import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s40217 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391851) (lf 90117) (lf 90117)) (node (lf 483371) (lf 9371927873127721943092) (lf 483371) (lf 483371)) (node (lf 5973368901) (lf 16845832248) (lf 5973368901) (lf 5973368901)) (node (lf 13577312604388730732592) (lf 8191147084731138834454) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 13624270987) (lf 1026919680013271092) (lf 13624270987) (lf 13624270987)) (node (lf 29140480991253) (lf 8412679170193105797178) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765696389844770185242) (lf 90169349013516) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 8523800679) (lf 855771894291857440) (lf 8523800679) (lf 8523800679))) (node (node (lf 1253401) (lf 126452763508832) (lf 1253401) (lf 1253401)) (node (lf 1126004372998013082) (lf 9371972930014716657754) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332287299617) (lf 936836692953399328) (lf 53332287299617) (lf 53332287299617)) (node (lf 140203773386943) (lf 101166210285606) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1319065) (lf 837764095133827116) (lf 1319065) (lf 1319065)) (node (lf 5973286983) (lf 1022405086275698708) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803303) (lf 90169885884436) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277113) (lf 1044939574134423612) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335443) (lf 3506547) (lf 1335443) (lf 1335443)) (node (lf 59927477723173) (lf 9150666023434607001652) (lf 59927477723173) (lf 59927477723173)) (node (lf 103367511432038939215151174) (lf 12751495230) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958547) (lf 114359276273686) (lf 958547) (lf 958547))) (node (node (lf 2214731789) (lf 119855827861558) (lf 2214731789) (lf 2214731789)) (node (lf 1098979476296319140) (lf 1135009369001033786) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510321755) (lf 8191237151226128269324) (lf 6510321755) (lf 6510321755)) (node (lf 66527500640313) (lf 118757993938976) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416393365) (lf 1117018059967332359) (lf 12416393365) (lf 12416393365)) (node (lf 8523341883) (lf 1080990361923141728) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280612) (lf 11141234726) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227913) (lf 118758396592166) (lf 3227913) (lf 3227913))) (node (node (lf 99517413499043) (lf 9298140892434703007788) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638077641) (lf 10067140630) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052578913616040) (lf 990873288056471572) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3490125) (lf 15570108476) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1171591) (lf 3506557) (lf 1171591) (lf 1171591)) (node (lf 1360121175547920422) (lf 1080981565829988406) (lf 1360121175547920422) (lf 1360121175547920422)) (node (lf 118211661586583) (lf 15235416144) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023635) (lf 90170288537626) (lf 2023635) (lf 2023635))) (node (node (lf 7674638256168252850316) (lf 138547525812278) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93696104730989123407855638) (lf 9372080998813587701818) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510338135) (lf 9933275156) (lf 6510338135) (lf 6510338135)) (node (lf 9187586568371679461560) (lf 7231952429390097743908) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805797005) (lf 1144046255808168048) (lf 10805797005) (lf 10805797005)) (node (lf 12349472928) (lf 9298276031209849946212) (lf 12349472928) (lf 12349472928)) (node (lf 57731273252903) (lf 1044939576684904510) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211553) (lf 107763951239216) (lf 3211553) (lf 3211553))) (node (node (lf 88859811120682653817520134) (lf 9372026947921477763116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 22415016006) (lf 15235022880) (lf 22415016006) (lf 22415016006)) (node (lf 2056363) (lf 120956211920916) (lf 2056363) (lf 2056363)) (node (lf 3490135) (lf 8191291225207982391364) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1253521) (lf 94566926254124) (lf 1253521) (lf 1253521)) (node (lf 16174686353) (lf 1035953265466703926) (lf 16174686353) (lf 16174686353)) (node (lf 8120901705) (lf 747675612864626700) (lf 8120901705) (lf 8120901705)) (node (lf 8389566517) (lf 8191345245313766752282) (lf 8389566517) (lf 8389566517))) (node (node (lf 1220629) (lf 1144016568994218042) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 9150666042126304673878) (lf 16711622809) (lf 16711622809)) (node (lf 140202699612375) (lf 792718206342397978) (lf 140202699612375) (lf 140202699612375)) (node (lf 14020088513050138345532) (lf 8191237164420267802660) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 4228128795) (lf 8412526040109193527340) (lf 4228128795) (lf 4228128795)) (node (lf 125357547602052) (lf 1022413881831981068) (lf 125357547602052) (lf 125357547602052)) (node (lf 66527500755045) (lf 14899331166) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522863) (lf 108863999754296) (lf 3522863) (lf 3522863))) (node (node (lf 7046897705) (lf 837768493180338228) (lf 7046897705) (lf 7046897705)) (node (lf 131955422724240) (lf 15235072038) (lf 131955422724240) (lf 131955422724240)) (node (lf 16175177901) (lf 720658407778156566) (lf 16175177901) (lf 16175177901)) (node (lf 3490145) (lf 8191327260602071187536) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539307) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 1116991671688233012) (lf 11611234443) (lf 11611234443)) (node (lf 6241853509) (lf 118753900298300) (lf 6241853509) (lf 6241853509)) (node (lf 132507057856721) (lf 855766396733718550) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1155085) (lf 1035926879402246196) (lf 1155085) (lf 1155085)) (node (lf 33538661720085) (lf 9298122885732774887482) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610379350219) (lf 91268860657676) (lf 122610379350219) (lf 122610379350219)) (node (lf 7986798647) (lf 7969849211738563002400) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972893719) (lf 136347495694343) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860085) (lf 9371981937213971415130) (lf 68723570860085) (lf 68723570860085)) (node (lf 12986944727638820388896) (lf 1044923084010487840) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 1148555359906676926) (lf 990883183661121574) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 11208532131) (lf 9150422824656682041388) (lf 11208532131) (lf 11208532131)) (node (lf 7047028805) (lf 124804502355988) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803301) (lf 91269397528596) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440955) (lf 1044942872669356092) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 97318390292621) (lf 9372062981116543303732) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038389123694614) (lf 16845930564) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974899) (lf 8560289131788860375062) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 125353251864630) (lf 5436088337) (lf 5436088337)) (node (lf 1098979476296204436) (lf 9150611983537613340730) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8389369947) (lf 114358605185036) (lf 8389369947) (lf 8389369947)) (node (lf 113643491687329514818043960) (lf 122056528871456) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14564139161) (lf 1144039658738401380) (lf 14564139161) (lf 14564139161)) (node (lf 1040447) (lf 1117024657037197408) (lf 1040447) (lf 1040447)) (node (lf 130307766132901) (lf 101164599705656) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244301) (lf 828759092486406192) (lf 3244301) (lf 3244301))) (node (node (lf 125905692598437) (lf 1080958476085887020) (lf 125905692598437) (lf 125905692598437)) (node (lf 119860392116362) (lf 1044959918455324698) (lf 119860392116362) (lf 119860392116362)) (node (lf 1630370142565974058) (lf 104463537258516) (lf 1630370142565974058) (lf 1630370142565974058)) (node (lf 3457359) (lf 7969930293024530235454) (lf 3457359) (lf 3457359)))) (node (node (node (lf 335877) (lf 3408255) (lf 335877) (lf 335877)) (node (lf 1450033) (lf 1026940568519524406) (lf 1450033) (lf 1450033)) (node (lf 135804116066455) (lf 14496325720) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056371) (lf 101165404979226) (lf 2056371) (lf 2056371))) (node (node (lf 5570207763) (lf 102263507648570) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136309) (lf 9298140915524447191126) (lf 66524279136309) (lf 66524279136309)) (node (lf 794719) (lf 792716007319142422) (lf 794719) (lf 794719)) (node (lf 1024123) (lf 101166076067876) (lf 1024123) (lf 1024123))) (node (node (lf 14832328845) (lf 1144050653720461432) (lf 14832328845) (lf 14832328845)) (node (lf 14161584323) (lf 9298240003512342544486) (lf 14161584323) (lf 14161584323)) (node (lf 13208400238163494748198) (lf 13154500676) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3227941) (lf 118759067680816) (lf 3227941) (lf 3227941))) (node (node (lf 126455112851590) (lf 837768490630168628) (lf 126455112851590) (lf 126455112851590)) (node (lf 1712209) (lf 124805576097828) (lf 1712209) (lf 1712209)) (node (lf 7584194661) (lf 5903651740395191353366) (lf 7584194661) (lf 7584194661)) (node (lf 3277145) (lf 8560262135479863541828) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1646745) (lf 1035922481221517356) (lf 1646745) (lf 1646745)) (node (lf 3959857203) (lf 1144039658134208566) (lf 3959857203) (lf 3959857203)) (node (lf 136903762043081) (lf 9530605580) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980582645) (lf 127553684439066) (lf 16980582645) (lf 16980582645))) (node (node (lf 810731505810817156) (lf 1035945571099918422) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33539064487963) (lf 9372062999808240975958) (lf 33539064487963) (lf 33539064487963)) (node (lf 17047478490) (lf 936833394418515994) (lf 17047478490) (lf 17047478490)) (node (lf 139105000128748) (lf 114360215797796) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 6375858209) (lf 9371756731943835041836) (lf 6375858209) (lf 6375858209)) (node (lf 6912925767) (lf 1022435872064864268) (lf 6912925767) (lf 6912925767)) (node (lf 66527500755017) (lf 7010438369321756573716) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375413) (lf 114361557975096) (lf 3375413) (lf 3375413))) (node (node (lf 15637749927) (lf 9297996781644673400884) (lf 15637749927) (lf 15637749927)) (node (lf 1728595) (lf 1022424879364341808) (lf 1728595) (lf 1728595)) (node (lf 1135039063399366828) (lf 8117288050842128351254) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3424613) (lf 120960238452816) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 8855464075059188760628) (lf 1417261) (lf 1417261)) (node (lf 12544308438262711205956) (lf 811068) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 1085498367919587536) (lf 7969849206241004863510) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11611021453) (lf 1116991671687872519) (lf 11611021453) (lf 11611021453)) (node (lf 101716973740197) (lf 8855419042361449857082) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610245001371) (lf 96766418878476) (lf 122610245001371) (lf 122610245001371)) (node (lf 16712130775) (lf 107762877497376) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825475609) (lf 138546787385351) (lf 3825475609) (lf 3825475609)) (node (lf 1423205656064114740) (lf 9298276025712291807322) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1876195) (lf 936838891976654884) (lf 1876195) (lf 1876195)) (node (lf 3416479) (lf 8117423167627042734118) (lf 3416479) (lf 3416479))) (node (node (lf 12013854883) (lf 8412679162496524402732) (lf 12013854883) (lf 12013854883)) (node (lf 13490512069) (lf 1022435872601735188) (lf 13490512069) (lf 13490512069)) (node (lf 136904835899561) (lf 7231952420594004721684) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195197) (lf 999913472794427452) (lf 3195197) (lf 3195197)))) (node (node (node (lf 565253) (lf 3506553) (lf 565253) (lf 565253)) (node (lf 792728653582860428) (lf 102261024309302) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610110881991) (lf 1044943973456347206) (lf 122610110881991) (lf 122610110881991)) (node (lf 111830139851395718072385586) (lf 720660606801412122) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456911) (lf 131950321729590) (lf 11879456911) (lf 11879456911)) (node (lf 31339772698647) (lf 9150620990736868098106) (lf 31339772698647) (lf 31339772698647)) (node (lf 1024093) (lf 120955675049996) (lf 1024093) (lf 1024093)) (node (lf 136905775325369) (lf 7010510435711887654948) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14698111123) (lf 1135033558861054054) (lf 14698111123) (lf 14698111123)) (node (lf 12819308705) (lf 1144050653250650208) (lf 12819308705) (lf 12819308705)) (node (lf 130307497435301) (lf 120955809267772) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277077) (lf 101166881374256) (lf 3277077) (lf 3277077))) (node (node (lf 8412490009117514285188) (lf 8486529189186280128556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6241689613) (lf 1022413883174158368) (lf 6241689613) (lf 6241689613)) (node (lf 1941707) (lf 107762072190996) (lf 1941707) (lf 1941707)) (node (lf 3391829) (lf 114361960628286) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1187975) (lf 3539327) (lf 1187975) (lf 1187975)) (node (lf 7583703057) (lf 1135026961187029046) (lf 7583703057) (lf 7583703057)) (node (lf 9076770979996205891734) (lf 16846127196) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9224480056518695862450) (lf 7231979445490303877146) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013707411) (lf 1035930177802911802) (lf 12013707411) (lf 12013707411)) (node (lf 11511308765289750265880) (lf 1080981565830070358) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6376087639) (lf 882787999866716182) (lf 6376087639) (lf 6376087639)) (node (lf 2072827) (lf 972867685371576356) (lf 2072827) (lf 2072827))) (node (node (lf 14832279693) (lf 1144052852743716988) (lf 14832279693) (lf 14832279693)) (node (lf 8338874188302428700867) (lf 9372081023002843512934) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 990906276761010256) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440941) (lf 855785088431390776) (lf 3440941) (lf 3440941))) (node (node (lf 3288670247) (lf 1026919677798301748) (lf 3288670247) (lf 3288670247)) (node (lf 7583965257) (lf 15235055652) (lf 7583965257) (lf 7583965257)) (node (lf 8389501029) (lf 7674539171474529533974) (lf 8389501029) (lf 8389501029)) (node (lf 3473755) (lf 127556503011396) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1812045835) (lf 1135001673023848492) (lf 1812045835) (lf 1812045835)) (node (lf 12148170899) (lf 1144040757645852726) (lf 12148170899) (lf 12148170899)) (node (lf 136354006220952) (lf 8191020978444014092300) (lf 136354006220952) (lf 136354006220952)) (node (lf 16980549813) (lf 7674593220167616217120) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838921751) (lf 1080983766262743130) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 1080983764853325914) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690051153) (lf 1044919785475604506) (lf 53332690051153) (lf 53332690051153)) (node (lf 2089087) (lf 122056797306916) (lf 2089087) (lf 2089087))) (node (node (lf 6375858199) (lf 94564442882092) (lf 6375858199) (lf 6375858199)) (node (lf 963880284776317062) (lf 124804637245462) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66528037642313) (lf 7674566191972782178324) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359031) (lf 120958627840056) (lf 3359031) (lf 3359031))) (node (node (lf 12416589993) (lf 9150548929844295155764) (lf 12416589993) (lf 12416589993)) (node (lf 6107586579) (lf 11811971120) (lf 6107586579) (lf 6107586579)) (node (lf 139654084813030) (lf 6125057705276382412822) (lf 139654084813030) (lf 139654084813030)) (node (lf 3359079) (lf 8560280160873489334360) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (node (lf 33538393350181) (lf 8855473082258443518004) (lf 33538393350181) (lf 33538393350181)) (node (lf 1761367) (lf 936853182742134846) (lf 1761367) (lf 1761367)) (node (lf 1085498367650955440) (lf 107762206408726) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 79174434898054) (lf 1144013270325116980) (lf 79174434898054) (lf 79174434898054)) (node (lf 134702591025317) (lf 1026922976333529146) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224362949183415074970) (lf 972854491232043020) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1144050661371723990) (lf 8191291205416773091360) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 10805780631) (lf 1035953267547095140) (lf 10805780631) (lf 10805780631)) (node (lf 4228341815) (lf 1080989262411497568) (lf 4228341815) (lf 4228341815)) (node (lf 1876069) (lf 891803995214495782) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 7969930279830390702118) (lf 3547567) (lf 3547567))) (node (node (lf 55528894341157) (lf 8412697176895033917484) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399365) (lf 16845537300) (lf 14027399365) (lf 14027399365)) (node (lf 9150666052579048063144) (lf 8191183112428646236180) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375437) (lf 14496235580) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1613957) (lf 3391869) (lf 1613957) (lf 1613957)) (node (lf 1062944631225090188) (lf 1135009369000722486) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441649815) (lf 1022435876628267088) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007251) (lf 8117288053041151606810) (lf 2007251) (lf 2007251))) (node (node (lf 14026940557) (lf 136348368306230) (lf 14026940557) (lf 14026940557)) (node (lf 30239992635415) (lf 9298239979323086733370) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690034775) (lf 720657313769455636) (lf 53332690034775) (lf 53332690034775)) (node (lf 136904835801273) (lf 8560081973902582349860) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120409073868947) (lf 1117024657909678192) (lf 120409073868947) (lf 120409073868947)) (node (lf 12752191664) (lf 9371981942711529554020) (lf 12752191664) (lf 12752191664)) (node (lf 8707908163813707907236) (lf 936853185627815998) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3293463) (lf 1044931877553012784) (lf 3293463) (lf 3293463))) (node (node (lf 1368103) (lf 9371972904725949218860) (lf 1368103) (lf 1368103)) (node (lf 1495254456089575436) (lf 1022435873407041568) (lf 1495254456089575436) (lf 1495254456089575436)) (node (lf 1958091) (lf 114359142055956) (lf 1958091) (lf 1958091)) (node (lf 3359063) (lf 120959030493246) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1187973) (lf 94566925910060) (lf 1187973) (lf 1187973)) (node (lf 11879686289) (lf 131948912312374) (lf 11879686289) (lf 11879686289)) (node (lf 6510288983) (lf 15571116136) (lf 6510288983) (lf 6510288983)) (node (lf 991349) (lf 108861986488346) (lf 991349) (lf 991349))) (node (node (lf 14161207443) (lf 1116994971095728186) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 8855464093750886432854) (lf 16711622837) (lf 16711622837)) (node (lf 8523604055) (lf 999881590178562070) (lf 8523604055) (lf 8523604055)) (node (lf 2072701) (lf 7231979450987862016036) (lf 2072701) (lf 2072701))) (node (node (lf 120957017735308) (lf 6862999537914772619308) (lf 120957017735308) (lf 120957017735308)) (node (lf 827461) (lf 9372081032898448162936) (lf 827461) (lf 827461)) (node (lf 9076843046387410583718) (lf 14496677976) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408175) (lf 104465953177656) (lf 3408175) (lf 3408175))) (node (node (lf 3825541157) (lf 1135006070465806388) (lf 3825541157) (lf 3825541157)) (node (lf 6510223377) (lf 1022424878693253158) (lf 6510223377) (lf 6510223377)) (node (lf 8389500973) (lf 8559982887014198624278) (lf 8389500973) (lf 8389500973)) (node (lf 3375457) (lf 120959567364166) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11476770955) (lf 98965106638900) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 1135043453861691446) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 87970325725196) (lf 1794139) (lf 1794139)) (node (lf 8523817079) (lf 7674674284960909033504) (lf 8523817079) (lf 8523817079))) (node (node (lf 963853893275631750) (lf 1144034161046044762) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911276699) (lf 8486529214475047567450) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332689952801) (lf 828750301896310816) (lf 53332689952801) (lf 53332689952801)) (node (lf 1720444884831944766) (lf 8191147093527231856678) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 1318945) (lf 1135001672419295276) (lf 1318945) (lf 1318945)) (node (lf 1035945575395639430) (lf 124809334866012) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751488355205487591464) (lf 7010501419716539875348) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3506487) (lf 936853181466918972) (lf 3506487) (lf 3506487))) (node (node (lf 1400875) (lf 8486484157588052852788) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 990893079735795768) (lf 14698569923) (lf 14698569923)) (node (lf 1657386792527921200) (lf 6494001593950499291158) (lf 1657386792527921200) (lf 1657386792527921200)) (node (lf 3506535) (lf 122060555403356) (lf 3506535) (lf 3506535)))))) (node (node (node (node (node (lf 155655) (lf 3441003) (lf 155655) (lf 155655)) (node (lf 352267) (lf 1026919677798645812) (lf 352267) (lf 352267)) (node (lf 5973368853) (lf 104460248924220) (lf 5973368853) (lf 5973368853)) (node (lf 132507192074449) (lf 8560081966206000955414) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11476885643) (lf 1026919677798285319) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286629) (lf 8486466146488078221370) (lf 33538930286629) (lf 33538930286629)) (node (lf 12765696388745191374874) (lf 747674507984289804) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8523800663) (lf 999887084515196960) (lf 8523800663) (lf 8523800663))) (node (node (lf 1677910037) (lf 131950321729632) (lf 1677910037) (lf 1677910037)) (node (lf 1126002723126591642) (lf 8855473103149164445786) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12986944728738600517712) (lf 972865489972428832) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555360443678942) (lf 855775192826740774) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1319057) (lf 8412553061706957799468) (lf 1319057) (lf 1319057)) (node (lf 7047028807) (lf 1022407285298987028) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404873) (lf 747678906030800916) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309881) (lf 12751192124) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597587) (lf 3539315) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651620) (lf 9298239976024551850036) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 103367511432038939215151126) (lf 15235268670) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958515) (lf 118757322850326) (lf 958515) (lf 958515))) (node (node (lf 3288473613) (lf 8926265398) (lf 3288473613) (lf 3288473613)) (node (lf 1098979476296319124) (lf 1144016568389992506) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057755) (lf 107761535320076) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872496543863466164312) (lf 8191345248612301635616) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14563877013) (lf 1135032459349426276) (lf 14563877013) (lf 14563877013)) (node (lf 516151) (lf 1117019159478976608) (lf 516151) (lf 516151)) (node (lf 107598678076771388835266596) (lf 855780695753605168) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260681) (lf 120957419880486) (lf 3260681) (lf 3260681))) (node (node (lf 125905692565667) (lf 9371927868729675431980) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638143177) (lf 15234940950) (lf 15638143177) (lf 15638143177)) (node (lf 893027) (lf 1044916484390223892) (lf 893027) (lf 893027)) (node (lf 3359055) (lf 7969876249829001691198) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1237127) (lf 3539325) (lf 1237127) (lf 1237127)) (node (lf 166030416937002) (lf 1117010363385823286) (lf 166030416937002) (lf 166030416937002)) (node (lf 135804653068487) (lf 16846028880) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023603) (lf 91269800181786) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 139646903238710) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 981902372954128470) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 69825498701911) (lf 693636815516811286) (lf 69825498701911) (lf 69825498701911)) (node (lf 1121531562716496056) (lf 7674674287159932289060) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14832378011) (lf 1135043453861691397) (lf 14832378011) (lf 14832378011)) (node (lf 1597507) (lf 9372063007504822370404) (lf 1597507) (lf 1597507)) (node (lf 65427854647335) (lf 12751847486) (lf 65427854647335) (lf 65427854647335)) (node (lf 3244321) (lf 108863462883376) (lf 3244321) (lf 3244321))) (node (node (lf 92370185240710) (lf 9298276000423524368428) (lf 92370185240710) (lf 92370185240710)) (node (lf 22415130704) (lf 1022408385884373028) (lf 22415130704) (lf 22415130704)) (node (lf 1663147) (lf 8560289130689348747284) (lf 1663147) (lf 1663147)) (node (lf 3539287) (lf 8560226106682844512324) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1384593) (lf 94567060471852) (lf 1384593) (lf 1384593)) (node (lf 1080961228892078224) (lf 1080989262411497526) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526963769417) (lf 855762003921715212) (lf 66526963769417) (lf 66526963769417)) (node (lf 958565) (lf 120956614574106) (lf 958565) (lf 958565))) (node (node (lf 10182836929063844724740) (lf 117656804655190) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1116994424494424216) (lf 9298239994716249522262) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 139652943790294) (lf 828747003361427482) (lf 139652943790294) (lf 139652943790294)) (node (lf 114852565098911132447113276) (lf 107763145932836) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6375612443) (lf 8486313016404165951532) (lf 6375612443) (lf 6375612443)) (node (lf 125357748953220) (lf 124803965485068) (lf 125357748953220) (lf 125357748953220)) (node (lf 66528037642343) (lf 15570419816) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211569) (lf 7969930289725995352120) (lf 3211569) (lf 3211569))) (node (node (lf 11342766245) (lf 8412553066105004310580) (lf 11342766245) (lf 11342766245)) (node (lf 16107839632) (lf 16845684774) (lf 16107839632) (lf 16107839632)) (node (lf 16980484325) (lf 7010483406417541988374) (lf 16980484325) (lf 16980484325)) (node (lf 3514795) (lf 8560262142076933308496) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 12550758563) (lf 1135006070466150452) (lf 12550758563) (lf 12550758563)) (node (lf 6241853461) (lf 124809065988156) (lf 6241853461) (lf 6241853461)) (node (lf 132507057856689) (lf 999881586957058070) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9887652990688889487364) (lf 1080962875541815348) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93091568025198314593337380) (lf 981886979791339578) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610379350171) (lf 6789194529629104635916) (lf 122610379350171) (lf 122610379350171)) (node (lf 7986667575) (lf 8191210140623480274976) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214797333) (lf 136348502524000) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860077) (lf 9150666044325327929434) (lf 68723570860077) (lf 68723570860077)) (node (lf 1859683) (lf 10738581536) (lf 1859683) (lf 1859683)) (node (lf 9408965512754617893054) (lf 11140562982) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11476967587) (lf 9297996777246626889772) (lf 11476967587) (lf 11476967587)) (node (lf 5973352521) (lf 1022421578950361108) (lf 5973352521) (lf 5973352521)) (node (lf 132506789388489) (lf 8191147083631627206676) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473723) (lf 13153894460) (lf 3473723) (lf 3473723)))) (node (node (node (lf 106501) (lf 3424633) (lf 106501) (lf 106501)) (node (lf 97318390243469) (lf 9372080995515052818484) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610110882003) (lf 1022435875957178438) (lf 122610110882003) (lf 122610110882003)) (node (lf 811091) (lf 122055857782806) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 125353386082358) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930803) (lf 9298185936127558189114) (lf 34638441930803) (lf 34638441930803)) (node (lf 794717) (lf 8117540246923703418892) (lf 794717) (lf 794717)) (node (lf 13872496542763149099064) (lf 127554087092256) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1269787) (lf 1080990363332509798) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 1135039055815114848) (lf 17114325179) (lf 17114325179)) (node (lf 134705812644037) (lf 936849887092932664) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260685) (lf 7231952435987167510576) (lf 3260685) (lf 3260685))) (node (node (lf 125906229469349) (lf 1116987273641721900) (lf 125906229469349) (lf 125906229469349)) (node (lf 6241787973) (lf 15234973722) (lf 6241787973) (lf 6241787973)) (node (lf 1958125) (lf 7305793440084505690132) (lf 1958125) (lf 1958125)) (node (lf 3490127) (lf 8117504245614475083838) (lf 3490127) (lf 3490127)))) (node (node (node (lf 335889) (lf 3441023) (lf 335889) (lf 335889)) (node (lf 3288702993) (lf 1035947767908483126) (lf 3288702993) (lf 3288702993)) (node (lf 9076798002144061571270) (lf 15235481688) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1859795) (lf 855768595756974106) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 102263641866298) (lf 1812127763) (lf 1812127763)) (node (lf 66524279136281) (lf 9371927891819419615318) (lf 66524279136281) (lf 66524279136281)) (node (lf 8523620447) (lf 828744804338171926) (lf 8523620447) (lf 8523620447)) (node (lf 1040507) (lf 855774093315112996) (lf 1040507) (lf 1040507))) (node (node (lf 10805747853) (lf 1144050653250650119) (lf 10805747853) (lf 10805747853)) (node (lf 13624729795) (lf 9372026979807314968678) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 999907978457628742) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260709) (lf 120958090969136) (lf 3260709) (lf 3260709))) (node (node (lf 126455045701766) (lf 963869282075590708) (lf 126455045701766) (lf 126455045701766)) (node (lf 794705) (lf 137999715631140) (lf 794705) (lf 794705)) (node (lf 8389533805) (lf 6493947550754970746902) (lf 8389533805) (lf 8389533805)) (node (lf 3359067) (lf 118760409858116) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1646761) (lf 1035922481355735084) (lf 1646761) (lf 1646761)) (node (lf 3959873587) (lf 1080990361923141686) (lf 3959873587) (lf 3959873587)) (node (lf 136903762043033) (lf 6051198665889813790732) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712114405) (lf 7231862355198526914592) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237015) (lf 1117010364258517078) (lf 1237015) (lf 1237015)) (node (lf 33539064422427) (lf 9372081014206750490710) (lf 33539064422427) (lf 33539064422427)) (node (lf 17047478486) (lf 972862191437545498) (lf 17047478486) (lf 17047478486)) (node (lf 139105000128732) (lf 8117540260117842952228) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 4228079639) (lf 837764092583657516) (lf 4228079639) (lf 4228079639)) (node (lf 118210990497987) (lf 1022438071088152588) (lf 118210990497987) (lf 118210990497987)) (node (lf 66528037642341) (lf 82473304375316) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424565) (lf 8117540271112959230008) (lf 3424565) (lf 3424565))) (node (node (lf 11879653541) (lf 9371783757939645825076) (lf 11879653541) (lf 11879653541)) (node (lf 712787) (lf 1022435874480783408) (lf 712787) (lf 712787)) (node (lf 16175194343) (lf 8191075027137100775446) (lf 16175194343) (lf 16175194343)) (node (lf 3457381) (lf 122059750096976) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 1138823) (lf 1138823)) (node (lf 33538124898341) (lf 9150611980239078457396) (lf 33538124898341) (lf 33538124898341)) (node (lf 12544308438262711205908) (lf 1859644) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 1085498367919587504) (lf 8191210135125922136086) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 774698310208405636) (lf 1116991672695062580) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101716973740181) (lf 9150566947541339553850) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956933029675210) (lf 7231952416195958210572) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114783975) (lf 108862389141536) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972959257) (lf 138547525812320) (lf 5972959257) (lf 5972959257)) (node (lf 1423205656064114732) (lf 9372063002007264231514) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1892579) (lf 999889286759956516) (lf 1892579) (lf 1892579)) (node (lf 3449251) (lf 104464745218086) (lf 3449251) (lf 3449251))) (node (node (lf 8338730055520019054755) (lf 9150548925446248644652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399367) (lf 1022438071625023508) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803273) (lf 7674674278363839266836) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244349) (lf 13959299132) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1155205) (lf 3187075) (lf 1155205) (lf 1155205)) (node (lf 1062946280693907620) (lf 1026922976333217846) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 135804653084887) (lf 15235334214) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023669) (lf 7010483408616565243930) (lf 2023669) (lf 2023669))) (node (node (lf 14026940559) (lf 131948911968263) (lf 14026940559) (lf 14026940559)) (node (lf 65424767508519) (lf 9298194943326812946490) (lf 65424767508519) (lf 65424767508519)) (node (lf 16980353243) (lf 122055186694156) (lf 16980353243) (lf 16980353243)) (node (lf 136905641238745) (lf 91270471270436) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12550627467) (lf 1135033558995271782) (lf 12550627467) (lf 12550627467)) (node (lf 12819243169) (lf 1144052852273938528) (lf 12819243169) (lf 12819243169)) (node (lf 134705543946405) (lf 122055320911932) (lf 134705543946405) (lf 134705543946405)) (node (lf 3293461) (lf 855780690384879664) (lf 3293461) (lf 3293461))) (node (node (lf 8412526037914533249156) (lf 8855464070661142249516) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1495254456089575492) (lf 124805307662368) (lf 1495254456089575492) (lf 1495254456089575492)) (node (lf 1941675) (lf 7969930269934786052116) (lf 1941675) (lf 1941675)) (node (lf 3424597) (lf 8117540274411494113342) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1253511) (lf 8925921287) (lf 1253511) (lf 1253511)) (node (lf 11216124826914660876304) (lf 1144034160575987766) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798002144061472918) (lf 14898978910) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007157) (lf 7969849208440028119066) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 1035930177937129530) (lf 14161191059) (lf 14161191059)) (node (lf 11511308765289616048152) (lf 1117010363385905238) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8523604059) (lf 936831195395260438) (lf 8523604059) (lf 8523604059)) (node (lf 2089211) (lf 990882084149493796) (lf 2089211) (lf 2089211))) (node (node (lf 87971266199692) (lf 1144052852273938439) (lf 87971266199692) (lf 87971266199692)) (node (lf 1613893) (lf 9298276037806919712880) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 999913476015767632) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457325) (lf 936849882932019256) (lf 3457325) (lf 3457325))) (node (node (lf 3825541159) (lf 1035926877187260468) (lf 3825541159) (lf 3825541159)) (node (lf 7584096337) (lf 16845668388) (lf 7584096337) (lf 7584096337)) (node (lf 893029) (lf 7969687076654419230742) (lf 893029) (lf 893029)) (node (lf 3490139) (lf 114362497499206) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2885787659) (lf 1144008872278605868) (lf 2885787659) (lf 2885787659)) (node (lf 12550824099) (lf 1117024657037197366) (lf 12550824099) (lf 12550824099)) (node (lf 1117012018962432152) (lf 81373255860236) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16443547829) (lf 91270202834976) (lf 16443547829) (lf 16443547829))) (node (node (lf 84023517546404981246148614) (lf 1117012562409111557) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178115550791936065562) (lf 1117012562409160794) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690051105) (lf 10335928346) (lf 53332690051105) (lf 53332690051105)) (node (lf 1720444884832141406) (lf 127554355527716) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 1288081174635479066) (lf 1026915279751790636) (lf 1288081174635479066) (lf 1288081174635479066)) (node (lf 1035937878814244998) (lf 124804905680922) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66528037642281) (lf 7969714097152671875092) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408183) (lf 122058139484216) (lf 3408183) (lf 3408183))) (node (node (lf 15637815465) (lf 9298122882434240004148) (lf 15637815465) (lf 15637815465)) (node (lf 14698602707) (lf 15235153968) (lf 14698602707) (lf 14698602707)) (node (lf 1974385) (lf 738672806287671318) (lf 1974385) (lf 1974385)) (node (lf 3408231) (lf 120960775323736) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1204363) (lf 3391859) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 9150620987438333214772) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106587207) (lf 972881979761164350) (lf 48934106587207) (lf 48934106587207)) (node (lf 1085497268139327664) (lf 108861718052886) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 9664848006) (lf 1144013270459334708) (lf 9664848006) (lf 9664848006)) (node (lf 134702591025301) (lf 1035930175722487866) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956382669815962) (lf 9395732492) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2039929) (lf 114359947362336) (lf 2039929) (lf 2039929))) (node (node (lf 12416393367) (lf 1080989263820882020) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705591) (lf 1117018059967332448) (lf 69823216705591) (lf 69823216705591)) (node (lf 59930430971941) (lf 936839991488282662) (lf 59930430971941) (lf 59930430971941)) (node (lf 3383707) (lf 8117504232420335550502) (lf 3383707) (lf 3383707))) (node (node (lf 88253503491431971867082756) (lf 8486484153190006341676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564270277) (lf 82470016352278) (lf 14564270277) (lf 14564270277)) (node (lf 8855486620552901755048) (lf 101165002326036) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3391821) (lf 999920069864292412) (lf 3391821) (lf 3391821)))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (node (lf 1062946280693858444) (lf 1144016568389681206) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 135804250415255) (lf 1022438075651555408) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007219) (lf 8191075029336124031002) (lf 2007219) (lf 2007219))) (node (node (lf 11879587985) (lf 136347495350279) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 9372026955618059157562) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338139) (lf 747678911533727764) (lf 6510338139) (lf 6510338139)) (node (lf 1121531563521933528) (lf 96768029491236) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 120409073868939) (lf 1117024658043895920) (lf 120409073868939) (lf 120409073868939)) (node (lf 12752191648) (lf 9150666049822886068324) (lf 12752191648) (lf 12752191648)) (node (lf 9003056068993060733092) (lf 972881982646845502) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408159) (lf 11811651632) (lf 3408159) (lf 3408159))) (node (node (lf 3691323431) (lf 8855473077860397006892) (lf 3691323431) (lf 3691323431)) (node (lf 1495254456089477132) (lf 1022438072430329888) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 1958059) (lf 8191327227616722354196) (lf 1958059) (lf 1958059)) (node (lf 3408215) (lf 122058542137406) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1253509) (lf 94567060127788) (lf 1253509) (lf 1253509)) (node (lf 16174686381) (lf 136347495694390) (lf 16174686381) (lf 16174686381)) (node (lf 8120901719) (lf 16846225512) (lf 8120901719) (lf 8120901719)) (node (lf 8121131061) (lf 8191291202118238208026) (lf 8121131061) (lf 8121131061))) (node (node (lf 12013756563) (lf 1135009369605242938) (lf 12013756563) (lf 12013756563)) (node (lf 136901614280873) (lf 9150611998930776129622) (lf 136901614280873) (lf 136901614280873)) (node (lf 778327) (lf 1044917586452348950) (lf 778327) (lf 778327)) (node (lf 14020088513050675347548) (lf 7969849213937586257956) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 120956615032972) (lf 7896017206044386557996) (lf 120956615032972) (lf 120956615032972)) (node (lf 125907571876035) (lf 124804100358156) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870067985174806694) (lf 999920073085534300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440943) (lf 7969876246530466807864) (lf 3440943) (lf 3440943))) (node (node (lf 7046766629) (lf 1144013269854765108) (lf 7046766629) (lf 7046766629)) (node (lf 7583965201) (lf 1022425978204897318) (lf 7583965201) (lf 7583965201)) (node (lf 892973) (lf 84672461881366) (lf 892973) (lf 892973)) (node (lf 3408225) (lf 122059079008326) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13624254603) (lf 837768495663366196) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286643) (lf 1144050653250650166) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278171) (lf 6789140486433576091660) (lf 51133398278171) (lf 51133398278171)) (node (lf 8121147495) (lf 7969822190140798730272) (lf 8121147495) (lf 8121147495))) (node (node (lf 963853893275631750) (lf 1144034161180262490) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911211163) (lf 8855464095949909688410) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332555800657) (lf 87970460172320) (lf 53332555800657) (lf 53332555800657)) (node (lf 14093884496544902398014) (lf 8560081975002093977638) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6509830169) (lf 1144008871808253996) (lf 6509830169) (lf 6509830169)) (node (lf 1646665) (lf 1163363) (lf 1646665) (lf 1646665)) (node (lf 132506789404901) (lf 7674584206371291693076) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522871) (lf 972881979022753852) (lf 3522871) (lf 3522871))) (node (node (lf 368683) (lf 8855419039062914973748) (lf 368683) (lf 368683)) (node (lf 14698569875) (lf 1044959920468590648) (lf 14698569875) (lf 14698569875)) (node (lf 13577312604388730732592) (lf 747680005542428694) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3539303) (lf 127558247841886) (lf 3539303) (lf 3539303)))))) (node (node (node (node (node (lf 155659) (lf 3457387) (lf 155659) (lf 155659)) (node (lf 11611234467) (lf 1035926877187604532) (lf 11611234467) (lf 11611234467)) (node (lf 6241804357) (lf 124807723647036) (lf 6241804357) (lf 6241804357)) (node (lf 132507192074417) (lf 96767089967126) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13624369291) (lf 1026919680147488820) (lf 13624369291) (lf 13624369291)) (node (lf 33538930286613) (lf 8855401027962940342330) (lf 33538930286613) (lf 33538930286613)) (node (lf 12765696389844703002650) (lf 7010510422517748121612) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8523800631) (lf 10737909792) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214797335) (lf 136347495694341) (lf 2214797335) (lf 2214797335)) (node (lf 9224227823600260169882) (lf 9150621008329054142554) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738600517664) (lf 990879888481943584) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1148555360443678910) (lf 882796790993616934) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1335331) (lf 8486340038001930223660) (lf 1335331) (lf 1335331)) (node (lf 5436416069) (lf 1022413882368851988) (lf 5436416069) (lf 5436416069)) (node (lf 136904835915977) (lf 7010510426915794632724) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359035) (lf 990899676335603772) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 90673421238057828838834188) (lf 9372026952319524274228) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 103367511405016791359471638) (lf 16845881406) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974947) (lf 8191345243114743496726) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 6442893319) (lf 5435957261) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 8486529196882861523002) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761947) (lf 108861046964236) (lf 761947) (lf 761947)) (node (lf 13872496543863466164280) (lf 120957017227296) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416458905) (lf 1135032459483644004) (lf 12416458905) (lf 12416458905)) (node (lf 8523341879) (lf 1135033558256894048) (lf 8523341879) (lf 8523341879)) (node (lf 134706081112293) (lf 891809492772634672) (lf 134706081112293) (lf 134706081112293)) (node (lf 3293449) (lf 122056931524646) (lf 3293449) (lf 3293449))) (node (node (lf 125906229436579) (lf 1026915279752134700) (lf 125906229436579) (lf 125906229436579)) (node (lf 14698504387) (lf 16845553686) (lf 14698504387) (lf 14698504387)) (node (lf 892971) (lf 9932603412) (lf 892971) (lf 892971)) (node (lf 3408207) (lf 8117450202418946539582) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (node (lf 166030416936998) (lf 1135024762163740726) (lf 166030416936998) (lf 166030416936998)) (node (lf 122609976533143) (lf 1022438076188426328) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056419) (lf 8191147086930162090010) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 139647037456438) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 8855419057754612645974) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510338135) (lf 720658413281083414) (lf 6510338135) (lf 6510338135)) (node (lf 1121530463204868280) (lf 8117396144929766834212) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10403094669) (lf 1135043454465704056) (lf 10403094669) (lf 10403094669)) (node (lf 13356277955) (lf 9372081021903331885156) (lf 13356277955) (lf 13356277955)) (node (lf 13208400238713586335814) (lf 936856484162699332) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3277089) (lf 8191291214212866113584) (lf 3277089) (lf 3277089))) (node (node (lf 1035920284480454790) (lf 9372062976718496792620) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 183624750727238) (lf 1022413883442593828) (lf 183624750727238) (lf 183624750727238)) (node (lf 9224444023323630321834) (lf 122055723565076) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3211609) (lf 114362363281476) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1646737) (lf 1026915281966759980) (lf 1646737) (lf 1646737)) (node (lf 1466419) (lf 1117018059967332406) (lf 1466419) (lf 1466419)) (node (lf 66526963769369) (lf 936826797214531596) (lf 66526963769369) (lf 66526963769369)) (node (lf 7852564533) (lf 8560289133987883630618) (lf 7852564533) (lf 7852564533))) (node (node (lf 12147925139) (lf 1026938369496236039) (lf 12147925139) (lf 12147925139)) (node (lf 1531963) (lf 9372026971011221946454) (lf 1531963) (lf 1531963)) (node (lf 14967062742) (lf 855768601125699610) (lf 14967062742) (lf 14967062742)) (node (lf 14020088509751603462204) (lf 108862657576996) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 4228128791) (lf 9150395803058917769260) (lf 4228128791) (lf 4228128791)) (node (lf 1630279) (lf 1130511268005314572) (lf 1630279) (lf 1630279)) (node (lf 62129454243913) (lf 5903633724897170210836) (lf 62129454243913) (lf 62129454243913)) (node (lf 3244337) (lf 8117504242315940200504) (lf 3244337) (lf 3244337))) (node (node (lf 11879653543) (lf 8855274923874838855732) (lf 11879653543) (lf 11879653543)) (node (lf 131955422724240) (lf 124806381404208) (lf 131955422724240) (lf 131955422724240)) (node (lf 15906676909) (lf 7674566193072293806102) (lf 15906676909) (lf 15906676909)) (node (lf 3375461) (lf 118761215164496) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (node (lf 12550758539) (lf 1144013269855109172) (lf 12550758539) (lf 12550758539)) (node (lf 5973254165) (lf 124809334456380) (lf 5973254165) (lf 5973254165)) (node (lf 132507057660081) (lf 10066821142) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9731940491) (lf 1116991671687872517) (lf 9731940491) (lf 9731940491)) (node (lf 93091568025198314593337364) (lf 8412697184591615311930) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610245066955) (lf 7969786150348663422988) (lf 122610245066955) (lf 122610245066955)) (node (lf 17114800375) (lf 8560145022098342395936) (lf 17114800375) (lf 17114800375))) (node (node (lf 3825410069) (lf 138546787385349) (lf 3825410069) (lf 3825410069)) (node (lf 68723570810925) (lf 9298239996915272777818) (lf 68723570810925) (lf 68723570810925)) (node (lf 827491) (lf 747687707626749988) (lf 827491) (lf 827491)) (node (lf 3260675) (lf 7231979452087373643814) (lf 3260675) (lf 3260675))) (node (node (lf 12013838499) (lf 9371783753541599313964) (lf 12013838499) (lf 12013838499)) (node (lf 7047094345) (lf 1130511268542185492) (lf 7047094345) (lf 7047094345)) (node (lf 132506789388457) (lf 96766955749396) (lf 132506789388457) (lf 132506789388457)) (node (lf 3506491) (lf 990900775847247932) (lf 3506491) (lf 3506491)))) (node (node (node (lf 172037) (lf 3449251) (lf 172037) (lf 172037)) (node (lf 130304007577765) (lf 963872580610506806) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311441748167) (lf 1022438074980466758) (lf 119311441748167) (lf 119311441748167)) (node (lf 811059) (lf 127553416003606) (lf 811059) (lf 811059))) (node (node (lf 9731956877) (lf 126452897726518) (lf 9731956877) (lf 9731956877)) (node (lf 34638441930791) (lf 9371972912422530613306) (lf 34638441930791) (lf 34638441930791)) (node (lf 8389402717) (lf 118756651761676) (lf 8389402717) (lf 8389402717)) (node (lf 136905775456473) (lf 6789149506826970382372) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6107389979) (lf 1117019160351539302) (lf 6107389979) (lf 6107389979)) (node (lf 17047216314) (lf 1144046255204073568) (lf 17047216314) (lf 17047216314)) (node (lf 134705812644005) (lf 12349194296) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195157) (lf 8191183127821809025072) (lf 3195157) (lf 3195157))) (node (node (lf 125906229502117) (lf 1135001672419639340) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436383245) (lf 16845586458) (lf 5436383245) (lf 5436383245)) (node (lf 1941731) (lf 8191237155624174780436) (lf 1941731) (lf 1941731)) (node (lf 3539279) (lf 8191291221909447508030) (lf 3539279) (lf 3539279)))) (node (node (node (lf 79791760605869320014184452) (lf 3473791) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7583703085) (lf 1080983764853276726) (lf 7583703085) (lf 7583703085)) (node (lf 8191327264458147414166) (lf 14764761180) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1859763) (lf 999883785980313626) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 1026922978548154426) (lf 10134659219) (lf 10134659219)) (node (lf 11511025036863824265240) (lf 1026938369496318038) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6376087639) (lf 82472902033430) (lf 6376087639) (lf 6376087639)) (node (lf 1007707) (lf 882795691481989156) (lf 1007707) (lf 1007707))) (node (node (lf 14832378005) (lf 1144050653854679160) (lf 14832378005) (lf 14832378005)) (node (lf 14161600707) (lf 9298276032309361573990) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 13288718406) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309863) (lf 122057602613296) (lf 3309863) (lf 3309863))) (node (node (lf 1384489) (lf 981883680853508148) (lf 1384489) (lf 1384489)) (node (lf 925777) (lf 1130511269615927332) (lf 925777) (lf 925777)) (node (lf 925805) (lf 693636810013884438) (lf 925805) (lf 925805)) (node (lf 3391835) (lf 8191345268403510935620) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7379454317793767374980) (lf 1080958477495304236) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550840499) (lf 1117019159478976566) (lf 12550840499) (lf 12550840499)) (node (lf 136354006221000) (lf 6493920523659648335884) (lf 136354006221000) (lf 136354006221000)) (node (lf 16712114357) (lf 90170691190816) (lf 16712114357) (lf 16712114357))) (node (node (lf 3691192343) (lf 119855693693018) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665770) (lf 1026940568519573594) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139652943790294) (lf 990876589947060250) (lf 139652943790294) (lf 139652943790294)) (node (lf 139105000063196) (lf 118758262374436) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 6375563287) (lf 963864884029079596) (lf 6375563287) (lf 6375563287)) (node (lf 127008023060679) (lf 15234859020) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454227529) (lf 84672327663636) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473717) (lf 8191327247407931654200) (lf 3473717) (lf 3473717))) (node (node (lf 12416524453) (lf 963869282746941492) (lf 12416524453) (lf 12416524453)) (node (lf 745555) (lf 990888681689284656) (lf 745555) (lf 745555)) (node (lf 17114734831) (lf 8560009908611962896406) (lf 17114734831) (lf 17114734831)) (node (lf 3506533) (lf 127557308317776) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 9298185932829023305780) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308438262308438036) (lf 2056252) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 8892402629997261095088) (lf 104463671476246) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 79174434898054) (lf 1135006071070359604) (lf 79174434898054) (lf 79174434898054)) (node (lf 99517816152213) (lf 9298140900131284402234) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029675162) (lf 101164465455116) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114783959) (lf 7969930276531855818784) (lf 17114783959) (lf 17114783959))) (node (node (lf 5973155865) (lf 139646903238752) (lf 5973155865) (lf 5973155865)) (node (lf 1564735) (lf 9372081016405773746266) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 11007016996) (lf 1859779) (lf 1859779)) (node (lf 3482023) (lf 8117450189224807006246) (lf 3482023) (lf 3482023))) (node (node (lf 1351717) (lf 9298122878036193493036) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 1044959918052671508) (lf 14564270279) (lf 14564270279)) (node (lf 136905372803241) (lf 7969822183543728963604) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277117) (lf 990910671452045372) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (node (lf 8707655931444491223180) (lf 1080966172666970166) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122610110881943) (lf 16845946950) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056437) (lf 7674566195271317061658) (lf 2056437) (lf 2056437))) (node (node (lf 10805715085) (lf 131950455947318) (lf 10805715085) (lf 10805715085)) (node (lf 34638307680295) (lf 9371981919621785370682) (lf 34638307680295) (lf 34638307680295)) (node (lf 16913244378) (lf 127552744914956) (lf 16913244378) (lf 16913244378)) (node (lf 136905641238713) (lf 6789194542823244169252) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698111115) (lf 1144040758115811430) (lf 14698111115) (lf 14698111115)) (node (lf 12416589985) (lf 8855473108646722584676) (lf 12416589985) (lf 12416589985)) (node (lf 9003074085041039229124) (lf 1163324) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162391) (lf 972874282441343024) (lf 3162391) (lf 3162391))) (node (node (lf 8412526040113556504708) (lf 9150611975841031946284) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1495245659191148556) (lf 1022424878290599968) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 1958115) (lf 8191291198819703324692) (lf 1958115) (lf 1958115)) (node (lf 3473749) (lf 8560262132181328658494) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1384583) (lf 810742499852582956) (lf 1384583) (lf 1384583)) (node (lf 11879686313) (lf 125351037239350) (lf 11879686313) (lf 11879686313)) (node (lf 9076798001593970114710) (lf 15235530846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389599349) (lf 8191210137324945391642) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403111059) (lf 1080966174076698682) (lf 10403111059) (lf 10403111059)) (node (lf 12416622761) (lf 1135024762163822678) (lf 12416622761) (lf 12416622761)) (node (lf 778331) (lf 972859992414289942) (lf 778331) (lf 778331)) (node (lf 2056411) (lf 1044925280483246116) (lf 2056411) (lf 2056411))) (node (node (lf 990879889287708812) (lf 1144052852877934716) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 598085) (lf 9372063014101892137072) (lf 598085) (lf 598085)) (node (lf 9076870068535266394278) (lf 13959807056) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522861) (lf 990893079265771576) (lf 3522861) (lf 3522861))) (node (node (lf 7046766631) (lf 1080962874132054068) (lf 7046766631) (lf 7046766631)) (node (lf 7583965257) (lf 124805710315558) (lf 7583965257) (lf 7583965257)) (node (lf 7315693613) (lf 8117261029244364079126) (lf 7315693613) (lf 7315693613)) (node (lf 3539291) (lf 118760544075846) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9597722763) (lf 1144008872412823596) (lf 9597722763) (lf 9597722763)) (node (lf 12550824083) (lf 1135039055815114806) (lf 12550824083) (lf 12550824083)) (node (lf 1117012018962432152) (lf 82472767504396) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1135043461982748852) (lf 8191147090228696973344) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 118207768879251) (lf 1117012562409111559) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124557991190806554) (lf 1135026961187078234) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690018385) (lf 747685508603494432) (lf 53332690018385) (lf 53332690018385)) (node (lf 1720444884832141374) (lf 6789194543922755797030) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1288081174635479062) (lf 1080958476085542956) (lf 1288081174635479062) (lf 1288081174635479062)) (node (lf 8486466154191170060422) (lf 124805308334112) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807456308923179341512744) (lf 8191075026037589147668) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424567) (lf 127555697705016) (lf 3424567) (lf 3424567))) (node (node (lf 15637881001) (lf 981883681256456244) (lf 15637881001) (lf 15637881001)) (node (lf 14430134467) (lf 16845766704) (lf 14430134467) (lf 14430134467)) (node (lf 62129454063665) (lf 7231862349700968775702) (lf 62129454063665) (lf 62129454063665)) (node (lf 3424615) (lf 122060286967896) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1335435) (lf 3424627) (lf 1335435) (lf 1335435)) (node (lf 33538393350157) (lf 9298194940028278063156) (lf 33538393350157) (lf 33538393350157)) (node (lf 65427317923927) (lf 1022435875420307518) (lf 65427317923927) (lf 65427317923927)) (node (lf 974965) (lf 8117504223624242528278) (lf 974965) (lf 974965))) (node (node (lf 9597698182) (lf 102263507337270) (lf 9597698182) (lf 9597698182)) (node (lf 134702322458773) (lf 1080966172667281466) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810525) (lf 7969849200743446724620) (lf 1810525) (lf 1810525)) (node (lf 66528440295513) (lf 8117540257918819696672) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14563877015) (lf 1080989263955099748) (lf 14563877015) (lf 14563877015)) (node (lf 516155) (lf 1135032458745249888) (lf 516155) (lf 516155)) (node (lf 57731139018789) (lf 972868788507312166) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178761) (lf 8191291208715307974694) (lf 3178761) (lf 3178761))) (node (node (lf 88255274378863047984037892) (lf 8855419034664868462636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012101) (lf 972859989528608790) (lf 15638012101) (lf 15638012101)) (node (lf 9150634525732254580904) (lf 855765297222090772) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3440973) (lf 14764703804) (lf 3440973) (lf 3440973)))) (node (node (node (lf 319495) (lf 3441021) (lf 319495) (lf 319495)) (node (lf 3288686631) (lf 117654187327542) (lf 3288686631) (lf 3288686631)) (node (lf 122609976631495) (lf 1022439175163199568) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056439) (lf 8560009910810986151962) (lf 2056439) (lf 2056439))) (node (node (lf 14027071633) (lf 136348502523958) (lf 14027071633) (lf 14027071633)) (node (lf 65424633159703) (lf 9298276008120105762874) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825498701915) (lf 936830095883632660) (lf 69825498701915) (lf 69825498701915)) (node (lf 1121531563521933496) (lf 828752495416639524) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 981886983751221386) (lf 1135039056419192944) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12752126112) (lf 9298240002412830916708) (lf 12752126112) (lf 12752126112)) (node (lf 9003074083391570215076) (lf 990896381156360254) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490079) (lf 104465416306736) (lf 3490079) (lf 3490079))) (node (node (lf 6912548903) (lf 9150620983040286703660) (lf 6912548903) (lf 6912548903)) (node (lf 6376005703) (lf 1022439171941974048) (lf 6376005703) (lf 6376005703)) (node (lf 1859787) (lf 118757188632596) (lf 1859787) (lf 1859787)) (node (lf 3424599) (lf 127556100358206) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1384581) (lf 837764097616855084) (lf 1384581) (lf 1384581)) (node (lf 132503030833297) (lf 138546787385398) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769431) (lf 675618018826567692) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389566565) (lf 114359544709146) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161240211) (lf 1135009369739460666) (lf 14161240211) (lf 14161240211)) (node (lf 136901614280857) (lf 8855473100950141190230) (lf 136901614280857) (lf 136901614280857)) (node (lf 8523604055) (lf 10067492886) (lf 8523604055) (lf 8523604055)) (node (lf 14020088513050675347516) (lf 8191210142822503530532) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 120957017686156) (lf 8043591158634331406380) (lf 120957017686156) (lf 120957017686156)) (node (lf 109964384813188) (lf 1022405085738827788) (lf 109964384813188) (lf 109964384813188)) (node (lf 1908841) (lf 14765113436) (lf 1908841) (lf 1908841)) (node (lf 3457327) (lf 8117450199120411656248) (lf 3457327) (lf 3457327))) (node (node (lf 3825606697) (lf 7896044232040197341236) (lf 3825606697) (lf 3825606697)) (node (lf 16107839688) (lf 891803993939427366) (lf 16107839688) (lf 16107839688)) (node (lf 16175177957) (lf 6493974572352735019030) (lf 16175177957) (lf 16175177957)) (node (lf 3440993) (lf 127556637229126) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10403045515) (lf 98964972765236) (lf 10403045515) (lf 10403045515)) (node (lf 31339638579237) (lf 1144052852273938486) (lf 31339638579237) (lf 31339638579237)) (node (lf 12765696389844770185298) (lf 738667308729532428) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 8121147479) (lf 8191183119025716002848) (lf 8121147479) (lf 8121147479))) (node (node (lf 117657945956486) (lf 125351037239303) (lf 117657945956486) (lf 117657945956486)) (node (lf 1126004372998078634) (lf 9150612001129799385178) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332555800609) (lf 855771899660582944) (lf 53332555800609) (lf 53332555800609)) (node (lf 140204310388927) (lf 96768163708966) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6509830161) (lf 7896044227642150830124) (lf 6509830161) (lf 6509830161)) (node (lf 4899528773) (lf 1859726) (lf 4899528773) (lf 4899528773)) (node (lf 136904835916005) (lf 8117306064141126238228) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211577) (lf 990896377800671292) (lf 3211577) (lf 3211577))) (node (node (lf 3959791659) (lf 9150566944242804670516) (lf 3959791659) (lf 3959791659)) (node (lf 981902380672499858) (lf 12348842040) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1657386792527724592) (lf 91269531746326) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 3309929))))) (node (node (node (node (node (lf 286731) (lf 3506539) (lf 286731) (lf 286731)) (node (lf 12550774955) (lf 1080962874132398132) (lf 12550774955) (lf 12550774955)) (node (lf 5570600981) (lf 124808529051708) (lf 5570600981) (lf 5570600981)) (node (lf 132507191877809) (lf 101165136543766) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7453250302387237781643) (lf 1035926879268028468) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638464533) (lf 9150548933142830039098) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610379350227) (lf 7231871351402665394188) (lf 122610379350227) (lf 122610379350227)) (node (lf 7986798679) (lf 7231979448788838760480) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410071) (lf 136348368306272) (lf 3825410071) (lf 3825410071)) (node (lf 33539064504365) (lf 9298194960918998990938) (lf 33539064504365) (lf 33539064504365)) (node (lf 12986944728738600452128) (lf 999887087736700960) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1148555360443547838) (lf 891803990382575654) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 2617548835) (lf 8855274919476792344620) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 1022418280415428628) (lf 5973286981) (lf 5973286981)) (node (lf 136904835915945) (lf 7231871355800711905300) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391803) (lf 999906875724562492) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 9298276004821570879540) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215052822) (lf 15235317828) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 974931) (lf 120956346138646) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 9060483126) (lf 3288604689) (lf 3288604689)) (node (lf 1098977826827436180) (lf 8855464078357723643962) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8389369947) (lf 8191291194421656813580) (lf 8389369947) (lf 8389369947)) (node (lf 13872496543863466033208) (lf 8560289137286418513952) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14563942553) (lf 1144039658604183652) (lf 14563942553) (lf 14563942553)) (node (lf 8523341879) (lf 1144040757645852768) (lf 8523341879) (lf 8523341879)) (node (lf 130307766132933) (lf 11812323376) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195149) (lf 127554489745446) (lf 3195149) (lf 3195149))) (node (node (lf 99517413531813) (lf 1035922479141093420) (lf 99517413531813) (lf 99517413531813)) (node (lf 14698504331) (lf 1022435873004388378) (lf 14698504331) (lf 14698504331)) (node (lf 811051) (lf 8191210134026410508308) (lf 811051) (lf 811051)) (node (lf 3440975) (lf 108864402407486) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 166030416887846) (lf 119853210615862) (lf 166030416887846) (lf 166030416887846)) (node (lf 135804653068439) (lf 1022439175700070488) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056403) (lf 96767358402586) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 963872583899070522) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 9150566962934502342742) (lf 1515577) (lf 1515577)) (node (lf 8523620447) (lf 747680011045355542) (lf 8523620447) (lf 8523620447)) (node (lf 2056315) (lf 8560118002699601379364) (lf 2056315) (lf 2056315))) (node (node (lf 14832328853) (lf 1135043453861691399) (lf 14832328853) (lf 14832328853)) (node (lf 13624713411) (lf 9150666050922397696102) (lf 13624713411) (lf 13624713411)) (node (lf 13208400238713586335782) (lf 999906878946000964) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3195173) (lf 114361021104176) (lf 3195173) (lf 3195173))) (node (node (lf 1035920284480454790) (lf 9372080991117006307372) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 22415130694) (lf 1022418281489170468) (lf 22415130694) (lf 22415130694)) (node (lf 1941613) (lf 127553281785876) (lf 1941613) (lf 1941613)) (node (lf 3227993) (lf 8117540277710028996676) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1384601) (lf 1026915282100977708) (lf 1384601) (lf 1384601)) (node (lf 3691421747) (lf 1135032458745249846) (lf 3691421747) (lf 3691421747)) (node (lf 103972048137830297584074776) (lf 999877191997833228) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 958517) (lf 122056126218266) (lf 958517) (lf 958517))) (node (node (lf 12147957909) (lf 1026938371845161046) (lf 12147957909) (lf 12147957909)) (node (lf 34638710399003) (lf 9298276023513268551766) (lf 34638710399003) (lf 34638710399003)) (node (lf 139652943790294) (lf 882790198889971738) (lf 139652943790294) (lf 139652943790294)) (node (lf 1139548161054703836) (lf 8191291207615796346916) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6375612439) (lf 9297969755648862617644) (lf 6375612439) (lf 6375612439)) (node (lf 6912811079) (lf 1022431474018287628) (lf 6912811079) (lf 6912811079)) (node (lf 62129454243881) (lf 6789077440436839301140) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309873) (lf 8191291218610912624696) (lf 3309873) (lf 3309873))) (node (node (lf 12416524455) (lf 9150422829054728552500) (lf 12416524455) (lf 12416524455)) (node (lf 131955422724240) (lf 138000520937520) (lf 131955422724240) (lf 131955422724240)) (node (lf 16980484269) (lf 7969714098252183502870) (lf 16980484269) (lf 16980484269)) (node (lf 3391845) (lf 8191345275000580702288) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 1335429) (lf 1335429)) (node (lf 837764100167843978) (lf 8486529193584326639668) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6241689621) (lf 127558583386172) (lf 6241689621) (lf 6241689621)) (node (lf 132506789224625) (lf 7231979443291280621590) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11610988683) (lf 1116991672560844852) (lf 11610988683) (lf 11610988683)) (node (lf 93091568025196665124454420) (lf 8486484160886587736122) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610245066907) (lf 8560081960708442816524) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712130791) (lf 104464342564896) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972893717) (lf 138547391594592) (lf 5972893717) (lf 5972893717)) (node (lf 1423171021246464044) (lf 9372026973210245202010) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 843875) (lf 90169483427876) (lf 843875) (lf 843875)) (node (lf 3285391) (lf 7969849215037097885734) (lf 3285391) (lf 3285391))) (node (node (lf 11476983971) (lf 963864884700430380) (lf 11476983971) (lf 11476983971)) (node (lf 7047159881) (lf 1022431474555158548) (lf 7047159881) (lf 7047159881)) (node (lf 136904835899593) (lf 7010591491709087449108) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522875) (lf 13288128572) (lf 3522875) (lf 3522875)))) (node (node (node (lf 303109) (lf 3473785) (lf 303109) (lf 303109)) (node (lf 130304007577741) (lf 981886979388424246) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311441748119) (lf 1044959921408114758) (lf 119311441748119) (lf 119311441748119)) (node (lf 679987) (lf 6493974574551758274586) (lf 679987) (lf 679987))) (node (node (lf 10805715087) (lf 131948911968261) (lf 10805715087) (lf 10805715087)) (node (lf 34638441930775) (lf 8855473085556978401338) (lf 34638441930775) (lf 34638441930775)) (node (lf 8389402717) (lf 8191345237617185357836) (lf 8389402717) (lf 8389402717)) (node (lf 136905775456441) (lf 747687702123823140) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550627475) (lf 1117019160485757030) (lf 12550627475) (lf 12550627475)) (node (lf 12819308721) (lf 1135043453861691488) (lf 12819308721) (lf 12819308721)) (node (lf 128108474179749) (lf 114358739402812) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227925) (lf 8560118009296671146032) (lf 3227925) (lf 3227925))) (node (node (lf 6641602578041397330052) (lf 1144008871808598060) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6241787917) (lf 1022407286104293408) (lf 6241787917) (lf 6241787917)) (node (lf 2056429) (lf 8560172037099036901396) (lf 2056429) (lf 2056429)) (node (lf 3375445) (lf 8560226103384309628990) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 7583703081) (lf 1117012562409111606) (lf 7583703081) (lf 7583703081)) (node (lf 9076798002144061571222) (lf 15235514460) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1728691) (lf 10335256602) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 1026922978682372154) (lf 10403094675) (lf 10403094675)) (node (lf 11511308765289750364184) (lf 1035945568885276758) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 69825364451415) (lf 855766402102444054) (lf 69825364451415) (lf 69825364451415)) (node (lf 1007675) (lf 936838887815741476) (lf 1007675) (lf 1007675))) (node (node (lf 14832377997) (lf 1144052852273938437) (lf 14832377997) (lf 14832377997)) (node (lf 14161633475) (lf 9372063008604333998182) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 972891878251495504) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375405) (lf 127555160834096) (lf 3375405) (lf 3375405))) (node (node (lf 2751782949) (lf 98962489393204) (lf 2751782949) (lf 2751782949)) (node (lf 6510223433) (lf 1044959919126413348) (lf 6510223433) (lf 6510223433)) (node (lf 7584194605) (lf 7010456384819777716246) (lf 7584194605) (lf 7584194605)) (node (lf 3440987) (lf 120959433146436) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1138699) (lf 1116987274514333740) (lf 1138699) (lf 1138699)) (node (lf 12148170915) (lf 1135033558256894006) (lf 12148170915) (lf 12148170915)) (node (lf 119311374549144) (lf 7231790286609372577804) (lf 119311374549144) (lf 119311374549144)) (node (lf 16980549861) (lf 7010510433512864399392) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838675991) (lf 119855827910746) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 1035947767908532314) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690051161) (lf 999883789201817626) (lf 53332690051161) (lf 53332690051161)) (node (lf 1139548161054703836) (lf 120957285662756) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6375858203) (lf 981879282806997036) (lf 6375858203) (lf 6375858203)) (node (lf 127008023044291) (lf 16845471756) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738633) (lf 6789122476433113088020) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522869) (lf 118759604551736) (lf 3522869) (lf 3522869))) (node (node (lf 15637749925) (lf 8855401024664405458996) (lf 15637749925) (lf 15637749925)) (node (lf 6107619411) (lf 1044959919931719728) (lf 6107619411) (lf 6107619411)) (node (lf 17114718439) (lf 87970996813846) (lf 17114718439) (lf 17114718439)) (node (lf 3539301) (lf 8191345279398627213400) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1335431) (lf 3539313) (lf 1335431) (lf 1335431)) (node (lf 33538124898317) (lf 9371972909123995729972) (lf 33538124898317) (lf 33538124898317)) (node (lf 12544308438262711091220) (lf 1022424880303865918) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 1085498367919390896) (lf 8117450180428713984022) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 79174434898054) (lf 1135006071204577332) (lf 79174434898054) (lf 79174434898054)) (node (lf 101716973625493) (lf 9371927876426256826426) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029609626) (lf 855760899175579660) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577781975) (lf 8117504229121800667168) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893333) (lf 139647037456480) (lf 10268893333) (lf 10268893333)) (node (lf 4228341815) (lf 1035953265466703968) (lf 4228341815) (lf 4228341815)) (node (lf 1859747) (lf 855775198195466278) (lf 1859747) (lf 1859747)) (node (lf 3514795) (lf 108862791794726) (lf 3514795) (lf 3514795))) (node (node (lf 55528894308389) (lf 981879283209945132) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638012103) (lf 15234924564) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579048063176) (lf 8117396136133673811988) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3547567) (lf 999917870841004092) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 3375485) (lf 1351813) (lf 1351813)) (node (lf 1062946280693907596) (lf 1116994970222805046) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 135804250415303) (lf 972891875365814352) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007267) (lf 7969714100451206758426) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 136347495350277) (lf 11879456909) (lf 11879456909)) (node (lf 34638307680279) (lf 9150666026733141884986) (lf 34638307680279) (lf 34638307680279)) (node (lf 1826911) (lf 675621317495668756) (lf 1826911) (lf 1826911)) (node (lf 136905641107641) (lf 7969786163542802956324) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14698373275) (lf 1144040758250029158) (lf 14698373275) (lf 14698373275)) (node (lf 104465954111648) (lf 9298194966416557129828) (lf 104465954111648) (lf 104465954111648)) (node (lf 9003074085041039229092) (lf 882809990099271742) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211543) (lf 999895880608219184) (lf 3211543) (lf 3211543))) (node (node (lf 8412526040113757855876) (lf 9298185928430976794668) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1495254455284170764) (lf 1022431475360464928) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 2056431) (lf 8560226080294565445652) (lf 2056431) (lf 2056431)) (node (lf 3490133) (lf 118760007204926) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1646727) (lf 810742499986800684) (lf 1646727) (lf 1646727)) (node (lf 132503030833321) (lf 126450683084854) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777753) (lf 16846143582) (lf 1777753) (lf 1777753)) (node (lf 8121131109) (lf 104463939911706) (lf 8121131109) (lf 8121131109))) (node (node (lf 12013723795) (lf 1080966174210916410) (lf 12013723795) (lf 12013723795)) (node (lf 12416622745) (lf 1144031961552781398) (lf 12416622745) (lf 12416622745)) (node (lf 8523604059) (lf 990874390923804694) (lf 8523604059) (lf 8523604059)) (node (lf 2056379) (lf 11006345252) (lf 2056379) (lf 2056379))) (node (node (lf 120957017735316) (lf 810742494550982700) (lf 120957017735316) (lf 120957017735316)) (node (lf 6778593349) (lf 9372081028500401651824) (lf 6778593349) (lf 6778593349)) (node (lf 8781695141208057757862) (lf 999917874062278744) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359023) (lf 12348522552) (lf 3359023) (lf 3359023))) (node (node (lf 3288670245) (lf 1116991671687888948) (lf 3288670245) (lf 3288670245)) (node (lf 7584096337) (lf 1022421580158320678) (lf 7584096337) (lf 7584096337)) (node (lf 1024109) (lf 8191048005539336503318) (lf 1024109) (lf 1024109)) (node (lf 3318163) (lf 8191345269503022563398) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10403029131) (lf 98964972421172) (lf 10403029131) (lf 10403029131)) (node (lf 837768498751226002) (lf 1144046255204073526) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 136354006106264) (lf 84671790792716) (lf 136354006106264) (lf 136354006106264)) (node (lf 2023543) (lf 96767761055776) (lf 2023543) (lf 2023543))) (node (node (lf 83573018345606) (lf 1135026961791287386) (lf 83573018345606) (lf 83573018345606)) (node (lf 105015911276715) (lf 1144034160576036954) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690018337) (lf 792721504877281312) (lf 53332690018337) (lf 53332690018337)) (node (lf 14093884496544902398014) (lf 7010555472807673069606) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1288081174635429910) (lf 1116987273641377836) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 1035945575462789254) (lf 114358739558480) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 108807751456828358694338600) (lf 87970862596116) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473719) (lf 882809985133166652) (lf 3473719) (lf 3473719))) (node (node (lf 8560118009301034123428) (lf 8412697181293080428596) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14430134419) (lf 124806918275128) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792527921232) (lf 90170020102166) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 3457383) (lf 127557845188696) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1597579) (lf 3473779) (lf 1597579) (lf 1597579)) (node (lf 33538124849165) (lf 9371981916323250487348) (lf 33538124849165) (lf 33538124849165)) (node (lf 48934106488855) (lf 990896378270679102) (lf 48934106488855) (lf 48934106488855)) (node (lf 958563) (lf 8191291199919214952470) (lf 958563) (lf 958563))) (node (node (lf 1187857) (lf 102263641554998) (lf 1187857) (lf 1187857)) (node (lf 828761849185206420) (lf 1116994970223116346) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6510321755) (lf 104463000387596) (lf 6510321755) (lf 6510321755)) (node (lf 66528305946681) (lf 8191327234213792120864) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10805780629) (lf 1117018060839911524) (lf 10805780629) (lf 10805780629)) (node (lf 8523341883) (lf 1144039658134208608) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280644) (lf 999890386271584294) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211529) (lf 114360350015526) (lf 3211529) (lf 3211529))) (node (node (lf 88255274414891845003001860) (lf 9150566939844758159404) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564335817) (lf 1022438071759241238) (lf 14564335817) (lf 14564335817)) (node (lf 9150666052579047833768) (lf 936830091722719252) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3457357) (lf 14898937916) (lf 3457357) (lf 3457357)))) (node (node (node (lf 581639) (lf 3473789) (lf 581639) (lf 581639)) (node (lf 4228259879) (lf 1026938369496236086) (lf 4228259879) (lf 4228259879)) (node (lf 122609976631447) (lf 13959454800) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023651) (lf 87971265249306) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 138547391594550) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855654) (lf 9372062984415078187066) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510338139) (lf 999880490666934292) (lf 6510338139) (lf 6510338139)) (node (lf 1121531563521802424) (lf 7010591500505180471332) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10805797013) (lf 1144046255673950320) (lf 10805797013) (lf 10805797013)) (node (lf 104465954111648) (lf 9372026978707803340900) (lf 104465954111648) (lf 104465954111648)) (node (lf 1892455) (lf 999903580411117630) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 7674728336952530599984) (lf 3522847) (lf 3522847))) (node (node (lf 6912663591) (lf 9371981911925203976236) (lf 6912663591) (lf 6912663591)) (node (lf 183624750727238) (lf 1044959918857977888) (lf 183624750727238) (lf 183624750727238)) (node (lf 1859755) (lf 8191345242015231868948) (lf 1859755) (lf 1859755)) (node (lf 3473751) (lf 7969930296323065118788) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1646725) (lf 981879285692973100) (lf 1646725) (lf 1646725)) (node (lf 16174686377) (lf 139646433230902) (lf 16174686377) (lf 16174686377)) (node (lf 8120967257) (lf 720654015100354572) (lf 8120967257) (lf 8120967257)) (node (lf 1024117) (lf 118757591285786) (lf 1024117) (lf 1024117))) (node (node (lf 7748434236364146507923) (lf 1144016568860000314) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622825) (lf 9298194958719975735382) (lf 16711622825) (lf 16711622825)) (node (lf 1040479) (lf 720660612304338970) (lf 1040479) (lf 1040479)) (node (lf 14020088513050675216444) (lf 104464611000356) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 2214813719) (lf 810742497369554988) (lf 2214813719) (lf 2214813719)) (node (lf 1026930679425286276) (lf 1022407284762116108) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243941) (lf 1044957168870948958) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506479) (lf 107764488110136) (lf 3506479) (lf 3506479))) (node (node (lf 7046832169) (lf 8043618184630142189620) (lf 7046832169) (lf 7046832169)) (node (lf 14027391120) (lf 972868787232243750) (lf 14027391120) (lf 14027391120)) (node (lf 16980517101) (lf 6789122477532624715798) (lf 16980517101) (lf 16980517101)) (node (lf 3473761) (lf 8117540284307098763344) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11476787339) (lf 98965106982964) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579221) (lf 963872581281824826) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357961242) (lf 7969732107153134878732) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147447) (lf 101165807632416) (lf 8121147447) (lf 8121147447))) (node (node (lf 117657878806662) (lf 125353386082400) (lf 117657878806662) (lf 117657878806662)) (node (lf 1126004372998078618) (lf 9298185953719744233562) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555735073) (lf 882793497424855072) (lf 53332555735073) (lf 53332555735073)) (node (lf 140204310257855) (lf 8560118003799113007142) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1297089471455625232) (lf 8043618180232095678508) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5436416071) (lf 2056334) (lf 5436416071) (lf 5436416071)) (node (lf 128108608659657) (lf 8560027921910960783380) (lf 128108608659657) (lf 128108608659657)) (node (lf 3227961) (lf 999903577189630012) (lf 3227961) (lf 3227961))) (node (node (lf 352291) (lf 9298140896832749518900) (lf 352291) (lf 352291)) (node (lf 6241853523) (lf 15235219512) (lf 6241853523) (lf 6241853523)) (node (lf 1657386792259289136) (lf 7674638250666331865110) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 3359083))))))
set_option maxRecDepth 524288 in
private def p40217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11c2890d12109b627c2890c4b70dae13544fe83f3224216e409b849aa243137c5148695096e1b5c195870aa23f175c88b4453826e27f2226c4530c82113288ec6cb0d0a0c9437a511b905a212a88cc09500c2018c05880af05c60d0288bc6cb0db6435488ac6cb0d021bd2889c50f0a9144462eb86e58cbe1b92887c1e903c614da886c5130a2e0712885c3b921621e6431591098e361ffc2d451078b520904400883b0eb144162d48837108e1ffa808c5110c76404483c81e90a6d440e2ea850d0d96275c0fd901520d51f4e38b87d2a20300941d450ff825643f636b8302a1f7175c1f1c4a909a61b2c1f186db106e1c6c3e5884520450f8e26986cb0c3a188437983e308f943e641d87cca1ef0e9c87ac3a5004d0f8e1f187cca1e71b2c19486f8a1e3179c11950ef8abe151a876d0cd109543ae28a8517004d1e7e40a879ea1d317e4873c8391076203a872d00b1019438e2e790cb0bf21d5c423880ca1c30fb4252847ca1bf212438887cd108a1c6c41b84a90db6188423e50dd8d961bd286dc5110bca423286cc32713ad435e18d89d6a1ab42ac42250d38a1e1d862d4876110011e1e3c387618e221d6412347198e321d82868c547219f1d6c866c82d0fe9432e0fd824d048143262dd85ab0465431e2dd85b705f9404e80985a8a18b0da42a450c38fee20543df50c18d0a275a85fc6fb214e090285ec5a90fa242ee40a8804a17309ac17650b7840209ac17a50b5823a03da859c3eb08411bce36586f2a16311f41dc90af8f96211c3cc50ad8f9642ae4238836a15320543ae50a78eba205442640f9813a026c00d806101f1429606680e8a14701140e142d185a20134850c781213f202c391509d868a0dca2a6c0450a9a0712154c03703c606240d9429f853e18ec15440d3808a07940e140d187e61252025c0d301a21942024c04b009201c4045509b84da0bf284cc6430c9e112a84bc42b0866194284ac035024201b2221c54f072e110a849c1890361423e023908ea12307940f18232a11f0d2c1b8508d8dae081c2e24443808a110a845c04503ce01b2844c1dd05990006003800103b2066a843c4910b89421641a87628887071c0128374887b110c21e8650a107011c1cb806ca103144c36986930ca141fe09f82a6a0fb0cc419a8f3c8e8f20d43a35077808a41da83cc1e320f141ee1988f12a0f301140c481c6a0ef071c007806ca0eb01140f281c88e770bd40bb878710761cea177c6c920e6120417787cb0c461c6c41b86e2a0e71b243c687170fa61202838c20704720524181506f8da2178c33786e8a0db0b7c170806ca0d71b2c34283270df541a61d0806ca0cf419c37188370e361e1440c82ed0b4e18c2833c5a30b4a18c41769065903a20b43c4506380c211ba830c7a10b521c5c403505f87d61164210505d8d2211a4225505b908e1e1282cc6cb04d61a1417a90330de9415e8208502a0ab211c3ec43e38e2221221eec3dd00ca0f8a829c3cb07713ff67fe849aa0a33ddc64b83ad1ef1407636b901ca09f179c11b502b8a1a19942ea902aa09b16cc17e504984da0a9a822c5110a6940fe17f83010c7616cc37750238d961bcc313847ca0430b6415147138e262d1c5a584cb20422d248119045207e1f4c38b9048a07f2d2c3898b47209a2c0c8108b490cd21b4426586cb0dd60fb481f504da0422d24825c6690da2412a824c6690da24124825c4b30dd541263f686690da224ac3748f9f1822171c2f184e7166a1a441ac8f8b0a3e0d8c2ae904787361aea822d021169219a436884cb0d9640ec24e84b316060fb481f87cb0e361e643f286e90b8e178c2f38b35137614341ac83bb043e148a821c12d05e9410680587d8a0471c4c5a38b4b20422d2426586cb0c3a408c37b88490e221f34310903b207f1274259847d160540ee334902d8da21baa810c4cb0d9640b4557903b0e3620dc32f9020a0770c84365903aa05b132c3659023205a20dc38d903b908a1be2816c6cb20761b2c81686d70606081c4dd84ad201140b6365812b205a1be442481370e222c0c81ec7cd090140ee1368a190cc240862579020a07319842ec830d0db940b6251902ca06f1b2c37c503590921be2819c849205f20ec3c3502984d20bb2389c65916961c4c811c32714d51c4e8148aaf20462d24368902f143209b433890330b660bf41818713205940ce8118b4920631b44374502f9696132c33c86cb0dee211438d882708be1a9c1648a6aa05b04dc581502b8332148a814cb4b099619e436583210dee211438d87d908be12ac813c3cb0a05408e2578b4b0cf2132c3659023106e1c6c42286f2a04b1b5c17e50238caa2d2c36590218bae1b6a80fc6cb0f9a1c4442486f2a03b081c180501b825a080423f862f05e91c4e5a584cb09422d2c3658679062a1bdc42487110f9a12040968aaf0dae11f41f78add025618bc31083e910961c4c3ba88450e36209c23c90191376081c181864304da29ac50c82c90d4e0b0422b80eb09d2113a80cc6cb0dee212438887cd0bb6405c315847ca02f1b2c0fd86f5202b16a4424901390762002808c273038d403e36683ed094e11f2806c345072219ac1af42f18d9a04b4178500b908e2112804c5d9200f197c36d50058e2e213a801c4992003193c1814fff89323ff61fc83fb004d16662608369077d165e2cb806b0b31) (q (ReplayFast.packedGroup 6 0x5728b1c665103b20b440e86308f8f1f1c4128742a217452c3c54c5b8d0e1084861854497cf20d43934bd3824e02ec0364b99924a2f2c322863d0b6e18d430986110d7a458c0f880bf17322f4c036908b008e15545f3893297332e645e9c0370072316c5e9851d185130d6185830910a92e6605f86350c7a1af40f891630da619142db86d700da422c00b80470aaa0b6412d832f17322f9c4698937111222b4435819906120c6c7654be798b62f8c2a08c34924b2f2c322863d0b6e18d48b289250b12184c30885350d7a14dc0f880bf007201b400b8b9983e20b6412d81ae924b2f2c2db8b99124a07c42ca8612979718f42db86350b2618445d6c39f0d7524965cc9165124a45a436b8c1504c22f2a492cb9922ca17042db86d70c2e249460a8bcb017208dc16c8be7175a278a5f3c30922cd2f2e16c8bcb20da233418488809797233c1848884924b0f2436a86d30d8e170436b8b4515fe2aac491892500da0b6405c8a15046e2c744db81b7097a12842ed81fd060e2f2c885821b17cd45ae05e806c9733459431e86350d7a16542c98b98a2d3248c4929150a2bf05e41a04b99980230548af916b060e0c2414289b722d22e628afc5b70dae233c466915f22da01b28b5c6490b8216dc31a9167054600d48b5892500da45448b6c617017a0d028b5c30b006a45a4433806d22a2060c1a051698b82096c1a0814b046d459e4428a1511020c2c036915112c2024411b51658c9218f436b863522c6162460a82e10d7e3004093812305462e641428a1513c60d04185825b12c1458e31e86350d7604a435e4bad861a260a5d2cbad02be2e928b0c3530821457e46788cd22a145763a3871ea2b740bc3b9425d84ba01b23a4c8250e914566493892900d9455e059806ca2ab21348a58710a2a704a4036515184c2097c036514f8d9a09ac096904308fe1e3e3c787970fa9415636986930bde1c123ffc6cf06361bda38ad0550f951b86345871486031b844f38301145216cc2d785ab06560bf617e87048f7b20b43de46e18dc2289c2f3896503fa178c509850d0bbe288436785c7079a16a43ff88470fca1e6440685fd0cc60d64291821b076d45263f187aaa28f04a40f890d7817e01b237ac7970f1d1b8637a90d70dc220fc40a87a9096e2824877c3cb0785435e2578a08a183205440282010b511bd68778a2909621b8441b8847108a1bd431490c08deb1b3c86b86f4a18343bc5148321218243bc51486cf0dea451c4b285e51426197428686cf108a212c423882d106e2074370863107d24522877d14712ca1794509850d0bc228842d785ab0e121c0c89983150cee1a4c4f88a1b13ae09ac07881bf058a43bc8a6c777229720543fb51498b6216bc24e84a9092627f28a3c6cf0b8e0c2c8a38847106e197c36e50bb8b5242ec3c5514786161e148a350b98d9e0c6c85c514783fa275c8a2c6cf04d6450e18c82eca28321143c286cb0dea18a417651298fb61412890d05b106d1b8636785c70db61b8432e830b142617944b244b987de12e423e44818d9e04b425f8480a2071e6c862c83b0fb5413609b901ca06b20dc3d1c8470f45401e28790c48fc31a04379471b8b7a192c24c471581e20b12388c3690a891ba6058809688a7177c37443018602114c180812b0d96448438887e106521b2c89090348e2344a4388849d0dae12a43768a2686031b5c180849d0e2a289c3768715144e1c4689085e70bc625948818a128df30e740364301a2420ca436586f910921c443e6830113fa0fb423e4715a2420ca436586f910921c443e68301201e27f2180c3290d960c048908893111e0c0c24e8489209a289c37c8845109a1c6c38a88370eba401c2d285d90b9617444b28a211426436c2f58a1b13ae44fe0df8246a09b223c44984b306071b5c7ff8303200609cc13a90f68dd71b5c37586ed0c76413284fd09f00993ffe36b85c3041608347ff513d8e861dfe412877e9003200441d87a48f071f5c3c1513b87de108a89cc54f0b390bf632182fca26f20142d451358bda1c0a899c6950e0543d636b864f04e609d487a849aa2631b5c24a864f0609400636b8497092a170c800512f8e2220e2896c3cd0bf9437e36685d721bd44ae38d88370db9449e366903d224e4022894c4a9144d446e88d87bca24f1f2c379871b0c3a20dc36d5119908e1f2a804c6cd09011bbe36b820d02760c0a180c3010dae40244fe84b3026e125424b86390b621bba804c30120122824366912120de284c2e990e106b21f2c38d8799207f0f2c1d95009941240fc09b9008a07f127450486d7207e0c0c3278495201140fe24e85c3092e402624f89fc8e1f1b5c81f43019412289c2579121060244ac7dd4301a24e0c045138a09225644843878fba911b17b4384470f8d924484448888d065628a44eb86f71d52211419983310e363d347b987d922510c065138a0922420b94449888d02fa44ac180832b145240247cf8965061e35843ca91190e1e01bc047872b011632ca180c6d70602083488c8d3ea0131b244eb86f7108a1c6c41b90088def1a1437b503d8d9221243f0c71120791c5e38b87e0a2570c8c4eb512983ba141c28280ab07160454850c04d21420b4a893c3150256289c3649121065628a437c88490e221f3409b848113f9449606a80fea2471b5c180447188b2108a236c46d00d2) (ReplayFast.packedGroup 6 0x3c2718099038a1da401481c322f20c5436480390c6a318446888cd123207ec8148eb3837e1e1a6d7c55d0c2523462718099038a1da40148c610332143400785d90cc2013c02e81c3062a1b240fd88d120521e1442387e50e9e20dc291822507621b8a468c19922f200dc6d788d0990f06fc2a34853806600dc832885c8ed300cc01b9065186a21ec186885c80530714643802910ed092e36490aa8053176418a86c9007218d4014869b0cc222744548853040209a4814850d03321e1442387e50e9e1da4290852304460a2c14781df0712092c686c10d05a1321e019803718c2419442a4c61862a1d760e28033006e419433086c9007218d442e88652052174486846dd8c7210bc35f41c5a302013c02e800f038645e401b8033230e00e431a81c5230a1d7436e8c61061a22644438325037e3ac410f8c8498c300d401b887310aa21a419281bf1d620a246c246dd809e017400781c3006600dc01c8c61190e1a1436e8881110e07ec192850d037e3c347588c850a3a086c2a38901a19e090236ec04f00ba003c0e186dd1202246236ec199064a1b72643c0371132249c8c4893498c321cc4348901864a1fde0df8f028ebb00dc0199187115221dc42c85d1033207ec186875d0446013c02e800f038600dc36e823f1d651d7636487550f2e210c81c46dd806e3b7a0e2c04f00ba003c0e19179006e00cc8c380390c6a01640058095231a071436e830d110e06fc686821f18c11b760058059009e025401a803710aa21a40df8eb3051232ea0e2c0390c6a0174007804f006e00cc8c381c322f20c5436481c51102219448c81fb037e40e441f88150eba091a0e2c0390c6a0174007804f006e00cc8c381c322f20cac8c58685062a1b242e8865d038a240444381bf1d5e1fdc40a883f0db91fde0fd850d006600e43ae87f70482151c10d851d190d24063428315006e099c0cc8eaf037e1b242a48847108a1bec26589008eeb14343f287690a420a2c2ae82c70d79152632e85d10a1a1b243f28769106e148c147840f0dc5071632e85d10d0a0c548bc86c9006e215443481bf1d5e1b74133850d107e20f440a882d0fee1dd42a48547057e0d942ae851d050e07128c8c65d0ba2463e36486dca31b00dc0199187009e002c02c8095115221dc42c830d1a1f0664687518b809e017400781c3006e226449388c310e624d41869189833206fc75751798a2645e28c3c25b040e08d28c2c68d0fe937ce75e8df305623aba3b6c76d0ea720543a951839dae36941438f56a30300d401b866d20911b7e36486dea053080481451798b021a3c5b25171849209028aec1991dad45062c085eb0c2542ae36e90ab22813dde7bb8f80a28720543d44f778a3a3dda895c03500660034005815d02a6122c09e50d1a2561e12842c42d0ca10a9601a8037054941de36782012285419612d823a96df00cc01b8b6e9dc700d401b8d868d8f00d401b9048813300d401b86c71b5602642c089310aba00e431a89230a1a199445f8689037e151c3f888470fca174c2904daf837e3aca3a8c7e9105a1d42363c035006e1b1c6d5c8951b0f0b6414f46c7807218d449181990d8e21c262bc54722160bb2628c5bb0c2d30a6854878a979b419431842458d1206fc86882448eaf211c3ab4bcb83322f2204cc099006e2f4404c80390c6a248c6138b998a3a31625c6d17900992dbe103823891ef0d6477147f58bda1c120e2c0350072361c6d585411b5d026645f81c50c66013c007805d013223dc49840998cda225401c86351246016402e805b00be14fc83b800b009e00dc5b7861304b621c404c87f496df016402e805b00be14fc83b80330016013c01b85bb01321fd4438825b04691fd60cc87f496cb17ac2aa41c589c607144a8868d0bda1af4309832f0e091f2e3e588470fb2140a492d0af076507160e284c7121d07160e286c784b61b1a0e2c04f001e017443881c512621a3c47bc5eb038615520e2c00b009e016404c800f00ba14fc0e288bf0d0207ec3658033006e0c940df87f5217e086410d8c828feb06fc68646358a2218d2363c033006e08ea324c7f5105a1e9a31ac66b0b1214d2271c4e3006600dc5cc89250b82192430782350c690a9616c82a48c6b143436a86d30d8e1b5c2e9863511ee254446d887103fa16a440288150fa2134c87046358aba18d23f5c8150fd51926271803300722dba31ac65d0ba200d401980370072143436386490c6a0d64258851f16ca2e345e687e9105a20f4371821f05120a9c42a4b6f988630a41d68b6e91a72094390804c906701348ae819a8c7b1fa4416883c89c7234c8b885b70c2e2f2c36a86d30c7a18d4130915120da138c35f47c78f8e119a39ac8330e69206e41d881b0c61234e4928b991796314462b488991a60c244444c578c7a18d462b86bf22e241b2396c8350e5931465e5892501723142393c727210a094a8bfc309130145f64b483091319314628c8c5116dd45ee026808b22f32f9c38f51778e8605fa628c6d506c612d461483b118a1315e28c86d518ae02e41b184b518a230a41d88b6e98af165462b917180822dfa62bc6d50da601b4271c46b09c6315c369917122eb12ec26984cd15ad45c636a86d322e22bdc8b9c4d9158545c636a86d3098e45be2608acaa2db12942558af4a2d328e418f8a7ca2cf20b43ba5165896a))) (q (ReplayFast.packedGroup 6 0x276020809c8ab7144c2ad40fb808603ea07fc04301fd03f602180fc8137010404d40978082025a049c033012503a601a80e881ef010c07b45378a2214da29dc5110a75156628985588aaf144c2ab45558a2615522a9c5130aa506be01b81ae836f00dc0db41b3806e06ca0dac03703690d7601c835c86c300e41b0435f80720d7a1b1c03906c50bfe36b82fe994b1b2481c45398a2214e229ec5110a791bb636886ec8dcf1b4437348bb8d9243423b4c6c91d651d9601b87688c6b177431a471b8daa1c6a390c0452219159601c900c812b03f453a8a6b148202542d585af0aca1d942ae88bb14e60ddc391836900c63d0c0e487211e2d22ee52086870d1a1c0c25b836911751d965208a6b0eca0ddc391836900c63d0c6a6859b015a17942948ca512ea086c7724d25865628d22b3c30b0acd200640085a88acf04b483982f08acb171c5358a410d0e143c53b83290ace1594539856114c61794621d01712e92b7e34390068acf1b24535850f14ee1a1c8aa8566916f087410c8c80812b22dc04a48bb94821b0c22b83eb08421efc3d4c8150f520f1a45bc5f1108b290453583770e46136c1b480631e863f6c0e487011e2e08fc7d3409594d602544228a4114ee0ca4287868722aa4452402d115109a2054402850f0d9217442d448458da61e165208a6b06ee0da46a68c33236202723b2ca4114d60ddc1b48fdc8acf0ca426e8c86835707e40fd823312e903be22e8d58812b06ac04a80ef1dfa0724031856681df1a6c52088b3115e03f40ef872300c6027c0e48f1f1e0237f41c680ef05a11c8e5208a6b06ee026c1b48d4c8acf2904535837701360da46924095835629044588a73012a11cc535856114c6144445885670d423c8483c81cb221e3bb4010867301d227541438dbc8acf116c7b741ab835615962ae846f0d8506ae53581b90aba143c53a86c9116229cc04a91af0ac207dc11e8a63035606a44ea89750bb2441481c43d1902a44da04ac59f15be02540e480fd00da0f442b28b4714e637e457045658b3e46ba1e8c0fd03920f445a38a7323462b821e8c3d101fa07242b385650e4329ac2b48a4103be027c2a0823f116e2114390811101de37ba390c8b3115e01343908723104a202c3b287810f09211605783771a991e163648253059a0cfc81c830d106e211c3c288452052445451a832b14ed22de1bb8f608acf0f4407e81c90aca06fc56e80f1235233722b2cf010d4211d479043d18b3e46aa04ac1c918860f4403081010ace29b445b88bb0aca3d3c0e48efd0a823d0c1ba801f012a349a2b2c251049e380c2fa856505a23da2701cfed1eea358c168809506fe007c1ba8fdc8acf018470180ff003602546938d630bea35521e8cc43039203f4036809f1c0629b445b88bb07a23d3c2b285671e62466470243d181fa380c45d88b714da027c12783d10bea15947b48e212333041c16843d181fa22ec45b809f1fda3dd4716810707a20b42701d199234a380a8ccd19d234a3dd41588e2c988707248d6806118864664093811d1cee38140af8d272336391a621c061233e310c8d091a701fd310e2fa8c43188235548d9c095236301fc04085c4a343018471691a1024e3aac0af8d63233639a28d0c061049a358c8d0809512da01fc03a8236a35b01b48d691af88e646628d6d1ab0bea46a46aa51ab9ac646a60578340a33f467c8d280fd023a46642fa8f690d423f928d2d1a51dfa3cc41588e04a34b46742fa8f69056238828cfcf271eea0ac471680fd01fe01848d34adf8392167c8cf806115be2d2453a91a5037e03fc00d80951a412b7e56f8a79169a06fc77e919d9e4e17d478f519b80fa025256fcadf235229bc2b18a452342049c1a04adfa3362b7c078919d235304641a0519d8682049c8ce51a7803602546b1519f8392167c07e919f2349380e77d8f2f0562380a8d2cb4914ea468c571519f81fa467c5738a79169a468e0df80f11bf9467e07e919f14de29142b18475234338b47fb841f06ee3f728cfd19b15be03c423a919d964a1174711519b8ac606fc7934df981e206fc6fc51999e9e3d243508f30a32f194406f918aa32b16fc106820b0ca2464e1fa83f7004d46367428f930a023e628c5c5bf0b7a021c87550058046006c1d44f8d82ba055c03b80929e133e342a08f088f571b2c1e186fb200a1eaa8c3c34b06e5460631b863f0d75434636686cf1529431626f906b214e091a855c66b0b121aea786c5d50332088a759c6cd0d962c52468c8d1008e1132643c6810df5318626384d915a914d633590470a691b1626386c498af1a4422786390d7d2346348844d089e0d341b946c589a62bd2361c6c30c661b1241cc3f71071221e1ca839b06a1214e08e811b0d7d20e623584508ed3015400b81b28ebb1b248684029806a00dc6c38028838b216418b885c8133143c3448c86809f21a442c885d0a1e1a240df820118ad00a62718099038a00e431a876900524614027888110f622642e8865d040220e2027c4e30052461404c81c50ed200e431a8661009e17643ae88cd124e07ec41cc31f04951d762718099038a1da4014804f09c646143ae831d0652237a3aec03703323b7a0e1d0c51071013e0e2875d063a214a014c09909c607143b486c9009e003c02e83150052070c8bc88d110f6221c100826b1d660bb2468c04f00ba) (q (ReplayFast.packedGroup 6 0x22c42f185910dce01b489280b10a863582899cd0b02ca3372892c09f115e22cc2a18f4d1ee63fac0ee91251ac1150e24e90c506cd0d5e04a81ab14b2197c256854314c6174436d883722320d9c6b0884514b212b432f8a630ba21b6c41b911906ce1a5438383570cda20844ea436789c2438c5264357895a197c53185d10db6210438b883f0fd61a6c34a8a6b115e22cc35e86bf0aba166c22b851f039a07a4282850306ae02a40bd82d117fe0d9c7b94543895a197c364869b0d2a29ac45a88b10a2219ac35e86bf0b2201b40e4913301623584369850f09c210c484b8a4d04ca0fb48718d4d1a421f3c2a1881ca267027c45788b306ce3c947b98feb1ac206f4892c0af079e3aa40bd82d086cf115c256865f0d921b4c28788af1166138484b8a4d04ca0fb487187d10f9e44648a187b3103a1f641e384130a8614141b3810b1dfa3c040ee82d0a21f07ac0db510d8cd21af2878c1f30b35438e1f6847ca18b1f4485bd14321dd419612c825500d9416620887b30f9d208618a832b146a0c243719121103d1e1601180f6835729dc26f81aa8ecf035407b41ab94ee0ca45358821109a42a40d58a730ece310c82c8a750f0a41bc53147858ac21e1282cca730caa29dc19490648f0b29dc19487851ac51d9e0d58a77065229ac410884d0ece416485b8a748ecf06ac5398a77065229ac410884b0ffa21348a587eb0d0222bc45990c514ea438c3b38a630cde411429b907914b211dc22f8ff71ec242c23b3c6570ac21a943518fed0a8a3d3c0ee8381022a02ac02687830ece3e8484482530506175429050e394e6157452c90e18cb2117c35150c5835629cc53b832914d6195483250bf809a1d9c129506594b2175c257911687ef113422583f701ed06ae04a8a77065229ac410884d0fd61a4485f8805035629d432f90650cbe29dc1948a6b116a22c40f9806d14b212b488b82590bb225d285fc6910b8e42dc53a86690bc6298c33183590d7a157428f50b78b8e197c88b84ad14b106ae3488a77065229ac4028a750cbe06ac832c6bd0cd6296453184ad0ba2445a402c669206106ae5358a7706522084348884f0e2e06ac33586bf08ae2964256915f0a0906ae53b832914d6298c2cd880503de06aa391c66b0b35025604a8a6b116a41941bb872301623532832c369148140a610082f4988707cc2cf4c318f4e1ef421048458162026a3c2c249116a22c4058824300da07ec12a8974812b22d404a8c43205229cc53587850b8e178c2f3859714c625d42b081fb148229ac287837706d21c4461890648f0b22d404a8c430da221143c250b19e4215047ea50719ee61a847fa5067868a0dd2422c8b5108940a652086690d1a1afc35e84db0aba40a45355065a0261fca814c45714820fac423c369108d310e45a809514d629043438a7709ba0ca4410884d10961ff46218a7320b240c4329866f2052298a82cca730fd629ac2e385e314c6195c2b0904386b2147a621ca770652290453588b5012a1a1c28786692062171c2f38c42a05315843bac45b0d4507163328774809f0714027501b8d9642fa808c6cd2161400e36b90708e771b3c39d4ffd863a406a643c6c920cd159e0fe856698b701048d948478a1e316a41dc319229d20e612690e2906b1b547fe482d8646431229ac5110a69091628782448e231a1c38842fd8da60bf2415c6d720052096367904290470c6c82c48218d96321a07ac0f510711b7632086dc903f1b3c81448198bc2419225cc6cd09712056022901081f3010c07c480b862e42da37bc6cb0ded200e36690e08fe30e7c1ef451f8a1a147a071c02d01c515162878544833b00bc0ce419f805e067a0cdc02f0335022e015808a81e700ec07941c1807a07022a3c50f0a8d1e6e41d879a8f6320ec3d847e790761f9a3f1c84710051ee642387f08f2f211c3dc4771908e1dc2004c80b00111d2e405874a8e57202c395472f904a1cba3bdc7970ef51dbe3cb876e8eab1e5c3aa473f8f2e1cfa3e0c7e30f811ede3f187b68f431f8c3d0473d8fc61cf2409c81510251ff6416882a8ed720b43b547b3905a1eca3f4c82d0fd11f5e3eb87fc8ecf1f5c3b3474d8fae1d323c8c8350f2118c64118630901320843184807903e18c2401c8190c6116a640485a88e4b201c2d4471f900616a2026c72500991c7638f804c8e1b1c7402640098e1a0022868c3590ba6198c1dd80890472065429147cd90761f3424242ed8d9e0bb217ac6cf05e90bce36782f28db71b2436d46e38d921b8a37dc6cb0df51216366848488fb1b3423e447f8d9a11fa241c6cd0905148628685208a47143429150b5808e461a443c515110d429602190b4a13b1b4c8c247f58da61fd2152c66d05491ba602086e896cb144c5b244e38da2138a446c6d31119114e3688452a1371b4c89a50938da644ca2a6c1e50a9940e60f190a2a01b14448875007806a42927b0c04721393b9610390f09d67010c89240d18daa0342701c6d7213537e60f19092888707a422141c7808a071a0e5c04503950dd6023837486f3011c1bc4373808e0dca1b8c04706e10dde02383768e0f1b4c38347058da61c12384c6d30e111c0e36987028e171b4c38541c9808a07220d8c0370361125e36a8496892b1b5424a43058dae0c1224dc6d50935124e36a849289331b5424c41938a2e064a1a8c51506a1) (ReplayFast.packedGroup 6 0x12bc8cd83cb240344944204587847a138404a858714c629048fb8a58a3ff20f43d98359082147de1e591e38ba6116433183eb0956477e1ac841107661e7c3da45878d2615f42c391c50d7547763e08808a38b17bc34983950746154a89ac5ef0d26156c2a981e90b41349680784a7230d161e2f786930afa1af42a9855503ce0dc401290a286cf46fc379423d812a296427484e50d2617bc11e806506da154c2c283a306ce29ca21ec0f708a10d9e04d845f1ab108f604a84e920aa0c542728a59149a12dc89a8a75047a19c44ea849f06ce1f5437a832b146a08041348824847b44d453a84e909ca02542c38a730bde1a4c36985131a4a08f42aa8553087a0644851806303ce026c6968d630d42356211ed13514ea293427484e5012a41542c383150bde1a4c36984b70a2647142ad8365087a0f1c13287a521f240bc8ee85a100c607cc195809b1a4e28d4690823d1049477625b85e30dce12741b351c583d2428c2d08025003a063c2f191c6a26b293452c84e909ca02542c385ef0d261b4c25b91c50f4a0f1c1b2855314e6195452684a3012a144c2ad81e92146009400e818f226a471e1d485c4a18b07a48514d258bde1a4c218842b0aa6156c0f490a30b42064433790808b0f025482a8a59149a12dc2c38d2514ea19a48624d25896e02542518d250ca619ac53183670ba2461a692c4a320aa1a4c35d857d14c6174432e86db106e44642408d248b0f02542f786930da6144c21885530ab61acc2c390972387064485150c5865628d4816812d093a431480451ada1f211f27e9c65f2335025652c84c9012a1cd2535c5e30cde1b9a04aca59238629048ef8a75012a29ac27583691fa629cc22e91c7116247dc7ea91e323593f4e52c86690d1a0f741e58fd3072a0e5c35d51c3a3be29d404a91ff14e6477427091c2a3bb296425b8a4d09d21a5425091dca3ff2964348866908d21aec1d0858f073a298c1e583591f8947f6424912f23e7197c8f6c4b12331477e8f691df096e47ca8fdc7110d4647e63dc8826a38f0e541cf91c6a3ef01ac034806521060e8c7ea51f394d629041b48a7314b219ec2eb91f2a3bf47b4539865514d6296425b91df14ee1f84424912f2335477e8ef8a58a38729dc52c8a6b238613a28fac2d90d8547be7508e93083e37ba8f6ca6b14b247bc5208687096e025427583690d1a47b48f9c459095a197c1f584210db647c689787baa3df12dc04a8a6b0d22197c8f684ad0db620dc88c900b06ce1f8453b51ed8b8e174453185358b1e14d28f5c6cb064209a437d881b109147a620486e2a3cf0b1c15051e58fa620228f1c3912383178c8e051cd86b247328d9c669221a0e8c35f514fa25e20a272cc0d5100b046c07b409594b2132404a873594b20f748a7468183ea166a04ac4b7012a29ac52c880514ee1f84424912f0d021cd472c84e68d0329ac3f08849225e212c3fe8681058e29cc8d18a63237e29348cf91b2a347195c2b086a48e6b12dc53587e1109244bc39a91a31499472610390fca347296472cc2d905be275472c8a750cd2468c1ee85e30bce0f2c5318975036e06647744e5985b22754330919a8e6b1a4453587e105b20b7c4ea90df14ea19a439a480594b229ac4028a411cb229cc22e837723920da403084751fa947860fa859e9cb32014520809514d60ddc1b488b511620b8483680fd1c36353405791d31d26057c72c5129a38a44a2402ca59012a0b1c535880514e619ec2708a4d096e117c32c849f06ce1a9c3fe87ce900b296404a84b709c229348ef8a750cd21a5416c82df13aa1cd639a8804a3bf13845268695096e128c8eed0c50902402451a812b06561c142dd9122a3b71fe48a483c6a3b347143dd51d788421ef43e751d5a26e402239ac5e30e6a166c35d47358cd2115c35c83ed0cce1cd28e9c07d013947467558ea10d4239fa8e7c5612087174c82147358e6a47362529059100541c68388ffaa397385420f8fb6a26f42b43714095a26e025403091c994822964535837707ca0da48e3c3cb1fa5471687c900e8e6b0d4c1ac8a630bc64112386c0f30e6a1c3289bca59012a019c030872314e6167c89b51c389921f84424912f10961ff433d845f0cb21a8c2b08a63233646ca8e0c66f208944de264913714d6072404d8d211a5a358c2a086a11a9a10c46ac47238d22019c23586c30e461afa8dfc84921f2200a8dec07d0dd146ee03e8096a3731a3438151b7894212e28dac4a108f946ce53a91b18cde46be2f191a2a35b29cc5358a630b2e15847fb51ab84d20bd28d4c51f234f10448d2c7b70fd9468e25986e6a3432124897919f8caa466e25791998bae1b6a2ccc3cb0b31461e85686daa30b02cc04d435786ae403a8afd1430fa1455622f849f0a05150e2188474812b150c04a51258e2e140a2a1c3e5017a02fc1a043578fa206ae8a183c2812b02542648a58812b29ac1ab8a7314b2025453185970ac20f2c7f64095812a06ac8aa912514ea19bc2f186e70a8629628aacd6101360274057801b00fa3aa407b8e6702be38aa892d12514b2453e1e58feaa24b0d5c04a81ab09c2449289ac5c70db642dc41f512594b229342518a730db2117c23b84b51fe50d5e04a81ab0d2a29641ab8a75221a44942cd8063226a44de04d8d60a26b13842a1809b149a127c6ae51258d2a19a4886869b116a)))) (q (q (ReplayFast.packedGroup 6 0xf929a5c39706ed4d2622f8459132543a62e590e8a68f0e0c469534581e24c2471153438b62170c119534185aa0cda99fc5e70ce21b9a99ec1d9005e00ec083909ea67707d41d186b90b414c7e8a58806815b02b498f53398a5e0d7a06dc0db0ca14cde0c681b2a66b14bc2d0533381c600140455331887203ea997c6b905c54cb6394808aa65701d40568096a65318943169327a1ba4c9681982eca64707ac0d950e9a1d21b6a81ec4a3097a40f237cc0390df14c862978362a63f01d4049531d895a129c577531b87e6113a98cc7fd0d494c5e33f867d14894c5635393138fc6209a988c5d90cbe463a982d14f0dbd4bf68c9844ea5f3190c327844ea52b080412150678722419a939c7fd109548260c3819aa38708ac0d847b1a60a12cc3d88b2b0bae197c97e8b2d093a025485bc32720831a149584ae5a06e410428347b18f62025483590b710991ec6982848b012a12cc24492fd093a2d5c32f85d7064649cc512826723862b9497c83eb08b203c434587bb0f861ec4897877b08261b8c14282c0a387175c87792090f4a0d648978b3f24ee4a5433589c12392436c8e185f0a4e74c1425992fd16ae175c32f8095093a09b49398ae525f20fac22c87bb0f6244bc209929501c24082939c4b316ae197c4a0893f24e62d5422f9202905b06fc416530f840e4b74986c63b21f94c2e1b283c4a613046407e5307815e026a39bc0e30e5a1cda982d2fd09d14c0e338826d20624c062d990fca4130f2c90452fda4964bf297fc26724e94bf625a848b25ed4bee3d18798a5f32cb492b8ae4a5ef0cac97952f587d64a32979c2ff2246190c2dd8704a5e3174c96052ef8e561cc2976ca07163206644d452eb88b2117c57052e981aa03ea973c26705814b960fd8242a5c7213c81b52e184020bc2806c45720194b7e33c92b0a5ab1f4c42792d4a5bb179c81852d98cce4b6296dc1990cca148296cc66314214b5e133881ca5ab0c8481b52d38c521bea968c309103d492e1959249a492492c81852cf8cf62072966c67120614b2e18e820110494b262d286e2a58f04b417952c583320a2a961c5d10bb226ca960c3590a454afe0d682a6a57b09b48ca8e02a57706fc78051bfa37e1bea95cc1bf0dc14ade3bd8630a56b1c642d452b38bae4ac636d90d50df54abe16c832d06754ab601b8035053d4aae8ca90fca52b4a545aa52a98d2e1942953c673208905f6335817ca4ef19842ec9276a54b06fc15f52a38656431e38387090c86431a950c68d0e0d4a7e2ec86daa53b1a3c2ad529ba4ea212c83552998d1e4a2294bd06b109244bc32f9198a52b195436d52938d224a22948d06b109243e4871528f8d1a4a22946c0f12517116c211525384d6494a944c66d05b21afa943c5bb1c054a16078836908514a0e344868b15b94a0608b80f6a4ff09b487e527d835a14da93dc7d3109e41aa93cc689037e02648a6d14d057d49de18686e2a4eb143c344881ca4e71b5c348866d05b209b48ca82a3028e43f2938c26d05fd40f681e86faa4df0834891526d8aba1552935c1fb221149a60788e10a4cf07f41859144a4cb1ff4353526382be058470852618fc620da92fc26b0dc14976035806708ed496e0df8f12a4b34774211525781e21a2c238c3eb08e149563c79008a4a7099c4f2513b81e244ea810c66d204149462e18236a49f047407e524d83ce0722925c5ab0b660bf2924c6330c76431c3825247a15a4022922c20b2049490e38b8830a48301841f3523f84da0a8a91ec11901ed48ee26590eea4731cb438e5237835a48d62f2853ca467018423b523186564882917c65f233642b4401522d8bce1b9a915c207204948a6136865084ff1ecc3fe881d082609fc3535227909244bc36d52258ba2197436d522380fe0272910c2071c05487e0d08232a423212c379417d8d1e05f239ac68308b248442824095812a29642648734a43b0d241ae521b8d2617bc381520f894e483a90cc6671039485e253901fa03e11f290ac2d90d79484e88d8422a4231f6480586f2a41f198c1f685d10db6482e41b91afa23211f2806c55d0d7522ce00e8276915f0d642e985878cc60fac20887b50f5e1fac3cb851f084208f62ae83650aa505f62be83ce812b12dc04a858714ee08f40be8a750cde298c9058a5882fb12dc29f817d14b120861038575826e43f20bec653115e22cc256857514e619e4379884b1092213c3fe912f0e2e1b6c2e8817c8aeb12b4329866b14c6174436d8837201643ca1e7c5530ab216ac8068820847b161c53b84b7242229cc11e8a59079e29d48d7920e879f19e48d086f282fb195422f84ad0d46141428186a702f605f41e781e1009a1f5c2ba5211812a1a3c2c3823d0daa12dc2898a5909d60fcc32891c3241f482c531520da1aa463a8e1c68f0afa1aec21885530ab216ac80691c2a417174c1e584ab06b248261d987990f4643ba903c1370605208685181890a6d161e11e84b7012a41542708a4114b2161c329882114e619f422e920714ea19c433789d514c60fac28683150bde1a4c1958a3504021b3c134881d10121d6c3e08247084206e41b2855aa40f08f42708a4114b212dc04a90550b0e2084539845d0ca6480a410c6530cda19a433589d514ea298c25685d11041161e11e8a5909c229042c38a7308ba0f741e5846d1fc948161a28370a407) (q (ReplayFast.packedGroup 6 0x517e033806b06be008c074545d804a06ca21fc43f01b203eaa2dc0d5214951661bb837900ca007c04b506380ca418aa2bc1cf030e067aa2ac1f503da14da902c3912409514e05f9068a8a3071ca27c01d012d51360188387213d2fde338866f03651f9e3f387f2978f16fca264b8397062f1c5fb8289170d513611c9323046d512e5c0810f1771512631b9030a88f0a1408680e2a88b204c3e854438a22144ca20ca0f1426158c508543f851248225c8c11302162e42a1ec037006608e2a1dd09f0d421e041695439814250de038808aa647144428b93229713048c23b4a219442286a5c1d43717120a0c5c15437850a0a1c5e44833830e20caa1ac0a101522d9aa19c8d30e3a1ca4999c72d2665311e14b942c987b4edc2fc4bbd987a2ee45de84f5176d30f66238c3909ee30f2623c50109f2311aa18c129072a11da60bcb8b081a305a510c55f144150be5088561143150b62888517282550aea148b170ad62c82a14c5610ac62c625dac51d1769509e05390bea84b18fc32585130a2a0dcc228541998b2312c3508bfe977750945dd941917715096a12850109fe3112a12cc3b09fa30e2a11c5110a2e50860f781b2a353174c1ac91a8a83f309c2068c4aa83b1f5c026541b989631042808bc084af095c0fa8612a83313ec5db541781720f7a5d6c63f0c6e0e845d65415872a1aeaa09c1ed03654d6e332851d051545ce378917522e54cc6288851324fb01a4033859aa2730e84307934e912304d40988026910719e486e45338ce649f214ec03b053a3372295c19104ed110608e9330853b110401f8d4d110610e46ac8891053a330489c8d490aca0d1447e86730a5614cc6b15139853a330401f8d4d110610e44a5c40d1ab1248605e83de853b224401f8d4d110610e46ac8441007a3484803829d053619b43398d151a5a23f46a489211ac607a489c49218d42147449048fd868a0d7a448c03f1a9a220c21c8d59088a3584220803d1a420db41cb8393072241e46b18d551a92345427a851d081a3304803867311f9220e441806901f9220e4418d59007e353401e8d210886358c44880fb022e330420692051a9122462208023019a33044a585330ce60d7c4724533888200f4690935b1a5a1a84448840d050e352468a853306bd252e01f8d4d0aca23962068d48910700fc6a6803d1a42110c6b18441023a0e5407d8473019a19b42b286b70cd633046a48d2d05523454143851d1105110601e8d21007e35345bf8b7d0882047421c839501f6008c9b0855106e911269b080f6888300f4690803f1a9a2dfc5be88e50882112432893610322252c0e3941180ce03da4a5c03f1a9a11146b08b7d16fe11249b08d59007a34842a794092436358c4a586a1100a34b24a5c4df1295239601e8d21007e3534472855116fa2dfca06d36101fd23966ac803d1a4200fc6a690671a92503483c84431a2a14ec6b1851d11ca116c490540f869a0de2a06c443281a046c361540d81f6110c01086c32817079c0e354098a9e154435d5007822e401aa03c189035d50160f281f30ab1500e0d982a903de1552a00c6430c7641141a283cea48b09cc92253ff8ab643142a953fd8a7a07bc822413b827649ba9c2c65727094f6634693d8a7f702f405f833ca7f302bc8dd50f58c9e43d29fbc5c30416083441a5265a4ca212a9fac32b11194fce836806d0b2a1b0a9d2c3592749485e1f684d3242d4fc612d8612a7df1a1486e53ed83da06da9f5c69725794fa601081b2a7cf177c96653e5904e1a9a9f1d20d0de5186e8a886198c3616ac30c53e18a1e1c429efc66908a54f761648f6ea7b7193c243848f1ffe0c129ecc32b0e091c5638a9154a7af1b6c8a786a283570f4c2e584a30db606ac41f53d589c21c2a9e9d3b70bed47ee287856323f54f4608d80fca79f1ee441b53cd902617da9e5c32b25414f2622b844ea1eb126c1d390f4a78f0fcc22553c5891e0c0a8bbc8d322ed4f0e2f28236877f0f341df5035a06a1b6a9e0c6f510a243729dfd3830a414ef69c186a2a77709c402582a6851b1dac3fe881d051a100c35353b98d4a4ede3fe8810a76b0ecc1e48610a76715ec2f58610a76317b484953af8d4210429d6c3d1100d4eae90e835d068a112a9d4c7eb0fa14e9e9d083baa74b147c9d1c3b327431e843f6504786c60e74823539f83de06da9cec39d06c54e6e13387e2a7330e741af53978afa1b029cac12d08fd4e4e311861d0c42194c8b387bd0582108c16384570d7d4e461eb85f6a71f07f417651e7909a212c3f587fd0a421a940ca91e6a71b190c150537ba6f621329c5c7e7101d4c6698c884aa71315ac2909387a7061a929c2c56b0a3d4e0e3f38828a703402c86e537f84e20394151537d81ce4192104c23b046e06841048026a6f7204c2fc53798c821b029bbc6610612463a872d0e50de549f62f2927ca57b1b5c95e5375a1ca17da9b9c4ad26e3197c36d47138e262c829b7c099037e1fec3bd82c4a6cf4d9c8525369a6d24db624f84ad13414dae2ca802900d94da64cb84a713594d9e06b80d90d671acc3568650a6cb0a1c0cd536381f64d8606c80d70ca14a762cd929d0b414d7e139820b21f94d7607182cd0f061cca9adc11b03ce0b8a9acc29701d14d5e2ee859ca6ab19cc29e53538bde1c2a9a8c5011fe94d3e05f83e6a16342c47fb534d8172) (ReplayFast.packedGroup 6 0x47969d4852285730fb4331850d06b2129415c4f15900a03dc07382a2857b0d1c2e242b99c2e3c5424182bd05724792ac0c39b06bd55fe33185c90ad60fb41ac851f2752120aabec68f0aa955ee0ae80b71f1955e60d28026aaef0d1c1ae5575a90e14eaab9c67d08b61a9aab8c15d2adf048c074556d808e0dbc013556b84ce555aab4c55f16a1559e03487849ed7158c59c4f5d9ed6365c2068f5caacb0fb424154018c9e190ca00852f2aca152c1a590daaacb4ffc2dc8350aac7521c822839727f944c689885c3092d558684c90a508a9557e2cf8536a7fb4ff42cf9044aabb554c035839d035e14da8fcc67b0ac6151c8fc86a4aab7555c4145559803e0ff2aabc6cd07da206a8fdc65923f555569fb90f5060951be345850f06d251bc40482bb0f8210a2aa9c53d27fa06ba889d14b222555468d68848aa9f0e5c2d0554d84b6552e2f08616aa9308041359547837e551615f82412a8742a43bb550b9dbe087c64f538d8c664e3290fc205243d541ea9095072a1555062ae85f8aa7f474c04e807f80fe43f208bd3d101fa045c15150f78ba2197429042718c9e09c487b849aaa7b54e44488495092e0feca9dc3a7004d54e61fc83a50925491e2549247244954de013804729fd54d6012834d29fd54ce0d08192aa6309b48e4552f874a0e9c448802701ca055aa95d52b0c9e124aa96c29f268608c40a28498aa57125c249863907f20a840d08890aa53463c8909144a56b4ad412155278bc2081c119550b8ad64c6698c8882920306fc480950aaa4b177c3fa86332061548e0fa85a0aa431724441856b26f5547e3468704a29b06fc8a6951d8ac20262a8dc6650ad654128eac4a923a95466376902d0b5618cc38253b9a77217e2a84c3072a114e0e2ea86650ad654149c192daaa2f15ac939c3252a0a49cc44155159e1a544e3aa8842a41b483486e55118b96198433c88830ad6213442588490fd61ff489785210d4a0a0c8c7550f8d1206fc8a6950aaa1b4ddc89092d0aa17157c04c538f84d20c1c9c7550984d207f4176878b0f121d4c3b5866503323c34145950784920b1c19c5505859219fc35250d38d96434aa37c50f28dd4dae2c9936aa5571b5c95552278b96489aa7ec5cb29f9540e31d922a838307540e0429382420a4a894c49f22514d76086935ca51b1a2c946529b8d964a6a8cac6d723293ff63678ffca7831a149e053e38cf24f8a9b7c68926dd06ae26481aaa78b121c9e252f58d164bd28e6c66323991c8e0348722a9ff17bca7f54d983e65362a69c39929a545ae021916aa96707c4a595465821a5192a1fc1cf287d095e2f08256a6cb07649b247b1896e1ec2a80c4cb20d549ee26b927aa34719ec8d15479899243baa3bc12728ed51b60f6946ca767045ca3c533583de4cd2997c1f5265d48260e79208a70b17249c24bc78b5a2f1a9acc12126b14d4e2ee93b2a38707ac8e152c38b964b0a07ac69101e9202e367880a91fb0e4447e52378d264d4a2d7c673246d138e2d784e2a073062481c4f6187223d826fcc0371bf14f0618d93c1217153fe34993fea44f489c9f754c584e25312a7ed20d27dd429e8538242a9f713541e154f98dea210c36f54f78d1a426aa7ad4870aa553ce3378452a9e3081c17ec32b05f953be3c782f2a9db169499354eb874611da8a9c1f122a553a61af801f0125539e0f581aea9cb07cc2d054e390361dcc15f54e187260ddaa6fc06b00ca08ac8e1801d0125537634b8558a54f06bc95381b0833b061c0ce54db8cd614daa6cc60b045a098aa6bc0b323754c861ce9320a9ab045446954d3807202e4036801906bd534609380bd0df1533e3488454a99b02e4049545383e6514aa65c08501061712a64c0bf03e6183c13154c7817a0f9aa62c26f004d530e05c815ca98302cc1ef54bf8272009a8b5c11922d5456e13582c522b60bb2a5ec6950fe948a636b9228a11b472484694bb826604bc87554b98162316aa5bd0e70bf91b7631c86410d7d112e22686910dba112aa5ac39306e552ce0f68230a963143c88454afa05a1bb43348671060152b691585e70c761b9aa55c49709320fcc27554a984da4082a53c5810d8510fe08c843f01f60fec24954a5907e1fac291443f823210fc9748498a9470fcc2708492a9430f4c6aa51fb8d0e116c8fd53e38caa4f8aa4fc5eb0aa51f2684f87c908cd52762ee853681b7037406d549b80620e1484f5499872a01b2a4bd4290e25525635886b70095524e06a8152a92317cc1ee548d80465232304c3a10bca18242d0548f873a0d72a34c12708ed08ee1d19468846308c42d9823aa91b10e41b85469824e51a2a45c02121454cbe094932e88e704a435c83a308e552261cb83708f8f1f1c0bf5487868a0e441ae5485873611baa41c1f500d952060578096a8ff16242ee8612a8fb0e541b8547b8e8205faa3cc0cd01f551de1cf8474a68f00fc9a354758016004c036429985320a44328533397ce4ccaa39c39f124151c61a3835ea8df206c3f99112a8db0a440d9546b83ea167214dcaed09522c72149c0e905260a6c328407980f201ec2e25339873a4ce2a03c1e3280d51a601980b500d9519e32a918e86930d241b0516d896245b2a32c0c7050e038aa31c06100d20f7aa30c06700d2153c2cf5335873a4cd23a6c04d0f060b320e0c03d07061504026874d0381))) (q (ReplayFast.packedGroup 6 0x20f43d9883f0fd6196451e964314aa0fac9d756d590961bdab69d4a30b7259e2b68cf991f421a847ab56cf8ba6105ab66c4b3267d5b2e2dc96b6ad930f3450356c78b56177cb3c8b2cad8b13849d856c389be2ccab60c9ad135e175c96f56bf922e245401356438cb2297451e96432331364601c80351b215af6160877b0f85523eb29948ead7712c452e56b5a05a18e431d96b4ad7312dc95856b787e6138424d56b5826e12cc87e96b38b861262b58c037006a0a9ab41c69b08da5a0c53f4fa98d3611b44c789a908b60f347d456af8d3611b47bd8f7908b60f3456853d58d2a4f5220bc2c706b219643f487b32582410c0ca86a1053e038420b56ad8c861c2a36fc65915ea27d436f8a46ad57585441e56a98d2e4aaa883c50f037e441ab53c3ed0d9a20f441b881d2232099487f959aad4b466458e55c38f3e1fac28685d32b864342b51c55d0af6410c54c54f58af653d482253b58ba60d642f685df213612dc40187d10fd61e7c9da9042ad434e741b183990c214ed62ae93b4ad3f37047f9840d1f9d5a7626990e2ad373a84711815f1cbd4e069c08836ad33212c86e53298b4e4ca2a7cc4df09aa2bda96ad2d52c05207ea7c881ead2f3e647c5840d1b495a563628b32ad272a2c5508aa30cf2485ab48c39b08ed5a3e1cb844cad1b18e422a43f5889e11341fa8372ad1709a44e75689826e49c2b43ca7f23f62a6ab42c69509c21c1ab41c45b1f315a0625b921aacff282c96b8a5c851b0a3441e567d88b6263a8c3d1872c3159ee2ae8b64acf31384849567793da28141f5845b0cfa136cb255675ac322a2ab39c45b24d15686ad08242abc320dc88c883d0f6620fc3cf83ed2b360d6409595e12bdd59c633986952af159be1cc8362acdb0d6454c51ff953247fc5509225153159ae87c959aacd30d4c2d75667aada4ffab32c9b30ac226eab31c3d30e2b12ec38a9160aab719644f08a991462546c133850d0cfe556a9cdc67f2735458624f9160acc317bc2a9565f8cfa4c4e9898774acbb0e6c1b15061a0c20ecab2ac4ab2ca9596e25b9236acb3204c3ef460184921802b2bc4ab08be1964af6856b2ca21fac313882f0d45576e1f695daacab0f2c3e5c4bb0f96200ab29c039006e14f2abcc5112ca5523eabc948eaca748a413683f52556523c09981a52325594632c8359234e57b2b27c0af18b5458625d90e2a25b173489646ab8cb21ecc3fe86ab0d4e15743139161208959361188151053d47361f691ccab8b0facae2564b86d21082b24c3eb2515590eb21883cac8f048407456458f3e0ecab21c7fd2ae54ebe8218359275d4b3e28792ceabd706b49aa95eb257d5906a439044ac7f09c4b1ec5bd0ca15886135865f2c411f261c787c884e309bc138563ba98a1942b1cc58f06b958861f59620ac6f0f347d65635899a403a0aac033006a0552b19c4a7201158c62539564a6f318e49bc562f871a234ab16c359076517a629485e8982f305c60e562b9372157c4df56298d1e154ab13c63b0c861b02b12c3ff0d4d588e25883cd1f5558863458c869f67116c7d9561f8d4610049c2561d808a011c2ad561b8ac61dd2b0cc4a72c2d1b7eb0a883d0dbd585e26a90e2ac2b19fc133828cac2704dca985611837e432ab07c5630cf6151ab06c695278d582e2f786932ba5582606380e2ac0f00b40188414ac0b158c33d86a4ac0704b4acd55d78a1e575ab00c3cd076546968d28522abff03840448152abfb1434afdc5cd07a157e61d383a5298a009c0d082a0abef452c9f055f5a74257baaf9c4110f6e2022af8c3f30ca157be25283ba8eeb19643ba55738cb255caae6c6592b9957b61ac9384abd70d4c07084148eeb19f43ba53a786b24e9c9c255e98cb20d649c291a50829579e1e685f6abcb15ac2e48359079a4e2e9c2938b0bed578e2e483ed0cb20d64abf938502561fb43d087b70776578620a95df811203840ad54efa9de566aaeec3ed025a576e7ad959a87830d941e0554f8aaa553c2ad55d988b62b8aaebc6871039575612090cf0a8d30f62e4856b187a546aae9c5af057a0814a4393feaba342a440982410bf2573e0dc926cab9b143c33d9556ab971574299553384de54caae4c3ed04021b3c2e6959b217a18943168f5aab8f17bc3498554ab8b116c20955c383f20f42ae0c0cf01d13d7661482429eb71b3c3e787d5103a1bd42d382f4851b19641464d919eb636447ae55bf8d9e04b485ec4a5217954ce1029532857b14442f285af057a56daaacd559027956f601b8033046156ee2f78554ab7306e42aa548fa6aa523c29b528b8cfa4a2aadbc5af291e14caadac023027956ce06d813ca57f19cc95f55b186b25612ad7c4a523c94b5e33f92d6ab5b521c29c440388061f8aad5c69716c956a605b8092a17b42f4ab255a7828a08e2ad2c45b15d5377673a8e2f02da3772ad1c2432b36568687c8758ab3f176c1e8559d828a0a5c1184347868e0ea27adcf5d0816103c7ad4ccd999a059c6994d919b2210246ca559b87da1354242559989aa200a8fcc1bf23f1565e2b185f8ab2b158c1225593a7ee43d487e559196a62cf42b08b48ab1f15ac5a6558d8a1e1a240df94e2ab17204c2fe51e58cc60d648f29564ab131fac3cf90d0a71317249c4558785821dc441355858b9215acac29384aaff1294abf5585a71617e2ac1c7e30fc9) (q (ReplayFast.packedGroup 6 0xce434d846d1f6e116c926925b159d41a634d846d277a59f47db47118c520ba432c87110cfe41a488f9381a70247b298bc4b1244d447eb878b2ca0d319fc32c90689a2f06fc68b5069a23e17ac34b961d262e178412d97112a9a0ce4ade90690c254c5e9de84b12a0d447e9de911f2e22060c04d8d42a23f12c488f47118c52196452f9707110518a617486cf0cb24154b4288090c5229745928ad5262e0fac40d87bb0fe64e5459585630e2118a6af5869b2d0a11b47db93bd0c52116c2f6898f2a9a46146a155eb8d365a14b2554f58d2e17ac9c7975714161434a7a8b1cabb71964baa5507acb626ba8eec1bf0ec1447e4d7911f134d18a636a8659277a12c43149507246e17bc34984b709c20f748ee85cb0db620fc41e87eb047a5abcaf68309159a574c4f651dd8d3611b436791dd15a1541e258867f0d9e1964a8388092bb62b3c8cc83eb24c1576e32c95d70b96158c36d883f22960262aebcad123320facaeb883caa0f0fcc9ea84e10b72126c0959199106e416c40546298cb226a42e586db107e452cba689a7246e12dc270869b08da1b3c8ee898e85d3196431782650c5209ac1348a5d139e5a54b428a5f1f060c2c4b882e914b2541c4418a55109617943d996bb2bd50ba61358a5d1f060ba472b830b12e2576cb8896fb82863ee2b4ac26b2d271a6cb25c46d2df628f2aedc26b2d750baeaed88bb0cb25d8c33f82eb15422a2c1f6962315463084ba5562387da2a8432c905515364b3c3e78f7d297a58d453f5395a0aa2c9433f94bd111a2b5425b845b2c95202634d846d0a1e306c22d8ace85d75d8c33f95db0cb230844048af52aae21241758b332d2a1ffa175c809272a2bd4bb195db117652f417553958d362b5423696fa90133084bb1867f2bb622ec32c880907da5d82404c8092d265d8a404d5db277a3084bb1867f11761964b1183ed094e20243e9900f096e22349ca562391de23b44cb96230bc2096cb8885ed0672184c30b90698302060c12b9068aec75d9452355dbaec65d6cbb1826b2ece52f4aed57678d3611b4b7d8a7eaec75d8cbb2ca5d094e12d47dc54f58ce61774a7a5763951609ac5235761903a20f48f656938cfe1964b498af6aebb5a646019614ad272bd48b6965b8bae4e0436d55db84d65a4a7bec3ed0cb22a8454e84a70b961b6c41e8837259e446454d965b08f90bae33f865922da4e54595976107da19fc32c84b52bb617347be82eb27594e561f68659272a172c36d883d2eba20729cac3ed0cb247b441e8837259e44649ca8b20aec3143c59292372ebf12dc7ad56ab98065aaab11caf515e212d41ee9622ac3f19642b5961eaebb12d460f53bd83fa0c2c988912105d94e162b593bd27095d6e32c826b15422a2c54e96e3894e172cb7186daa72b0fb491b84b727295d6670185b325995d5e36781fd2b3d5d561f5845b183620728e7c659239d5d4e81982f4aea3516c22a574f89ae3d6a867d0cf048d5d360df960e9eb70fb40968f5b09095d2e364881b10924372ba4cca5273620da8eec26b08b60fac33f865906324a3460d91dc9eb70c64135812d1eb55d1e33c86f2ae8b27849258a0cae871754392565f8cb20facb2f57418a26165c62c573f825612dc24b573d86424e3a993c31f04024c9a13ec56b0b9219e432c827cae770934a90427d909a212cb9987eb0ffa148413e86a4ae73135c1b3573794d65cb458c573595e253cc57655e9860e57a2b0dcacd2c362c5a60cc5f307ba0f3460c57338ad6143433c86cb0cb2213442587eb0ffa587c40e57318642220aa84c5d32582410c0ca855d2192184a5fbd06f15da177c96689f52e5a114c1909509132e096cb888339029e52cc40c904f040a2fdaaffc5d30a1a19e43658659100e1fac96081992b86265aaf4c26903fa19e4365850d0c621bd418f82eca62719f432c9312a74f17341f6957f2bd24e9c09595feae5f44243f2558586b20934ac2572d8bbe1bb2b95c6710cde283458f85d503321bac24e91e4ae5312cc5359727abca2c7ab92d05b0fc95c8e2ef92cd20de1bb45068b1f093a12cc57b812d0ba647940ca8199135e096cb88814f04613ebe34d85971f5e5c8c32c812d063a5722b91cb211632080428785d32b7d3ebe1ee8af115de158c18e83cd1f5d4c4e286856b26255c86096971f9eb61212b8ed3d50b72528ab8dc849205e4e3ab8cc57b0c255c5e09682f12e2b1e343e99630ae271394383571184b60cf2b87c3dd079a3ec2b86cb1d2e1714342e99012ae132cccb6186faae0f2124b82d12f23d900260048744ae0716ec11b57018a464e140ca881916594f8e25b93e2adff177482256fd94fe5bcc4f656fb88b63edaa9dd5392a76124ab7cc135074e126ab7bc4df0de55bd62f08236ade70c84184826929db53b490656f1940e26a418687b11a6110862b58b16847b19f422d83eb0f7a1ff4210823d0ee95bbeb7089ec981319641f5845b0cfa302440e56ed940e0c7440f531186164c4240fc309103d5baeab9828518115ba68569632adcf031c9ae51fb96562b548fd8b24adcb0c2c4cb555f82ae057403b813caabb06bcaae955eadc720dc88c9674adc30c74a8656dfa656054a961d2c30db55b761268242a5c30c7497056db879a2caab6cc87f1416283487a85d72d7312c4b5c56d78cb21e2437a87fd108655cc8f68ad4a75f) (ReplayFast.packedGroup 6 0x9f432c9689026e407489182ff0b76170c13286430c9e126c15a84b7093a211c5998b1f141a26bca938ad6908f1a6c236867f0cb21b2ca088c1b108d549e28683eb20d1211e1928846a8231b2c34d846d0cfe19644578c1b85920c948d18c1b28075b0442596152bb60c3456a48af93da280c22d88aea3470c9486e46abaaa6521c1f98659109621243fe912f17ee0b24a8286ab0aba115c29b8451282206ba5fbd1ed1415101613e864f0cfe196436584050dbf1b2c09b82b5224612740fc85c3093612dc3798849225e4664b86440584fa09b4132867f0cb22bd457689f50a1a0b2436f85d115de15848d1882f10521fac897881b0a3e101436d46df95da143413e826d13ea2bd432192450bd6500c8b686df061a265c3dcc25b2a4d0ad609b96b322450aae922867f204a0bfc2dd820d026e04bc57b88ed15da0c9c86e884d2296547457786972ccd09f63dc865905560ad413e8a5f20aa295c33d9583148e0fb4ae18a3d08b62fdc52c951920de1274b288a54ab871a543838705096e16ac18e9721259a5a2aac1c7b9055609f48f38a5e8f730aac83787b8a8530b248fc4fafa08a521c1e747b9856a09ac33f827d17ee196434d87b92b8611b47d78b1f16322b3482a845b0b2e2c5ca1495cd1f6a1fcc41495832c1d57a6af695e8ab871ee433f827d056a19647d78b1f0d2a5d7c3834faf8f720fb415a826b0cb21b3c33f850d0fc61f9423c827d17ee570c82a8faeab8757b45965583855a1aa23dcc27d17ee0aacae1958315ee2bb482a8aef2bda1f943dc951cab070ad418c9582a6270fac989558384fa0aac2599519163e0ad4135867f0d9e1964af58c1b15ae0facac195ecabd70aac259827d2e3a5c9aae1cb2d15e2479e259951884fb479c13e9507948e19e4b9c51e7856a0c6c8f3827d0de22fdc994d4f907ba13a4b1b51e797ee19e413e8af107da0aac8f38a6b093a4aa6269901ea3cf2fdc32c82b50cf209f45788b1904d61434aab8849063643721ffd71b110509f615583ff04fa46c452a4c1987e64aa213ecbf707fe296415a82ab2e6215ac2e486790cb25ccc13e8265139e19c48f343ff855646c41ff463185920c6c33c86cf2d324ca4b0a43ff8c620b2415a831b17ee19641ff8883109a212c3f587fd2bd209f4b028b1687ff0aac2598bf7056a09ac18d86312bd60c1ca8385e7059219e436786592b86220c13e9319109615748b387fd057e55cc3538c1903722b3440e94dd08020ffca438fa4ab872c6428682c90cf21b3c32c84df20d6213442591eb2b861ff4b1255eb85920c6c33c86cf2eb918c631891b1055518c615a831b04d62fdc318946eabd32c648e78b20aad719c418d826b0cf212ccb6686e72a0e16c40fe956aa8df281ca378a028c630ad418d826b17ee0aac31896cd2a0d18c61558671056a0c6c13586790d9e19640fe84b30dce16c4ab583e907e6306c318881b0dea212417a973f0ffd55ae18d826b0926126425b812b2ea61beaa83c9a9134a51beb99888297ef0aaca928bf7056a5c8c1554bf78d360aac9c085df259a0ad432c946f17ee273c4b88a4707da57a48378a5497ef0ad4a37867905561964ba78bf6a8df0aac9cac4b32e59211e34d846d13da2814501884708b615849ce8fb4a703177c966825b067a0ce409282e304af07b48648256a51b096ca84528b87da0fac5614c1b8d3611b42868c1b08b62b32885d6410aad211e34d846d13da280c22d83591f450ad61558659146219fc15a86f120aa2a6c8858a9d0ac64a2c53f845b108e1c242d58099259a452cba2882f05921aa2423c45b07d6158c25b8846a517415454d850f0de25a1434a8a8b0e0a16ac04c92cd0fe655acba2510b8556549415a4f7d8f9e5a7215aca3115460c9c55182b5153a28c433f84df0f2f0f343d542e989ba4bd215acaa305560ad454d8a310bbe4b344f08267059219fc8a6906f15310ad651882ab0bbe4b344f0826705921b2c33f86590d3617ac15a846d14fe0fac22d8c1b1036538c41481b90d5215742aa82b78c66114a15ac2b5223a28c215ac69714620aac2ef92cd13c2099c164867f0cb2213442587eb22ce0afc0dc96a316c90aae174831d05d22a8451886c922160aac54583ed056a2234b1194bd096e0adc53f928b0f7643e4b1a42b585d22a8488582ab151628c4364975b1ef90aae3698a310cfe1b2432c869b2d0a11b453f83eb08b60ad454e96870a2648dc34984b701e24a343dd8797104e55cc3ba82c9055615ac4f0881b15322e74339940c856b0fac518867f0cb2223482a84b715360da4a37928d056a444e88987bea5930c9c518510b954628c419382e8905b40bc89792c905d90bae405910b01310ba6174976705d22a841759685105a2a8a834c6c92e9120b6518867f0cb24e02388c1fb10590ba617482ea8c531774b8c42e98e220ba4b878b2a85d30ba438886291666297433f8c2111c626b483485eb0bc2096cb88954d0c264a960c1911f87420f7a834ca5d0cfe2c9488a884d1096452c8b390692e9a2caa834cb2514ba096c19c82c72549238e86e975710991c4631482e90d9e196434d871108da5a4c33f88e318423edc22d8ad115ae4fbc913884b07fe2072471c6cf223e17ac83485e104b65c44aa683392b7a184c0c081830742095c2ae857b00da23fc471850d2cbd447eb49906904b6))))) (q (q (q (ReplayFast.packedGroup 6 0x8f413e82b514ba492c52f8679115e291c925973914bd22be11e827d056a297445388a3087b12cc90342b5847a22bc4e7843d148e129c1f682b50d92196434d8c2108da28f422d867d23da20f43d987fd04fe5bac1a34c21894e1a543fa8a591807172c8c348af847a10f452384a704fa1964910826d12e20bfc94f812b106e4464ab2443d856a1b2411e827d0cb21a6c09b96892246407417f89cf0b7625c413291ed27aa0c3441e846d181228f215ac23d14be19e415a9217148d0ad611e827d2d120ad44e743478cb2571215ac8a7114604dc80e912312e24fdc2eb830d27c50a36502974d140d08f613e823d24420a3492582b514160b2491586430fea2cac32c843d246e0d1a21ec27d047a40740999221051a492c15a8a0b059248ac32187f5165622bc13a92450cb2300c1a3d1f916490ad6146827d056a431a15cc5cb0db50ad613e823d24420a3491586430fea22bc925924504ea40740958133180630840e584b70c9e18ec34d84e5096a0ae42f29563087a0d1c86d82b51f723c8c07b82ad02363dc221ed3fd208a01a41d1843c857319648cc883d106e1ff488c9009057136461cc83e4987b014c0744c218cb2129c98e89f528522bc2601c5ef29fe139434d96670862017402d887d05c60b2425a8d90915f09f4826823c856b17bc0e58c3c85570c8c28791dc847b09f4146924b047a45b425a82b5055619fc32c8c0322460bfc2d9863b0c8622bc4d68af51656282c12685cf2bc60b249dc8b1d23f215747d78b24915f09f460191230b760a3417f86430e1612dc925823d22da19642eb86db115e0fb49054c03847a0ad413e828d249604ac60189ad15ea2cac12681fb0646568a601c12b056a0aac32c88af07da129c60188098b962022601ca07135241a41868323180522be364823d055627d44cb82c9194a0c3419196aa857327d4578951b15d908f615a82ab04fa4914146924b0cb204dc89182ff0b6616ec31d93d507ba08f4aa9920529fe47ec8f6883d06461ef47d496af061a59da11ec27d051a0ad4925823d163a5794595423d851a09f409b82ff0c8604ec89185bb0e16027425b864f0b86126424e93d5056a0aac32c91992de220fc41e87eb0ffa08f4af4961a847b1ff433f823d115e546c56642b584fa0a349fa94bd25ee04dc27242ab84fa0a34925865904da380cb4492710b6604ac15596b1057245b461082b50bae202640486da984309f4146924b2d1245b425a869b11de59c42368fb2856b09f413696b1051a492c48982b50d2a4af215cc27d2d1249c409582ab25ae04bc9229329028e039c07b812b0556196496182b918420ad215cc27d04da5ac4701820d0b7e16ec922828d0d2a599c91492bd03960d2415c88fea5874b0c57853a783e24252994d23f20920b540d842b584fa0a34925832305694b5e13e9689051a4fd4a5e84e485731b3415c4fb395860c8c7d94c3d9f72389c15d8f22855709f470185bb051a492c32c86330ce61fd438584b7187a17348b692c307da59ac155847f101e09343e985f9108215acb5252c3932e561457642ab935a4da41554c3d96562bc425382abadd24b0a146c28d05564b5c5068267187a09f434d93812a06179c373849d165a4074095922b04ea081c9228659026604dc0a181492d7e2bdc9d382390d9a0fb4acd8b1f0f9e50049678b26987b0aac4d792d7141a0b2413e828d0cfe1964994863b0c86114c59685cf049a52b489185b323f230f49dc8b27163e15747d754ad855609f4146812b026e2bdcabf9383a0de2c7a994c2ab135e09f4146902505fe07e4095813715ee0c8cb958453165a0934ad152d784fa5d64146528b80c2098a36fd4872ea24eaa155c2ab064a19fc62642ab8dbe09f4146867f0cb20aac94584b313ea2bc416491a32a2e49cc8fc884b15da157457787fd0cde178c7d795730d2e2b0a945d4ad0e1e29ac09b8aed13ea2bc49c1899685571b7c13e828d0be6177c229972d272a5cd4837863b093a27d41558267251657fa36fc27d051a19fc338968908a60c9c36f8c4d89ae46fa36fc32726522bc2146c28d0dbe2ccc25383ed0d9a11e413e86592a22283425a91ed107a313496b55278d2e49a2930c50d24c24892a88c4a707da11e49109271135e04ac94f8837223253e423f5411825630868f68809a15a566a36fc6df051a0fb43668659101219fc19291a3184259fc42548098cfe485a36fc28d04fa09b417f812b08f219fc19392170d8a1becb358848827309d409c82fe856b1a6c2368eb32ce62b52146c67f0cb20ad414686ab95ea2bdc202d70723450a3613e92452d1204dc80e912305fe16cc2dd85c30c76190caa9948727fe099413e901d0cfe10145998a0d135e2c9c36482c9194a0c34287828c880b193c24d84b70932127413e82750c8618ec80e867f10121aac37942b584fa1b7c57a8af715da0ad4155840504da2bc44fa83272a211b7e13e813705fe193c891901d2d1219fc32c86df166628344d7922328070c3469a52698af617ac2ee93ff24d22d92885c5dd0af6442a934d0392b59306e23b8450908f44bc5fb48098c76594c132827d203a1a6c236867f0cb21b2c42382c9064a468c4049402908f0c94b6c42b58d3611b413e8659056a1da457b8aed15864a2c286845b108e27d4164939b104e55ca423cac324e23acc1929268856b) (q (ReplayFast.packedGroup 6 0x177c96689f52d420b241ac8f8b1ebe0c1c19789970c2654242ae93868c6318c41ab8fa984d608f433f83150cb25772318c631051a12d48b68af107ba0f347f44631851a08f48ee83570cb20c5433f86311f523d6e26a8f5aa18f13447ad4fa98d3611b4135823d062a2bd456193bd08b603c44cb93451c46096c86346318bda09ac84984b71eb62bd49de89972a9a46148b684b51ab90d5e1468a8b06ae2a743188aa120de556c54c867125ba56144c0463195161964b714357851a2a2c8ee865906ae2a8483784532e5a2a64319849d27690d5e545867f0cb20d5c53f845b09a2476489d43579516129c2f693b1096e59d43e9835710820f2494f954d13010ffe0d6964c857b08f418a8af111065ccc4268aed2296204c33785e32e9a2bbc34b85cd1f5e1574af3428d8cfe08f418a869b051a0af48ee83ff10c22a84595826b0c622b5422d80f110c62c748688a0b0592561cab948638cb20d649c24631a3ba0ffc14682bd10c22cac1f984e12df218c2430c4b30eeb179c376463189c21a5432c95e5163a004450582c923f2486c592442595aa08f418a842510c10af614682bd07fe18c43ba88631f5212cc8d8902d0dda18e42d88499025644b4af289a4a25b09ac11e831503fa0bd43c590d5a1525b727d4c77510c61a6c236823d135a2b54126845b01e256c458e90d51f52282a86ac23d062a0b24b6b938e9f5319cc7a48e23065e3ea2431c69b08da1b3c33f865916562b4425983eb08b603c481686ed10c618e42d884988eeb1dd486a911b89665b4a86ac5cd0d2a09ac33f823d062a19644d681fd049a56c458e90d514160b248fc93b92a8a2c942ae81b92b754356288824d03fa243c48984e10d2a0fcc36a86730ca209c4610c12b179b3d7440548e3a152090a3bac6f1165612ccb6386ec8c630af41ff828d13022a74550824d236256c454c43ff851a19fc32c869b272a17b455096790d9e09ac2368ad507d6116c0788c49268a3a84431881b1cbe1eec0b192f4857b0a3415e87750d9e09ac1ff863111c62ccc56b91b126262c7a471c23d062a220cb99884b0f7a21848d882e9159921861748ad48c630ffc13586cf0cfe19645958b2d0c622b4425983e905d25cdc3dd850d10350ffe1f9863107fe5ca459943ff87e618c411e8315110621341ff91b1135a5d5c1ee8847879a30fa1ffc26b047a0c544419733163a2694ab583ff28dd18c65958b2d135246c4ab58a07060e18c23baca9d154246c4af28a98857b0a3433f823d062a4e5455089ad16660af456a86df85d2109626e87bd2da90af6471850f164a43744268849205e53d215ac40516590a3642386d50cfe196434d82b523ba218413582bd0dbe172c5e690d12dde116c1f5826b0db219fc11e83150cb2169c0788bf7107e20f48a591670f7a1ff414686e1084a30843ba50d18a6606b4adb85af073a00941fc834529fe47846219069ac9a54b25e6c67f179a08f418a8659159a47b41f5845b01e220f48b387bd0ffa1b8421287752c3630860dc83650aba1a4c2ac4bcd89622e7236fc6c915a20fac25895d72dda4984590960b16310af632c83f309c25be45e682bc8b4f1b2432c82c906124ddca94883d0b4e5852008c3f30a6656dc2d7839d0022006401283a50dbe20d25e6c5cb0d92196410091ed106e0f7404e83cd16ee44225cec5cb0d92196436d9261107e20f43f587fd2c3d0af636a84b123da5bb441f88370fd61e7c82d880b02565adc2d885c30b72434415e8b18915f15ac9c54861847a477415a88470daa19fc18a8659153a47b441f883d0fd6452c8b387fd2bda5d3454c8a9b0bde1a4cae989e10592099ca8295cf057d0ad611e83150d9219fc32c869b10c211b415a826b277a263c1f5845b23da20f4624881c90c709ac0958eb310162e745e642b5847a0c544238863056a19644c08a9d049a12c48f690e9107e15742b190a9115e432c2f786932b71218e33f823d062a308413593bd10c6263a610c67f14fe218e17484dd22361bca430c23d062a218c423865907e6308427091ed107e20dc3f5914b20b641a493388611352202cba695ed025622bc4d290d525a2257a86ac2710ce64202834c65923da20fc4098981153a09348964c21847a0c5433f8659056a30268f690d52ded211e61086c90db2196434d8c090bc2096c8fd846d230e17b4309855d20d20fac22d8775189220a4413939b108d461e11e8315230e2b5c5068aa323ff12c41849620a30f19fc11e83150cb247fc36c867f0cb25bcc8c391f117ed47fe53f84b10bae137495851fbad8a4776196823c9f671dac1454c0998421b2433f823d0cb21a6c7d9846d0bae47b441e883720b6477413596ef24ce3024184895ea3bb26044f0830d2d05461e33f865905d25bf27d9c31523da20dc80596f72d8a0ad2610c23d0cb21a6c610825b1f6611b419685ed20d2116c07893451c46431e9e88340a0d31784309855d23da20fc3f5914b2a1202645668629159d3eceb62832c984312c461086c90db219fc11e83150cb21a6c15a85ed2cf211b48f6883d106e1ff482d8fb304d6499c4c783eb08b631243f14fb38d3611b432c8a7f07d6116c078957323fe388c16386731f534dfc07f4f239c4603e46ac42b595460ad44d74c21847a1bc419648af95360ad44d348639196218c15ac26b277909f6ab6855a847b) (ReplayFast.packedGroup 6 0x4bd298ec15f0a11477616b91dc882f1ff420b5313897a128c95852f589964ac2973c03d00760b12972c5d707a111ee23d881ca5af135c3ff50c1a18221321ffc533035a16bc2ae839d0d4a0b1c14f937d07fd4b0e2508480a1831b3c860529f8ce240b220bc45f082e1a9a93dc65b2a09482e0aa84cb0ffe47ee42691f9a28651e28f0c4c7206d477603682e3012206b411851cfa02e134caa851b581e22b228d1d27b201145362f392cca2770e3c469510b897a46d2880d7570f15405e26986faa003136437d4ee184d60c6ca764c4d8b6216e43094c4980c601841714c19844e08b42e24c09865a0cf2601c32d06712ff6069834097ef033cab74b07837e2c1a577c50f263e0262561c5830d2e17ac1b68552922f0cb4b88491391061964b8348ef8a1a0d64af946df864e1b7a22dc24d25c90d1e10393c2847b055411e8347148e41bc52a850d0ba6116c52f924b1462211e10095be88b70554a83834782aa08f48378a5510c24e544b8958514b108f60aa823d062a196452e88ef065628c41008347148e129c096971706120c2c4e789710bae5724acd8a590fa217b412d954d0bc21fac3cf83c92a120eccb348a54868f055411e88ef065628c41008a5d0d920c5432c869b2d76175c8f6881f107a20dc4e787b3108e11b451e9643275e0fac22d867d068e0b1c3398c4901c21f8c13282a2908f13849d883dd14b2211c88448ef82aa297c33c8a5d0cb2302452f48ed85924b9a41cd6cb2cf11f9e339948e8f57158c0df88388d571a5427083f32cf24ec490d85b92ac65adcba8960c8b0f08043144405a15244fa201c51318310ba634b8fae857b474c6ae848b1ac10ad62f586970af6154a146c26b05e9055611e828d0656055415a9383047a0a3419582b5122e055448a843d15ee0af459683ed0d9a0b9432c850d2bda55fc3f2812b27364c0cba242bd847a0a3419582b5122e055448a843d15ee0fb436682e50cfe0c5432c85df08a641bc9668633163e5d1428682c904ce4e6c2e983590806538c3f2851f164e06e4b3d42b58cfe0af415a823c857b0554146823d062a101421288ed11de2bc4441884d10961fac8a587bd2bda5d341748aed15de2b0c33785e3057a1a5cabc826713e9109625996b4880b0554146823d065619fc2f993950bbe114cb96973511da4b3431986370cde12744fa85d306b2100c57785eb2d4210945618405261e4d7c4cb81b5033253e42748ee0880b1b5c17d8133025e10142e2442588b613742c34405a202599a201d51d0fce473a0aac155051a08f4195865908062ccc253840518062cb2202c155047a0a3419584031666129c23c867f062a1964a08935f096a175c8f6883f107a578485487bd163e101456b9527164e143c0df96a703f2091a202c67f08b6134489d440382aa08f433f82b5862a31320aac23d051a0cac18a865902aa0ad457a916d15ee489c57842b5847a0a34195867f062a196415a8b33165a47b441f883d0fd6450c8a591670f7a1ff4af6974d163e2c9c2018a0d0592099ca8286a72ae60afc160855d08ae2b5c0dc80eb07e61a5ca6e844f06ca12dc1df44038a22245448b81370dae09b493f867327ee306425b92f515ad0ad6146823d065619fc18a8659056a2cacb618796856b0ad4202849d244d055611e828d065619fc32c86ab051a08f4195867f0cb204dc0aa83310f56109448b891516662c7c18186c923da053441f883d106e1ff48858a0d0592099c3538bfd0806366a212c7ab047a05541988183051a04dc5fb8913121e0c0c212809b1b5f0b246964bf7851a08f433f83150cb247e4202c5d708091eae11e815506620a3409b832b0cb21eac48b891516660c0c2e891ed06b2053c0a6883f0fd64bc4b808195135e0a7c0cc8a0c8f5708f40aa833103060a3409b832b0cfe0c5432c86cb0f565c244268849013647743f5912f1a6a49fc9788d2d05062fda3d5c28d047a19fc18a86590ba247e4202c1372d7240020aac28d026e4d7c11e832b0cfe0c5432c914d02aa2ccc58f86c923da20fc41e91670ffa47ec2ee823d051a0cac09b867f0cb2442c93f82c7065e16ec6d786a482ab4534146813726be08f4195867f062a10140aa8b1d2e12212cb6191670f560f249a98b25039606fc72182c502be39ca0aac28d02aa127433f8659202d45361468155093a04dc11e832b0cb2453459985d1244a20fc41e87eb239e410c9788b270aba06542f591a3141a06643dc89aea3470d6428c927f082e16ccb508613065e3d7a8a6c155093a04dc9af867f047a0c5432c86cb080a477493f90fd0c86478416491a3229a405c4268b25228617ac9ff83652d860f1a8fdca0d0592099c15f9573037e2b5ca938b26a21704dc136953124fe19cc4d781f90b760a8481c910b164e143cacf4425826e1b5c33f865923f210945058b1d04da54c42888673135a30643888b24a3f3127480bd1a3109244bc8cc4155826e055418191f902b2004c02895310125101633f823d062a19643168265104210144d685db202d47e609b815502ae0c0c61ec0151879478643e96d8a3bb07e433f91a32e1621228ecc0d701fd461e2f08612a25b08dcaa686131f530e84a0b46298c520bb2318c30b24ce18a689086e286af17ac314428d851a47741ab86311f5241bc576912d2bca2bc2896d06f15da19fc11e86590bda))) (q (ReplayFast.packedGroup 6 0x3ecc41e52c187de133423e5267a1ee18f491251ed8a225d028eec66325814006341900088071b5420151558cc64bc2821c663208544862ea92daa2370634a36427f8cb609fa414c2d51051440e25083b8a1a3158459f50938ba6409a834c201217641da7c6c34104b63e3281fc7190f851c26a3c91490f191c1e38387090c6616ac8184f0984023d749684c1f8d2659824ddc1fd12d120c61008f5d20ed20a60f7829e904f04ac0a9425784b6095a3eec307138d0f3e2ae939082ab17bc3498555079e40e4aba401180221a6c236815508be4f8a2d3c5ed2a9915ce0f58340882f158c2b08a1087ff117c11e43d98fb24552174c31905e90b2e135831902be0bd2008c3ff05d21384008849d294616e4849401187fe0ba4b6282e907fe138490d86590022055422f85a705d20ffc33f84170b964dcc41e87fd21c21a9c2b98571059613841f996f90632172c9b9883720b620f48b387b304d61b3c9738201101602741ee91090c56104cb0380c701c61cc484f83d916ed105e0aa83190022196422f85a70fba09ac00893bd07fe0ba432c869b082e307c4dd90d11669105e32c867f0ba2489420b883c8fbb4f3c50c45e38bc6594a008c3ff05d213849d883ff05d2446c27080110cb219fc90d815508be1f741eb85cd224219fc1358a1d05920c5c3538829104e20c481787710e2e202c98e82c08fbb19fc51182c90d4e1aae8fc882e80230ffc17484e12762004417483ff2cf216ac966869b02aa1f7433986aa8fbb0ba422f86950cfe0c5c10093d3167a26dc3d59305166d00461ff82e909c21a541f986590cfe59e4b42921b229a16ac2dd85b9062a528cb5b812b02aa117cb7c8149002208dc124820110161e2c3c490a90ffa090435381bf2d9e2cda174cf0905d21f740aa42e9a8020ba40aa502786b240fa3eec65924ce117c9cd920b0cfe28ac16486a710621c5c264902685d31f7417446318bb218c23eed1030bba19cc32c867f23da175c41f883d0f3e1ff4870855d208a0d4c81f42e9a2061774339926707fe0fcc905867f0d361b3c4aa9069138e07f42ed845f09920f2c28187dd0fb21ff4a5890e105d22d42834c5dd0ce6594c12d95b70b5e14cc0d6835b0b1a4774834540182aa117c9338659241619fc9cd8b4527a7174c9e953fd8af614e29fbc83f0f3e40fa9e9c65906b2105c3ce903ea75f10246d85267a2064e541ff523380ca48ca881c31902aa440c93382e507ba0f5c1968fb0a7371324901526788be1964905867f04d62d5c25685a7063228949de89c12332175c41e87fd082e4384ae58b3ea207440c1ff84b302aa0f7425591c787ae3fa2881c3ff2362055422f920b167e13241e584ab06b2174c2819103076544862b193ae9eb71f6c2814b9da24241da583c5e325990ba62ae82e887ff19641ff8b9d02aa117c58393b1096e480a583cb9d160e1274b96916c960f0ffc5ce8f5b02aa117c9d884b70d2a1fd418a867f238e08041e59267160e117c28183c50fba15743fe90e0a38f0ffc5ce93b10d2a1fd418a815508be17b47ad85df20de114c31b93d32736471c21893e3879635648c28fe4a38f1b4ca7f855b004a00740c791c6a7a7117c9e7c201037e0f2c93353c38cb219fc2b090e1105e1fac821539b8d9e2be49c5c50d040247062e9914f900251e25cecb9d1e1312ac0aa43c58bde1554b3081b906ca091c1e291490ebd2e761ff8f5b0d2a196433f826b02aa117c78485a7229e172c5ce86db107e20f485487fd21c215742b191c10bde15540dc83170402091a8e0c26b15f227e418b8533277a266a8a7c65902aa117c78485a707fe3d6c34a867f04d627ec18b8201277a26748a78afb244a470441f883d160642a43fe85ef21c215742aa81b9048d453e32c85330aba47b48a790e0a38348949e7951c9e1305547ad91c11e114c162f783d30992499c28181b90fbe156c8a1930aa4cf132428182470eae1f628e0c15507ba1b3c1eb85cd040251e461f88009e131b3c586906f15f614342e98359079608048304c1f840206fc12397050eb1112636986950ca2115484c811d0891218e1a9855d23810ffe90588631eb62c540aa84ad02aa117c905886307fe3d6c58a86590cfe169c5008b150cb212d42eb91ed107a1ff420b90e1160215742ee86730a660ba429b904513462c2483c948706163c222d3c67f05920c2498286a687ff482c4318f5b162a12c49058f5b271614345808863162a2c3c2e588fb11f2196433f86db107a20dc3fe905b183e499c2d389a307fe280260fc2e506320cb460f538ba4163d6c4318b1509621b3c13586590cfe482c4318f5b162a2c3c2e586db107a20743fe883f0f3e2e74580938b080258029c5d20b0cfe1b3c35386a3059215745008533134607f4972507784d641da7adc6590cfe3d6a431d20b02aa117c431939b271641bc7cc8b0106b259747c5539b90c6177c0aa845f0cb2482c33f938b20de4b345808a0105920c1c35389a3105e096c3f59508a71753cc24f83ed0bbe117c32c920b0cfe09ac36792cd27160b24353882921f245829c5c8ef142d218e0aa845f241619fc9c58b0f0b9a218c1eb8b010cde178c9cd93afa7a643829cdc55d0ac60ba4584538b82aa4e1e22f9654a70b5d5c403538384020bb29bec3d30bf94d161eb85cd0bf94ca61cc835c882f12ac20b52f58bae) (q (ReplayFast.packedGroup 6 0xf441950f78fd643da242c3ef025a1212a7dc3d129f557d63678201100314342e9880121dd57ce09b92f6abdb03c466e55eb80220c2c4bd55e98bd64ffaaf2c143068119b62e99043095619b2accd0430fca4464acc55e3853e062c10753f18022294a3efc5e127e119ce53b8011157504e609c823d095604e41ff823d0ce6174c81383cb0f3e1f7c2648502abc302fc1ef5011a0222b02aefc325244d5776805911cabb708940518222ab9f29d49058ab8ab9b04440bf913d05994a561249294ab3f47ec8794671899643ca09cc6730ce2174409c95cf107e1e7c2569026a61717449b9466da742409a09cc66d261604e4598500f89aa403a946d11d14b504e63398671027220fc25892248273573409c86730ce212c41ac87eb22aa19cc33885d10a1a1b24acf41398ca619cc09c87eb251a19b488e8976ab3f1e7c10a959ea51b178494655d783f6404aae9c12b2bbd573e8f98670ab9b47f4338530ba616573409c85ed0ce619c42e886c90a1a19b432996792b9e296c569826b0d160fac10093acab9f573433986710ba21b24286914f8402453a985d5cd261604e42f686730ce21744364850d0cda194c57984ad149e18c4100899f2a9a0f24830c35920c1573609c86332b924c2c09c85ed0ce619c42e8866d0c662a4c54f84ad213659e451b84b7150e11641f580f10d16108c3df879f204d4c2e33886730ba204e43298633213612dc692500fa01e129c89b4671ab9a04e4338866d26162d642f686730a1a194c31995c9213659e453c8abd165e12dcadd8ae6ab9b19c43368b112b9a2af40968a7910161e3cb0155cd8ce219b409c930b16b218ccae4c32b0fe957161f68359094a1052adfc5e12192185a7bbcf771d951cde06281030e6d4c2e3368671261619cc2e986cb0a1a0f4442695bea5a71b2c1e8878b109a4b4c176530b8ce219b498581fb1385570e1ac95f522a94c2e336867104022af4a98812b26162c441f684d7090a1f4c42790f2a61719c43368201157a18ec0fc8574a227444c2144a6d8abe43a209cd30b09be19b43388139165e4c2cae18673095657121f1c45915cd04e68f9930b0cda20dc80586f30d0a1a0c521930b106e402c3798685206e0f8c18a87e10cda18ec31983212b921bbc09c9025248a29b445c85bb2ccd57263368a3687c7570c33985c907c619b43388b1115e64dcc41b900b07c64c2c33686f30d0a293aad1c5c92b4557162e483592c021e6480586f30d0a29e2ae1d5c5106e402cae155c58cda19c48f98b52ab874c2c336911d14e54b562e4849f06b2200c1eb892487c74b5433985d107c64c2a96ad30b0ce6143433686710c762d4c2e492d5157a1b2c19495c32b3604aca9890fd138607e412692b4ab871f4c42795bfa23a29e296ac4d325a956ee1f5845924b156e62af8244ab6707f41859528a4b31b3c13580f10d16496239dc0f10e754c2e338866d26162d4c338866d0ce60d642e495b30f4a1e6cb0084ab165d56ce338866d28f22cbaad8d1472b314c2e339930b095a489441f879f0ba2409a985d5b30ce61744ad8866d09620d64b0083cd0f3a1e643f487a3208615742af8b232436307c25b930aab6719cc2e8866d096256cc41f879f204e2ca2ad9c4b1244a19caad8c6730cda2d542e4867116b2568e258835923e620fc3cf9600ab435ba49b955878962410c31e86e2ab0b157c2fb54fb907e48925a0d5f70fa119ce33694fb0ce62d04a588b1aab0747f488e4ee18d0a3b827fed11920b63ff2abac39703de1682ab9c12d2ac555ae41e91f2aa9f172c9b954fb8ca653ec5a041a7a072069caa75563ab36556e85691f2aaa3182c2e2552dab425862a7dd4fb0479549e09f8340aa234dcc25f96e8aa0f06fc1918f12a9f7117c9cd54f580222a32385c32b1c0616ec38554ed886a11b2a0ec67b0b96158c9eb515f87a645848a3d15f29f52d06339866d0ce22d04a0e8b450c66451c3fa8b3d20aa1c1459b85970b76158c7018fbd063a2aaa8a3c32b228d5076339866d0ce22d04982c23d23c719e426591fb0de5451e555801114cd40460088a7c956b0c841938a36956729a40088aac95631d2c3ca4aaf8ac6157c5a04a838cd62a0a54dd00b20012a3e12d83bb8b12186210ac21507752a0e2f6868d228d15e6a0e8578930b2a6c5418ab529ea53b455984ab130a2ac422f8aa5155e4e549828a8e954b5d1c1eb9056930b53b455984ab15062ad436594f50cd24b742299031205a41bc4c28aaf0b8e12cc55283d7151e14341f688032a1240443e8821507a12a0ea888a8f1536541c54194ed15660f2c8f191b115495446a838a8315361164b2a550990064ea48aa55078d2a53d4a768ab31536541454784e121360f7455784ab07ae12cc7f35505a2c2540e8fc87d0a9eb132454d54f3872a0dd2a76ca9b296347cca56d1f9107d528e12d96f4a1bf437c97186fb0fa6189c885548f8cc206aa8a3c5dd0b1251fc85585350c22451c35e41c38386141aa41d4cb2b6551be03e813ca8db137c81b5429a65634d2a08c3a12905500625986eca7c70f4c2e5850303861b6a9e9c2670cce206a1b3c4bd06cd4f3e86f9036a63b47cc41b900b0652220a982d1cd20de2a92310c6210db5063e0f2818f214520ce0e78832a5e303f407b869126c14b9e33486e6a5b73d246c6840d1e813ece93b830d0332) (ReplayFast.packedGroup 6 0x1d843ac8cbd18ca0d5468081bd0486042c051917681a303440958a5b00122a7c1008203202a2bcc1a1873d10161e2c37a90a910a244745988247037e2c8c90d84b709c205dc0788ad281a3080c80a8af306861cf40048a9f1216241c1a48403141204e406883a5074e53142eb86cf040202745bd8761037254cca9e952f004e12dc246817901ca037c07581748807080c6c24349840640545798009153e12641fd83f315a6100c4d58a5b01fe03c41a491ff14110d2680a8af307f256dc64283490962385a201d01515e6126431c8203042203445048009153e09a49de40d18cbe26ac2ec8009153e0c2c0fe901515e6242c0688ad322020fa489e84030fce10fc52d80f117363e12201c9ab00122a7c18581fd0bb2034420191009f0b17640048a9f06161a2cb0744039636002454f830b06920d642588f8481a340545798009153e242c48383f301a2126425b84e1074a0e9c59894c50642100c969850f164544f60048a9f13560c2c2588159015a34c2896c5d92b651f9e1fc83fb0b621f9a880d01515e6002454f81fd1216241c24a8499074a0e9c27594c52102296c59191450a1e4402846d38f20664002614c3ed24310bc6100824318520bc280ac009153e0d0c3e996028ebb1d7417950038c56187c312862d190d3c4628985110b3936160048a9f0bae543265dc091046132161a983590b5e2c6a629d13d02fd205659887f9ab06296a3fbd5dd106d1c968f9863d22a9092e12587250c464c92392d0dd0c3a092a23dc31b27dd0d0e1a18b2f108247ca1a1c3431652002454f86cf20de2c6c2e6850d04021c921f8c62305e50d3e28686cf03fa5d0a1a1c7f90f1a002454f86cf0402296c13583172c3626ac2f0825b069e2cc42f686130aba0264591835706862c6a1a7c009153e296c18b878d04d6586c4d5880b0256213c34286fb096e11ec579834f04b617841f983f088f7213c0048a9f25ae296a1f8c49b0b8616e4896434fa0022b4a1a1c50d0ba61c9217ec55b0aaa0d2ca444241862e41dc0df8c29048100264858907001226ac10182fd26be296c23d8b310656492c17f8b2f04da0d3c50483f1061a0d0a23dc0091356296c23d8711164511ee3658009135607ec23d8b1b0a1a175480a928c8aaf04e481c90a303ce0a8229bc1ef036111ee17e8a5b0d0a00244d582031216241c946884d109642a43de87f7141204e413696a915a61374078847b05fa09b487e85bb0b66241c48581392d522b4c2bd85372072155c1b283eb08511fde946884d0fee20541248356902b17742bd90a90ea600244d581fb040609040dc8b650c66114c29b8b2f032a176418682228fef4a3442690a9001226ac101847b88b62ca21f8d35f05fe448c31d864304ea16cc2dd820d2aa64ffc1a28026878f09cc105830485fb0bf409b8af286872c8c0e587f685fb0bf4598924b165e04acab142fd89ae0bf41a1434f963649141018009135628240da830d03323b2a1a1cb2f04064f3a17ec12b001226ac17e8a6b163654245358b1b033252ba17ec2032c3e1f4c97142f98c4e1bea101c32314b500260048b2f2496241c4858009165e10f457983ed20062c6c535849d1662296c34292a883ff17b417e4009869e282452d82670cc2400c58d85e5040e242c483800916620c9c34281ff164606fc1018af3104204dc9039593102a127425b85d7244e1bcc594884b1092096c8b3912f046e0afc371815126560a1465d4203869e2824133866109ae0fb494d41ff94b60024598868503fe208490b8af283ff07fc52d800916620c9c1a78a0904ce19848018b1b1216241c321827305f2080c5799207093a489c9348b288407296c598911d109a450c42584df0d0a0c9c3648479078e13a41b295e91652489c629847b1ccd07fe52d800916620c9c80e813715e6135c2748fba80130d3c5048a5b04ce1984364900316361794103890b120e2424482832b245640749228275026604dc0138af30686423459188150a1e1a2419181bf1e063c440a48143028e08dc6428e6f1b0a0924050828502165514a71817f040607fc1f880089e23407409b8af309523c42846c32b248a17bc86d834b29fd400e4858907211a2bcc801843d165d400e8468af3026e42345798a5b20062cc419386850ba60d3c5048665040e242c48390fd21ea0c0c25b849d2561423652d900316621a14b9c5003840e0cac9259123165e04ac09b8af309aa491a1a7c26d069e2084579434f869e2ca491083152a6204ac09c90030b5a179c2f28b2f163612a432e9225106e446424183e907de48a4569869514b6489c5985003aa6204ac8019563165d400e09c908d069e2ca42e69531025609b499f9003032a06b48f28b1aa11b127425486e7165d0d3e910834f06562cc21a7d62312161784483961315e6488418a953104da1b5c099812f211a43ac26b8af302720ea41a786512c4b19dc8df56238bc209b42f685eb16462084274953f29f2096c90f8a5b0396347e0df8d1eac3f127480455f18daa57c2b0dc1fd271e0bb4504830b0272114c597561586424372b07c26b0d921f8c41b918eac1b0ffc598845915d14fae09c826d2d624faa8b7d17522dd582e0d2960a8fcf0e9c3f3560b9bf255d62ad95750aa9470628691c0a12342440e4560786b23f2aafbd5f7148957fe53a8011157157de0088a889067)))) (q (q (ReplayFast.packedGroup 6 0x71c31f86370d764a34ab14b4f969e06fc53d528d8a2e14440e385ad0b6a184c12f825b036219342df832f204a18dc22986110c7e1aec5e88c59251a304c10f8b6d2a86491c16b94d32649558e62c90d19ed61444289876121a22d2aa11d42318b152962e8865d294a4892ab0c5130a2e502aaa1cab31685508e5f08541186524de46281bf126d497e288851324bd4c9662c8c270a3a2f425dacbb5177d2fae3319324970b2e145f55015967e4054512526f8b7e19349374fdb862e27aa5ebca7d13b60c2451d41c7aa86144c28b81f5038e3f6c16c942317ae5584ab18c230a22144c1d086810c1e55a611f8bf2aac7144c28b81f5038e2f825ebc64d0a22144c5938b1f14be28340df8bd717860c5c0cc8aa3245626ba7edd5430b7e16b416c832f284608cc7ed85130a2e07d40e39563037e2f82ab1c51114d2550c2df85ad05b20cbca1189db04662f440cc897a9fb714442898b39143e3f6c4df5561aa860b64a1186b90b7e193428885ad0c6e506c19a9031204a08cc609924717a155164e295eb1319550e28985110b2e07d45cd859d07460b1c2da85bf0c9a16b4aa6861704920cd4197941b204a00244d78b271546297c33d826b03fa06fc18b9544aa671d5411248e1a2425c949c7476d91361db447054e38746538aa97c1f51735538e0f98f10a51b1444289928d137152662888517206552365d882191765491e8be9247145545f68be941f861a0c2c4f553e58b6a16b430b4c0596c630141d68c06a67f144428a8360a64b1744ac3530da83e2e5a96bd1e516651c860f28720a5a718fc31b86bea57b183c1a0425d8a22145c01b81eb04ba06c25eccbc30a3a2f62954c48b09d14a6e35082d097970c345e5528d938a15844df5281926e15844a6526fa97643f25dacbb5175d49a62508b14a4bf55a45a25247968a06644e34be98a22144c5f45219850e4d728ffc64d0c6e0a8a8fcc02f03b245da8f2c4a9095e2bda880c5170a2a44025f4ca170abe287a5c2cb85081a2fa28eecbd117e6086c5b651578a22144c8a2c06500c6166a89ec3d7135d3dae2898f6aa203224438d50b98a22144cb154f6b9ed615ac2af8b4e9ed714442898f6b1685424e2fa8bf2a06707ac0d85015833227027edc19917a11db6134866503fa0664786876d05153e162b091ec9dd31afc1d190f09c2f0e8c2cd4d85850a0a1c7694d4584ce0afa642d23318370e7c1f24b9b87423c425bdc5b30b76184a5bbc1392d624af25aac39f08ed2d4e1cf9156968f08f40044b3b9d4a3fa427c8ff896633a947f985011fd12cbe774821b19512ca627f84fd1fc92c8e33c84bd093e19641ff91af27c9241e1ff86a691af12fc80446498b3219249f045958b26165403648c7918e235c028805707c20f340208d5491971954a0e48c78082232c46388e109be3582463c04715e64ec44c288c706d2136c7ed48dd8d2211da467c69507e6241a465c8cf11ba197c46548cfa0de233a58dc05300ae11da467c05700a20f7c46748cb919612dc22b9202919f233c46580190082015c1af83cb06b235122acc68f0afa1562585c55f13092bce2f786932c392b862c0962895a71764aeb4441872a52342204a9f83ce428a483c043008e1152400c907153e137c25b8941127e200255bc6432ac12a7e48384df15750556335857d02a9241e54f832b156e2b4c09b890695a7132426d8ad0956f136cb428a84953f132454e4a7386421bcc819902894b70334940493b808e526249cc0f718351ffe25f84cb16251d863ff8ab70ec22c2c49d893914b61ec49034a5b8ffe2adc3b08b0b127624e4400c1372b251ffe3ff880116aa1d845858009096629ac59d84cb064240dc4268a098f3e26ae25590928fff2d4c8f98837201620045aa87ff1002137c5aa48ef8cc612ac477490b8dc2550c1234907ad6e16e49ea473b84d61cea400c31d04021b3c3b08b0b0012241c5a386930bde486cb3c84b707ba0f2c40090ef078a2cec3d287ad0afe1c6412381b90ab60dc400f809d16ee404c2eb906f16a5241e004890b120e47e43df490b80121d8458584c912131384b3c85b907ba5adc1e591d31aa5241e00484c915c21a1c1b4905f00111ffe3ff8a72902b2124817884b0ed621343a987eb0baa07f413483070cca066489090b904460a2caed828f0a460e240ef8d0c8ec3002424f88150ec2200c3e8879f0012424c8378b3a920b19bc8184815897600223b0c00909761d823fcc12b2b411d865a9922f001116f60d0960a899f07c4131448d8bce081c98686e6887f0c6492f4403812e46ec9374375a6120cfa1aac4cf07de1f3442486fa86930e4c1ba434381e2456a101c1390daa16f41d3963a837b1b54b1e849a81a304e436a83f309c21a54b1f96b6801340545798009153e080c0688b2f09661dd453589ab163617540de938f03321e2c3f591dc837b405457980d1165e12cca5740d1902a405457980d115a60fcc0de84e127625be404e8b2907ba0f346a940d181a212741018009153e20541a48309068628221a4c009153e588452d43438bae0d0c3d08009153e0c2c4d58c85076658041e485a7165106f60de84db15a506f625b87f91662486c591850f202a2bcc06885d7093a080c0048a9f0d9e0d0c3d08909120a0fccb3c93b12df202742dc8b2907ba5adc1009013079a58040a481470286) (q (ReplayFast.packedGroup 6 0x4f9ca6ac05b00ba4c9e88582e32031442e01a803705060a146c05019806a00dc76482891b35324e3a793e704fe07ec43b890fa23a0c94853485f82720a7c82488bf05b2236c90589448e9f228c13f81fb0652243c85386708c4f1284885862720310a0613f81fb0be6228c42f82810e9e582c49193fd192624c298ac269264d324e45189450cf2225445f94d5064a099caa3474f91460a0442f889504fe07ec36585d50e9d0a0642f8035006e00e42f193df08a6304476b8da51f16194c1ac86cb1102247c14382810cf21034203931490bf4f9c13f81fb11461b1c45f93c111b51a9632b803719263ad428e86a484ff00cc01b88192c8221bc33c88a32c3e1434b1f93e710aa177c365972d093a5004b7b884b10be0fb41ff827eac7f00cc01b963eac83228c019803727be58fe40c88709b470a0c6d1563d8cd24b72a99c19911ed54362ae90e89e57447442c48a38652543436384b12c7a1984a998f2b244e228aa86cf2b2a1a12c444e865f2bbd543679585cb063e5434b1e8f2b0cbe47cc2588837244e402c4418ee3117158f679588770cbe4c5aa99cf2b0ce22124897954ea38f12bc8e345a9861a175c28681992c7a40ac2d4910524ed16a61d895330b5158f62eb972eab0700cc01b881895c317ac570424b8616092a98ec6550cc2223a795d5832c7a4c7477186d90052178401c863511523cac42c53fd8bba4ff298ed31d117158f6ac188b0ac770c7c9685637806a00dc6c38c34ac6b04e482453fd806e00e49fe562b807218d48bc89188d8f04e43635629806600dc3b0881910dd588e1339162aab7556c4014dbb894e197c2eb9137100535d66ba8db50a0236ea90ac1392429473e1f691ceac3f21c42f18864ac3717242fc5235806e00e491a49bf86360c2c4df463da4ee18f4815560f837245e2b05c039124618d449e486990da45e44344f2b90ee1c960cc87249d83177429c4c93806600dc01c8ec11926086c795470d80761c32af5c5a107ce3f460198039196a3f441d68feca6b74d6c81551d58ac624628b1c50d22c541ce2e586e487e304b40fe85d9061612fc83983f123a957a6683816d198948d63359234abbb00d401981529b2b04446ca531b8d2a4c6aaebc49f107536de7e18fe3081a36daad9c8bf0022236aac3c21f10a955a646685e311b5558e45485e3117d438633d856321c1550e2e885d910c9535645f88950592251249bc5d9126d1d3e28691090e9e3c328d4c663235151262e981992b5d50761ff941ca8870d6481545e38cde178a040c0810139368e1438da2a74b1a24577530d8ba64e925dccc2706a64c325c0cbb9170210346134b8586a62e12a12c63f0c96509422854358b6a16b42ca8612a84b0e4ca12542b872a0dca5becb7d01422d6c8c2943496fb4cac5be43558d0a0d52a0fc5130a2a52d28bec3a122f94dae1bf909ea67f0e0c84f528daac22f6a616c1df03ae07745e78c4717f52f6e01f803d17b52e7e5cf8c2c80eb01d403e815a9443144ca218a2114e215ac50c4a218a262884a2148af8b9222ba940c63f0b6a0ccc382525f818a0ac49ae517d8a22144c8be5247870253528bec60f21e1309e99f8c26973f311420f8b9ea2e717cc2cd509398b2424c62050d1898e45ca85cc63f0c96010c02384508dcf16b431b86e69f0b0024288851328550d26289851506913dae5f394369dd30ffc2334bcb80e2028c0454b9b83ea1ae45cd4b71807a075438e4007800e022a5a7c64d0c6e0a8c9914b4b843e4822538c5610abe1d823b6cb7502be2dc20e3c1c706462d2c0e383150a26145c0e59562838f1db45a78a710c7e18dc0e386bd0d7e0e8c462851114d216fc32685ad0a2640c41a08a7d024e2fa45e5859a97d316d42d68617017a4daa538cb4f0a221db453481c70b6a16fc32685ad0c6e40c453e8a710c26185c5cd8bcb83de08cc150897b1796276a5a7c76d1697230c46281c70c7e193428885170c6e2d2c35e86bf161607cc2c9825b04c201b40d8812305422e0c4ed4b4b8c6e16b48188a7d0a22071c3268517182629c412d825f12f606c418682a113b529c62898a710a2229a47c28a7a961718fc28885130c6e3ba435e49bf84d624de0fe86288fbb45f456087dd145524d62d694488edb144c28b81cb17c21db40df8513126a24dc937476d937e144c28b81cb0eda2f824dfc1c705ca300c31b85ad206218fc0e38b0b0d7a1afc1d18b4b04020b94289851703961934288824921e2096ca4c82a1137e06fc1209247178526fe2888513167226fc4708a1e9617144c58585130a2e072c5f04b4b8a26145c0e58be10c7e18dc0e3855d0d7a144c585c011169d1db60df8984838f071c62c9561038e16d42df85110b5a144c585876d0c2643445a58a7705b206fca168bc3046640523b6cb0b058e16fc326851304920cbc8128be90eda2d2c53b8abb12ab1a2418b95488edb07c4946812905c619342df832f204a092431b85ad2062071c16385b50a22184412d826100520e7c8a8915912aa21d4a0f876c97d307c49468129038e16d432685110b5a144c31b82d92d6243443088261073e4544940915896173dac16c8be90a2e144416f81b30c6e16b4818925f0b7e193428990b9065e4094609830916162ab285cc5bf0b5a08cc85c9543061a2f92ab1cbe12ad2308a5ecc1bf17b1550e12690b8a51b) (ReplayFast.packedGroup 6 0x58dc186885d27b221ca203c277007218d401980371032101c45f88590e4a22a2203c05d001e428c8bc80390c6a00cc01b881904ee101c4388923231224c2203c26700ba003c851917904ee00a42d580390c6a00cc01b88190be609fc364840710e621a443293d9037e013c757851d1e09101e02e800f214609dc01485ab007218d413f805b00b200cc01b805f080e4564b1593d9037e23346418eaf04360902203c03722b900360198037103209dc02d800d001e01742f1888f10de2514186931d21460b8c45c8267080e247c0cc80f71be5101e13b89450d9200d401b80390bba4ff429c892d0aba1a240df8aef1e0a101c6c145e3806600dc40c805b00ba178c171887710aa09dc44a827f113200cc01b88eb186a21ec19583232a1523ae02e800f2146016c0068f571e160ac407b8e0c8bc7017402d82e311ee016c02f847707fe3e621f3c31d0c5109de01a803707ce361c02c83e727be017433490310bce098c13b8855127a23aa1f3c3e7006a00dc2f18139053e5ac436392cd0c8616ac38288f90e05178e13b85e300b600e402f888110fa223c23b845f2c0d09de02d803700ba09e413b8915124e3b5c14382e31ead249e13b827929a9245613b827900b600d402e93271b4923e6198912a84ef09e41f3868d0cd240c42d587030e0a4f7c2f1805b001e017402f90a304ee0cc488686bf253a10c4237427787ce492c006800b0d1a19a481885ab0e0640b42d686d1001e09dc3288487027a577247bd10b203123ae019803711e109061008240904f209c8ea48a38cca4b121f3c27f07ce226445189490bc6249c01b803911d624fcac1953310e523ae2f1805900ba017c2f9856b2bd50f9e13f88a31292178c493805900ba017c9f385a107ce24fc2b58fd0914709fc451904b11f1228e13f89150bc6249c436c9ab215e458242fc1bf15bd209e2b5856112551d3e2ef85ed0c251a9625293b484ff1d3c2f1827f0d4a217c2f3963d2b7a50f43b0891f0492081c2e488d9063e209c496855f26f64452413c74f10be58f43528827111e179ca1e820711b209a418f85e3123e1994286827f0ec217242dd81f92b7a0924365886d21ba213442595d1103a1a5c1f588ea90db1d3c42f963d0d4a179ca1e820711b2002418f85e3123e09fc3b085c90b7607e4ade82490cee574442691e090bf209c3a7827f10be21b401c83591f1521b647b874f16de09fc413885f10da1724451893d006a00cc01c828918e636c428e8f2b075a4dd247bc74f04fe209c42f8037007223da5b7c27f104e228c49e874f10be0664649493d9116093442a48a384fe209c02c805d04c600cc01b88a310aa23c675d960b1921228e02c827f00ba098c01a80371d7636341448f3a90bf016402e82630bc600dc48d88651102093475d8c6d1e751a96413874f0bc609fc02d8059006600dc02e869b10be0b8c45182630d4a246c4328881049a0b247948eb5043e322a352c27f0cae1a94478824d2a2e2152478c05d00b61a6c1718033006e222c436819905923af410e8c7a8d4b016413f805d04c6447442587fd00b61a6c17183250cf25484445886d05921a92451c85f24160c94413874f1146179cade943d0492081c47895212ad1217e3a7885f127a179c5b7493d927a1d3c02e827f00be178c34d85a10cf2209c451805904c62fc463e956298db00d4019821f051231b263ec033006e195c2e4856b1d724ee46478f390506561a5f8c27f116124f613f88b1049256f4126885890bf017413f805f0e9e178c34d85a10cf2209c4518035006e23c442f8249049a56f4b0f885d10aa195c2b5831f262a4c6414182851afd23c633c874f0bc609fc01a803312362354445850d0cae0c7c13490dd109240bc814812b2aae056c25988f090bf209c451956300ba09fc02f874f0bc61a6c2d08679006a195c2e4856b2a4217e49dc831f102221ec3f48da30a41209e3a7827f114600d401b914d0d8e0a7c16388270cf2217c458956310b2195c2e4856b049a4ee242fc27f11460c9490588d510ba5cecab44827806e00d43a7829f0d8e09fc8a68ee300661d8443788b911b207ec1268325104641f4413474f914600d401b885f114622543a78bf104fe016401b805d127a098c75d493d914631f44a2874f04fe24f401b803924e655044418923109a179440985390aba17342fc4c7d97e200d401b8c7d2026360263ec8a300b209fc02e8dab04c648d44918665127a17243a78bf1006600dc45f911d109a1fac40985230bfa0eb463e52739146551a809cdab17e2228c01b828520320cbc45f83251dbd36ae3a78bf1006e3aea3a7c8a304fe1d3c49e4bf1914609fc49e8bf10e9f09243a74bf1a4e6228c01a80371b56228c13f893d24e62fc443892351246172401a8039202620342fc851d1b620a247c550139146402c88e88be97e349cc451827f127a1b2c02c805d042207ec2e7819904c6248c5f8866b0502404c4075273914600cc4a29273192256f4438960b843e3cea939c8a304fe24f493989232a42551e19288bea4e7016413f805d04c6228c01b80390bca16bc29e8539112a194c2ae9273117d550632d88a32a2e22fa3a7c24d2b7a21c2140c0370072594c29d85c72a8109fe140827f00661d3caa3821b1935551e13f828119271d3c01b8ed68e9f00cc01b88b685030a04649874f27be))) (q (ReplayFast.packedGroup 6 0x48721dbc5cd079a0eda845c4dd01e2484c84550df816e098a86bc04b2add42f616386c295df0c9457750af8f6655aa845c4dd20d5420e35c8340a0ff4e84815507da95a467a5c6c0a303a22e345e5506da87e0a243a58731110141960e882b120930a149ae50198392072c035802506e5002e005943496a7002c5a95013801652ea807c00b24dd3ffe00591008b2b002c2ca40d180160342101c00b040524ee005893a9fa3002caaa4a8380162a0a30dc00b0c353e360058f8c9f67002cb33427d801609f27c4c00b2b2510f6005843c9e73002ca9d4f2b801655e2794c00b2bf13c56005956c9e0b002cabd4ee3801654f2138c00b04e13b3600595369d7b002ca954eb9801645aa75ac00b29893abe00591529b57002c9034891801622426d1c00b28a5361e00593f29b07002c9ed4209801608226c0c00b21e935fe00593c49a5f002c9554d2580164bf2688c00b232532f600591949927002c8cb4c8f8016462a645c00b20c92f4e0058bd29907002c7ff4c7d80164542181c00b060531ee00590ea906b002c41a4c6d8016422a61ac00b2105009e005802680db002c0364c29801617841044aef837e2bba5f8c02b043a42fa5bbcc9b04363b5a5b7c08507512bbe56f90ed20012b4e0e4924d03d21b0a55bc50d0cca099c40d46478c9619043238639281926fe005839f21ad1cee18c873a92a31314add46a58cc61a9243ec03f10f925263668c28928b0c8c95c493f8bb226fa2d4c6c90b510f8613483e0927b00fc923493184da2dda496c6c915a50bc618e82f09257193c55b4833805e20ca493c65f201d08562d28214924712f486f491f8cc23eca48dc65f1a4922e632e88b88c47020c31142fd8b720bf248cc6632b8924562e995c2920758f49c048f98ba656ba39ac4c30e6923de09c907e9103040c44048eb818e511a46fc26d00b1236e270931a91b304e491f48d5827248a2467c13928bd233609c937e854f04e415342a382720a8a33ac1390ce9232627088ce878b1a4c1e248c38d9a4ad245fc1391e2922e6364926091631b3485e41178272045a454c6c925c9207e330881e87a31b341e8489d8d9a57f244cc6572711225609c93ba8e6b12b439a488f8b9a5802445c00b074607cc5e94881818a038a43ec0a926d521ee6858d6102d2350a3fbc7f7233120ae09b882a90ef057c7134873898e567a437c6330c721142432c69108a12176023804307e6533a42cc16519b1209e27d8e988d8f200c9d490428c47002c10594be8bff10d492745e38272401a2c3c11b01ee03f42239360880308745e543e7801641b21f2c00b28210a961f6868527590a862e485cb14cd0a060f6829727d24d6213fc385006202a4088871c84ef0194031859e80bf0f4c2b190e1276e17fa02ececd273e3e2202cc1390541013e1ff8b4708b22a1a01bc6690aba157c35d868f130900d600580bf28a6454c35e40338bba1624a6d40298cbe129c89b9630801f04e4197829f054607ac0c681b08017002c09c800f04ca5ac2007c277005219742e8800f009e08041f3827f006e230c007803504ee0c2c0198858806f0164008800e8067002c09c96b10c8600cc01b95bd065e016e38285ab0b7608e202cc04f001e00d416383e504ee00a432e85d104fe252445c8201062e18a4185886f2c5256f4a87832f20aa24b2027c4b104ed00e65ce9190801f003c13b80290ba2161c9b988c8801f161c44e83e511b219fc13f88df006a0b1c02e800f214609dc014865d0ba21434364883f107a1fac8a587fd103a54744c295c70aba147c20086a8806b4ab400540298b0e002c01480351dc6236201ac587005200e400588cd0b5e217401b93550bba235412681390a76157413b8655096243a2014c00b04fe016c02c80350066003c01b803900ba017c01485af22b256f485188a9053e20641248317058e0b64a9195c70bc62462014c277001600dc01c86c7009e4d54432830b115241dc3c586f51026210c140891f0052246c12682a48503519c13b404f8502219442c804f002221ba027c00b10b209ac01b8039027214ec2ae858704ee1b24b1b857d009d0a06363800b1dc60a02152c00b054a190c16c81390bf2157435e428184ee0c2c007805d214621cc4078281104e0c5c83b86f51086463c32a8623123d209e45485dd11610a06005813904fe016c02c805d00be17cc12685f9050215748ac891f2b8e209a439c277205e44bc83b918f0caa22e2363c277001600dc01c85c726aa550a311c0370072002c09c853b0aba4d542ee82770c4619549c187610f1615f48a588b1013224aa2c3c6c7001509de0058139006a00dc8248277006a002c01b829f05b256cc4a2402984ee00a21f2cee300150f8633083090b0d00360788e1e80170034439800b0796240a005c00d07ca016402f83e10016025c01a8877197a0a246974877801a016402f83e10016025c01b8d1090e7016402f800d07c2002c04b8037079a344401a8db907ca0a247c948718cc20ae2434c5cb2dc1215689793728bc71a24aa443e590fa003444580590016017c04b83e52941101e0df8d20838b4e3c0cc905b0389003613b827f006600dc01c8819001a18d401485ab080e226444a885511024f6432e887710f618c4257887c880f09dc01485ab006600dc40c827f080e178c4a8887127b20c1c46d45e384fe) (q (ReplayFast.packedGroup 6 0x3a3428e8e869333007c012820e932301ac033846e930743448b78af692c306fc519486793be099c51747fb837e27221b3c4a12011091e4d2824713720d9c18a87fb232626623fdc7fb1306219c4b0843d136d258612389b91fa620dc805896092e719841848ee092c354044b947fb85ca0d9c123832c8dd73b2c7a882871b390d9e4b9824713721fec375898306360d9c4db865f1dc20c244b089a505b212b419c833b1f72489c0a689b320420a7c12f894d84de06c21b3c7fb048e26e44b9868520960d9c4d246eb8ff625344cc8991136e19a481886eb134a16cc24e912312e6091c4dc832709963ee42458fba932325cc12389b9132247f48354991848e137c4dc494d848e26e44b98685129a485c4db494d87da091c4dc89730d0a1bac4d2849d118b12f480f47fb936a0ffc4d28973048e26e490589830d0a0c9ca8084cb0dbe308c7db884b1f762644219842b0ffa235448382c912c11e1e4a487ce86cf0d9c4cc4247918a26c4123899912e606fc191878713060cac789882f1a85091e4b981bf0d12091c25b84e1132203c456f836922261fec317877b128923164b9824720aa0cac4c1820104d625341b28b39133213844628991037203c4ae3839706e2007c011809d01fe337259cc97304d608041918247096e20943d4878a929b25cc4c1826b040217bc34994ff0ab6007401081b9118a266409e812d105e33ca462c9730646091c270890b13211e1e0df8323040209ac3c38824905f027404d801d00c6428a387c3cd2b61091e4b9921b136206fc38789b50d1a4a843818315065616e44c1820104d6091c4858759132240bc405882502565adc4cc470fa43626c40df870f27ea4ec4446898313220c54100826b12151c3e34d921b136206fc4d985970ac65d34793914b249a072c6fc882f032249ec02c89608b4307748bb4203874a080a2a2c1431ced106e33e90cd0ffa4b3c2a2841b0d451236387848d2496294c38785a124964f9c46295b0928306c416a85729253490c281470f8b424c0c095929f20de1c3c246924b028e58d40ca8929162623e45a149298b424a7c981814711b20b1cb1a81950e1e492c5a3812b093a41bc246867f120e1ff441787cf0fd6235c8aa8b00920f196448345a1a0de1c3c2d0848d249628045068a29142e21d625f88748e1f1a6c2d094af20de4f7c246924b0e1e09b4981814720411c3e5008a0d142e1c3c51245a1a0de168247dc207209d231653b83d714bd22667c88db505123b9a353d13d13811806164867f0d4d168613c848d24961684b1e8669205a40c42d986011132268c47d8199125249148129123036a190c13a9047118a0d641708ed9028603dc73581651be924a630085a12c7a1234925889913460c549ef8b0f033245543f2875708b523be3f291548fff1ffc85148c5a2ba0ce244cc6010b4219a481885c72c7a4f7c92588990d9a14340cc915524d61f9244cc9c1135e1c3e25f92d48c03168433490310b8e16acb1e93df091a492c4dc9287167e099c3338b0107da1b3458f83d722c21f443e790a924ea2ce4347870f049a1802387c70f0fff079c0f486bc8e1f06e485190cb062a4912300c7d10f9e204c93a85fb24da2ce22d0d24b091a16844628b008b431684300924b091a2c4c2f38207094a56243e888030ffe2d1a300c5a1091a492c5a3870f11de19fc13386650a1a179c1038601161e1b3425083ed2b12201a300c5d30cfe0b242b5951b11320f5c41781951026180477248ef94a629dc1f683ff093e5942387c2072e5a096c9878149209d1686246924b0e1e16845808199249612345808af722aa1fb43d089aa8b43492c2d088c596864e1c58f45a18b421274332870f033217545a388c387da0d648aa950911361fb427a87a10765226e1ac91a722a91c3e92589c5135e492c387897a90eb0ffc8e6470fa49626e433f8267091a492c4d186cd07da0ffc47745a1a49616844dc870f24962714095924b2e5a2704246957f13451686b96848d249616845808b3f16861c3c09586eb2b36129453487cf049a099c164867f12922fe41978bec8e1f40b4376863b2601168638785a102565122387d72d091a492c5878b130ad644843f5882f2a36294a2d0c27926be06d438783150baa1434b96848d24961684589876103f6093446145a183325cb4246924b0b422c3c2528eee8b4317542b591210fd2204488a448da496226c13c8137087a12cc81d91b1272a123402b805500a621d43b289291282253446285a105c606642b582c91d8d4a1e9258a689137492c09b843d2606226a939c3d70b8e41ac4268813116e17f2937c24d2b162132552c4ab154949060349240a4c338841d68c74a48f0c5c1f0523f8c9e408291ac95d0616277a8b1c26922c53f6e1928fdaa433031c90c522d80b209bc8515229818a511a90ec4b324593f4609b8fd0a42714443358650a01b1b1c80691cca40f1794a6d51d5824652128cbc339232b07ac02c5193a2b21f4c25e849f21c5462e347857d0cd61af28c4c2c70ca61af28b5c9e5130e4484553515d8cd2443435f888b0675456625e92e2a2a716ac38151518da217ac2ef85c4a26f01e4049512baa62081c13692bf0bca06b4ad346a98cae4efc3545115849a17e2885c32b21394406195928727b143d60c181810b2943b634686bea1d720f437150e18a6a) (ReplayFast.packedGroup 6 0x40c42e385ab205a127483793df2c7a08545088a0723262264152c68d237212dc806421584fa41bc10a82f5140614340fe86cd04fa19a481885c70b56198c44e87d1100612dc8dc89cf141a09ac15242f584fa278210ac27d0ff619a481885ab20de08544f1919325aa27ac25b91b8842b1fec8c981fd04fa19a481885ab205a127483782f5142e46e41f6821513a10bd6334902d07ae40c42e3849d069e1e84b164215896e20ea03ec1b7273e0b7c361400d80fa04ac13e86692062171c816849d20de58f41f4800d12be280c286959b06b223e445887d10f3e0852006c3e902561fec334902d093a003425e91590fa64022006c07d04fa4f7c246800d0d8e2892006c00d04fa19a481885ad0b561b4417a46c7891a0fa403e800d04fa19a481885ad0b5641bcb1e86d102560bd450b89eb2b361f444dd889c87d301f4006845704fa1fec33490310b8e40b424e906f27be58f44ae89f513ee27ec1eb83e908fe12344ef81fd13be1b3c353c50d20c111fe82b903687d301f413e89f50cd240c42d584b72372132c500407d8cd240b4006906f2cba04ac13e90310b5658f41f486a7096e46e423f807d09ae1b1c4cb46a7ac7a41bc006845707d219a481687fb0d4e09f423f965d0256127436390090faa1bd49c791cd0326123454c46c7aa662bb2353c247239a265a2cdc18d036911fe0db82df03d657921f4c47f04fa19a4837902d2c7a050c26583e9036e0b7c2b941c5860e07121f4c3e91f3e19a481683e9001a051c837965d2c7a05249ef8ef105060a246cc8c711b5a4cec6da8dc287d30fa423fc00d025609f433490310b5a16ac368848d00fa0bd634691b901b6139409e88b3212d01f624687fb20de1a9c03e830703fa4e3c3c587eb04d253bca218b0080fb2ab4a248a96801b58f4334902d0292166c00684b705ea11fc3fd906f0d8e01f492584e88d8f19a4b1e902d0292166c00684b705ea11fc83793df0d8e267457d88d193560d6483f46c78cd240b40a193df07ba46340a4859b001a12dc17a847f20de0fa4b1e848d0d8e1b3c183938b048d1b1e54680370cd911fe837827d2c7a0b7c0db8669206216ac9ef895d13ea27344fb89fb07ae0d6423f8bf90d1a547c1ee9047065e2cbc79f447f87ae171c8359273109a2ddcac5419383262952146c1fd05190bd600682f507d31bc427442f5a7be19a41ee902d0286003425b906f04fa58f42cd82df036e0b840a4812b0ff640c42e385ab093a1234468868d2a3e474c35d8e59065e13942ae80c1186a11441f4847f0fa21f543f588130dea0bd4363824685eb0f74492894105ea32624a0cb2f0bf50bd60fe82f50c5a22c2492c09524a645ac0fe82f491a313a4006489991322cb459f901511851a9eb1e906f048e19a481885c7205a12749ef86a713460d64492959a9133198c3338a1683271a148df400d8cd240b40a1800c80fb265c57689b1151500369ef866907ba40c42d591b920de09f4b1e859b05be06dc17087fb0b6616b481686d125e22504023800d29f2260c56f8e8f0d2228ec468832f0292113c1f394090182193c03e81931a49003683786691282011c81885ad0da2166c17092f127be0f7413e963d05be06dc816814702561fec2d98ea918a600343488a3b11a2113c1f394090c9e05240c98d1100fa03041978da71efe3b747d682892d9100369ef866907ba40c42d591b904fa40b424e800d11320f3452c8af123462cb24a0c669206216ac8dc8669206216b4368859b05c24bc4226906f04fa58f416f81b7205a051c4c18ea923a625024d8c30713612506226898327be0f7413e8941001a314e9a88fea801b0f74b6489cf001a27b24a0c98327be0f7413e906f2c7a22649a883cd25da344a2cdc66920de40b49ef963d0d7e1b0c347814306823624878427d85b219a481885b30b6216ac837902d27be23342cd8059271a0a7c1379289236644340a380e7029a0544237834117fa07cc878929d04fa30d405880868b370b64334902d20de4f7cb1e8df50546039c0a683410b36443436186911b1211ba359cc5305a5166e837963d0cd240b416c8df5054605344a08025068207ac6fc88cd209640c42d685ab27be1b442cd86b307460ff4216929c8b370b64334902d2c7a41bc6fa82a3029a0d040f593df253236242cd45218cc614826fac64304de14dc8864db5843e367628e82469b130194035826299330f341e58a9c9807391c72e85f51cd126de10d8c988ff70c5433490310b5641bc816963d0ff626dc16c8339067607ac0a681b1031a0a8a5fcca0d142e4b545004bed954e2a4496c8a9d130e27940cc88c29673132c8b74a3b8d2228ea56fc4f909ee3f9251dd68f0d751fee36886692c7a40b483790310b5616b42d987fb062a28ec8918143237a0cec17092f1226528ee33490310b560c54a8f89b8863f0c7c551831714bd0c7e18f92c893730c8c18e832914751fee18a8339067a0b7c17082d90306050c0a6814f25e2448c2c28adf13722ce418e87fb1e152ce618e87fb1b12322477e8289043a25623fdc98512c206fc3fd819912d52b7e347961d0ab615541cb83e68b0b0724636868f0b0a50542a949b99c8205ac6fb49b7aa3e06dc0da82df03d6491460149b58d0a0afa4d9c55d217926c613488e1271e15743c587890d861fac3b582c726b5260e8ba8982934b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf468c4c6f805a00c40158c6e9adf057c7284d659bbe35940838d6e9bcb17cc1eb96c89bb351bc060413d89c204f26e8cd5f075131ae016802f005631aa6afc01f2b69336e6af816719b52fbe5f7815f02c638a25f7cdd902ce39925f2c16d1bc92f162fa8dd096c3309c1188b6117ca2fbc6da8bc49bff3d140b38dfe8a870e542a1510d80d60b8a845c4310ab531ee845820e81bf037c63d4e3182d638c26e8cdd102be058c70f4cc78076331a72dc0a9071a45da6e8ce5b02ce37426e5cdcb02c6380272ac15f02ca059c72a4d678216359a878ccd30bea336a806c1f3201943460128370a197532c01350bd8a82274a663c03d198d42ee02281e500d93b9e7738e46965f2cbc00450b3a042190c9444ee79cee057c7024c53a266350a56fcadf18a5394e0f08ee69b2b1ffc6ca4dd39ba6059472944218842002284bc01d2117008409e4af995f244cc67245e9845a17a283fc0a91aa9377e086810b0206377a82bc3ad1a910a9602082a4a09f060c60d504b83d607c414f50479e8e0ebc7a55045a8ea024a632cc651a02029462f4c65814202a46324d67822204146b344218ac6108277dc39901723bea81dcf1506a1407e0838d6a9f9f39747e78e9a9d1b0d040938e8c9d9b1b4c2f794cb1d9940362cf8af300d93f3e0af8e209f8b39640a94fad8436091a6cec21b1b393d4600d80929e7f03140794f2f814e342a77fc21d0ff53beea3a94cc9deb00fc99f4ee7871e50ea13fc72d04fd3b9622280fe9dbb046476cc8cd01ed3b562f28ec78cd6411223ac11d08e923a620f88e89d7f049ca424e8d830601b2735c2d5232d37d636986d509cd0a5609c82950ca1370e11595a89b5b00f467a4da79b4e36b40ef81d11dfd36b66d38ef503aa3cba6d3c1d303c2077477d4d999e0207447984d258312034a689c28505123afa651c5c50922520a638c11123f12fe608e893a97db0784b174b778d06422a591c3ed16452d4e13a892a965f0f5c3b04af995f205840b58cc495f333f40af8cce937726c40af816319b10d3e1a78e66936357a466f49ab829a40b24cdc99b135632c41d58ca293570eb41d78fce93373f1465483b11fd125060ec81dd1d7523c647888b7916e2dda0c9c49f0325249690d89849203571c4c247a9837e136c1b487a891670fbc8eb92c090c702dc26745f78b9a204c3cf83b310c617da1aac12d06a922c609280bd07c9226e28885e50b89092e0fe824a913307f418593c08f531b843d4877690a301045a947ff821e044c08a8d6e8ff700b4a19475181720e641ef454d831215341ce852f1bf251c460c46c7824e11ba0f4d03903d248b2313c09505921d822fdc067251514160cc8f0d0ea24552269c3eb0d164a12263c50f0d0e11641f5836910361eec85943e99a0a057c676434f9cba13e471f42f98a0239720e2c26903890bd61268240854b02c4036427d9cfe3dbc2808f68842f14bc9cf42158fb214120e2c2671461064e25f812d24aa4b1a02ec04503d201b201bc2672749003682593df006e41bc0068afb15da0f5c02e82150ff619a481885c70b56064c546938f0f1642a440981c516021a34524824d219658442fd81b924da2be20e2c05d0ff608548378037001a064c546938f0dea21448f08aec83274f7c01b906f001a2bec57683d700ba19a481885c7091a0d3c524400d80ba00dc10a800d04fa1fec33490310b6641bc9ef963d033207140c9935f21fa06d432190472a6507160cc938f0f161fac8aa41938cd240c42e3902d093a41bc3638a8b06b245541eb93a280bb00dcb1e899700ba58f4837824727be00dc4ce87fb0cd240c42e3902d093a0f5c0c9848d2bea25fa0c9d03708fe213422b88130bee15742af86bb0d1e266a02ec0372c7a19a481885ab096e46e44d184c7132d00de01b848d09ae58f401b848d00ba1fec17a405d80ba14343349031006e12343fd85c7205a12740c981fb07a21f4442682f908f9064e01b924b091a12f4a7c405d806e12343fd906f2c7a091c83784d7032645643e98626806f41bc9ef805d006e2a9c8af8a98806f0a943fd8215271e1e343e9805d006e19a481885ab205a127483781c522c22c7a0e2d1b9096e04b4804405d854a08543fd86692062171c286805d04d24e3c0e287890cee252202ec2a5042a066433280370cd240c42e385ab205a1274a8488c3096e46e45514037854a1b3410a827d0cd240c42e3902d093a41bc9ef963d07d2134c286866503321b1c1f6835922aa226c48a87e508ae442403e8037042e3b549ce805c8d8f12745f644d3854a0fa43fd906f23262a621f4c7fb042a4e3c3c687d30cd240b424e969c854b1fec15284d32c7a0bd683782470cd2589480642a5ac7a41bc1238669206216ac17a82a513190bd610a82692c7a41bc123850d0cd240c42e386cd04020fa210ac27d0cd240c42e3906f2c7a0854123895d0a1a0bd44ac86cd12ae080413583e9a1764b2a17ac27d2c7a08544ae800d0ff619a481885b320de0bd210ac00d04fa1fec33490310b8e16cc2d5906f27be08544fb89fb0a1a0fa4246935f21fa1b2c4e686430ffe09340fd890113f215542ae972f20850fa613e821513be07f4367906f13ee47044fa434fa4de540210ac00d04fa1fec33490310b6641bc10a82f5891a43f4321866909ae40348df868513a1085613e87fb0cd2) (q (ReplayFast.packedGroup 6 0xf749718f9119325b24b6d93a104d2175c330875c9a1313ac7528b471a120b640988ce11d79342675292e31a113cd656a8a7f061227b2684c9171d4a13ac5a395391dc63cd433581a31a1258e49034f35aa720d847c38f7f1e6a3f027bfc3dd1f9a3f9c7bf966c9e6b3cd425883eb15a93e1e7c38f9b08123e5a79ac4b11e6a2b5458e8aa10cce1a0c28691eaa55f32647bfd6c906125b6a48bcea5122e4abc5a349179d4a13ac48b917f25c60c7c1968f7ea5c7137c26d8ad690cf4b8c4334d3d801a2d1a682cd3d1a094e9613282a2a74726bc4b8831b13014e861e689a8a7131b0c35f866b27394e069058a469a131794684517fa7124e04186917ea713282c4f0830b12bd4e064d6830715414dfe16c8b46a6f70d8c1b0806b28b94d1e2078dbc9e6b12c45054ed18456365a63fc1e1268d26de63f8ed1136e3cd271dd32b136137ae71d816b1bd54dd6306825b26a94dae9d992bea6b7096c2f08819046e52cc10281b28ce719cc3b05359a6ea40da964c68f05f93ed6286866312a13ade19492c8991b12b41f04c7f98fe323410f8eb698ff087410c8c7e9db7059466a4c9d993a3e8c7da8db51db54d461948fdb9fb6276a729c1151ca54cfe05c914aa5bf36249a7516387320e4c1a8501180b24e34327820309313f868088b589fbf096c1a04ea589d613c274bc65525bd13f66278c4b09fa2f02277c4ef1d2d3a7e367916296630f345964827904e2cc2278c4f11d3d0b6e16e82da9d47589c02c4e9d8c72190435d4e979d2e3a9427b84f91fbd3a5e74e8ea309ea3a5a279c5950d7513be27784f29d4b3f9c2808fee9d3f3a947f984f71ff13a56275849496533edc27e8e8e904f2ca475084fb1d3513ce7f088271d3d13c699f935089df13bc27984f11d293f8627e84ff1fc14d5605c9136a6a33aa427e8ff4a67f13bc2798ea0a6773b8456b53278b6216e430b4f859f0a47b298ec67920352d9e61383b107562d9a98dc5ed2a95386e70d8e2d0a8237f2865d0971abe0354865531987460e7c30a475d83fa1d7269eccd702ca34f298ac1232d214c3e1cf94c0a6070e8c1cf8618985f309c1c4837d185d4c0618e881ea4cb19e432d95010592499247fc35911fd2176245885ca5fb1384a7b52ed908a314a972cfbb1d1e13e47d847cb893e1f2a16dc2db00d941661f6905922c14b8e135826913994b3e4368246a5930c7455d4b3b96764b2474d84f31fd54b2627884ff1d514b1e2e59126a57f341495f8d5aa50b172ca5b9072a2a3350c11f8d209f67350c679816b19b91b9e3738e639f66313a71ad1bb1c5f372c6854d6b9b5235b40b58d6a9b974a146b04c858be632125f2cfb91c4e05ac7314bc5978a372c5f78e2f1c6a17d45f24fb39ffe45b267dc65521d133366668cfa9b4349346d04d95821636524ddc12b13750d5618d83548bd3182c2f44f3f82063cfa2c8c51322a106760e7819c81a3232406841a98b2206a20d3c1ad034d00d61cf803492170c8c4854f298cb25072691c6971f65338609c8f289993348c664816b19c14b164c2855f15554afe0b38cd6a37f46fc7d852b9a2da313a7e0c4b116653a9e26494f89ceb19ac2c886bc9c7b18ccb464caf8b224e72653c24d135d32866508fe7195e0eb47e64ca19c7a32841d58ca69c7b0ebc1d88fc09c6b3a9c73a85f51d3138be7178e3d0bea38d26d0d039039609bc02c4d9783d637a26becda11b2e0a0c6be41a98352481a686c02d1a19439654584a91541398687285fc9c7317242e782469bd325340db4dd59bd239840b181671ba937a671c8de902da3a8a6edcddb1c7e37bc0b68ea89bb7376c0af81631c554ad6a3b899aa2a740b4376863322a54ab60a289b0a55705340a389b0a51705148ac528785b20d02942c16719b949d68b68d5ca4e705248ac4d09834614f266dccdb1a1137b61cf934e97df2fbc6f6526f814602947a351759eea17d47b44ddd8be60f748ba4d9b821604446cd49b1936226ec6edcddb02ce399a6e5cdcb1bb949b60508c68a4d7123caac47a986461ea275fcebf1335494619886bca48739fc6f782b11ce5485e9d98af8a3fb040c0868e068edb1db45b951f9820a044470351d79c5a38142fa8e20a37f17d47de51b385760ac47ac51a79c2a37f41568e0699d30b6402c4cd39a0233a40af8cd29a57334c69582b11a35468e831809b0be6306c8ba51979a420ac466e4d3999d234e46695175879a35528b7c6bd00960a4a806c0b7201945ae04e9158996b324465a85f5195145766c68dc70bea36e2673ccff19ce057c66851599a1633cc0af8cdc99ef33dc0af8cc890ef3a9443b8e6287d30fa466b4d3982d634e2730ce6102be3892832c0c520c9452e03b8092a27b122c25a51338ab653fc0c89080929b0a8c4a6829e81bf193432580dea2433ad41514ded9bda3a9c0b68e3ca22b0f5c4f050a180ae014c2374bc597de2f146e54e45aa72357a6e5cdcb02ce057c7224f5382520b8a7a2d4e52b8d3b3e0f982a49d870444850422f8b5a16fc11c4229845208bc2e24e658b5a16fc11b4e518b6249426b3c5ab2e0535966b38d649c530e541bb4ddf87a62972507c5f3082e15ac5074d9f946e29e4b7089d69b27270c18489889af759642fe4b37966e364c6cf82871d9d2cde6c98285050635ea557caaf2b1e2cda6c9cec31b260a247a94d19807e) (ReplayFast.packedGroup 6 0x45f400581491722309c01885bf0b5a145c11b853717e6304c170956117c22f0c3b3803d284a0d246159427043a535c5ad400b9702054c005917d2301002e05c85bf05b250b416f82e10b5a08cc822805700160f725aecb7d1762028c5ae4b8197022eec5c5cc270a2223fc7ff85ad25ce45b45c94b81970200345c5913d17792e2e16c800d184e14440a48c39178e23fc809917e970316d42df864d17020cbc87e941b2a3e0c7c5c54bb7888a03f25c2cc2706a616b428b81ed254d2e065db93e5070e18fc31b86bb283607d499891572512558461a942d251a2e145c04bb796fa2edc0558bb0a3670b64ae048e7984e14441ac88e6987701043b64c2b9856309a605cbb7075a2d725d9cbb30226302a61ccc27180e0eb45b14b819722309c018917717012e166138bc317090e1e6138385070e30e25c8cb91289530766138b6b98760eb45b54b8b984e30742068b8aa34f07bc02c4bc383ae07445e1508788da0d52808d32523ba091a23ac5b50b5a11d26d6c5b50b5a36b43094f1180ae01547884dadaa5e185a10dcc9f1dbe086c79e4d1d9f6214047db4d1b807a36b468d85011a390aee3029550855f469c15782ba9cbf041c0888dee9c6317b4808458b84c216ec2d98c7d0b1618441cc96fe88eb10d423a4de78daa421a6cccde71b313826685816119e5378605d826299f3359c1188e5121b606ca040c0810b89338e1c590be88eb4c6423a4ccb99c633e40af8cca9b9b38246e68e311bc10be617c8e5ea21b3c4c8d98e149c9701a48864dcd82ca05846e64e099d0238240af8e4aa2a317fc3b650858c324d5c30b4c2b86fa0e1c615501f89ca52f42744ff78bda13a2227c93b089d3f367e68a969f933f247f241d583aa3bd2780d1fd203d36c601680311b610aee15d8f009fc747b45c18a209f9317d47fb49bd849a267a120c977131209044de4fbfa2a2349a628c5b318a13ab6993911f189934be2278c450c9e34ba6cac1d703ba07447564c458c6618e42274b93972610346224437886e42126c7d0e313f9153e6ca8d8f1fc60e247df405d80ba153c13b4fc39e2a072a6cac38b1f851ffe6ca87ff1f914bbe1cf946892cb25644b2801112ad3f2673d810d022235ca7e1c385071a3f226c7c387071e3f0a6bcc46b08d201b2689cd131af20a0c6c752c9a23643f2935c1ef035d152e2a585f096630f2c59844678716119a931c3cb2d9148e6a178760a35f04a42374225833217541124ddf9bbe29d26bdcd7b0a0d08568d7821493a7261400889d2a1c7277c00889cc8f0f1e1c871520787ba209a32dc24d25090bd655e89c30ec229e417a8b4c8c03196c30051bf874638ca8c8cc7d0671448632a866113e143963459622a023177430b4fef8caa0ae27f3d4c90d852bee57d918b16053f5e16482672b193f369f88b129f8357dc57342db82720b6a557caaf2b210b6e16d86be9f5b322c943411b82364d8a7cdc9d92416289a54dca9b106d3e5e33586ba9d3f0fac74f4b6f86962dba7c8c78b0bde57427c3c6430d7d26ce4d9958c9eff46448c785d9048d3dde1f5931e9edf198432e8a029e6b1a3c33593969e67048c2a14ee38d1609ac40e4edb8b6216e43084ebd82720a8c744c6430d7938ce31c86410d79325e64b8f328843002421094969bd746fc79e4d099bd634247454dc99ba638cc0b88dc89cbb2a7c5fe4e37805a48e44754de783a6077477e4db99b723da26c1d26d1a1501761cb946100b9357e6c1849887c7117c1f140dd81ba49aa0dbcde9053206da63dce65052a08c2041c08318f5245e48b8e371d1205ac6f34d3b91b2357c8904ceb99d634ec0b58cd49bc7378c75e4e3f9a7e05ac66c42f985f238fa6dccca91e8e36e47c98e4d1cb9378e56f8de29d7b2b7c7504cad995a397a752c1ef1bd1325e7bb8ecb1f5a325a741c0a303ba1c9a2c5c58d0b1601b20c5c18b20650fee1fd8d0280e301c46344cb39966399a6dec60d0c0e52e2659ccb31e9932b67a48f991ede32b47268dbc996732cc6e28f9f1c9a3dca393c21d0e4e1002726c8eb25de10026f5cd091bd538ee6b3947f26b513ee7d884fb1f7135a61ce805c98c7028c63141098212043c6b44e259db6340a6ebccef02c234fa684cd091caa375c0b48dce9c271ad435786509c1716cc2dd86149bc73aa427a8e9a9bab043c0714dd382da05bc6f14dbf8c0e4dd2684c16102be384a48bd2631ba50fee69d816119d50d567528d3d06aa0fec6d5898287f713ac1fd815702b24ecc71d43fb89d60fec8e98d5a8fcf081ca51475d93da12565778a0487f70d546d5916c86ab3a94971835484e309c4151435589d60d54741875d1c9a36fc0ab43558eba055c2758d0909d61d740ac83fb1d4a45fc5a382d9122e12549b490e506162ccc57a8ad506aa297224ac497092a40441d387e726f2024c6fc92c9228936fe9d9815f1c150fee75284eb0eba0fec0ab916d1a134ecc6ea43fb82b2055c24b849507f634249bf8ce09a13401c71d491785b242cc361834101ce164c63e475d8eba13ac7528d0922da2d1c16c88cd122e557a684c75d130613ac752916d1f363fbc79a89172abe36fc06a840d1c4a3f3420f94871fad245e067946f26d51d7675292e30eba3a942758b4705b2245ca9c81351dc63ad48908059028a0694a9c836107ba32823aecea5122e3424275812b22fe))) (q (ReplayFast.packedGroup 6 0x71e0b08015169e47fc092917d046a45f45a78b8323fe507c6178387001616d40a4827f265628843ef84092b51058600a812522fa218c31f80150b6a0cbc382812501be0584954815282c316d48be85110a2e470c0a482370fbe02b40b04125802a04940a6900f066a4a041998b4f1706193415193511845049600a81c7024a05440a382532646526446682590136323a129c015038e04940a8825310b904961298b4f23fe04921a4c01b2b5109fe6078bbf17f62f3c5ca8ba916fa1c840ec8e3684a7002ca71941b00162d1a0e3c015065e308c31f85b50e0a071a11bcc590016309c1a9864d0a22144c99282a715b25102092c00b0b6a16b40924235978e142a06fc0bf073e3aba00ac0df029a037c0058c2706a616fc2d6851702a208dc00a8b8900d60e8c9538234802b0d0406f8151028e09fc00a941f18562d742df85ad046e309c0188511188e4a3423a8b61185a0d2448e83dd0be6094c85f876302262f9c5d3840116d1005600a85ad0b7e08dc2888c4716c230e448e85ad0b6a1854a0d9093135113f6a9792bc88eb16fc2d68233184e0d4c288853681bf2ee4005863f0b6a192c32686450b5a18dc06f8143029e13f423a8c93261e185a27ec5bf0b5a053c11b800b0a22144c2cb8235006b19342888517006a06d206fc34109fa2ee40058515170a3994047814929da037a28ac5ad0b7e08cc28581492656454227ecbb90016144428983a328d60d02204c01b0eda518c07b4161984e0d4c0b08c1684ff002c28985110b2e36b42da85ad257a185a0b0cb7502c22dca0e3c329038d04963088fe2806b2e141514015801616d428885ad0a26185c2cb909328321d82005c035001601443f88014801704942d692e700162d9c0928c1c8017049401a80410016050438d916d16f104960058015006a053424e85bf0c9a14442d686372062050c0a790fd118e04941518765178e2e0c4428879112e215c13583170cba09761858936824b002c0a78125002a2e6c19a85ad006a01542df85110a2e08dc0d8850a824b16b431b9031002a16fc326800b028643f42048035118e053c0a68c2706a613f41518b4f178e2e0c44b88570616301200ac035002a42e40238043184e144447388ff09562e7a01ac00b04ba18fc31b827f024e00d4092800b04fe049c12e80bd0c7e16b431b90310d7a2fa460d41258016097405e8125073e0f9a092c00b024a097405e83e52301097612e800b04fe18fc31b840911161af427ec33500151026005814f081216d42d68617029a145c0a785bf046e144432682a3036a2e0c0a192631b7110262df85ad046e1ae45c2850a84ff005412ec5ad25ce398a046c40918950056005814d1771002e04685110a2e13f4326800b00b2470c2df8b0b29465262005c25d00160054ab7808d264613f412e8b8310fe023431f863709fa1af48be83cb18810976046863f0c6e13f435e800b07462c2c12e827f0dcd097632682a300b2048c12e427f811a4c8c31f863709fa1af48be85ad2062002c28985170a2a2cd42358123096a53cc448827e966b023431f863709fa1af400583a318fa2c2a27ec2d90c6e16b481884fd166a30f47314b3589fa002c35c8863988e054442ec22f0a1513f616c84fd011a2174782450b984e14446098c5916da36d45e844fd90ba16b431b800b206202340f881290a160e7c05f91af208a13f2285c85d011a16b431b800b20621ae42da861110c613f4850850a90bb023400586b90b6a1f7c6f6800b0b6a023435c87df2ac24c8c62c8c4115b2379442e4ad998262e5c1448bd090bb309c1a985110a26284450c8bd913a913f625a850b10ba054a046c00b0c7e16d42d68637011a2d8c30986bd188e13f41cf934d046913f627e85bf0b5a023431f863716c61af462382332062193456c871b21fa2cd46278b5b26da52345d74b35984e1a0460683ab180d2b666238145046913f6046863f0c6e2d8c35e8c4702a208d2046cb63001618fc31b86bd011a0e7c2d685b50c2616fc9a684fc923b086410e8b5e8a17145c28a84b51122054a046c08d184e313c1d5840f171d02365b1863f0c6e1af42d685bf011a13f611b8b8504690236005863f0c6e2d8c35e8129212616d42d686172062192c32685130a2e145427e8469123a12d444881bd2cf20dcc21a871301be508c0468c6c89fb002c5b1863f0c6e1af4850900f09fa0b64a1644fda12616d42d686170c6e40c42df864d0a1614442898233054e13f456c8b35167a2a9c508824725b20fac34386c904d24e125b1d08300152d6e27f8c40923b309c288835912391c860858111170d09fe1c38c27178231045e88b9717562ffc0ec827f28c908d62df85ad046a309c1a98511202113f66138b9917a10e1e3908bda80174b4c005812123660e1c27e81588a6f2ebc5da948d048d0e1e005838702a2048431f86370d762d6c29b83e5019a02cc3b64b5b808630ea340c2d922fd14de1f280b3191d0e1e0058c270a2216b41c3853717764b9c0a288ff1ffe45b45b545378016051c1c3cc2709fa302c27e800b188e08bc2d68637206216fc32690fd28360e1c613803116fa0b64ab0917f17aa2ecc5e4803d039e45da27ec00b0b5a054438d92e72571002e00584fd1715002e0058bc08693309c2888b6317923674607400b8a2218fc31b86bb0a262e045d686810be6) (q (ReplayFast.packedGroup 6 0x1114a7f436d8bda1b4c2ef88d5272a24740a9408586560b2c4c28085157a41bc554836d272a1a94549436d908a1d8400483d71aaa4d3c1d08393183d0216199832b065e0b2c4c280850a7e41bc2f785612cf20db484b8c9907ba14da1b6d4ff1cba0db47a24561a436158464c83dd0a6e122c236882704791586272921a8a8f44544f2453f908a14fc6d789e88a7f17bc29f825904aa069c916829f0ab6571c0738c348a7f362455c8aa1070f4d3ca50408586660cac19782cb130a211412d8085070e020e0419158870f5b14af68a888107096c2f7921b0da6425c0418e5d2b8e15ec305867511cd021683793e7272a02141c382c919950e1e4f186a513bd021604180850b210b2e29f9075108a101a162c32b0082011457982c5130a101c44f42c595e60154197832b06660c545d182c505961a3400688c106120c2c43c885b02724a3c7ef86bd08ae22d470b91a30b5e23241a9865f114e0e1c45042cb95e60b14456804100aa015c45e82cb118241bc2ce88ab0ac2358a165c8bd115a010402b830b10b63f7c45a8c430ac6358a162caf30492151c1628011125d0b16100826b0d1206fc5cd875b0eb2459c81782c5008a0104165454784d62bcc0228041001a151c4998689037e08045cd875b0eb2459c81782c505970b2c67a454786160c24346869b04d60104100886b0d1225540df8b9b0eb61d648b390cd205e0b142a39029020e15740f082d30d7a1df409c872d187a58240af8cb890d71a34579801900aa22244358139251e3f7c35e95b71c2d2e8e0208d34973f43d4928485390a623fa4d0c9a1246a0c34184897e93432a544d0830713fd088e2ec8b6d2a26088a5cdc33b06820c548b84b99900a589a5cbc4b10bae197c1348309129243aa5cac85d01fd2e4e12681fb121d2e4641481ef029608c25c7d1a3251d2e3634888b297171b3c8344b8984b655341a0941726b52e1e83792dd048d2e161918d169707296c8ac421587da12f410a4081a44602025c0c15902ae4cac52d83e8832707f4134830703252df628786871eee4f821a1c2010d0e06fc1a14b7988d211ac8c84b7581e23c8a5b9d03924592dc619a8c5296db17648c74b6b82721a4416c92890d7a11ac2ca4b698caa4f5a285d1bd068109fe684850b04fd04961b4812496cf081c8e481492de92d8e5288b1100222a525b0d2ed06791e160a391588b7f1f9c0a485be8afb438490943f78cd615f42f28fae87eb0fdc1c994b50f0a0fd24d9c32128d900de13389b3006d2d7e33f88ec805304b4184802896bb135c9e7479786521a143cb473b8d161cea5adcfe706812d3e19189da968314342e99060966b1f3c346939296370804965862d07a12c2e5bd90fc95b33acc717472381aa1d9c4028722954b535c7174a9b9c6a376a51dc32f20490bbe09682ee8017002c6f342bb80160aea040c00b01012886005964e886f002c21b411b8016046a0dbc00b036d27e60058e129353002c6de429580160a5249bc00b1b7d08a60058228926b002c9aa491d8016432a48bc00b22dd23fe005936291d3002c76648e78016328a2a6c00b0a9923560059136918f002c86b45878016161a461c00b183122ce00595f0912f002c97848958016520a224c00b0891224600594ca910b002ca5c487f8016235203cc00b00f1036e00580da8533002c14c429380160a4a431c00b29292176005936090af002c44a47b980164d9a3b6c00b18b5012e005804a8b8b002c2e246518016194216dc69105b51d8e26a891a8e77143c95b894487f70fec07c89168e4f080439d4721811a430c9f0471b8b6616ec30846e78d2617bc899464d803e45aa325d5ff0ec1191607881bf1bf518fe31781608c6f2d0496041d7953649da0e8c1d103ae3ac230aceb318a516fe3dc825b040e4b241a045b589ae4b1a2d6c9cd037e27e22c2cd571a06059c66a4537908a334a28bc65f0571145642291588a2757643b0427f9a1209fc6e48e551b9d144687395e68a1705a46e444fd89fa142c0b7816919bd142e6eb8d0689fb13f467e816319c913f66eb8e8a89a756945ac44758c763e1a204cd5f2261100622f8aa4870f127c82c41bd893e06f208bd1d9022d0ba61638f0084ff058c6e942538112360a125c26b05d100c62348030846f131492b418b844e062a11ac1e70b0908be09c8f2a838f00ac5c641bd8cc6230a0b0c687222502160428dd0824b1334459410b8bb2092a046c4db09a500c66228a3a802b076490c400b8016005402b805308ee00c200ac0150dcd00d605187268063309c0468c4f002b002c00a8b1b002a42e40058f11008e0114021851318962e8ca1188e91865005649a864d0c6e192c00a863f0062051c09240318b5a18dc8188031002a18fc325864d0c6e050c092403182c2005401a81bd038e06f4613803117822e5c62c8b6d16fa042c1c4885d2646526413c821126662dc4ab08be0838f2d3c42e4161806a00540e3863708a605820e3c1bd0a22145c8e18236837b002ca71917d177a2d1a0b0c64d0c6e192c00a863f029204960de84b4806b00542da85ad024a05843098237006a399405c8c1b1771058600585110a2613f42cb41258b6a16b430b800b1f0a315462084f91781005600a812502c205340a78335169e08bc8be850a82c300540928161038e05440a3917d10ba4c8c4669185191d) (ReplayFast.packedGroup 6 0x63c0f982451b120924422934f059600dc17e94a113010bf616582fd22fe07eca968a8b2cf2138441c85ef0e46333217ec5cb10aa1d6422d42cb930e500c4f240378d1a092401b424580ba0034195808303e62ae45508d89108a0e1a0f9c18f01060174162832f06560ccc18a825504b2003434681f31af21afc36191390ca619ac2ae824515722a744f28aa7095a09f48c6828324cd09162ae913904920b2c1228985243613843878a8a8597378c41384e1093a43a48af8a9483e70034346824903e600de8d186bf0d86194c335855d006d0a5689c8826806f468c01b8a89052a29fa01bc68b01e20fac1658aa113c22a6436485cb04ce1434b118037156e201c41e89850ee61eec3f5921b0582148428f84b7050647a421142cb846e1efc3dd8813225e553cb0d8aaa83e7003455c8a9d150a279492986c905961a2c35e866b03e50b2e078868b001a2ae4364855d26de26148c581f3954e08dc1f58ab70f75063e041805d001a1a34162832f06560ccc09c928f0d7a0e8c2ae81f3031e09647d68d790246468c14f8ab9153a2a140ca81ad046e2a9c87b87be831f0174197868d02721af494783a3010617ec76781f304c653242ae86d30f720794195833304920c540c7800f231609144c24295895a43a20c7d28f001a418c3c2818e840b486c2f7908a831f5b4c64c916d1eca3c6c1588e1c8107017434682c5065e096c130825f1506020c042c139251e253435e81230b29020e12d82c500ba2a0c887832b06660cbc041898520ea097c130808500ba0cbc361855d06560ccc1628083130a0c541248244827b3acc2c84085801a35e4927808513c227744ac81bf03f608dc81f8b9a810b021409e830d15562a240df819901e237c209ec2670d12143c4c5897d128a1b241f593d30ee502166f98085033219144be408592c22a040788dfa8107097c13085ed0b0255f457094a717fa0e546bc90d080bb0cbc1958333010a017412d82cb130a04f410286930bda156c90d88450db25b142228082827b1a4c90d88450da606e45fe818f03ca009400e8021052a5b1409e9159088a527c1d482ba852b008490d86930bda211412d80ff0db2139414a82fd0a2a002c245860b0c1a209c7828f33293d0bf64f0917f059234a214ac989150e279c0fd82671215081634985ed0da6571c2ad82fd0b060dc44cc82ba8323117432a939a80bb0cac02e9075108a101c4c24079a48203f202ec32b108a017460f807907264d3a02ec33306560cbc04282950bde486c422805d1b1217eca648191040a2ff40c7802101ee45640059096840b1a4c2f7921b0db2156c5db85431a6a34b469092431aaa45fc15885011c450646a7286930bde486c36c85250bd206442ad8bb7082d0646349921b0da62ff40c880210ca203dc8ac848f212d01760f9832b108a017430480799932355202ec33306560cbc14a86930bde486c42286d306da081402e839729ca0eac293822900f2423c1a596790751149e90d841714b6524c77244179a6a34b46908d55056237dc141854687570e5c3698227118614b484788e7088a326466942398862468a102c33306da1a4c2f7921b108a0cac36994ff0ab6008410290390b8a08e41d5806901ee49cc9458416875740e410282390da61714010801d004a0cac1999577075612241d443ab882e296c0a28ce719a60eac1f44417aabe12440ab436d87424d3a14ac6930bde2114369813903ca571c2ad839729ca0a5414f885700b2296c13784170bca0db220bc29500b209bc14f8a5b0da61a4c42b81e52b8e17bc2ad839729ca07cc09c884521be53241b685271a5a348415892611c310db629e8345082d0a560f295c70d2617bc2ad839729ca07cc42281ad0b7a14a486f86930bde486c369836d02721a4c36982950096296ca9a841791d245621b6c13902a62244af188e683cb07945b940858656021434989850d2a1bfc33b8633065e0ccc18a836d04b60984229898b157a2a240fd81bf01e22e6c3ad916711da27a408b8a9a86db0cac0428693130a1bfc1978333062a0db420b906f0b2e14fc538886b154d14fe5f7850b19b5105e124878686db021434a8633065e0cac199831501d6296c75980fd0bf64b742b04085858a0cbc195833304920c54042836d082e486c4c2853f20de1e1e55e9595157114fe19584172436261438185b90b560c54199832f058a02141b682490a7e454c9669031093a18e443c8767093622243c38b4691132aa4adc87608f0f1a24287805f0992279454892530f0d21e608e87aba4821dc66f18b468a7f26145578244882f0c54199832b065e0b14042836d14b61b4c380853f20de1dc42598349229a179c48e8153045208ac3d58069248240147729135130a326459b89e7082e278c3368b4690d7158c2af8aa88f57401407b434994b617ec3b3834901ed1dc63ba8f048a7f0214380831506660cac19782c506da296c075856115721b4c1248eb30ece59e42fd891d0a7e17944c292c50489158655c8abd0cfe09240a98aa10ac208ac14f89e9268a23b43b8880c8ac302dc55c8abd1b1217ec4c5900d21761eac480436d94b6096c130909b06da158242dceb302ad1586130825b14b63e342b096c50916164607f83498692054a2b0c98b0bb607ec52d82491176441c4c2853f02a656a400e801b1dca53fa29fceb3212e)))) (q (q (ReplayFast.packedGroup 6 0x92418a80eb00ba2d1c007825b27ce0b046c7801110620c1c4cf400f866603ac02e834f06560cbc01b8b47040241bc03c826b0d9e0f74413827d05820f2c1c38d8f229a003c1a481470a6d0e1e16491c115f90d3e01b820100f2092418a8c2106660d3c52d8514869f03ac02e923306660cac01b87f1168e41bc197800f02a63b441a785ff0a290d3e1a7812d1b1e0f2c59b405d80ba0c54195803700f203ac1248b6304d60db61008f5d25950b0696582b78f1a1f4c961400fa0de4534007429585821a7c2114241856e426a075c33301d613845a3824108da4e542599206848301e402e80eb09c22d1c195846d1f820f8c5ba422381e22d7a0ddd24f28b620e2075c84501d60ccc1ee81bb10722d1c1208de2837738bc927877081d709841998a9b2d8a096c1998a5b02790176075805d04465b4c0dd8117066621142f98e2f052a2d1a111c333065e01740dd884501d617cc11181171c5e122c28a422382720fcc27084491c5e110411141bb81d6017401b8079065e0ccc0dd849d06da2e74839436d893a172c2f982490612145c41f881324c617f20ddc5f303760bf6184884507ba08e69318d54837706ec28a850b1a6906eeb6980ff01fa006c03080971a6903ae02e833305fa0db4199832b006e01e402e81bb05fa0e1c18a849d14b603ac135865f04ba20b43b9823916be1d8412d96c502790e1e184830b0473259412d823886db296cb69885a85fb0ccc17e88451c5d0bf60dd805d00f200dc19984e1108a0bf469a83092bda27ba17ec4b704b645640958d3505e30c24185872712b506ee199832f108a04e436981bb0e0217b437e8e2f03e6088e46687ab01ed06ee197805d108a079403c80372cf2045c11c825b168e11b469a830b2692388c69082b11a59017603c8037065e0cac19983150446017418582f104720c242e58845040209246c781e5002223d447982430eb21c6489788172a9e34b46858d210bf217f408881bb1cb50bc603c803704b600444cf423980221d82111c03700f20c54077c12d04d609241008f5d2051038613584a3025a40a43c687d3090101e601b832f04920c5403c80e101de08e4178825b0446128c25f856712ee3ff441b919e8447293c4b782010caa0c2c2ec96e116da088c4e68837032a416c02c826527050bc61248095048a293c43489cd03ca0bc42568cfa85e315742b195c7149509162e584bf025a568211cc0ef168d07ce42e90a481df038403c8037058a0cbc18a80ef03e602541248a4705e20c2418589cf12e24a3c12c82551af2468a0f9c25b04c2097c04285d7139e291c25383e081df1a340708079006e0cbc199831501de07cc04a84e5213507ce34691a3048903be34680e100f200dc162832f06560ccc18a884501de02542e5824508d611a46458d35061607cc4b740ef908a096c130825f15062dac6bc85d716b608e2070c079006e0cbc199831501c2486c077868d29ee02544228245234620e4165c7231c5d03be5a380e124360ccc42280ef0596378c17e86952d8a49041fa42fd8666045c71742cb88da21140708333059503be42280e100f200dc197832b06660c54077846d059720e4120d45b1c5d03be422921b049213c46f1849d2272524404a825b2d8a03bc134866106120974b68824081df03bc4eb40e180f21b6401b832f06560ccc18a86ff09c2211407080950b96468c1228b47052a367c43480ef81de272a14ac84509c20ccc08b84e1234645642459206848b092494786bf0d86194c2ae9139048a3c244e74245904e127487442398db201f411c824506164632122cc8d12ad08e64b88a55139e45fc68740e184b6211403c8037047203844b84239806e12dc124831504020912070c30b1a6901e601b831500f203849ca96c50492080411c84b714ba0916121875f229243ba11cca450bda46e490d8a7914de297422e84c506d221146ab8e291a95038619782c5006e01e411c825b04920c54070906f08a64f9c3198295048a2d1a14aca4912de273410083070a09091696187d50dea080409691ab0d4a2742070c32f058a00dc03c823904b629e44bc8a5114ba12fc096865907fe127c1f68193201227643e787d50f661bd420992cb01c24e9211cc25f04c2096c006808512f2294452e819313b101e601b8249062a01e4006820104861d7c8a48a5d1bbe13241e14079968e025401b83150b9a0254124937d101a1d5c94a4037858a0cbc195833304920c5401b8a3100f228e4006906f146e28cc11c8a350b9215ac2fc880d0f4613241e983c2847341bc5198a3104b64f9c4b589c90baa06649ca81bd145d01e6124807904b6098412f896b03f61764122849d052a28dc32a8238852b25ac54180851466272493b830d2a29091603c825b12d6097c1308a31048a28dc5418a33095a02144e4910f03320c34769408595061a34042424580f2096c4b585d903f628c41248655095e08e636d808391c620fa03cca31049228d403c8a37010612bc67d8f710aba158c35089851fe6486c11c8c1e810719542e58249093a1b6c41f8813268901e651a85cb1462020c24e8079145e07ce25f891a831f1afc36186532a1901e651a8a31108a13241e982bd1aaa20e403c9158810728c40418a2f2da6468c14a86c28107172c25f84a30ff22e0202ec8451a6900de197832b06660c5402e800d0106) (q (ReplayFast.packedGroup 6 0x32c696804300330cc47d940178026342c6348017029a357400c83b11a91005e66080190026342c6a48c69045251cc4a54013802e015400980451a2a06bc3b28c3d198200646a480cb1a5a014c02b840d1ab20b2c76a8476808f051c6ae40198032015c1ae40458086337408280471a9a0114690805300aa00bc0e780511a9201e40798cc120da097410887311df621f46aa4079808a3484009804319ba31a410f906d187a3302028c0451a42073c017804319ba04140238d4d053a0df40288c6924da087c38e906d07622f9c6608d5d2872051c679405180a203cc6604051808a34840218cdd00a6014402a805703a9004e0228d2100863374029805100aa015c03c8cc1030e49b405380d9002634540ead06d04224112009c0131b85061e13c804319ba01e466088810e6200b408280cb1a5a011c6a680451a4200640ea8d63030e345499c82cb1a91061e13c804319ba01e466088810e621d2c0168105008e35340228d2100a6015414e81cf030e2d2c0cf887d213e31a428c8d5506fa534c6a4407984f2010c66e8105019634b40238d4d008a348400c8057052e345403c80f318d2087c419837d06ba3522079c04302f24a2a03cc17924da051403c40cb808a010c66e919706e20db4065834f1981032e0218cdd0196052c0a283871a15032e634802b06e2011c6a680190196094c079838306fa358c6a493392732345428c835e81e70db40228043232e34840e98cdd020e0a743a640cb86da0dc40228043232e3374083813f19e6032c07987390f0642241ca436d872e0db4660439784f230f21cac16b01b20ccc6a1438782be33ca1b8c04319ba011c6a6805300ae106420f846f1ab10db61428d3486bf011469081cf00863374083919706be330461e827928ae1d1c3be82cc86bf0a1c1a7c7371e7d0d260e982b10e190b2e2068d5902521ae4a75425d851222020e6c5e302a50366693918501b239dc0e6814b1922053482341cd9a4e07349958c90839b363406c8e7705960d247028e4702d63cf41988f3101963cec14292290e6209740c081cd26b9097606c8e7705960d246938e051c8e05ac79e83311e6205b47a682b11dfa461481c8f4724de3aec12e933c839b363406c8e7705960d246938e051c8e05ac79e83311e623cec91487310e5602bc02081cd1b3225040f0804900da3d3c10894510afe3a921a4c0d91cee050464883491e960d3c1d78f46869f535c693434981b2151217ec11322750bc634886bf0aca112a165c11901ee006c0c182ca85d704e40f694130cd60b8a165c0971a4d0b1608c87668583078477a40d981b205e469391d31dcd09761c5837f070a3d247a18f410862481206cc0d91e9a058c6938e4702f2035606a88050a15036606c8179048720141a042398732530206ccd27019a036406b801b004608e47a48bf5012e019403080b31e8e140407e844725b60d7c9098b46847317fc08e8f4d02c61d9c7234229a0ae35520ddd45b15bd063e2808f6c827b13e427b8f62820309d409791c881df0d4c457408589624442041c689006d01e6021915880bb0e8c414806c806f06fcaea400f8106003c02e8845001a01e401b832f0666092418a8085243646e42dc8101037626ec07741018d861b742ae91390936378c09582eb16490216007868d00ba0cbc19986d30e0213840428a5b10a606ec07f80fd0cd61b0c011802100d2019c1b88e5d253a096c09e408580f200dc1248315010a04ac077c2011799021619985148107003c346805d108a0ccc3698083031e04e494781f30472003c0c7928f00ba020c0778333058a2114197883902021c04042418f801e017419988450452063a11cc48b1c5d08a697e9679107213842f782ca831f003c041833300ba03bc369818f0e02122c28a8a5b027a08a40a9418f8666003c4228079006e0cbc90d94f720ea0f740808eb3199a0c249318d2a820326c4323849a81df16e424491b881070ccc007805d108a020c077849109620ccc5c040ef8666003c02e884501061c0425b96d3058a01e401b832f0da603bc08081bb07d234c4095808505e204c41149570810b418c4c8868d0da604e435e83a308de048c14f88c3010a17ea080c083096e5b4c94786c30dba44e424c8827025634c4184872713d903be199800f00ba21141958079006e0cbc69a96d301de1454323849881df0c2404184b72da604ac077928f0d860bc489c825b047103be04196d301ba3acc0958309096e1a3436980ef02720bc412d82fc81df34b434d86bd01b619441d1913908de355408080ef1a42490c0e9907f09fe1aca077c1e50a55020eb6991b90b722b6424b405d806e01e41358249062a0db401b831506560cbc1628079001e01740068af5062a0cac19782c5006e01e4007805d010603bc8d184e529ee2bc2077c315058a00dc03c800f06560cbc02e800f251e01e401b8249062a03ba041c24901064a3c077c9f5061220c2041c24908d211ac64596e51061017602e80ef031e12b4041418f801a2c341008249048613241e9875f22920f0a041c05d01de1a34124865f010609748d1818e84bb09ac3678ac507d6254439d850d15f5020e135865f04ba08041248083133a096412a88311af20c2494789fa81070924041954e80bb09ac124836d001a096c130825f010a26841248830801f00dc03c826b0656) (ReplayFast.packedGroup 6 0x2a8a20ec3590cca1f443e787d30fd61ecc4209155082a065e144911080e7127c41b87af0f32566420e851d0e6e065c28d802f04d21d6410886650ebe0fb425295ef12321ce420883b3014a0a241c784bd0e3a2f9ca1b808b00e653ba25ec01712a5127e88c9602883b23bc3ad85a50e6e09a43ac82112b32199420e44678192031c241441d8a1a1b341f68359094a06f447c9155122a54243f1849f0fda107434e87a10f6e0ecc39c80a5097a119a3adc75b11dd1d7e25483092221152613483090a911d6e28686cd0ba644223acc7370eb221b44d747598ba606643ac81bd1a791d660cc85d30e4a06f4599448589a2121239dc157200e21da39cc3ed094a0d6448c810f08211cde4368a0c8e4f0f5c50640eb9a7a03ac8f1848c81d7123400680ea8e2b267c4688afc842b117c5918215058e05e419d831523251c3e26b92908e1b135c2658af08e03083409991228d3f1c0455c94f70922138434f4701957212445558a8923ee2a8237ec4c115091be61f996f900251a7e54a8aa110da2aaa337ca9310da2aa2324c55d0b0219244c2466989924f8a24bc56508d211ac35c838727f6125a30dc89d0f6a2462104c01f0036023c104449f8cc6469420844258b0e11420ddca5b02a5005e8a6849f2496127c3ba80171a7a081c96e842509d217cc31d90fd07ba3a9ca9f81431d5206ec6e545e7941e02022e2d337223607bc4c89626893f127c2f385c50c3619bc90e800d1f99186e2f3832d002e127c2f385c50cd234f430d85f307ba2cc44dc84ab1f5519a62f3849f1a7a003455f8b430d9e4e2a30dc4b32cae2c022e2c61b0bce127c00b800d1a7a458443687d10b8a2d0a30dc0170d361a7a2f3c7752c7a005c2f386690c351a7eb318b468cd32d1c1eb9657096619a400887150d3d1ace2648d528d3f41bc5244669acc62414546461bac7a020433384b3093a58f45a3801707ae19a4549906f15524b5430d84b7124919a6259963d168e19a410080172c7a2d1c1eb85cd0be60f741e8cc3f07a21f448b046698d9e41bc9c58afc8097012c06d81528c474584a22937c87b30f5c40192d522320f64554461b8abe4c3225ecf6b0f89127e006861b0c4619a45498d3d002e127c25e92d500f2171455446698d3e2d1a30dc5e70c464874334866f1a7a1acc36584cb0956470455a861a8d672aa434fc3210c8b132c8fd90368c47005c69e8401099634f200bc0171a7904f609e8e7b1cf213d473e46098fbe0e84aa640178c12005c378825b25ba5cb4481863b16ce0cb200bc6090c46453483785ed002d188e481848d0659186e0fc90372b122132304c00d0ec2182430d924b10c2188c548461b801a1d841ff8609012a004430d84252d9a19cc93289e48c37478c5874609801a1d84304861b0c47004404a461b87fe12fc8e68aa70cde4b72304c49f07da003424687610cf223122fcc04b01d10fde34783f68bef355498380f923a63f3a085c321021517a68b389b48bc7501cad645c589420f5c2fb45bd84b60ce419e814f26b51516628854516f5168626f87968b2b1bd442193768b2316ec2d980b30ed9162e130851485db09ac176457f8a1a1744a7d41d58096591a009c01303a90176009805c8acf004c5cf456580262de22b0c01316d509c6009827081bf004c06f42db80260b6a2a3c0130b15151600988b08a87004c843453f802635e229ec0131a5d102600984088a6f004c69d452d80264e9a279c01309e50d5600983548a57004c7464529802643d2293c0131fa1149600986228a43004c4df451f802630a228bc01311150f9600983e48a2b004c2ca42038026080a282c01327d5125e009861a8923004c541448180263e2223ec0131e7108be009822e888f004c67044418026534211dc013047510f60098daa8847004c6d144178026361a104c0130411104e0098d80880f004c6bf43f580261be21f4c0131a210f9e0098cbc8787004c64543b180262f4a1d5c01319050ea60098c7c8607004c1814397802620d21cac0132129009e009802680db004c036438780260f9a0c7c013126104f609e818f1ecd0dc67118def0a0238821b6c16719f90d7e6fe8f17083e3c821a7c5c92b09029e2e980a68693003ca5e4301820e0d22177c45724b10b2e1e98fec851b093406c425d89520bba020c00f0c2d004e020801284a7175c9fb9372849712ec23e422982b22fdc0ae41f399fe059c66841d582723ad432841cfa8f20c743d2902f2051061e61b881c820b466c41f9143247503ce714934b0d75032e4ab830b13b102060408a270196284c07984b3001221b44fe40f38102289c18086ec81d721cc00440cb810241bc51340a787da477a040c00901021d842578517107e00243b083d7014e279c10083dd187e22a2040c009019627f404088731451020636a80a713ce0c042f6967913ae27c407883190102350c66e80eb01fa518c30b40cb89aa029c4f3820113ae029c4f3812d04961e343e99632814f224c05389fd087a04dc6d58f89144e4bdc4eb849d096e175c32f90b71451029e00480a714520cac82a924513ae286c0e59506814f43648c94079897a1f44426902280af044405385a080ab04b4961878f0519014e73f8e4902c63dca028cd1d1d1d01160f9843b249d010e1368ce8802f55343ef83a1223e060c5c440139a6a004c68580170282))) (q (ReplayFast.packedGroup 6 0x3341608333248a013401b83350472539c15681e512ae542c0a5814100290ab6160804d006e0ab415742c1866a031c08f88d8855f00dc19489da855b0c34194897a84730ccc0669245009a00dc19a8a7d0302031ca7389d9065207967ac82831dbd03360248037066a0ccc0668279009a07944dc810781763d6470a8f13020e074c166877d0e5a48a46d4813f01363eca066c049066603340f1c13f02b721147d940cd806e013402483350666092406640cb81962722066cbd706523d6470a8da905d20a140629229139e27249ae8733099608040e98783263a0b3a063c139066a0ccc92292211c0609b473580591bc2151c819404980920cd476e404980920b1402680cd023200dc19a83330fba0ca480380159cae3d646d48015018e0a149ae940703a63c4a024c1e3058a01340668119006e0cd4199824904b6296c76e8049093a056c1158015095e45a2024c211009208e47ed8eb7063a2b042e58871107e204c9be41e3809a033408c8037066a078a11cc32900933d647dc8e57029a053c6d48c9f11d60a14b7387310e5601220f1ca5d14623b7418489ce82c737041428f7082330ccc06b40cd866a00dc066810f20de005c8878119028612cc75384e902c500566d48f591dbe005472b41639cce37147b980151de1046605d8017058a48f47a8815a819b0464066814d253e03a2087d04b021d00de01b8a5b027e02ec19a833302c63ecca2780d2838f108c29086c282c70abc886410fa0de45344a64037866a0ccc1918037248a035c069910c81af0b1408740a58022279201bc0a5001a41bc1918335066609240c080171a7a365c14f80d70102259433f81fb03c60ea40b1855d0b0600dc4e94163814a0ccc19a832320de003400b8d3d1b2e0a7c06b896503c65cb40a7818107524e54040816304720e6c97781c68473407c753907083c7365c05d8de11b124b7c92e8363038e4cac0a08093029e006c27d923d19d5071ea85905082c70034837833506665494a8c8017029e37846c48d9725be0d8c82580d720a2542c4b240a586460cd41998f59009a0c8c0b18335066602940e3828513c227a414281e313d6415483a925b1309078e0bc86852a02132c424884f225e1cf40f18f13056205d20f1c2490372406c2d29372814b058c142810d064602ec19981e30472029481c80d31dbe00840c281d9247a385491487310e661d2c3c1936505a6084490587dc814b029491e801b012e350a11cd05520ea3c4c05281bf26122874502968501c216b20f1c323066a0ccc0e3c1e51dba02920dac68d21da145c35e419d9bee087c63a416386660c8c6d4411586520c8c53d40a5814a3852087c2ff04ea48f206bcd130dd503563278643089e24aa052c2b11e2501d6345915a809b01d40268e0d1c9e02940af8e84814b4c1c69a4075a3a634d202bc14b23aa266a026c0571d0a01347cf8d3502c60354727405794b601d408a8f93009a015c0528e4f0282050c64d83af1f3902967cc8da5021e10647c9838b1f3e13d477487c50e5a2f9cb0480d704f2053cb4b8b4719360bc434880a5066a50dc47893ab26f614c429a4115822a01d40a6923d00464ca4b4b411580ea296c06bcda51f32102c7ce40758232305402b8439087610bc7c7803f058a393c11c839f017a3ae491e80230042006c06b80cd002604546d28f8b06fa01d47ab810d055a0ccc06c819d28ca3b5c20781e308ee3e747859213029e06d464d8211038d067601f873128520672156cf83055a0ce203ac2c51c9e01347cf833100e90ab67c781f10a2e412c85d83b1280a3d5c7d08f0b23060ab485e4239809a3e7c02b84391f1e0ef47c9411587365604909847680eb05bc7c14057823203ec00d94811a6901362ff8c15009a015c64d80a5014634d47c9851b1e75015e02b814f029634d403a9480809b3e6402b804d1936052c02b814f1f3a102c6d2404d809a3e3c22293b3240a5a5a026c54d1c9e00ac1608f571f32045401f8381047224f484f804d0e521cc43eb94370422296c6d2969728ca582476b827926424deca0383ff1f42146478585410aed08e61608f5700ae04640ee81e104723cec7d0844108463e4a0f3c1e729162012160c2c11a691536162805688830eb47c542c180ae520400d880480af015c759805727665b7c69a42399eae076422040579d0a10d42228f991f1e00fc1c08a5b1b4a00b41608f57285208e402b8f3b02a646f469a44418a9a3b5a11cd18d1a6a08e4b4b42c1a852296c7e2419d9eae1d2c64d802b017a305406c80a303ba0b0484f8fa106fa0e047c58f99024e11046b481ef1e163b5c478819d2412146413c9183119e4c548ea8691118d15367ab8c1503a607740f08f0b1e7615347d0457385aa15cc02c462b823e01b21d8c1eb0761187e1cf86c688df23742374565817201b228ec39f08dd146e4d483dc8a231ec454e44bd99ca05b4667449f86460ca452f44258d2204e416c85650d7d10763d480f109b60da431f44158b9a14448f9441187e610949e343b381fa45620cbc31d09aa04b4423862b0c3e1894316971e80e71d6439b83ed094a005c03982072c2e0d643e8841d0f3e562444785e116ad01ce3ac801700e62b04857873707da12943ac801700e62b0420e880306b2199420a841107661e743cf87e9107e065c8aa43b3894a0d642e983b309ea) (q (ReplayFast.packedGroup 6 0x59bc30c425d86120132087c05f250d01d603a8529021d026610081bf219e0262087c075213a0cc402f861928e61b0a03ac2ad2216017c00680750a1a174c0268341021e0b3434041db87f20d4203ac2ad04ba5b1484e83150922017c00682af058201d42eb82470bc245040ed84af20060b36367914e83b7295456681db162d01d615782ad0d9e0974b62909d062a12440fe85db059a295456682ab01e201d4b078b16859b0ab40068491055e0b0484e8315095e400ca3c892d0f490b065338b1d0e1241da157c2ad0922017c00692870682043c123830b060e2852156d10b04ba5b14346909b096e427418a85ed0922017c00685f30d3e0ab42eb8a3315322a0425780f128f219243d387a50f5a18648c393930f3644bc39f918528c6091c82986e302ee03f410e8cf6855b442c00685f30d3e017c2e882ad0682043c34084af28f21e943cd9026855b442c00685f30d3e0ab42ae8bea855b442c00685f30d3e0974b62868d2136124402f8619230a59bca3180fd09620d64698848b19cd097602f8341055a442c00685f304ba1a7c24882c705b2043c1578867151a277c545897f095e247a157c68d213612dc6dd42ada2160974346909b096e427418a805f001a0ab49438341058e043c4d08037055e18642ae8581130a026493c87f30c5e46b2157c05f250e00341a0810f05c20ab4157425d80be0034943834105c2043c156825d055f12d45c0933f2b82057212ec25d001a442c02f92870682043c4d0812d05c21a3427186190d721ad428a917f104e0be40a480db1bb1043e17085ed00be043a12ec25d055b00348b6425d8922003412e82ad15fe294483b878b14122bd2156c68d213612dc096925525c10976346909b096e427418a825d0bae197c371883720b6175c84e831500be0f8483b9287139909762eb825c821f4c6c8c3810f01720f9202fc05f001e4272063c0c5209100fe01f803d1e2d01f631d8e8880bf031c02f800d096a01f41968253826e094a03ec07d009109ee18a804884a713ac24042398daa1042107c6cf1dc5081636a86f8814f129405341e58962094a02ac31900a9078e1978b7083b70c8c1a1410f85b2043a0e6c695040906f62e981bc838f17042c841b58bda1f7a024c049067104661188c96821f096c71d40cd8dae225a065d1971a59031e00a826100be031c0658229019a055c2758eb3153503d6097832c819b098412d8f512add032e03e80150676097c063805f09c6096c006813901964ecc09191d50752162c0e386351c66245c38d8edb271a537c0ac850b065a13ac415916d257d032e4a685891d79031e00a805f06a9030e099802680fb0984170832f00be096c00a807d0186452c04980ad003603ec57c407d85c20b6427180e910c6006c04b807c81870984170805f001a0054054815325d22a6a03ec355028e485a02fc4e304be096c130800d002a1584348853f00be0e1c170859309e63a7403e860d0c0e0e4c49a905d10de401c054c153227a057203ec69104c2097c29f805f05c213cc31d8387158641d42c9832f2156096c2b0807d0832003400a871b204a02a4028918d0fba0c9401b40a98d360c7c3408f791d023dec7658f031f02044c054802f03b600f43e4405f802a0cec130825f0a7e1b0ca5385930c16181434886bf04b6138c00a805f18ae112c19680c305f623540e640c3a16a0aea02fc32d00be02ee09b84e880bf098412f853f0d86145436e805f065a03d423a869121fa4d7c2e1820d004e4e241a8405f84be098429f86c30c16138c302876d294e164c12d8015088a0dcc85a801f004a0aec10782fb22b1012600a833a806f032c05d4015866a030c09c80151356043a00ac015009200dc52e8a510942046200ac049066a00540618139036a3b740c080c70666415401b824923ce29745378a7903c604fc15186430fea017caff4049818606040638049009a00dc06684af0231078e199815a823304644228d5c82330cd40618edd0666050c0ad40cd94620c2c4b840c3809200540268037066a0ccc06181070196491497995f329ce04fc0a08143019a128c0f240cb8db2032c186830912d5041e4b8830d139d03364e6830d12dd030e0248015009a00dc19a83330186491497992492be6539c09f81410286297452884a103c9030e0248015009a00dc1998249017641bc38395191a7a030ca9280948187127425b81791c720f5c6bd40bb92f228e418389d88093060400a804d006e0cd4199825b002e025405d80cd018627640248f59050a36a452d81e2819b06041e180150666491497995f3023204bc099922b29e2009c321864f0b72221cb89836b08a1030e82a9075019a0c2418e8f59020e3c4c07b8a5b03a6030c9ae8da8819b41541248a311392261433080cd146e06d43358a33095a29b2066c66120aa26142e586c90cf6158cacb90e927722044251827b083628bcb428a2c817700dc12d80950666005482a9075002e0604026833504f204e40638edd020e06d45a38049063a261451b84ad1e51012618e8a38802b0cd405d80eb002a043c0a6929e802b02ec83780cd221e01240268037066a0ccc69e84ab002a053409f8be4802b08e44e489db06425bec00a423982c6050c6b5828505123b220f2c16319623bbc10f8956819b005c05dc0cd066602ec0f2901d080641340a1927483cb) (ReplayFast.packedGroup 6 0x28cc9ca80171492064c123421594ca29541508a63272a5cb4524849d04290a8652a82a107a6132417442a194aa0a9c53482a108ae468c2708a4907a61f2a150c2a714d20abc1958a330596003494782a085970b2c53242a194ce0a84b7089d085970a9c5348a5507a60b2c52484e1147e17dc22e91851ab10b2eb318a54855f29541538a690be6415453082af14ca165c2b182cb230a358a157ca55054e29a4006928f14ce0a844e886612dc206ac51995f314910a9e1538a55001a478c53242a78416299a129c3070099082e52a81ff8cbe04120c5c3c91aea13e427a8d72821f082c087812f03fe04bc105818b18a209b487e810f27ce2d1c89e8de28417062c087826d025e186410582a3025253aa105c12329d507b613686ef02721b5c17f90fd26be12042e182af0dfe19420c5c1ed01ce094c0f6826d00b20984087812f0272062c87e91bb0026082a129c261021e07b4097826d0a5a28ec197871b24e20e8c105c14703ff209c5a341ed84da04e415182a714760b5c0c5c5470315020e0fd8082838f028c77f412f838e04bc0f6825283e30b5c16a806c838f04bc0f684ed0272114c16e841103e2380c02493fb05ae0f945bd8015038d07c68c2812f03da13b408b826d03e243f44d880bd002a0cc45bd88d900b20e840f7862a83e304bc0f6813908a610440f88331096a0d520f8c12f03da104446c81a1827e06820f6c12f04da0cacae481ff27ea49c40248e6b27f619042e182d700da458c29284e4838f12d42788b46825f04bc0d8c6952b9104be097826d21fa06c405e80b308361d9c0e384e91c5d071e136812f0ae906c6136812f21fa06c40f685728363106c136812f21fa1d9c208806d072602ec226412f883609b409c85c3041a081c10583e9025e02fc0f8854700da06c48b18059054e009c19780cf24e104be13685bb0b66106c0978421038e02f4198806d234e2dea0e3c207025e0bec0e3820d299a108e5c1815288430e84309412f883604e49388767038e082c10683e90b86108409b812f004e458c03680bd08a645b425a8d04884349c4136934103db04fc47b81ed0545106e16b842085bb106c16e842181ce236220dc2d90836104428a86c2883702f4087441184da1044810826d08220a8c0948b54882309b4091841b08222d5220dc1f10a41104620d826d0d5a2dec20890fc8837106c208927e883709b4091813907ce1472208c13f021d07c60f89194881f145430c440d9c12350a205c4a107ae591403c43bd87d616641b4845918610a1e639828719010ea65878073167d05be25e817102de330a171c4d513f50b16a7b921b22890a269228cf882a3547c72540c39b0a3b141448f54816b030c10380b502a2050489190fd066211d20a8c0b50186081c07581010282053c91e912321fa12041958643168e45b429e8b391ff103566a48d59081a330205ac0c302a2049c05a82070202050485290fd24ba035423641518186081c0a8814121f90546327827504e6054423e80c3279600349958ea722da356a0a8c14f01870aa406188fb0969030e09080c304520d1c06182a90306081cb7a8c1b02a23a9cb2e8ca0855304dc24040c3840e0d1c11880c322360b1410383470462030c88d90fd11f604dc140c28122c9030e1a082a90186081c1a3823108ea43f409f814311b24dec4cd42c586624092154c2072dea0f720d0c14706a904860619287018652a409f953081b707740e98ef88187036c09088d9040e030c321952721f9036e10380c30c8643f4090952701b506265008a5305922c4a06dc2070186190c1188347055243f4090815106820b149fc804d01b234b409b8ea71b8a036c71541639b8a38ac7b980dba0ca3c92061c2072dea0d1c1188d6701b60aa4aba85970186058c52d81891ff638b40b68e688313058c090952681b7058c0a881a10461030e10396f51ace0d1c11886d70aba0b8caba85530552062409c953110fe036c1a680c285c7058c0a882072dea0d1c11882e307520686a9881a110fe051c09f813307d2150a171c15111f6081cb7a8231068e04840b18aaf04f20aa41a0813f26be06cc035814d0842531c8e383bc82c7081cb7a83470462359c09088d9055255d42cb82e30202058c91e804d1c5a03647ba8f2720ca371a0b1c10104620d1c6b382072dea048446c82a92aea0b8c0bc815111f62abc1d48661247a013421080d9077a17d4257919b02c621040a187172392120465985090c9e4f244c143bd812a189c95d871285c70d04090c231068e23ec10394b32236409487e8121066204dc8b24121ab3a048417141519ace0cac0a843a98bce48e20edccb9196e059c65f4151ad5a48aa09ac1212b8103a68de8d5c810f4b5c8f292688027048c12f8521010e017c23683a90746005476d834908da2d1c59d8123086610ac27488870daa52ac09a80132b81021e09183a90746097c29082611276017c23680870bbe296c30894011fee38f4229408782460ea402f846d07460e6c12f852104c224ec12d8151096a0fcc36a814702461c6c76d808703b6126c219801301d2231c010867529ce3b021d8c00f11190e5e26084bb15890cce199969e86873a1c6b78e0e867346f40ac433388164eba192c0ab014632a2178c69910fd0ba67f591851ac10b3e3468f968583156ca448554855f121c1cb42ada73a))))) (q (q (q (ReplayFast.packedGroup 6 0x113e00689d8889b0034515444b801a27ca222c00d13fd11060068966887700344ca4409801a26b21d5c00d0ce90e9627b8f188147028c8bd430587560f1c2048305074a0e9c21cc275004d10be00692ae8843077c2bc43338166214427941bb89fa4cac0dd827e83234cac4228d6681bb553c8f882368023003404080dd066600444ec89cb032208f2199c0dd13ba136c04089c901ba277407896490f76003489791f313d1037600680810666037432c8695168e0ffc21089e9095a10e44f2842f096e426a217c00d0842020432c8b4707fe27a4256843913ca0ccc06e842f0ba217644f189652d8a363c3e583c904b638c2217c00d0842020432c8b4707fe27a4256843913ca0ccc06e891b085d10e6006866913d11086006808107fe2d1c32c801113b212b4210866913a91086040833301ba1084217d6c51b1d10860068081002255cc4ec4413894e2022199c00d01020ccc4f489c9168e4684a804333801a020433c865924163e6c19089cf095a4bd206ec9eb0022276a061c0c31af9033e0ac815d01ba033a15ec97108260af4006841312f241f41994413801a104c4b5897912f626cc20dc849225e3f4a209c421109244bc006841312da106c4b783f312f2467c8cd89770cc21a4443f8956884319c44bd441b92f6003487d8978882700344bd84c30d0625e4209865f0e6a48443de847102ca4aca15ec975001a25e415e907d12ed0af60068979083625bc15e895710d257cc4b542bd883625bc2648413171e0af4068441b801a25e4122948f12d644044ab4413801a12b44bc4411801a3182205c14d027e12621fcc00d09690f960068a7d10be2d4216ac073142d0a6626284bf158d083e26492e284133edc7dd84f71d1d047608e88fe83e30fac331820e839f13840e741b5887a208409b84890825012e03a85ed2a9a06d430483d91fbe0b540f88091103206b402586930b39012e09c86d321360824272804b0a3e0fe414c43d983022e4411242098bc2082490f81390bda1b4cb6283e9223e505c44a80bd18f6054a1e8c3a30092003c4c8852a87531304263433380ea25da147c28f11c10bee0fd95fa851f06642ea866503fa0c1c134878b0f121fac3a9876b20563c34aed88a3051e0e240ee8d0c85c7173420542dd86665a7c9a38fca824b1a1c09242cb8cce47aa153c6c9220a0212129c22b21bd090e01383e920750906ae78b56844b0e8405e806c814b029428084f91aad073e34a9539040906f61b786e6832738fc677416d82da335a077c123078503ae3be82d281cb08ac0f5893721bd0016002932c814f050c72240a59aa613dc6a7405581ca054a006c0a7260a003200bd23d0485003605280eb00aa12340538659001a2aec00b91b11a7a4e1c5874017944a005c4e0830703fa09a41d48b3f202a12cca2187e50fde416c3aa876f05e60894ae9828e801b0154075848d001a005c9ca8b4720de03bc0de8aad1602064c50b41bd80e628041298a9681df091c03989a281d70154246800d27ce19cc052c0a7001a029402a848d014e00345a39657156502965a391b12cc6003402a848d1f99015605280a7001a1b4400b906f00aa4f9c2ef85ed0482549400786ff0e9e185c9cf893507fe1a9412389b724661fc202ac055014a41bc0068b47002e12340539663094a0ffc07580ef2d024732077c47907fe0fb407591cd037a46a417181992cc903ae508824703262a9a02ac0a520de00345a3848d014e015404a801110ea2a9a02ad2cd0b8e04e400680a5168e029c1eb80eb00aa15ac96193cd0fa101568378055170d03ae00680a5168e41bc24684bf07b1033e0678292814b03ac24680a7001a2d1c0e782cb054e12cca00939523ce40b4b6985b107ba18e423688270932050419880a507ae03bc4cd40a5814a4bac9ee42a781d600345a381cf0596029c33f80170ba61234871965707fe0044164897f15220664a9286a9001e0a9a165c48d014e4f9c94f84b32cae004454841cf81d6029c0e793e7253e12ccb2b8a4c839f005c075848d014e073c9ca96570129073e517896f04a6438a075c48d01d62c1c94f81ff014e12cca7a40eb891a029c00682cb14d603ac5a386ed205a16c431c94f52da61264236812b039e013c5ba8a80839f09ac0e742cb891a005c259906f151a0b2c4fb42a78aba1d3a075ca6b03fd029e0068009014e0a9c3b040a78be6003400483d7001a1d8400480a705f6005c1ee82dc80ab01540ff40a7801a002400680eb20de2aa433180171312176c1ac82fb1526129436c81bd0332013404083110426087c9f387932bde1d84397879907ae186c88c80a708ce375217dc4b3001a4e5400483dd165e0ba62558fe885bb0034255906f1c720b74967899e85bb1b3c0fe906f001a1a9c1e88afc854f4e54153906f002e00349f380810e2a005c837800d27ce020443682cb84a6091a153c0eb001a41bc337403180620e1a150cec91dda1a8477942159d5a126a0ffc2a114c606c410a8a66836329540ff81b114920a9c51f82a12d8a298a0d8c1b1146604b487d8a6914aa128c1f882470542298c2d383c90417451cab241b18362082c53441b1854e28fc15081b114c50a9e1538a6714aa0b2c0ffc1ff14d10b2e1508a6300ea29941538a6703222952157c30b00990a9e1508a63042b4f7c52a82a114c608549f3848d13a2) (q (ReplayFast.packedGroup 6 0x12a425789f484530fe411442d7aa62237cace96348597163c1ad8ec68497128c87c912f0c42092a15bc4e5069213a2157c14905f10a366ac85011aa909460e995cc82db356c0b68cec849f0fac34184dd059507c628681f0836301a4030846b05b5063e422932b046105ee1f684bf2bad048615b8824822b045424e843d024212c42964121894a04560c78249022a0484263824f04a20c8c00485cd0b22165c17283d702f614b4826813709020cac25b84c3009a4d6416b847f06260bf43c9417b87ae173417284bf02f60cac80e812b11ae1f4488c879f0fb2440c283808902f20a2419b417b897e0f5c2c884c3009a0b5c23f82e3062605eca268794824304840408871107e450ca3c80088243063c9108315225609249188121096e0abc1469037098e06c4424865d225e12c415c428d8492063c0909221062a48c425b82af27de2124004912f21f254c4095912b2c2612ac804852d26162bf2090d531024202d49958145051a2362157c4c32c26556c589428daa623964717418f822a063c4de8561049b172c3b1418f822a15840c789890cbe08042e582bd2a520934aa295df095a0022126c9890ac221a4040824d039e041406e8008849b197c4348081093a0ae4004883701ba416c082880b025603420c7c561087a04dc15e849d0902002432f80dd2bbe041427089c4822b093406c88450be608440c7811501b20a34026832d065e00542fd82af22b203dc76c8275010243f418681f9098e243c26142af8be608440c7811501b20a3419680150bf61d9c05d8e2e851b005402485f3099e02c46248c2510f6314c09c858684bb07ec88e90d51099095e18683070aa507b636585cf194a198441f920d0c4a0bea0c7c00904ba063c12b84ad07a6196a0c7c25d031e07ec12681ed0012173c18584c7062e0a342f795d10f7e0abc11b8104855f4f54311852c851b063c18584c7062e0c1c040824d03da002410885cf0be613b46d081bf2c223bdc38c8d890bf6005440b84771cde17f42808f0e84bb063c0f680090d2a1a4c8d1825d060e0c2c04084c709da368418b81bf07c63c3a12ec693031e0b941268009042217cc17a83d3095e4a1212bc18f05ca07ec12685cf042217cc26382f5062e3e44176418f849a07b400485cf26fa2044407880d0f7a4334897875704ae063c9228105098209740408ca5098e1a2c42f84ed29fe0d9482f425d8cf61c2cb4484e484af173c9b98552831f1a540c78081194a116c19184c683db003c1464105820a2a1c2aa82af020a2a1c2aa825704ba0202082c555020a095c2ec8a4306461054563843d026e1204203849d03da12dc43f8ae90cbe19dc95844158aaa00245218323082a248c5744415820a002425f855504ae176419587f924e10416004855522420414574832b082a264c80e904d02562b1c14c919b215a0d9a20ac555020a2ba433d95c90102290c3b08ca5107e42a40fd83232db904160048555224204121ecc67b2b910b5e2658ae484af264c12b87610aaa568c20a95cb15b5095e00482d71326290c352855504ae2b6c32e812f04b61fdc0258ae885af264c12d85552b7e4c6c0d68ae915b619740828b4684af096c29981ad07b24af416b82568d4b12bc2aa42eb802a036202dc63305d6016a144d22129660a2234fca19083a27ba34cc69909211a765528dda8d33025420e84528c2b185420646819eb24f4470a467b8d2a190c19582ff026e13949514675867a4fe47df4673826e0fe2338c091294519be02f947e883b06fc20e4667878e448c17f85bb041a09d469141d5897e2cb208fc4c909aa2bc202bc18300ae11b408f86d30d1a012416c86b703a9047e236814d00ae047c02482d90d621adc2fc86d51bea260c2b24665895612c427d4397872e2bc42668ad080af053409f805706064bdc273c98309ce159203ec0150a5201f458543f189460fc202bc32d029a052c8ea92b5029a01d460d80568c972c843d48ad08acb17047fc43e5a37e1b1a1d0c3e5097902e605c839f070d095e86482312b7e095c8c383a10ac919263008010808317b4020463f874604a403646398d6a0752317c47104d612320b5cd39199217d43178cf102d643c2317ccc91a7217d46a041f383e6351a120cf951f8e32ac7f88db51dd5003600682408503003414040a9801a02a201bc00d006d18b6006864a8c5700344d04627801a2d8a289c00d0a25134e00684d28c370034aff42f5801a0bd21f1c00d07c5185e0068fe08c230034b6d460b801a45fa043c00d010d179e006913c8bbf00346c945d5801a1f722e3c00d23690a6e006829a8b8300348b645ad801a4da22cec00d0d89166600687688b2f00344a14591801a251a2c5c00d1639160e00689528aef00345a24575801a253a2b9c00d147115ae0068a508ac700345224561801a270a2aac00d15cd154e0068abc8a9b00345954547801a2bd22a1c00d122114f6006890c8a630034544452d801a2c42292c00d152914860068ac88a3f00345114517801a2972285c00d141514260068b2489f7003459944f9801a29f227ac00d154113ce0068ad489db00345a644c7801a29e2261c00d16b112f60068aea896b003456044b3801a2d42248c00d15c512360068a7488fb003459e4479801a2d5a23ac00d138d11c60068ab888cf003458a445d801a2c32229c00d1691) (ReplayFast.packedGroup 6 0x87c2208001095e05fa034c053009a0a0c00780d305c60cb40c291bd028a0b94634821f061e2ac40794059865e016413680da8037025c00a842300360474ad4401b80a6066c007832d05ca079c00a806f011602dc029819b002a079c007832d05ca01bc045807b041a43f431d801b012e0a7436b811d22b2077407b90a500d217ec15d949d29d2153c0578c70811701340a9808b14b6087c07d4097801e0cb417281e700a601340cd801501624cac04b806f0116087c63b815302be296c0ce41e7908a00546c1811d20fe2dfc0eec9371b124d320cdc8451a29059612b808082af177c040411d80a60cbc00a821101b60b940c7804d1a2a0a0c18787930e9203cc904818517fa348208dc04d1cda0a0c18787930e9203cc904818517fa39ca045c283061e1e4c3ca87490e5648240458c8880030134141874117ce1d1c0798001241206140458bfd191103ee63a815f18ed03ce14181d90335036e007832c80a70cbc0298c95265634b2029c32f1802005407980fb00a617fc13e851b1a59014e06d805281e70cbc00a80f301f7381c73f8d2d02be46f472440f3865e013400a8e7f014203ec0bf874117ce03cc10f8ec90422003c52d832d11b2539c00e86e91a5903ee6cd8a5b23f103cea1b8e4901b746f4696405b83d6094a011d055213a055c011805b23462b7452080db2a0d016e82a805b15a6055c0ee842716c1016e00a8157108a1852011c0f300b6008c0ab905508b235641b494591fa903ce0ab868d00921adc369811d00ae2d8202dc15700b603cc239804881e7055c02d868d20aa42748d1845308ae008c95084b7242a28643309202815f0a34685405b81e6055c34690550da6016c05780d915a63efc983833f0d6a03ec08d823f03cd03ee35a811b15a60d7a057c68d0046055c3699139002a014402486b5023647bc0b2837080b71b0c34686bb20aa008c0ab8705213a0b8416f8ad300b603647df80fb00da02bc0598051047e3c8478f85011ce503ee032809a80b704e431d85bb20aa005451d804d130a0aa40328d89240e03ec11d8097003a016a154c01507864d3c01b831700a103ee02680151b1208ec02d802101f6078a11dc3dd04760142079c02302ae1a3438285bb213a4154a70945906f20ddc9a580f3004a01a4361863b28163efc6c4801514760144413804d00b6261411dc2e7055d008e0ab868d0e0a16ac84e90550da608ec2848b210d920aa41bc8377269603cc16580230ca604e458b849d140a0fac15c883d21ca295a154d05504760b3c1548fa6859f055c82a909d04762c848d182a91f6e350c20f80f91c290aa61918a568477055c95084b7213a08ec2a691a306d20aa4167855d23b64f82167cfdd059e157c2c542a982ae42742a6868d0e0a16ac82a945906f20ddc9a582cb0b16157c6b1423b896208ea011c3791c52503c83380230d860a4c16e423b82ae415411d83691fb251646ae423b8476175c0ab868d254212dc2ae83690552468c35d8653206a0efa154d09d02ae1574950830707d60aa2183c36920aa38a47d3831d0a210aa6343868d213a0b3c35d8b19027222e4503826714b108ee34692a1213a1b4c32f86c927c218dc3f9912f244a2df415c826515e22c64243921283cf472c7d3415782ae4154024924d16c24c1c00a8fbe82af296cb42909d20aa01240f382e10e4603dc00d809d1f7e00541fc8156846b2a449078aa683bb4f441ba407f80fe025a0eac04d1ebe3dd464a8db51d9104362bb847509f62344226410389ea13ec18d851681571c340ea8b0e80af015c01f804880af060c02b80ab08da017400191a300ea040c36391c5012a4a0c34c810d0bae1a7c1848c111715043654e8a85077a2612081c46d00061a3403a91a3020600fc25b8703072e16e41f2849a800711b4081803f0006053c4c8823b1c663a542734003809a005406c846d0d36040c02b803f0c3e1b1c1bd83a3073636c40018f691eea392464a81df0bea00d2001c0d9064a07740fa8285021a0b4c3be87810e5a427c001944683eb03646b6915d006a31ca0e4c4ad1c4d058e21d897d0612256a081c1430282187c75f40ed8a6210ec183844a81b726440e440ab865602ac06d810326be050c09b80ed0ac9040e4c890a281b70cac055930900ae005401f80ed0206036a083c1070a2d040e0b1804c81db0cac27540db9e5a362c7008f371df2036c142925e815712dc154898280bb00fc093805d1d7900fea3980ab08da01340768127002a0364055805703ea0cc4163869b0d6e0b6416f818300da24ec1bd839b1b6208d47df803f2656100c19289b90d023ef46f58da920f63e9c0818541084108d681c90a3046a432492284eb0baa26e430584cb1f7503b61989055002a11aa055c415027200540fa8331009a03b4055905508d7493421340ab937202aa076c50524e2493433a40ab802a036430c8c251f623ef46f5804501560e340ef80951c2a00ec00a80d901da116c5f88c9e88b705049958fb2882b060c20a82df24b9109e9838fbe882b14fc7a941f583ea060c31f435b81e21a2cb5e842686930f8c5a34313a8f24bec829412f825e043c00a8c5124fe380c09f833111b10bf626185d7168e51e442a87a485f704e402f9303250e049c237856685f306040c1806c85eb138441c921b0e450bb616c804885c7034c9af832c85b7))) (q (ReplayFast.packedGroup 6 0x14c33985e7237a26e469f405387e6000424d8047886a056a01ec03d00be2d1c016803b00020124a5e825b04be098400a80511bc6122c4dc92710276392cad48395015100f602f8b47005a00ec36a8001297a005449b803d0152082429389b8807b051c0008a5b02b500ee36a80010956096c00a8f05002626a452d8d04805b000402494bd00be2d1c00a83f90026037c27484f08027005412d8f05104e004c0568338801f013412d805f000200545a3846d005a1b4c1d883d9005e00ec413860f1e0a24dc9d9800e8077179c1fd400f802a0ec405480010092097c1308395001e0a5c3fa8633293a017c5a3825b104e05641cc91bd1c4a3272017cb4726920d24185804e805b017cb06846d04c213ac04d8d568057000402440258002005406f833a8037097c13080010c7e0122007c5ed02a20122005c8d90659001e0b28156800b10f409b87b10901000642280530002001400a8d0b000e2dfc0f5804d001e0cbc00d8a5b065a37a466088d9050a539c0058021214a356200dcd8301ca41fa005c02d053a394c6b1852f11c9001e02980151a16044414e8005000207ac026821104b208ac6c18c69207234840e980071a9a2fe46ac8a5b19820a143fd933308c203aa003c053000240e469081d3045631a400a8d8304b608446858111009a001c660828526661df414e87fb05a60e0c1be869b1ac64cd46a4400794b6001600081eb00a6013419780150036084412c822b004a00f40058845000a360c6348d6320720784015803b1cbe348406580c71982001c6a6802f1ab20e3c94d402f824624ea003c02b18fe0704394800680172dfc8de8ba4800b009400a801b04b22a6c000822b04b608440298e5f009a003c19788451b06456463490391a42032c0e980c7198200bc0058d591a9a074c015803b0702107c18088d3000900f600a88451a15002e2a58227045a230c0058b6e805f0e8c0774025908a337200dc84500a6006c0128dfd03a600f400a8def005e31d4050802b1cbe011c8bb805929924b7caf08e2d0be60e7c1c98e231c361a842bc4059a2b238bc6f78d5509fe179c7134047801e0cb400d802f18ea00040f5832f00b601640238e211c4653241c78e2c80b7005471780bf04c235541d783d50f62389a023c1eb00b21fc47104025a072000200dc0012072014c00d81d31a42014c00d81d303c23c9c5f1800103d602c413194d90c0a221200dc01b00a6000402d8df9004a0ac40af8d21237a390a012c0530002016c8878279065e365c00d81eb008e00941314047802a027c05880bf2b9a45640238d5480b7006c01d802f002a014c72f800103d6013402d85fb1b12098c152809f017e01a40638c6922b23554660802b00de05fc023c4ff008d01be72f87430e8a2fb4a4d8d630a5e3522034c2b12072348202dc0530002098401282b12072026c6904025803600ec017801500a6397c02680c7004a360c02d95cd18d2330401580130e9a3564057838f2992358a02dc01b009a003c18a8249057a0c3427c816721e607ec853402584c2026a00dc02f002a014c72f8001065e006c42280150002014c01281d3207239ca012c01518f200ac6c1805b1d3600ec0008053009a031c6bb80251d5601a41bf83851d263a441a2933880d300ac3a68279075a085c7484025802a3a6c63c8d8300560004029832f0aba0e34168874d23a209e41d6801329ce3a446c4802506b9016e01d800103d6014c026832f002a02fca6482631d5607840638d7700263a848e8838f05a101661bd838b071a0e140368e231ac63864091852f1d4900be000832f265600bc81c80ca805f4cac000805b005e014c026805900d2052403b8145299a41fc9a9907901d233046aa8d2109fe0a141284069802a456202cd033003a370a017c01500020cbc6f7801b26564a2c000805b00a6013419780151aee3b44062904903c2074c7558e730af641e200dcd2524850006029801500020cbc00d811b05ca036a00dc015000239b4026821f18f24cac6854001823a014c026800f062a04440cd802f050607640f38059003604ac8de80db026e0b94034829d0442000463888d31d861e4c34d831100de54440c4406f80a601340cd8283023a079c02c801b01b60b9408881d9237a0a740178315001e04ac09b80690002234c3c983111d8631c411084cb095a3a5a034c44112d2255c187895d0d0a1e4481e947a8003066c0f380590036036c1728053009a0a0c09b81d90222003c18a824904260004188844f089a11143c98791223a1a1426b877f0e921d04425901b05a605fc3fe945708c6195c2b786a28003066c0268221043e006c0008053050601640f381d9022204740078315026e01ec34d808300de19fc03480d303120614045817f0e821d1c039819e8117195423184a3097e1b6c5b48841071a4492041c65513b62734ae68679262501ee00780f5237a014c088804d01020b4c02f877d0efe17ec396874301ee05fc6608c69245205240e4406f80a601340cd828300b2006c09b800f237a0c54124869b00d206240378a1f00f6022c04182d48117003c1248a25094e33ea041c57b1ac501ee2ae85710ade289450b8b650c665272037c5690105006e00782e3003501a6026819b04260924487400180a601340cd828300b2079c088811d065e0054034801b237a05140a38c6901d2) (q (ReplayFast.packedGroup 6 0x4ee294800482470eec0024025804a001208fca8f000904762f9955c82373134002403380660012088c5f304ed03ee5bd800481eb145400240f38be6069a077d5ab000903ae15a800481d35c4400240e586ae0012070d54d0009037ea7b800481b71fd400240d3a1560012065c6350009031e8a08004818b45e400240c189c6001205fc5f30b3d02de2bd80048163163400240af8b120012056c581000902ae3018004815317b4002409f8bd6001204cc5e10009025e2ee8004812b164c002408d8be617c2045c6130009020e30c800480f70c8c15e40778e02003c19e804903060604294803f0a8a105c2078c4d1d3a40948b1806880df09d41398f1516a501a6139843880bf0cac97b8049248a39648e98a9f03c63efa02dc17106d9016625088d680a7003c8a0403b801e38c2012c00f16f500361768001250d0016006802503ca00ec029800d0cbe001401284ad00b229dc31889c106a60d642d78b3e80b3014c01d8005144a0b9475b800d004a12b400282690612197c41687a528f1014e002800d004a12b432f84cb0642016404a4005812a00ec00280ab00b6014c587402d8d2219ac02486bf1cea0004016405b801a00942569296800b001401d800d004a12b432f8abb1d6e132c02cc685256500ee00680250d9201643b08023062a00041958095007600c402d8a850dfa0fac11b868b01e210743dd87c3130a1cfc0aa8175154e05e455b928713c900c6011832b00021a3417a96d307e6138441c88db243611548e9942b014e05241a083dd018200c202dc00d004a008c18a805b0d1a12b440f89ef05b248541e8928e80b712b432f823712a21eec2d1912f26e100ee02c8761004602541958315001a0094256865f0076016c100817b103e2b144fd895101e2045c5d0405b801a00942568a85152208dc3dd90f9097100ee02c8761012a0094264805b001a008c1958a912c321f448548315046a1d8c0aa85a5227e00ea02dc023062a003401284ad00b6017c98089fa80bf0094070800c80b7008c00083150d1a009400682d9242a4a3c943855d03d2115c0bc81cd225202645814059801a41f40124053aab60032028c13f005500a60968029061209a42d2971505e500ae0158340804b016c02c8053004a2a740288b47001a197c52c826b062e017c2708ad10c960facb10815506122c64503850d05de4a6202fca9d14b2080400686c90bae0aac90d8b2080b70164012805300a22d1c54e8a59062e12dc100868d001a1b2426d8ad107e6175c1f082ab140e2c8409c81bd0409016608f8af114b20fb40128a9d0402014441d4053965a0144006865f0fee2962012c025168e014c9e587b10879009600691f3106e402c1728b2d004a2bc4400906b14b1014e5788025968e014c0128b2c80a72964387805189620032023c2d90dba102c859403d8d063a7a01dc713130a00961958022801b009422e800d08e21534961802508ba1f5437a800d08e204b4405848c801b003401e832b091a491401d91230cce072c9118b8508a500ee2a6803b004a1174095950306cd00f623c854d004a11748c98327091900ee01284d508b900962a684c9004900b6234852a804b009423c809520d647ec2a64025801a24242a6400d801a1232010c1f11095007e04e882f003e0b02006c00d08f2008419590550d3100862388025005a1d82006c6f10042003423840218922137434586f310961ef407883eb085200ec378849100420da4229403b89221b7c3b0402188f2447442587bd0d1e124407884db0d160fac010842906ca05f42ad847d0a1a198c01d40218922136c1f5809501e21a2c0dc803d08a6008423e804708f20c9c88e884b16ee459c22b851305860b1c79a4047804211f4248809501e20fac26d81b9007a114c191804702aa1d82023c1b901e259243e1877b0dc2088c132851f065649142ab4021812a0c8c248809501e20fac26d81b9007a114c01086e10ef21f0411b854c807b0da40b04021812a099c28f813904ca198c28681b90922136c36b83eb01e21a2c01d802106ca154422184290ca22e543e187bd069a1dec425947d0586400416384790d82144c1958e1080430254133851f0272099401e8479210204e436b867b172a124426d809501e24ffc41795350042336420383fc807b0254133851f027206e424883eb01e21a2c88e884b16ee459c22b851305861a3c16386be8077136c1f5809501e21a2c2dd85ef08f21bcc19486cb1092213c40d873d04ca43fc0bb400d85ca00343b0849108f2137404a911d1096459c21f81b90f7a03c434583eb011a07c4214845308fa0d942ac402d85ca186a012c4910a9a13143468471012a0c6431786cf005a486c01284e4805b153404a849108a60da422c872107520d6c2ae9188804b0254238862d0d1a009441c84e105ea0fcc8e9921b0a9a115422984c92032347a012c09509221a640aa847d1f6a153200dcd75031636cc27b8d70802700bc026400f804a006c02f8b47001e000400a80130652179c9724025800200540dd801b00be2d1c0078001002a0ca4028804708d9006e02f8b47001e096c1308001002a1834303802500360adc36a88d50152296c1948b291f72179c0ad401b804a017c5a3800f000200541948208801f017c00784c9168d003e007805f168e0004a5e802d007600f400d80251db6) (ReplayFast.packedGroup 6 0x1ec02f814d029e318c02d834518de554c2cd821b016a13ac7e1843106d6331c0e88ceb07be042469c83cd19c5016e03080d70e02520405a81810306005489185c305fe09d4327864300d2017c1a8805b026613ac1ce80bd1271016e89185c30e02018417f864f00d20d440c1815500b5018689185bb0b660bfc13a901d0dae033c0a9932b15f203dc03088d4819f448c52d922315f1016e024800f00b60cf203dc151062a05bc18a815102ce407493882ff04ea017c18a80cf00f608fc1868dcd01ee201406f4167a3a60c540b38e590091059e02f831502a202ec02c415184f6005418a80d708b60bac02687010512520403d821d18d104b672c876701bf054419b40cf86520c8c27c40c3850e325205eccaf07e902ce9d992aa81630fe42e094911fd102a6268812d07de19f413590c701e20c643e687730f760a52045c08b168e17041e9812d0415022e02f862700aa19641ff8b47095a19a2032ce2f23a6376a02ac0090076017c02a824d1525015601d82450956015426483d30076172c184830b0102267caa7883f10264e442ae853315fa0c74100834f078a2c1202ac03b0b961b9441b905b20ee293a020c5cb0946092c25d83d31eb500ee02f85530a5a17340cb402f801e020a00ccc5f18ce059c62e4011809a01d45a3805f001e010400c848b09c205d405486d300aa1bfc008802b104e033c7d481608023019402080550dfe01d402f800f0032122c24784e102ea02a4369813f06620504058802f0076020c752829f01860042017c0bd223e0f7c045806b073200bc04b81b7048102c605481cd12420782032c07509562d1a02ac075168e010400c800f09160cf49fc84ab1ab90066007804109c205d4054801900aa025c01d81690116518c05882250765006600c804880ab01d41d58b470da61bfc5ca80df29620f8a00cc04109c24f4402a801922b101569838041265601d45a3800f02ea02a4369809b00ca018c62480b30376209c349815300aa121c14940dfad364c1c6ac405b866a07a2020c0a92cf202a40bf805b030a037c4d8864701fa126ca3185b10081037e02d80df168e05d48c28de2830b4f5413f80f909f9016e0bf815f001e19040c181e680b3016c02c417f82ea037c5a38185031205fa0c9c585005e33320c4c1430d3a378a0bfc0df168e05d40af800f0c8213c4249817f254a046a0c2ceb3015259e20bac0a92cf201d4236416f801e0cf20b5cb47095a0f8a0b4d1850081016e0b4805b199d04ce0b58184816b05bc0c9406f80a209d45cc80f71d66491484c870104ea017c013806f0696023486d814480b308d469f4051840e0b94108810100b209e4a988e032c2609b40998001117e013418787930e5e0144ace80b5265633044408cdc816b081c701833100020b5cb09912b05010146028853680b3017c05a8059209a0c543228b4680b302d45a384cb00b2081c109809b07f217042748d5a816b02d4261844d09f20b2433f84fb0d56241a05ac65f00f2466441f879f040e01640ba80890bae414c5a34079893a10f4043405980b201e405a843d093a21c441f914328f22d1a05ac0790cbe016402f822d047602d40c491f300be294c133867f107e20f48a191670ffa49ecb02855d16120c8c11182bf159606e4a6e83cd078102d605a812b00f2197c20940b5a03a000402f8101002e13a405a8dda8477017c17e422d80f2197c2e5823b045a0c54826901d02560c9c52784d70952449a116c249209a4074095822d244e16d452742498002045406c423b8652244c03cc059047601e402f84fb08ce0f5ca4884bb09d23faa03ccb4700b208ec03c859d080101e602f84c30a5a00242508079102604549a2423b80be04dc21e8481093a12dc5a3823b0986131c2e683d70d0a0454730423b880213e41eb83ff1252180202cc05f01020164226850b047604dc24084b7080108ee02c823b01010166040805f05ca0844026830f0f2a1cac124825300b20942129c5cb0102017c09b843d0902127425b8fef168e3a5c42087270e2e0ffc28140598b960b6c7f7883f106e1e7c88c900b110628043938a0d00020ee402c8bcb01b10946826901d05b619cc7dc424980be08fe1948b4e8477017c22686792e721112116c4b1094a14b2107c20f09d608b411ac8591a0d08b6275820f1a7d08ae5518a5f225a26ba113ca5b255905860418161267d08866b381b3836608c210fcd670462226ca1041b3913606ca0b4c05b02d233120f7c1ef22e503a619680e8842f13ec50689af0c7a2c7a10ac02108f507660ec82152525063e1f99751278d01de000932b260e54fc0c78347223600aa002c077000900c62f98030842b0bec002412f825e0012007c00f0009084e338800480fb01f4002405380a60012020c0410009012e0258004821f043c00242098be610ba0f5c333000907a62a2800483cf085400241e5881e00120f0c5a700090776156800483b31094002407580ea00120e6c6090009072624b8004838316f400241bd8b7e001201dc03b000906ee8428004834f3fdc002419fadea00120cec88d0009066e337800483171f7c00241859c1600120bfd327000905de3f3800482eb528c0024171a6b600120b2c5f30c2105868c3800482bf426c002415ba60600120acc5f3298d055e2f9904e82ab17cc6c841518be617ea0a2c5f324f9)))) (q (q (ReplayFast.packedGroup 6 0x3408280131526013c09289850d2613940af4013800e0044006829909ca041400384ad0026197c040830904d2057c0ce8677062a0fac6434013800e11b40078ff50096004a006c00700221394264846d07fe3fd2003c04d000e00345c7801d168e006498384c91ac10066003800d022e007400c8e2f2656474c0a94019803200340038117171e468c00e805f003626c40c981e32b39006e00d8007001a2e3c08b801d004500660068007022e2e3c8d1801d0032006c00f8023908a026c8e9918502222f1200fc0b30b0a05ac95f401b800e003408b8b8f2346007402f85ef0d2648dc0008035003e064c07982308033001c0068b8f168e045c8d1801d00be0a8c14f864300fa00642f7801f01e6064a00cc007001a00745c78b4723461274011806104e2474ca4880a51a01003600e8007027209e402f86d30d2a003403083f3006203444598205168e073cb7c844900765244a43813123a60524132826f014e0dac0a3836f1f861b246378c650032236c00d8d1b00fe39643b387ff027a019c0e980bf0a9e1d3484f82b30f021cc4aa7865f1b6e0b4c071883d0d4203240c34019a862011492e8d6500b207cc66381db0032340405f80011bfe369c66d8389038d0036003801d0d2a04e43698037251e0b640d89215001a225c01682c5260e01740a6813f0b8205b201bcb4700aa02a4256865508be19a2011c05f0116013c02a89851196598c313401d8082007482a802300aa0ffc01b401d8002010425b8007003a0f24031928f00aa2d1c05484ad01aa3fba031cc8502ae4a1a00ec04109ca1bfc000800702721b4c00e8457086210ac3738037250e0b6490a846903064c1c02e802d03de05340a58c7b1aba23c42d6403780be01540458b47130a02a425688ca803b4a3c02a8b4708be0f347f24007806e001ca4880611aa9001e00380370da64cac04d809d108a488c0c88063003a0e9c0d9404189c2524403085f6806f00dc020932b07ae52446aa40a980be015404596630a49010601b83d7000e524402088451aa901063698e511aaa027404d9223003a018c110403780be01040c185c107f200dc8e9873a8083017c04d8037a92208242e083f91aa1001e02f860b00be1bc4054803700be001c31580310175001e2e580370d2a017c06b800703560104125865308ae203c1e786ba806f017c37880a900be033c01b80dd00be182a067c0cf01d9035e32a81aa81ab117c90040bb800e182c05d883d0ffa117c0038649006d033e0b1830d0616277205dc05f233e00ea02bc0570175030e37b90010ac502f602b802a817700ac017c1290a3a468c239802e804300849f740398a8e2bb401c8a46816315f406540a981520f5c01d84b50b9a524461f82cc815313ec01dc03b00c202c4a4885f6807702c48d1803b0a8e1484260856b0b8e151c1eb949109ca387c98480f9014a3a6201dc0b10076133425d84f2807702c401d84f30ac614c41358317017500ee2e6803b0ae6145c8db87d10faa1bd458d403b807613d48db87cf0f7a08da01dc3190d1603c405490c700762cd424240bb84020482058c0b109c20fccb7c809d2922018401886b3168d02c603780b0816b10f40288207104202641098643005606f429a838681474a1c0284003801e4a1c0ec813b000647d2049c171005501fe73883a51e3901f6a4884ee80e34e0457b406f87ae0592035c7e113662612034c95f141a281438889ce80c30f340084035a656089a005c00b006a4fe46b08035026e017c75340358016060c240805f01363a9c6b0400b80be02ec0c18049006a40e49af805b00a20cc4000805f009a36640308303029a053c005926b035e01ac1ef808301b205646018cb503ea39348ba403580b6012419888df03024d7c03490c50002017ca758b4700de01c40a6814f01b236540268cad006a117c0404035818600d472482831c8101be02d804906622d1c0c0806929d6000402f80d9022a01bc038c30309d101be0a6814f08be32b2034c06900be13aa034c0490662016c000805f00de060c034806b09d20c0c24484070816053c1ef808301b232b41ff811480d301f4024833111be06040c1806f0dae01b403490fd0c76193c13a85f9247a11441c8930701a901a602d8049066206040c1806d06f600049af90a31b4e01f45a3806f00a21b5c2d985bb041a03ec0348a2107d20e441cc8d1901b211446018fc9022a024c52d807108ca31ac65a88b7014501f602d80490662237c5a3818300de4d7c02880010c66190c34b90fd00fe072c2d980fb03ee047402680d91a5a0454150821905060af412393c312c501be02d85ff0866497409380490662237c9af805b00a2000436b852b2146056c1cd839f009a475c06c919d00d243f431d853b0bf245748328d2d26560752034c5b305ee0f9c29c83aa80b7016c9838ddc80b70124198805b00f9018602f84e880b74fe40a18d5d026e1702024c061002a02d402d807b026e050c09f8141248a52a402482df051206bc10d806880c30cf402d805f026e13a4030800f00b60164a2d812d00de48aa05ac05b016a012472c91bd03c502d603d805b00a20cf40a08c9f01b2013410e8137028601a62d68fb880c346f402dc05f0e020184a4080d7016a016c18284e880b71c040309481002a035c6648183224616cc17f82750c7601a493883c7203a) (q (ReplayFast.packedGroup 6 0x2d1c16c88cd088e011c1aa4023800e00640018b468033001c00a801b05ca007400c84fb09e6142c341803d0206212c20886fa8033006400d802304d20c24003801d0ba2197404c801b05ca12c4042831f0c5220fc0fc95888047001c00c8099002a28344f68b4700a612544e74019803a568c00380150036007428684fb09e6093c2854015800e007411e8b4707e6106400d82e50a320c7c00c80230f161fac3cf803b06b2410c8aa855d032a00a424e8031001e000400a825504b215b44d2853f1f46044c3e383db01420ed2018c007093a08c4044814f076a0f340744029800e008c3c587eb003a146400d82e5168e00648aa819506b20fcc01d879f063e00a400e83590002211469b4029800e006c17282312686022424c8141076e03a2011c00700360b9418f8b47003a008c27d803100522832018c00725a213ea011c02300361a1400e85d30a1a4304b0a4023800e00745a38517004600a44e74023803a145c2e8801b0b2a001c00d85172c76297a00cc00700360b9418f823d003a008c0188019006e22944e782bd051e5cf201bc01b05ca008c018860b003a198c01b4019800e007450689af033200649c74037800e0b94770822a8063001c00e802300360b9418f8663168e1a441f981390006080c5c6826504564ef415e86852bbe127424c8493025612dc5394023800e2d1c34883f300361b3c00e84fb0a2e10240fe80230006080c411812b093201bc24e8b408047001c20484fb0a7a150c11e801b003a142c40a911c8037006c5a3401f800e13aa00dc007003a1464018807b087a04dc240849d26be0d64011800300b602d40158e5d042e0b1c06284b7003a006c01b8725057a269c8358267003d00de00380688037145c00d8508804700741ac8137090212dc21e849d00f600dc0208043032a529401184088083001c00e83590a32085c81b884d10921fac89791f30a1640ac204403bacba0d841b188fd2ace219201bc0490002016c00e8359026e120421e84890daa1464b098101104218ec321803700761aecb2e80452ade5b7c673403b8202081c9af939d043e023c995824319ce051406640379042190c31d81012c2604dc02b80ff0b8a1aec118939d2656339a018c031006e001c18f800f04f213d400e851909620774392835913020cb40e08fa4806f001c01aca311546007427a865d0962577a018c007003a13d44f08029ab46000a00ec01d168d009e00380711515007600e8029004e00d2016d0dd0de613640184027800e009c18f8041007600dc1fb865f0059009e01d85e5040e040402d8049000208cc1a381a30122023c01382cb070e00aa020c007008200ec01b804b036a436c1fb808c8097001c5068a5f154619942e592468083001c506803b0082001c57b866114be1b241f683f907ee2c9c287868925fe2e5c3e78aa3090604ac02d8b808077001c01b85cb007628344d7830d03f630441534041800e021a01dc007008200dc01d860b0096198418f94fc8097257c44c89e08077010401b807b27de2124897803b1726257a01dcca5007621c2020c007006e297c15e8107139e010403d81ec8083001c52f810b146100ee24e843d0b5900de003800f012e066c01980af0196031c81c819501063d8424f87511ace00dc020849d009e00ec0258a0c8077003c063803b0eba176400780c70cc20c3402c8acf03f606fc869405984ce4004425876b05160b1c02ac0bd0d85013e003849f14be0af40838a3d139e423426c8a31087a46140d38d328083001c24f804114be0af451e81d7139d010600380410eba2832020c0070082012e56b89af164e0da418681bf1e0d010601d9277106e402c9f7403b934e2bbc4c740378196066c00780af01061d4404b80c71ec216dc335869101a61af40e488c70662054c0ae82290916063a01ac007005200747b78a03163e07fc3428035007600dc02091cf15d901060038035163e00740208247127e49dc54c8837026e120480584b720d5010600e85d707c22a6421e80b5029e05da01bc007005207fc58f8a03006e007201dc007006a2c7c501801d1ede489c01bc973093a2a6421e829a8053001c00e80030cbe00a458f81ff262e00d60038b1f00f60c6c54c4029800e00d418f8028806329fc18d8a3c805300d4018804100520b64466803b02fa3cd402b8b5d1e2a10c421696f9006d01060d2826f19d100ee0038035000600c432f831f005900de4cb8a4711322a2a01ac0070062197c16c800302721b5c03d826d005a05f401a8f34806300a40184035886e015a018c007135e297c018800100922a8c135831f277900c6003800301b2001c653402d8962172caef911714ad00a616c81ad0a6606a414f858f01ce01b41e18cba803b00742c54023825e001c27d807b04ba145a00ec0070a2e13ec2d0801c803f212c0df85e8803b025c0078517168e066c02980cb0a12048c3a88d6700371024003871109f5006682d8548801b0b240064011895e070c8cf400d8cfe06fc6a2400780320034003801100ea017ca8286268033001c00c400d800e003400cc075168d0036003807500be41f400640138d9215fa006c00d0d2a004c25680190cbe001c008800f01b6293c18a8631133e207c02580808033004c1f880290102001c007804b040205ec15e4013800e004454984bb245d00360038011095a) (ReplayFast.packedGroup 5 0xc42e9850d000200b400582cd003100b602b8001009e003c04c8211004200d401683cb00b216ec04f8d672122084c00b932b037e016c04194170fe20dec1c980d921623c9c7978e7303be044c85f405b80ae02ac78f405980ae013c000803103161574336404f80ae013c02c805a80bb015c02dc12f007d016602780038006015e000949107ae0ba400083d72922015c9838d5480af00041eb949100ae296c0158e5902a64cac6aa405780ca179c7e74007801e000c17081e501064cbc0c188268007001c0014053800e083a027c0070219012e00383a0808f001c1784045800e26e2021c0071811010600384d2807f001c30b403d800e175201dc007295500e60038598806f001c4c64035800e160a018c0070aed00b600385748053001c1964027800e2afa011c00709d1008600384f8803b001c261401b800e12f200cc0070969005e00384b2802b001c23a4013800e1132004c00713890016719803f1d3900060038001002e00542cc801d168e000c1f68073000a145c2858685156e135c424906a800b007400b85d1124e001c0048001168e002c00e8017000601cc26b8005094e005428c84e90026041c0de80771ab5004e003800100122d1c03d8017094e007400180730d0a473a004c007002e129c00e8001168e000c03980090a1a278451881c50d0a25247be4001800e002401a8001000e13ec28b86852e72005a000c007009200040058017003a006403c8013135e028c0394013803a07ec0094019a1f6005e003801500122a2c00d80510202002c0248001003200842748017265638ba00cc007002a291c00e85470cba006457b401b800e005457b80091516291c00e85470cba265c0fd85a913ea04bc00cc5c12bbd0026003801505ca006c01380090a8e007428c8019000627d418480388033001c00e80150036151c32e801915ee0c6c2e092268043001c00e85190006024a00dc0072ae6006427d868505ca040c00a859907da09ac00e86630a1a207442590168033145c00a801921f6291a00cc00714bd00560038019002a006c172801d0052008c4d782bd274600844c74029800e005400d801d09f613cc10a85168047001c00e86630032005400d82e50a320c2c0118a5f147a3dfc3418837201600b2011c00700360c2c00e8663002a008c0f8933a804720f4988401980322d1c0148023029a48fc0184023800e00a424e801b05ca0c7c00a8019022e008c02b801d06b2198c5a382d90a3200dc0ca829f1d460cb40d0939d068500de003801d0b92148ca5287e509f6137c80580c28063001c014801500322d1c16c88cd088e050c275849a8053001c00a80570032))) (q (q (ReplayFast.packedGroup 4 0xc06086af01ea18e4a61401380ae004c348801705c203041fc83f30036025405686b90d6a27e444b823925f20dcc2f3864c8037015c00983f907e6003c34880170106046c00d85e7230a103402b800f01060094060802921fa09d431d82930d7602e40a9401b80ae0fcc007801c8027015c00783f90036046c009801f003b126c09b80428037005c17082df005e0fe435a86af003e015c07e80011bc607ac02989b1026e00a200cd0410079005e02b801700ae1b0c02a81c90056002c0144017827600aa00ac0231ac1004e74e802f1c650036000800d09960ca48fd9037001b015c00c800d019600cc81c80c5005a004c833801b002a176c00b850f0042012c0fd81bf219a0da45ee871e8027015c06080af0cd600cc04b869101621af40c6829128aa06ba006c01d0042003400d8031002e00fc02083eb0cb201ec0df8035087a04dc240848708da4d7c02381cb00262f7c7eb403580ae00fc03d801d0cb2003400d83eb0062005c01080391fae04bc009403180ae003c0728018801b015c0168019012e00fc0068017016e1a5c07580ef045e178a006c03f00f600740188021006a1ddc006805d002500d62028020806300b40fd8014805b00c400c802d00ae032c007811f0ea2067a018c5bb040e015c00c819b007d00b6028803e8033) (ReplayFast.packedGroup 3 0x5e40358329109e350c39e833102e601347418d2c802300140c1809b0b7205040a7803b0029001e02b818301360004006800f095e359c0a78d5c800b015c0c180050316447c0704005801605e4001800d00020f2c25780110a0e262400487db0fb20c84897900b2336187437d400380ae005c16f82e10006003c0068001000e060c09d800506620be40f2811b00920e6402280cb0cbe12bc2eb8fb90286053c1fc81c109364fb425b821b0232006415e4007801a000400984af000e01240228fb8800f015c00b80130002001c00682e1095e006c001800f00522e0421e81350ece535c0ae92bf034e058200dc05705c2)) (q (ReplayFast.packedGroup 2 0x34000833d062a106c8f040038006003483e80008007000c006800701020134184830d004e0144004400780ae0014007810f0085001600084c9000a0034000804d00ae003c06c821d0bb212bc189400580ae002c0c18005013e026c003801118d2004c01b831d0052350a009c057001e03640c1809b0016) (ReplayFast.packedGroup 0 0x15c0018005001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40217 : (runProg 6 (evenMask 217) (s40217,get4 s40217 0) p40217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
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
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h38 h39 h42 h64 h78 h87 h91 h94 h96 h102 h103 h106 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u7 := (R u39 (R u23 (R u15 Z301 15) 23) 39)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u55 := (R u53 (R u39 (R u23 Z2822 23) 39) 53)
  have u57 := Z2912
  have u121 := Z2913
  have u37 := (R u53 (R u39 (R u38 Z1874 38) 39) 53)
  have good : Claims4 f s40217 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 (R u23 Z1038 23) 53),Z5396,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨(R u42 Z2138 42),(R (R Z6532 u64 64) u128 128),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z2885 u64 64),Z7235,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z214 65),Z4290,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1296,Z5553,Z1296,Z1296⟩,⟨(R Z2319 u37 37),(R (R Z6805 u64 64) u128 128),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨(R u57 Z3010 57),(R Z7444 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z546,(R Z4654 u112 112),Z546,Z546⟩,⟨(R Z1497 u94 94),Z5827,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2472,(R Z6940 u7 7),Z2472,Z2472⟩,⟨Z3257,(R (R Z7587 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5108 u112 112),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u4 Z1827 4),Z6110,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2697,(R (R Z7094 u64 64) u128 128),Z2697,Z2697⟩,⟨Z3585,(R Z7739 u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3840,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1094,Z5412,Z1094,Z1094⟩,⟨Z2210,(R (R Z6597 u64 64) u128 128),Z2210,Z2210⟩,⟨(R u57 Z2917 57),(R (R Z7282 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4340 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1336 u94 94),(R Z5570 u112 112),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u38 Z2350 38),Z6860,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3072,(R (R Z7482 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z586 68),Z4683,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u15 Z1569 15),(R Z5843 u112 112),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2582,(R (R (R Z6970 u7 7) u64 64) u128 128),Z2582,Z2582⟩,⟨Z3353,(R (R Z7626 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z895,Z5170,Z895,Z895⟩,⟨(R u68 Z1863 68),(R (R Z6229 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2718,(R Z7133 u94 94),Z2718,Z2718⟩,⟨Z3677,(R (R (R Z7768 u64 64) u94 94) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3878,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R u23 Z1151 23) u55 55),(R Z5477 u91 91),(R (R u23 Z1151 23) u55 55),(R (R u23 Z1151 23) u55 55)⟩,⟨Z2230,(R (R Z6670 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u121 Z2937 121),(R (R Z7319 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z384,(R Z4364 u91 91),Z384,Z384⟩,⟨Z1364,Z5586,Z1364,Z1364⟩,⟨(R u39 Z2406 39),(R (R (R Z6900 u7 7) u64 64) u128 128),(R u39 Z2406 39),(R u39 Z2406 39)⟩,⟨Z3102,Z7514,Z3102,Z3102⟩⟩,⟨⟨(R u78 Z680 78),Z4720,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5860,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2623,(R Z7007 u7 7),Z2623,Z2623⟩,⟨Z3470,(R (R Z7666 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨Z941,Z5189,Z941,Z941⟩,⟨(R (R u39 (R (R Z2000 u7 7) u37 37) 39) u55 55),(R (R Z6346 u64 64) u128 128),(R (R u39 (R (R Z2000 u7 7) u37 37) 39) u55 55),(R (R u39 (R (R Z2000 u7 7) u37 37) 39) u55 55)⟩,⟨(R u117 Z2750 117),(R (R Z7169 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3722,Z7805,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4162 u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1228 96),(R Z5494 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u42 Z2256 42),(R Z6718 u7 7),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u57 Z2953 57),Z7392,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z440,Z4420,Z440,Z440⟩,⟨(R u96 Z1439 96),Z5811,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2439,(R Z6920 u7 7),Z2439,Z2439⟩,⟨(R Z3182 u64 64),Z7543,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 Z708 15),Z5082,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5982,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2668,(R (R (R Z7035 u7 7) u64 64) u128 128),Z2668,Z2668⟩,⟨Z3543,(R (R Z7717 u64 64) u128 128),Z3543,Z3543⟩⟩,⟨⟨(R u4 Z990 4),(R Z5333 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z2079 u102 102) u103 103),(R (R Z6446 u64 64) u128 128),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u117 Z2783 117),(R Z7192 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3762,Z7834,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3809,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1059 117),(R Z5400 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u42 Z2147 42),(R Z6549 u94 94),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2897,(R Z7248 u94 94),Z2897,Z2897⟩⟩,⟨⟨Z228,Z4296,Z228,Z228⟩,⟨Z1305,Z5557,Z1305,Z1305⟩,⟨Z2323,(R (R Z6817 u64 64) u128 128),Z2323,Z2323⟩,⟨(R u57 Z3014 57),Z7456,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4663 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1507,Z5831,Z1507,Z1507⟩,⟨(R Z2480 u64 64),(R Z6944 u7 7),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R Z3261 u128 128),(R Z7593 u94 94),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z5112,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1834 4),(R Z6130 u94 94),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2703,(R (R Z7106 u64 64) u128 128),Z2703,Z2703⟩,⟨Z3593,(R Z7746 u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨Z1105,Z5416,Z1105,Z1105⟩,⟨Z2215,(R (R Z6628 u64 64) u128 128),Z2215,Z2215⟩,⟨(R u57 Z2922 57),Z7290,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4346 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1340 u94 94),Z5574,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u38 Z2356 38),(R (R Z6873 u64 64) u128 128),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3076,(R (R Z7487 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u68 Z592 68),Z4692,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u23 (R u15 Z1573 15) 23),(R Z5847 u112 112),(R u23 (R u15 Z1573 15) 23),(R u23 (R u15 Z1573 15) 23)⟩,⟨Z2599,(R (R Z6982 u7 7) u94 94),Z2599,Z2599⟩,⟨Z3375,(R Z7633 u94 94),Z3375,Z3375⟩⟩,⟨⟨Z903,(R Z5174 u112 112),Z903,Z903⟩,⟨(R (R Z1919 u102 102) u103 103),Z6286,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R (R u53 (R Z2736 u37 37) 53) u55 55),(R (R Z7144 u64 64) u128 128),(R (R u53 (R Z2736 u37 37) 53) u55 55),(R (R u53 (R Z2736 u37 37) 53) u55 55)⟩,⟨Z3684,Z7782,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3882,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1182,(R Z5482 u91 91),Z1182,Z1182⟩,⟨Z2235,(R (R Z6685 u64 64) u128 128),Z2235,Z2235⟩,⟨(R u121 Z2941 121),(R (R Z7352 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4394 u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1398,Z5794,Z1398,Z1398⟩,⟨(R u39 (R u15 Z2410 15) 39),(R Z6905 u7 7),(R u39 (R u15 Z2410 15) 39),(R u39 (R u15 Z2410 15) 39)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7521 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4726,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1694 65),Z5864,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2639 u55 55),(R (R (R Z7015 u7 7) u64 64) u128 128),(R Z2639 u55 55),(R Z2639 u55 55)⟩,⟨Z3491,(R (R Z7681 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z5313 u91 91),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z2030,(R Z6362 u94 94),Z2030,Z2030⟩,⟨(R u53 Z2754 53),Z7173,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3729,Z7810,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4170,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1242 57),(R Z5498 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2276,(R (R (R Z6730 u7 7) u64 64) u128 128),Z2276,Z2276⟩,⟨(R u121 Z2973 121),(R (R Z7397 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4604,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1453,Z5815,Z1453,Z1453⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),(R Z6926 u7 7),(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z7556 u64 64) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z715 15),Z5087,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u39 Z1782 39),Z6010,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2674,Z7044,Z2674,Z2674⟩,⟨Z3563,(R (R Z7722 u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨(R u68 Z1006 68),Z5338,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2083,Z6462,Z2083,Z2083⟩,⟨(R Z2805 u102 102),Z7198,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3778,(R (R Z7839 u64 64) u128 128),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,Z5404,Z1076,Z1076⟩,⟨(R u42 Z2157 42),(R (R (R Z6565 u64 64) u94 94) u128 128),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R Z2906 u128 128),Z7260,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u78 Z268 78),Z4303,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1316,Z5562,Z1316,Z1316⟩,⟨Z2336,(R (R Z6828 u64 64) u128 128),Z2336,Z2336⟩,⟨(R u121 Z3028 121),(R (R Z7467 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4667 u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1523 u14 14) u32 32),Z5835,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6953 u7 7),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3331,Z7601,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z851 65),Z5159,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1848 68),Z6150,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2707,Z7120,Z2707,Z2707⟩,⟨Z3599,(R Z7756 u94 94),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3863,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1123 u94 94),(R (R Z5424 u91 91) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2220,Z6647,Z2220,Z2220⟩,⟨(R u57 Z2929 57),(R Z7297 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4354 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1349,Z5578,Z1349,Z1349⟩,⟨(R u42 (R u38 Z2365 38) 42),(R (R Z6880 u64 64) u128 128),(R u42 (R u38 Z2365 38) 42),(R u42 (R u38 Z2365 38) 42)⟩,⟨Z3088,Z7492,Z3088,Z3088⟩⟩,⟨⟨(R u78 Z632 78),Z4702,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1638 96),(R Z5851 u112 112),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2605,(R (R Z6997 u7 7) u94 94),Z2605,Z2605⟩,⟨Z3417,(R (R Z7642 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z913,Z5178,Z913,Z913⟩,⟨(R u38 Z1942 38),Z6302,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u117 Z2740 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3708,(R (R Z7786 u64 64) u128 128),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3886,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u23 Z1192 23),(R Z5486 u91 91),(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨Z2239,(R (R Z6700 u64 64) u128 128),Z2239,Z2239⟩,⟨(R u121 Z2945 121),Z7362,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4402,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1419 u32 32),(R Z5798 u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u15 Z2414 15),(R Z6909 u7 7),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7526 u94 94),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4730,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1706,Z5868,Z1706,Z1706⟩,⟨Z2659,(R Z7023 u7 7),Z2659,Z2659⟩,⟨Z3530,(R Z7688 u94 94),Z3530,Z3530⟩⟩,⟨⟨(R u4 Z976 4),(R Z5321 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u39 Z2036 39),(R (R Z6398 u64 64) u128 128),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u53 Z2758 53),Z7182,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3738,(R (R Z7817 u64 64) u128 128),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4182,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1271 121),(R Z5502 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6745,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u121 Z2979 121),Z7417,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4634,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1471,(R Z5819 u112 112),Z1471,Z1471⟩,⟨Z2456,(R Z6930 u7 7),Z2456,Z2456⟩,⟨Z3211,(R (R Z7565 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z5095 u91 91) u112 112),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R Z1813 u103 103),(R Z6034 u7 7),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2683,Z7076,Z2683,Z2683⟩,⟨Z3572,(R (R Z7729 u64 64) u128 128),Z3572,Z3572⟩⟩,⟨⟨(R u68 Z1013 68),Z5387,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u57 Z2102 57),(R (R Z6489 u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z2857 u87 87) u103 103),Z7202,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩,⟨Z3784,Z7844,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1087,Z5408,Z1087,Z1087⟩,⟨Z2189,Z6577,Z2189,Z2189⟩,⟨(R Z2910 u128 128),(R (R Z7271 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z4310,(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨Z1329,(R Z5566 u112 112),Z1329,Z1329⟩,⟨Z2346,(R Z6843 u94 94),Z2346,Z2346⟩,⟨(R Z3050 u91 91),Z7476,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u68 Z577 68),Z4674,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u15 Z1565 15),(R Z5839 u112 112),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2560,(R Z6964 u7 7),Z2560,Z2560⟩,⟨Z3339,Z7618,Z3339,Z3339⟩⟩,⟨⟨Z882,Z5166,Z882,Z882⟩,⟨(R u68 Z1857 68),(R (R Z6168 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2714,Z7125,Z2714,Z2714⟩,⟨Z3671,(R (R (R Z7762 u64 64) u94 94) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3874,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1127 u94 94),(R Z5429 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2224,Z6654,Z2224,Z2224⟩,⟨(R u121 Z2933 121),Z7303,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4358 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1355,Z5582,Z1355,Z1355⟩,⟨Z2402,(R Z6886 u7 7),Z2402,Z2402⟩,⟨Z3098,Z7510,Z3098,Z3098⟩⟩,⟨⟨Z644,Z4710,Z644,Z644⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5856,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2609,(R Z7003 u7 7),Z2609,Z2609⟩,⟨Z3428,(R Z7650 u94 94),Z3428,Z3428⟩⟩,⟨⟨Z917,Z5182,Z917,Z917⟩,⟨(R u38 (R Z1948 u37 37) 38),Z6330,(R u38 (R Z1948 u37 37) 38),(R u38 (R Z1948 u37 37) 38)⟩,⟨(R u117 Z2744 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3716,(R (R Z7793 u64 64) u128 128),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4130 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1222 96),(R (R Z5490 u91 91) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u42 Z2243 42),(R (R Z6710 u64 64) u128 128),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 (R u42 Z2949 42) 57),(R (R Z7382 u64 64) u128 128),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4410,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1433 96),Z5803,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u39 Z2418 39),(R Z6914 u7 7),(R u39 Z2418 39),(R u39 Z2418 39)⟩,⟨Z3158,Z7531,Z3158,Z3158⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5074,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u42 (R u38 Z1729 38) 42),Z5872,(R u42 (R u38 Z1729 38) 42),(R u42 (R u38 Z1729 38) 42)⟩,⟨Z2663,(R (R (R Z7030 u7 7) u64 64) u128 128),Z2663,Z2663⟩,⟨Z3538,(R (R Z7704 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨(R u4 Z984 4),(R Z5325 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u38 Z2045 38),Z6418,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u53 Z2762 53),Z7186,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3758,(R (R Z7829 u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4256 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1288,(R Z5506 u91 91),Z1288,Z1288⟩,⟨Z2295,(R (R Z6792 u64 64) u128 128),Z2295,Z2295⟩,⟨(R u57 Z3000 57),Z7438,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4646,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1485,Z5823,Z1485,Z1485⟩,⟨Z2463,(R Z6935 u7 7),Z2463,Z2463⟩,⟨(R (R Z3235 u55 55) u64 64),Z7575,(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨Z758,(R Z5100 u91 91),Z758,Z758⟩,⟨(R Z1817 u103 103),(R Z6086 u7 7),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2691,Z7086,Z2691,Z2691⟩,⟨Z3578,(R Z7735 u94 94),Z3578,Z3578⟩⟩,⟨⟨Z1023,Z5392,Z1023,Z1023⟩,⟨(R u121 Z2126 121),Z6517,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2881 u55 55) u64 64),Z7215,(R (R Z2881 u55 55) u64 64),(R (R Z2881 u55 55) u64 64)⟩,⟨Z3791,(R (R Z7850 u64 64) u128 128),Z3791,Z3791⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3805,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 (R u23 Z1039 23) 53),(R Z5397 u112 112),(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨(R u42 Z2140 42),(R Z6533 u94 94),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z2891,Z7236,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z218 65),Z4291,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1299,Z5554,Z1299,Z1299⟩,⟨(R Z2320 u37 37),(R Z6808 u94 94),(R Z2320 u37 37),(R Z2320 u37 37)⟩,⟨(R u57 Z3011 57),(R Z7450 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4658 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1498 u94 94),Z5828,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2475 u64 64),(R Z6941 u7 7),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R Z3258 u128 128),(R Z7588 u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5109,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u4 Z1828 4),Z6114,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2698,(R Z7097 u94 94),Z2698,Z2698⟩,⟨Z3586,(R (R (R Z7740 u64 64) u94 94) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3841,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1098,Z5413,Z1098,Z1098⟩,⟨Z2212,(R (R Z6598 u64 64) u128 128),Z2212,Z2212⟩,⟨(R u57 Z2918 57),(R (R Z7286 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4342 u91 91) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1337 u94 94),(R Z5571 u112 112),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2351,(R (R Z6862 u64 64) u128 128),Z2351,Z2351⟩,⟨(R Z3073 u64 64),Z7483,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4686,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u23 (R u15 Z1570 15) 23),(R Z5844 u112 112),(R u23 (R u15 Z1570 15) 23),(R u23 (R u15 Z1570 15) 23)⟩,⟨Z2585,(R Z6973 u7 7),Z2585,Z2585⟩,⟨Z3355,(R (R Z7629 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z897,Z5171,Z897,Z897⟩,⟨(R u68 Z1864 68),(R (R Z6230 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2722 53),(R Z7135 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3680,Z7771,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3879,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R u23 (R Z1153 u7 7) 23) u55 55),(R Z5478 u91 91),(R (R u23 (R Z1153 u7 7) 23) u55 55),(R (R u23 (R Z1153 u7 7) 23) u55 55)⟩,⟨Z2232,(R (R Z6672 u64 64) u128 128),Z2232,Z2232⟩,⟨(R u121 Z2938 121),(R (R Z7331 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z387,(R Z4366 u91 91),Z387,Z387⟩,⟨Z1366,(R Z5789 u112 112),Z1366,Z1366⟩,⟨Z2407,(R Z6901 u7 7),Z2407,Z2407⟩,⟨(R Z3103 u128 128),Z7516,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u78 Z682 78),Z4721,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1659,Z5861,Z1659,Z1659⟩,⟨Z2633,(R (R (R Z7008 u7 7) u64 64) u128 128),Z2633,Z2633⟩,⟨Z3471,(R (R Z7672 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z5190,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R (R u39 (R (R Z2001 u7 7) u37 37) 39) u55 55),Z6350,(R (R u39 (R (R Z2001 u7 7) u37 37) 39) u55 55),(R (R u39 (R (R Z2001 u7 7) u37 37) 39) u55 55)⟩,⟨(R u117 Z2751 117),Z7170,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3724,Z7806,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4164 u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1231 u87 87),(R Z5495 u91 91),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2259,(R Z6722 u7 7),Z2259,Z2259⟩,⟨(R u57 (R u42 Z2954 42) 57),(R (R Z7394 u64 64) u128 128),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4596 u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1444 u91 91),Z5812,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z6921 u7 7),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3183,(R (R Z7545 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z709 15),Z5083,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5990 u94 94),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2671,(R (R (R Z7036 u7 7) u64 64) u128 128),Z2671,Z2671⟩,⟨Z3546,Z7718,Z3546,Z3546⟩⟩,⟨⟨(R u68 Z999 68),Z5334,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R Z6448 u64 64) u128 128),(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨(R u117 Z2784 117),Z7193,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3763,Z7835,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1067 117),(R Z5401 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u42 Z2149 42),(R Z6550 u94 94),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z2898,(R Z7254 u94 94),Z2898,Z2898⟩⟩,⟨⟨(R Z249 u14 14),Z4298,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1310,(R Z5559 u112 112),Z1310,Z1310⟩,⟨Z2325,Z6818,Z2325,Z2325⟩,⟨(R u57 Z3015 57),Z7458,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4664 u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1509,Z5832,Z1509,Z1509⟩,⟨Z2507,(R (R (R Z6945 u7 7) u64 64) u128 128),Z2507,Z2507⟩,⟨Z3263,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u65 Z843 65),Z5113,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1836 4),Z6134,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2704,Z7115,Z2704,Z2704⟩,⟨Z3594,(R (R (R Z7747 u64 64) u94 94) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3860,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1114,Z5417,Z1114,Z1114⟩,⟨Z2216,Z6634,Z2216,Z2216⟩,⟨(R u57 Z2926 57),(R (R Z7291 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4348 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1342,Z5575,Z1342,Z1342⟩,⟨(R u42 (R u38 Z2359 38) 42),Z6874,(R u42 (R u38 Z2359 38) 42),(R u42 (R u38 Z2359 38) 42)⟩,⟨(R Z3078 u64 64),(R (R Z7488 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z599,Z4694,Z599,Z599⟩,⟨(R u96 Z1583 96),(R Z5848 u112 112),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2600,(R Z6986 u7 7),Z2600,Z2600⟩,⟨Z3376,Z7635,Z3376,Z3376⟩⟩,⟨⟨Z905,(R Z5175 u112 112),Z905,Z905⟩,⟨(R u38 Z1935 38),(R (R Z6290 u64 64) u128 128),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u117 Z2737 117),Z7145,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3686,Z7783,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3883,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u23 Z1185 23),(R Z5483 u91 91),(R u23 Z1185 23),(R u23 Z1185 23)⟩,⟨Z2236,(R (R Z6686 u64 64) u128 128),Z2236,Z2236⟩,⟨(R u121 Z2942 121),(R Z7353 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4396 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1404,Z5795,Z1404,Z1404⟩,⟨(R u15 Z2411 15),(R Z6906 u7 7),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7522 u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4727,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1698 65),Z5865,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,(R Z7019 u7 7),Z2645,Z2645⟩,⟨Z3493,(R (R Z7684 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z5318 u91 91),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u39 (R u38 Z2032 38) 39),(R Z6364 u94 94),(R u39 (R u38 Z2032 38) 39),(R u39 (R u38 Z2032 38) 39)⟩,⟨(R u53 Z2755 53),Z7176,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3733,(R (R Z7811 u64 64) u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4172,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1248 57),(R Z5499 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2278,Z6734,Z2278,Z2278⟩,⟨(R u121 Z2974 121),Z7403,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z493,Z4610,Z493,Z493⟩,⟨Z1455,Z5816,Z1455,Z1455⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R Z6927 u7 7),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨(R (R Z3207 u94 94) u128 128),Z7557,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z717 15),(R Z5088 u91 91),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1793,Z6014,Z1793,Z1793⟩,⟨Z2677,(R (R Z7052 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3566,Z7723,Z3566,Z3566⟩⟩,⟨⟨(R u68 Z1008 68),Z5339,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6474,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u117 Z2833 117),Z7199,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3780,(R (R Z7841 u64 64) u128 128),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1081,Z5405,Z1081,Z1081⟩,⟨(R u42 Z2159 42),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R Z2907 u128 128),Z7262,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z277 u102 102),Z4304,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1317,Z5563,Z1317,Z1317⟩,⟨Z2342,Z6831,Z2342,Z2342⟩,⟨(R u121 Z3036 121),(R (R Z7473 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4668 u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1524 u14 14) u32 32),Z5836,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6956 u7 7),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3333,(R (R Z7604 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨Z859,Z5162,Z859,Z859⟩,⟨(R u68 Z1851 68),Z6154,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2709,Z7122,Z2709,Z2709⟩,⟨Z3601,(R (R (R Z7758 u64 64) u94 94) u128 128),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3866,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1124 u94 94),(R Z5425 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2221,(R (R Z6650 u64 64) u128 128),Z2221,Z2221⟩,⟨(R u121 Z2930 121),Z7298,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4355 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1350,Z5579,Z1350,Z1350⟩,⟨(R u78 Z2384 78),(R (R Z6882 u64 64) u128 128),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3092,(R (R Z7500 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u78 Z633 78),Z4704,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1640 96),(R Z5852 u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2606,(R (R Z6998 u7 7) u94 94),Z2606,Z2606⟩,⟨Z3418,(R Z7643 u94 94),Z3418,Z3418⟩⟩,⟨⟨Z914,Z5179,Z914,Z914⟩,⟨(R u38 (R Z1945 u37 37) 38),(R Z6310 u94 94),(R u38 (R Z1945 u37 37) 38),(R u38 (R Z1945 u37 37) 38)⟩,⟨(R u117 Z2741 117),Z7158,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3710,Z7787,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3915 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1208 u32 32),(R Z5487 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2240,(R (R Z6705 u64 64) u128 128),Z2240,Z2240⟩,⟨Z2946,Z7365,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z422 65),Z4404,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1420 u32 32),(R Z5799 u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u39 Z2415 39),(R Z6911 u7 7),(R u39 Z2415 39),(R u39 Z2415 39)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7527 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4731,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1712,Z5869,Z1712,Z1712⟩,⟨Z2660,(R Z7024 u7 7),Z2660,Z2660⟩,⟨Z3531,(R Z7691 u94 94),Z3531,Z3531⟩⟩,⟨⟨(R u4 Z978 4),(R Z5322 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u39 Z2038 39),(R (R Z6400 u64 64) u128 128),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u53 (R u38 Z2759 38) 53),Z7183,(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩,⟨Z3739,(R (R Z7822 u64 64) u128 128),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4186,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u121 Z1279 121),(R Z5503 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2292 u106 106),(R (R Z6747 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2981 121),(R (R Z7422 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z517,Z4637,Z517,Z517⟩,⟨Z1472,(R Z5820 u112 112),Z1472,Z1472⟩,⟨Z2458,(R (R (R Z6931 u7 7) u64 64) u128 128),Z2458,Z2458⟩,⟨(R (R Z3232 u55 55) u64 64),(R (R Z7566 u64 64) u128 128),(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨(R u15 (R Z729 u7 7) 15),(R Z5096 u91 91),(R u15 (R Z729 u7 7) 15),(R u15 (R Z729 u7 7) 15)⟩,⟨(R Z1814 u103 103),(R Z6038 u7 7),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2684,Z7077,Z2684,Z2684⟩,⟨Z3574,(R (R Z7731 u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨(R u68 Z1015 68),Z5388,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2121 121),(R (R Z6490 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2859,(R Z7205 u94 94),Z2859,Z2859⟩,⟨Z3786,(R (R Z7845 u64 64) u128 128),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3835,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,Z5409,Z1088,Z1088⟩,⟨Z2191,Z6581,Z2191,Z2191⟩,⟨(R Z2911 u128 128),(R (R Z7277 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z4312,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1330,(R Z5567 u112 112),Z1330,Z1330⟩,⟨Z2347,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2347,Z2347⟩,⟨Z3052,(R (R Z7478 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z580 68),Z4678,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1566,(R Z5840 u112 112),Z1566,Z1566⟩,⟨Z2573,(R Z6965 u7 7),Z2573,Z2573⟩,⟨Z3341,Z7619,Z3341,Z3341⟩⟩,⟨⟨Z885,Z5167,Z885,Z885⟩,⟨(R u68 Z1859 68),(R Z6193 u94 94),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2715,(R (R Z7127 u64 64) u128 128),Z2715,Z2715⟩,⟨Z3672,(R Z7763 u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3875,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1128 u94 94),(R Z5430 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2225,Z6658,Z2225,Z2225⟩,⟨(R u121 Z2934 121),Z7304,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4359 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1358,Z5583,Z1358,Z1358⟩,⟨(R u39 Z2403 39),(R Z6888 u7 7),(R u39 Z2403 39),(R u39 Z2403 39)⟩,⟨(R Z3099 u128 128),(R (R Z7511 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z645,Z4712,Z645,Z645⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5857,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2610,(R Z7004 u7 7),Z2610,Z2610⟩,⟨Z3462,(R (R (R Z7651 u64 64) u94 94) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R u23 Z922 23),Z5183,(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R u38 (R Z1949 u37 37) 38),Z6334,(R u38 (R Z1949 u37 37) 38),(R u38 (R Z1949 u37 37) 38)⟩,⟨(R u117 Z2745 117),Z7164,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3718,(R (R Z7795 u64 64) u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4132 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1223 96),(R (R Z5491 u91 91) u112 112),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u42 Z2245 42),(R (R Z6712 u64 64) u128 128),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z2950 57),Z7385,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4414,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1435,Z5804,Z1435,Z1435⟩,⟨(R u39 (R u15 Z2419 15) 39),(R Z6915 u7 7),(R u39 (R u15 Z2419 15) 39),(R u39 (R u15 Z2419 15) 39)⟩,⟨(R Z3179 u64 64),Z7534,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5079,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1741,(R Z5954 u7 7),Z1741,Z1741⟩,⟨Z2665,(R Z7031 u7 7),Z2665,Z2665⟩,⟨Z3539,Z7707,Z3539,Z3539⟩⟩,⟨⟨(R u4 Z986 4),(R Z5326 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u38 Z2046 38),Z6422,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u53 (R u38 Z2763 38) 53),(R (R Z7187 u64 64) u128 128),(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩,⟨Z3759,(R (R Z7831 u64 64) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4258,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1289,(R Z5507 u91 91),Z1289,Z1289⟩,⟨Z2302,Z6795,Z2302,Z2302⟩,⟨(R u57 Z3001 57),Z7439,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4648,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1487,Z5824,Z1487,Z1487⟩,⟨Z2465,(R (R Z6936 u7 7) u94 94),Z2465,Z2465⟩,⟨(R Z3237 u55 55),Z7576,(R Z3237 u55 55),(R Z3237 u55 55)⟩⟩,⟨⟨(R u15 Z765 15),(R Z5101 u91 91),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1818,(R (R (R Z6097 u7 7) u64 64) u128 128),Z1818,Z1818⟩,⟨Z2693,Z7089,Z2693,Z2693⟩,⟨Z3579,(R Z7736 u94 94),Z3579,Z3579⟩⟩,⟨⟨(R u53 (R u23 Z1027 23) 53),Z5393,(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨(R u121 Z2128 121),Z6526,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2882 u55 55),(R Z7217 u94 94),(R Z2882 u55 55),(R Z2882 u55 55)⟩,⟨Z3792,(R (R Z7852 u64 64) u128 128),Z3792,Z3792⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3806,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1056 117),(R Z5398 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u42 Z2141 42),(R Z6538 u94 94),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z2892,(R (R Z7237 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z219 65),Z4292,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1300,Z5555,Z1300,Z1300⟩,⟨(R Z2321 u37 37),Z6809,(R Z2321 u37 37),(R Z2321 u37 37)⟩,⟨(R u57 Z3012 57),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4661 u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1499,Z5829,Z1499,Z1499⟩,⟨(R Z2477 u64 64),(R Z6942 u7 7),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R Z3259 u128 128),(R Z7589 u94 94),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z811,Z5110,Z811,Z811⟩,⟨(R u4 Z1831 4),Z6122,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2700,Z7098,Z2700,Z2700⟩,⟨Z3589,(R Z7744 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1101,Z5414,Z1101,Z1101⟩,⟨Z2213,(R (R Z6600 u64 64) u128 128),Z2213,Z2213⟩,⟨(R u57 Z2920 57),Z7287,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4343 u91 91) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1338,Z5572,Z1338,Z1338⟩,⟨(R u42 (R u38 Z2353 38) 42),(R (R Z6868 u64 64) u128 128),(R u42 (R u38 Z2353 38) 42),(R u42 (R u38 Z2353 38) 42)⟩,⟨(R Z3074 u64 64),(R (R Z7485 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4688,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u23 Z1571 23),(R Z5845 u112 112),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2597,(R Z6975 u7 7),Z2597,Z2597⟩,⟨Z3357,(R (R Z7631 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z899,(R Z5172 u112 112),Z899,Z899⟩,⟨(R u117 Z1914 117),(R (R Z6232 u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2725 53),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3682,Z7772,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3880,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R u23 (R Z1154 u7 7) 23) u55 55),(R Z5479 u91 91),(R (R u23 (R Z1154 u7 7) 23) u55 55),(R (R u23 (R Z1154 u7 7) 23) u55 55)⟩,⟨Z2233,Z6674,Z2233,Z2233⟩,⟨(R u121 Z2939 121),Z7340,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4368 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1367,Z5792,Z1367,Z1367⟩,⟨(R u15 Z2408 15),(R Z6902 u7 7),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R Z3104 u128 128),Z7518,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u78 Z683 78),Z4722,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1689 65),Z5862,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2634 u55 55),(R Z7010 u7 7),(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3472,Z7675,Z3472,Z3472⟩⟩,⟨⟨(R Z966 u87 87),Z5191,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R (R u39 (R Z2002 u7 7) 39) u55 55),Z6354,(R (R u39 (R Z2002 u7 7) 39) u55 55),(R (R u39 (R Z2002 u7 7) 39) u55 55)⟩,⟨(R u117 Z2752 117),(R (R Z7171 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3726,(R (R Z7807 u64 64) u128 128),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4166,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1235,(R Z5496 u91 91),Z1235,Z1235⟩,⟨Z2261,(R Z6725 u7 7),Z2261,Z2261⟩,⟨(R u57 Z2955 57),Z7395,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4599,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1447,Z5813,Z1447,Z1447⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R Z6923 u7 7),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨(R Z3184 u64 64),(R (R Z7551 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u15 Z711 15),Z5085,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1765,Z6000,Z1765,Z1765⟩,⟨Z2672,Z7038,Z2672,Z2672⟩,⟨Z3547,Z7719,Z3547,Z3547⟩⟩,⟨⟨(R u68 Z1002 68),Z5336,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6454 u94 94),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u117 Z2786 117),Z7196,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3775,(R (R Z7836 u64 64) u128 128),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1069 117),(R Z5402 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u42 Z2151 42),(R Z6554 u94 94),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2901,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z256 78),Z4301,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1311,Z5560,Z1311,Z1311⟩,⟨Z2332,Z6824,Z2332,Z2332⟩,⟨(R u121 Z3026 121),Z7459,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4665 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1518,Z5833,Z1518,Z1518⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6946 u7 7),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3323,Z7597,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z845 65),Z5114,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1837 4),Z6140,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2705,(R (R Z7117 u64 64) u128 128),Z2705,Z2705⟩,⟨Z3595,(R Z7750 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3861,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1115,(R Z5422 u91 91),Z1115,Z1115⟩,⟨Z2217,Z6638,Z2217,Z2217⟩,⟨(R u57 Z2927 57),(R (R Z7292 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4352 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1346,Z5576,Z1346,Z1346⟩,⟨(R u42 Z2360 42),(R (R Z6877 u64 64) u128 128),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3086,Z7490,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z615 15),Z4698,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z5849 u112 112),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2601,(R (R (R Z6991 u7 7) u64 64) u128 128),Z2601,Z2601⟩,⟨Z3413,Z7640,Z3413,Z3413⟩⟩,⟨⟨Z908,(R Z5176 u112 112),Z908,Z908⟩,⟨(R u38 Z1937 38),(R (R Z6292 u64 64) u128 128),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u117 Z2738 117),Z7149,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3688,Z7784,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3884,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u23 Z1186 23),(R Z5484 u91 91),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z2237,(R (R Z6697 u64 64) u128 128),Z2237,Z2237⟩,⟨(R u121 Z2943 121),(R Z7359 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4398,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1415 u32 32),(R Z5796 u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u39 Z2412 39),(R (R Z6907 u7 7) u94 94),(R u39 Z2412 39),(R u39 Z2412 39)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7523 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4728,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1700 65),Z5866,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,(R (R (R Z7021 u7 7) u64 64) u128 128),Z2646,Z2646⟩,⟨Z3505,(R (R Z7686 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨Z970,(R Z5319 u91 91),Z970,Z970⟩,⟨(R u39 (R u38 Z2033 38) 39),Z6372,(R u39 (R u38 Z2033 38) 39),(R u39 (R u38 Z2033 38) 39)⟩,⟨(R u53 (R u38 Z2756 38) 53),(R Z7178 u94 94),(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩,⟨Z3735,Z7812,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4174,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1268 121),(R Z5500 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6736,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u121 Z2976 121),(R (R Z7410 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4622 u112 112),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1469,(R Z5817 u112 112),Z1469,Z1469⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z6928 u7 7),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z7560 u64 64) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z718 15),(R Z5093 u91 91),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1799,(R (R Z6026 u64 64) u128 128),Z1799,Z1799⟩,⟨Z2678,(R (R Z7067 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3568,Z7724,Z3568,Z3568⟩⟩,⟨⟨(R u68 Z1010 68),(R Z5383 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6477,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u117 Z2834 117),Z7200,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3782,(R (R Z7842 u64 64) u128 128),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,Z5406,Z1082,Z1082⟩,⟨(R u42 Z2161 42),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨Z2908,(R (R Z7264 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4306,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1322,Z5564,Z1322,Z1322⟩,⟨Z2344,(R (R Z6838 u64 64) u128 128),Z2344,Z2344⟩,⟨(R u121 Z3037 121),Z7474,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4670 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1553,Z5837,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z6958 u7 7) u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3335,Z7608,Z3335,Z3335⟩⟩,⟨⟨Z864,Z5163,Z864,Z864⟩,⟨(R u68 Z1853 68),Z6162,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2710,Z7123,Z2710,Z2710⟩,⟨Z3602,(R Z7759 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3868,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1125,(R Z5427 u91 91),Z1125,Z1125⟩,⟨Z2222,(R (R Z6652 u64 64) u128 128),Z2222,Z2222⟩,⟨(R u121 Z2931 121),Z7301,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4356 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1352,Z5580,Z1352,Z1352⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R Z6883 u64 64) u128 128),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3093,Z7501,Z3093,Z3093⟩⟩,⟨⟨(R u78 Z634 78),Z4706,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1649 96),Z5853,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2607,(R (R (R (R Z7000 u7 7) u64 64) u94 94) u128 128),Z2607,Z2607⟩,⟨Z3422,(R Z7647 u94 94),Z3422,Z3422⟩⟩,⟨⟨Z915,Z5180,Z915,Z915⟩,⟨(R u38 (R Z1946 u37 37) 38),Z6318,(R u38 (R Z1946 u37 37) 38),(R u38 (R Z1946 u37 37) 38)⟩,⟨(R u117 Z2742 117),Z7160,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3712,Z7789,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4126,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1219 96),(R (R Z5488 u91 91) u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2241,(R (R Z6706 u64 64) u128 128),Z2241,Z2241⟩,⟨(R u57 Z2947 57),Z7367,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4406,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1431 96),(R Z5800 u112 112),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u39 (R u15 Z2416 15) 39),(R Z6912 u7 7),(R u39 (R u15 Z2416 15) 39),(R u39 (R u15 Z2416 15) 39)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7529 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4732,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u42 (R u38 Z1723 38) 42),Z5870,(R u42 (R u38 Z1723 38) 42),(R u42 (R u38 Z1723 38) 42)⟩,⟨Z2661,(R (R (R Z7026 u7 7) u64 64) u128 128),Z2661,Z2661⟩,⟨Z3534,(R Z7693 u94 94),Z3534,Z3534⟩⟩,⟨⟨(R u4 Z980 4),(R Z5323 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u38 Z2042 38),(R Z6410 u94 94),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u53 Z2760 53),Z7184,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3741,(R (R Z7826 u64 64) u128 128),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4188,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1280 121),(R Z5504 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2293 u112 112),(R (R Z6763 u64 64) u128 128),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z2998 u106 106),Z7431,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z523,Z4639,Z523,Z523⟩,⟨Z1473,(R Z5821 u112 112),Z1473,Z1473⟩,⟨Z2459,(R Z6933 u7 7),Z2459,Z2459⟩,⟨(R (R Z3233 u55 55) u64 64),Z7567,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨(R u15 (R Z730 u7 7) 15),(R Z5098 u91 91),(R u15 (R Z730 u7 7) 15),(R u15 (R Z730 u7 7) 15)⟩,⟨Z1815,(R Z6042 u7 7),Z1815,Z1815⟩,⟨Z2689,Z7079,Z2689,Z2689⟩,⟨Z3575,(R (R Z7732 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨(R u68 Z1016 68),(R Z5390 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2123 121),(R (R Z6492 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2878,Z7207,Z2878,Z2878⟩,⟨Z3787,(R (R Z7847 u64 64) u128 128),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3837,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1090,Z5410,Z1090,Z1090⟩,⟨Z2195,Z6582,Z2195,Z2195⟩,⟨(R u57 Z2914 57),Z7279,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R Z4314 u91 91),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1334,(R Z5568 u112 112),Z1334,Z1334⟩,⟨Z2348,Z6851,Z2348,Z2348⟩,⟨Z3060,Z7479,Z3060,Z3060⟩⟩,⟨⟨(R u68 Z581 68),Z4680,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u23 (R u15 Z1567 15) 23),(R Z5841 u112 112),(R u23 (R u15 Z1567 15) 23),(R u23 (R u15 Z1567 15) 23)⟩,⟨Z2576,(R Z6966 u7 7),Z2576,Z2576⟩,⟨Z3351,Z7620,Z3351,Z3351⟩⟩,⟨⟨Z887,Z5168,Z887,Z887⟩,⟨(R u68 Z1860 68),Z6213,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2716,(R Z7128 u94 94),Z2716,Z2716⟩,⟨Z3674,(R (R (R Z7765 u64 64) u94 94) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3876,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u23 Z1130 23),(R (R Z5474 u91 91) u112 112),(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨Z2226,Z6662,Z2226,Z2226⟩,⟨(R u121 Z2935 121),Z7305,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4360 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1361,Z5584,Z1361,Z1361⟩,⟨Z2404,(R Z6895 u7 7),Z2404,Z2404⟩,⟨(R Z3100 u128 128),(R Z7512 u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z651 u79 79),Z4714,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5858,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2611,(R Z7005 u7 7),Z2611,Z2611⟩,⟨Z3465,(R (R Z7659 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u23 Z924 23),Z5184,(R u23 Z924 23),(R u23 Z924 23)⟩,⟨(R u39 Z1982 39),Z6338,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u117 Z2747 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3719,(R (R Z7796 u64 64) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4134,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1224,(R (R Z5492 u91 91) u112 112),Z1224,Z1224⟩,⟨Z2248,(R Z6714 u7 7),Z2248,Z2248⟩,⟨(R u57 Z2951 57),(R (R Z7387 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4416,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1436,Z5807,Z1436,Z1436⟩,⟨(R u15 Z2420 15),(R (R (R Z6916 u7 7) u64 64) u128 128),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R Z3180 u64 64),Z7536,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5080,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5970,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2666,(R (R (R Z7033 u7 7) u64 64) u128 128),Z2666,Z2666⟩,⟨Z3540,Z7708,Z3540,Z3540⟩⟩,⟨⟨(R u4 Z987 4),Z5331,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),Z6423,(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨(R u117 Z2780 117),Z7190,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3760,(R (R Z7832 u64 64) u128 128),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4286 u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1290,(R Z5508 u91 91),Z1290,Z1290⟩,⟨(R Z2316 u37 37),(R Z6796 u94 94),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨(R u57 Z3002 57),Z7441,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4651 u112 112),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1495 u94 94),Z5825,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2467,(R Z6937 u7 7),Z2467,Z2467⟩,⟨Z3255,(R (R Z7577 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨(R u15 Z767 15),Z5106,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u4 Z1822 4),(R (R (R Z6098 u7 7) u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2694,Z7091,Z2694,Z2694⟩,⟨Z3582,(R Z7737 u94 94),Z3582,Z3582⟩⟩,⟨⟨(R u53 Z1032 53),Z5394,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2131 u106 106),(R (R Z6529 u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z2883 u55 55) u64 64),(R (R Z7226 u64 64) u128 128),(R (R Z2883 u55 55) u64 64),(R (R Z2883 u55 55) u64 64)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3808,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1058 117),(R Z5399 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u42 Z2145 42),(R Z6546 u94 94),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2895,(R (R Z7247 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨Z225,Z4294,Z225,Z225⟩,⟨Z1302,Z5556,Z1302,Z1302⟩,⟨Z2322,Z6810,Z2322,Z2322⟩,⟨(R u57 Z3013 57),Z7453,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4662 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1505,Z5830,Z1505,Z1505⟩,⟨(R Z2478 u64 64),(R Z6943 u7 7),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R Z3260 u128 128),(R Z7590 u94 94),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z5111,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1833 4),Z6126,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2701,Z7099,Z2701,Z2701⟩,⟨Z3591,(R Z7745 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1103,Z5415,Z1103,Z1103⟩,⟨Z2214,(R (R Z6626 u64 64) u128 128),Z2214,Z2214⟩,⟨(R u57 Z2921 57),(R (R Z7289 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4344 u91 91) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1339 u94 94),Z5573,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u42 Z2354 42),Z6871,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R Z3075 u64 64),Z7486,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4690,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u15 Z1572 15),(R Z5846 u112 112),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2598,(R (R (R Z6981 u7 7) u64 64) u128 128),Z2598,Z2598⟩,⟨Z3373,(R (R Z7632 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z901,(R Z5173 u112 112),Z901,Z901⟩,⟨(R u117 Z1917 117),Z6274,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2732 53),Z7142,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3683,(R (R Z7781 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3881,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R u23 (R Z1155 u7 7) 23) u55 55),(R (R Z5481 u91 91) u112 112),(R (R u23 (R Z1155 u7 7) 23) u55 55),(R (R u23 (R Z1155 u7 7) 23) u55 55)⟩,⟨Z2234,Z6678,Z2234,Z2234⟩,⟨(R u121 Z2940 121),(R (R Z7342 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4388,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1394,Z5793,Z1394,Z1394⟩,⟨(R u39 Z2409 39),(R Z6904 u7 7),(R u39 Z2409 39),(R u39 Z2409 39)⟩,⟨Z3105,Z7520,Z3105,Z3105⟩⟩,⟨⟨(R u78 Z685 78),Z4723,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1692 65),Z5863,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2635 u55 55),(R Z7013 u7 7),(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3489,(R (R Z7677 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R Z967 u91 91),Z5192,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R (R u39 (R (R Z2003 u7 7) u37 37) 39) u55 55),Z6358,(R (R u39 (R (R Z2003 u7 7) u37 37) 39) u55 55),(R (R u39 (R (R Z2003 u7 7) u37 37) 39) u55 55)⟩,⟨Z2753,(R (R Z7172 u64 64) u128 128),Z2753,Z2753⟩,⟨Z3727,Z7808,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4168,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1239 57),(R Z5497 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2267,(R Z6728 u7 7),Z2267,Z2267⟩,⟨(R u57 (R u42 Z2956 42) 57),(R (R Z7396 u64 64) u128 128),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4600,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1450,Z5814,Z1450,Z1450⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z6924 u7 7),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨(R Z3205 u128 128),Z7554,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u15 Z712 15),Z5086,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u39 Z1771 39),Z6006,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨Z2673,Z7042,Z2673,Z2673⟩,⟨Z3550,Z7720,Z3550,Z3550⟩⟩,⟨⟨(R u68 Z1004 68),Z5337,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z6456 u94 94),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u117 Z2788 117),Z7197,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3776,Z7837,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1070 u87 87),Z5403,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u42 Z2154 42),(R Z6562 u94 94),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z2904,Z7257,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z262 78),Z4302,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1313,Z5561,Z1313,Z1313⟩,⟨Z2334,Z6827,Z2334,Z2334⟩,⟨(R u121 Z3027 121),(R (R Z7460 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4666 u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5834,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6949 u7 7) u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3324,Z7600,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z849 65),(R Z5158 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1838 4),Z6146,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2706,Z7119,Z2706,Z2706⟩,⟨Z3596,(R (R (R Z7753 u64 64) u94 94) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3862,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1118,(R Z5423 u91 91),Z1118,Z1118⟩,⟨Z2219,Z6646,Z2219,Z2219⟩,⟨(R u57 Z2928 57),Z7295,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4353 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1347,Z5577,Z1347,Z1347⟩,⟨(R u38 Z2362 38),Z6878,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3087,(R Z7491 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u78 Z631 78),Z4700,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 Z1637 96),(R Z5850 u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2602,(R (R Z6995 u7 7) u94 94),Z2602,Z2602⟩,⟨Z3415,Z7641,Z3415,Z3415⟩⟩,⟨⟨Z911,(R Z5177 u112 112),Z911,Z911⟩,⟨(R u38 Z1939 38),Z6294,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u117 Z2739 117),Z7150,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3707,Z7785,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3885,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u23 Z1189 23),(R Z5485 u91 91),(R u23 Z1189 23),(R u23 Z1189 23)⟩,⟨Z2238,(R (R Z6698 u64 64) u128 128),Z2238,Z2238⟩,⟨(R u121 Z2944 121),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4400,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1417 u32 32),(R Z5797 u112 112),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2413,(R Z6908 u7 7),Z2413,Z2413⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7525 u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4729,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1703 65),Z5867,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,(R Z7022 u7 7),Z2649,Z2649⟩,⟨Z3527,(R (R Z7687 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5320 u91 91) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u39 Z2035 39),Z6394,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u53 Z2757 53),Z7179,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3737,(R (R Z7814 u64 64) u128 128),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z175,Z4178,Z175,Z175⟩,⟨(R u121 Z1270 121),(R Z5501 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6740,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u121 Z2977 121),Z7414,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4624 u112 112),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1470,(R Z5818 u112 112),Z1470,Z1470⟩,⟨Z2455,(R Z6929 u7 7),Z2455,Z2455⟩,⟨(R Z3209 u94 94),(R (R Z7563 u64 64) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u15 Z721 15),(R Z5094 u91 91),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1805,(R (R Z6028 u64 64) u128 128),Z1805,Z1805⟩,⟨Z2680,Z7071,Z2680,Z2680⟩,⟨Z3570,(R (R Z7726 u64 64) u128 128),Z3570,Z3570⟩⟩,⟨⟨(R u68 Z1012 68),Z5386,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 Z2095 57),Z6486,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2843 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3783,Z7843,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3832,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1084,Z5407,Z1084,Z1084⟩,⟨(R u42 Z2162 42),Z6570,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R Z2909 u128 128),Z7268,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4308,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1328,Z5565,Z1328,Z1328⟩,⟨Z2345,(R Z6839 u94 94),Z2345,Z2345⟩,⟨(R u121 Z3039 121),Z7475,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4672 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u23 Z1564 23),(R Z5838 u112 112),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6962 u7 7),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3337,(R (R Z7617 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z879,(R Z5165 u112 112),Z879,Z879⟩,⟨(R u68 Z1854 68),(R (R Z6166 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2713,Z7124,Z2713,Z2713⟩,⟨Z3620,(R Z7760 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3873,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1126 u94 94),(R Z5428 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2223,Z6653,Z2223,Z2223⟩,⟨(R u121 Z2932 121),Z7302,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4357 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1353,Z5581,Z1353,Z1353⟩,⟨Z2401,(R Z6884 u7 7),Z2401,Z2401⟩,⟨Z3094,Z7507,Z3094,Z3094⟩⟩,⟨⟨(R u78 Z635 78),Z4708,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5855,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2608,(R Z7001 u7 7),Z2608,Z2608⟩,⟨Z3424,(R Z7649 u94 94),Z3424,Z3424⟩⟩,⟨⟨Z916,Z5181,Z916,Z916⟩,⟨(R u38 (R Z1947 u37 37) 38),Z6326,(R u38 (R Z1947 u37 37) 38),(R u38 (R Z1947 u37 37) 38)⟩,⟨(R u117 Z2743 117),Z7161,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3713,(R (R Z7790 u64 64) u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4128,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1221,(R (R Z5489 u91 91) u112 112),Z1221,Z1221⟩,⟨Z2242,(R (R Z6708 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u57 Z2948 57),(R (R Z7369 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4408,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1432 96),(R Z5801 u112 112),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u15 Z2417 15),(R Z6913 u7 7),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5073 u91 91),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u42 Z1726 42),Z5871,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2662,(R Z7028 u7 7),Z2662,Z2662⟩,⟨Z3536,(R (R (R Z7696 u64 64) u94 94) u128 128),Z3536,Z3536⟩⟩,⟨⟨(R u4 Z982 4),(R Z5324 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u38 Z2044 38),Z6414,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u53 (R u38 Z2761 38) 53),Z7185,(R u53 (R u38 Z2761 38) 53),(R u53 (R u38 Z2761 38) 53)⟩,⟨Z3756,Z7827,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4254 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1282 u91 91),(R Z5505 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2294 u106 106) u112 112),(R (R Z6778 u64 64) u128 128),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z2999,(R (R Z7433 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4642,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1484,(R Z5822 u112 112),Z1484,Z1484⟩,⟨Z2461,(R Z6934 u7 7),Z2461,Z2461⟩,⟨(R Z3234 u64 64),Z7569,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u15 (R Z731 u7 7) 15),(R Z5099 u91 91),(R u15 (R Z731 u7 7) 15),(R u15 (R Z731 u7 7) 15)⟩,⟨(R Z1816 u103 103),(R Z6077 u7 7),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2690,(R (R Z7081 u64 64) u128 128),Z2690,Z2690⟩,⟨Z3577,(R Z7733 u94 94),Z3577,Z3577⟩⟩,⟨⟨Z1018,Z5391,Z1018,Z1018⟩,⟨(R u121 Z2125 121),(R Z6494 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2880 u55 55) u64 64),(R (R Z7214 u64 64) u128 128),(R (R Z2880 u55 55) u64 64),(R (R Z2880 u55 55) u64 64)⟩,⟨Z3789,(R (R Z7848 u64 64) u128 128),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3839,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1093,Z5411,Z1093,Z1093⟩,⟨Z2198,Z6585,Z2198,Z2198⟩,⟨(R u57 Z2916 57),Z7280,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z334,(R Z4316 u91 91),Z334,Z334⟩,⟨(R Z1335 u94 94),(R Z5569 u112 112),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u42 Z2349 42),(R (R Z6855 u64 64) u128 128),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3068,Z7480,Z3068,Z3068⟩⟩,⟨⟨(R u68 Z583 68),Z4682,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u23 Z1568 23),(R Z5842 u112 112),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2581,(R Z6968 u7 7),Z2581,Z2581⟩,⟨Z3352,(R (R Z7622 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z888,Z5169,Z888,Z888⟩,⟨(R u68 Z1862 68),Z6218,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2717,(R Z7131 u94 94),Z2717,Z2717⟩,⟨Z3675,(R (R (R Z7767 u64 64) u94 94) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3877,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u23 Z1134 23),(R Z5475 u91 91),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z2228,(R (R Z6669 u64 64) u128 128),Z2228,Z2228⟩,⟨(R u121 Z2936 121),(R (R Z7306 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4362 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1363,Z5585,Z1363,Z1363⟩,⟨(R u15 Z2405 15),(R Z6898 u7 7),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3101 u128 128),Z7513,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u78 Z679 78),Z4718,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5859,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2613,(R Z7006 u7 7),Z2613,Z2613⟩,⟨Z3467,Z7661,Z3467,Z3467⟩⟩,⟨⟨(R u23 Z935 23),Z5186,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R (R u39 (R Z1998 u37 37) 39) u55 55),Z6342,(R (R u39 (R Z1998 u37 37) 39) u55 55),(R (R u39 (R Z1998 u37 37) 39) u55 55)⟩,⟨(R u117 Z2748 117),Z7167,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3721,Z7803,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4158,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 Z1226 96),(R (R Z5493 u91 91) u112 112),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u42 Z2254 42),(R Z6716 u7 7),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R (R Z7391 u64 64) u128 128),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨Z436,Z4418,Z436,Z436⟩,⟨(R u96 Z1438 96),Z5809,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u39 (R u15 Z2421 15) 39),(R Z6917 u7 7),(R u39 (R u15 Z2421 15) 39),(R u39 (R u15 Z2421 15) 39)⟩,⟨(R Z3181 u64 64),(R (R Z7538 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u15 Z706 15),(R Z5081 u112 112),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1762 u106 106),Z5974,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2667,(R Z7034 u7 7),Z2667,Z2667⟩,⟨Z3542,(R (R Z7711 u64 64) u128 128),Z3542,Z3542⟩⟩,⟨⟨(R u4 Z989 4),Z5332,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),Z6431,(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R u117 Z2781 117),Z7191,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3761,Z7833,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4288 u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1291,(R Z5552 u112 112),Z1291,Z1291⟩,⟨Z2318,Z6801,Z2318,Z2318⟩,⟨(R u57 Z3003 57),(R (R Z7443 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4652 u112 112),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1496 u94 94),Z5826,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2469,(R Z6938 u7 7),Z2469,Z2469⟩,⟨Z3256,Z7586,Z3256,Z3256⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5107,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1825 4),(R (R (R Z6100 u7 7) u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2695,Z7093,Z2695,Z2695⟩,⟨Z3583,(R Z7738 u94 94),Z3583,Z3583⟩⟩,⟨⟨(R u53 (R u23 Z1036 23) 53),Z5395,(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨(R u42 Z2137 42),(R (R Z6530 u64 64) u128 128),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R (R Z2884 u55 55) u64 64),Z7232,(R (R Z2884 u55 55) u64 64),(R (R Z2884 u55 55) u64 64)⟩,Z3801⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40217 ok40217)
