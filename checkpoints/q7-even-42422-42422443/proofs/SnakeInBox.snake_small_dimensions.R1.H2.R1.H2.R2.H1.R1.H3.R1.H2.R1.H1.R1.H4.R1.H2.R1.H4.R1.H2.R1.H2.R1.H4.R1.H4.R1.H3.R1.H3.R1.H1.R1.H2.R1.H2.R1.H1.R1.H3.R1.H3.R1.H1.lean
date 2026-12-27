import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s37812 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260687) (lf 7969930291925018607676) (lf 90117)) (node (lf 88858040197222780681601030) (lf 138552827486294) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630151012419) (lf 1008905279020384308) (lf 56630151012419) (lf 56630151012419)) (node (lf 1859747) (lf 118753900347480) (lf 1859747) (lf 1859747))) (node (node (lf 1646745) (lf 3293509) (lf 1646745) (lf 1646745)) (node (lf 34637904994343) (lf 927840484519739420) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306155323589) (lf 1026932871938015286) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063144) (lf 8560036925811680657422) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1812111379) (lf 3408241) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337364) (lf 138553900974108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8855378520966094717072) (lf 9150593969139103825978) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577312605488510992464) (lf 9932881940) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 51129237069837) (lf 837765197128482862) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548475) (lf 138553498779744) (lf 1548475) (lf 1548475)) (node (lf 123709622509721) (lf 1135033564296691798) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783975) (lf 114359947362336) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597575) (lf 3277083) (lf 114361960628286) (lf 1597575)) (node (lf 3825541157) (lf 1035953267547095140) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 8486421107193269551156) (lf 1646665) (lf 1646665)) (node (lf 9003074083391570215076) (lf 82472767504396) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 42333143932939) (lf 3342673) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403384938639) (lf 131948911968284) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232238784527) (lf 138552827101238) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941731) (lf 120955809267726) (lf 1941731) (lf 1941731))) (node (node (lf 98966046916740) (lf 3473785) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002839869819446395028) (lf 98966650142772) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6241804309) (lf 8486430127586663841868) (lf 6241804309) (lf 6241804309)) (node (lf 958547) (lf 118757322850326) (lf 958547) (lf 958547))) (node (node (lf 87971601760398) (lf 1116991672560844852) (lf 87971601760398) (lf 87971601760398)) (node (lf 17114325179) (lf 7896017207143898185774) (lf 17114325179) (lf 17114325179)) (node (lf 1810525) (lf 9371981940512506298464) (lf 1810525) (lf 1810525)) (node (lf 136905641107641) (lf 11006623780) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1613957) (lf 3457327) (lf 114362497499206) (lf 1613957)) (node (lf 3959808043) (lf 138554572333168) (lf 3959808043) (lf 3959808043)) (node (lf 14564270277) (lf 9150548929844295155764) (lf 14564270277) (lf 14564270277)) (node (lf 9076843046387410583718) (lf 91268860657676) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 96217938911371) (lf 3342681) (lf 96217938911371) (lf 96217938911371)) (node (lf 16174686383) (lf 1008918473160097820) (lf 16174686383) (lf 16174686383)) (node (lf 1071971074416623758) (lf 1144040757645852726) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16175177933) (lf 7010501419716539875348) (lf 16175177933) (lf 16175177933))) (node (node (lf 1677910037) (lf 10603429895) (lf 1677910037) (lf 1677910037)) (node (lf 66524279136309) (lf 131951999451190) (lf 66524279136309) (lf 66524279136309)) (node (lf 48934106488855) (lf 9150666036628746534988) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 990895278289027098) (lf 1859795) (lf 1859795))) (node (node (lf 10805829777) (lf 139646903238710) (lf 10805829777) (lf 10805829777)) (node (lf 12685090977) (lf 9150422825756193669166) (lf 12685090977) (lf 12685090977)) (node (lf 12913288357932668993614) (lf 1135039062928654438) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 1139544861982818492) (lf 103365904662576) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 598033) (lf 3522871) (lf 14764720220) (lf 598033)) (node (lf 12684976269) (lf 123155906297884) (lf 12684976269) (lf 12684976269)) (node (lf 1663115) (lf 9150666023434607001652) (lf 1663115) (lf 1663115)) (node (lf 132506789404901) (lf 118756651761676) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5435957261) (lf 3506533) (lf 5435957261) (lf 5435957261)) (node (lf 92484965266054652776169490) (lf 1117010363385823260) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 123709085573325) (lf 8412643141396086767674) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523735119) (lf 846758100114833428) (lf 8523735119) (lf 8523735119))) (node (node (lf 14563877013) (lf 16911663109) (lf 14563877013) (lf 14563877013)) (node (lf 34638710399027) (lf 1117004868378099788) (lf 34638710399027) (lf 34638710399027)) (node (lf 1108004270019068054) (lf 1135033563759820878) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16443547829) (lf 91270202834976) (lf 16443547829) (lf 16443547829))) (node (node (lf 55528894275619) (lf 138552155930631) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161600707) (lf 8412724199592309817390) (lf 14161600707) (lf 14161600707)) (node (lf 12986944727638820388896) (lf 10738229280) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3547567) (lf 104465953177656) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3227925) (lf 8560262131081817030716) (lf 155659)) (node (lf 127005338443943) (lf 1026943867054456839) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 1144013269854765108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280612) (lf 14764761180) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1006739467) (lf 3342663) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 1035926877187244060) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793800333) (lf 963883575726948406) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150666052578913616040) (lf 8560081961807954444302) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5570256915) (lf 3506545) (lf 5570256915) (lf 5570256915)) (node (lf 101716973740197) (lf 1144046255204073500) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 1135032462905999418) (lf 1728595) (lf 1728595)) (node (lf 13577312605488242360368) (lf 90170020102166) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 51129505521685) (lf 1080959577006932014) (lf 51129505521685) (lf 51129505521685)) (node (lf 16980091067) (lf 138553767215204) (lf 16980091067) (lf 16980091067)) (node (lf 136904298930329) (lf 9372026971011221946454) (lf 136904298930329) (lf 136904298930329)) (node (lf 2039929) (lf 10738188320) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335443) (lf 3277089) (lf 118760007204926) (lf 1335443)) (node (lf 7046897705) (lf 138553767026788) (lf 7046897705) (lf 7046897705)) (node (lf 7047028807) (lf 9371864822732938641460) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798886) (lf 990868890009681932) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9887797105876965343236) (lf 3473749) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781442908838841073806) (lf 918836583665713180) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929465358) (lf 1080987063388209206) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958091) (lf 82473304375316) (lf 1958091) (lf 1958091))) (node (node (lf 10256632912558071889926) (lf 3219847) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 31339772796951) (lf 1008905283181477940) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973254165) (lf 8855401037858544992332) (lf 5973254165) (lf 5973254165)) (node (lf 974899) (lf 846764694902669338) (lf 974899) (lf 974899))) (node (node (lf 104464276177038) (lf 1144013270325116980) (lf 104464276177038) (lf 104464276177038)) (node (lf 105015911243935) (lf 9371756733043346669614) (lf 105015911243935) (lf 105015911243935)) (node (lf 6241755165) (lf 1135043460572577888) (lf 6241755165) (lf 6241755165)) (node (lf 1121531563521802424) (lf 101166210285606) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 581639) (lf 3309873) (lf 13288325190) (lf 581639)) (node (lf 1400995) (lf 138555109204088) (lf 1400995) (lf 1400995)) (node (lf 15638143177) (lf 8855446060660679245876) (lf 15638143177) (lf 15638143177)) (node (lf 66527500755045) (lf 101164465455116) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 6420178585566483398790) (lf 3318163) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16174686383) (lf 138552155930652) (lf 16174686383) (lf 16174686383)) (node (lf 62127843434573) (lf 1144050653250650166) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941733) (lf 90169885884436) (lf 1941733) (lf 1941733))) (node (node (lf 2214797333) (lf 98964972404764) (lf 2214797333) (lf 2214797333)) (node (lf 11511025036863824265240) (lf 918836589168787514) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 65427317907479) (lf 9372062994310682837068) (lf 65427317907479) (lf 65427317907479)) (node (lf 2007157) (lf 12751192090) (lf 2007157) (lf 2007157))) (node (node (lf 15100813457) (lf 1008908580172857402) (lf 15100813457) (lf 15100813457)) (node (lf 104466222612656) (lf 8265060175009817395246) (lf 104466222612656) (lf 104466222612656)) (node (lf 53332690051153) (lf 1144052859253276774) (lf 53332690051153) (lf 53332690051153)) (node (lf 14093884496544902398014) (lf 108863462883376) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1187975) (lf 3309881) (lf 1187975) (lf 1187975)) (node (lf 15906349233) (lf 136350046027804) (lf 15906349233) (lf 15906349233)) (node (lf 51132727140365) (lf 9372062981116543303732) (lf 51132727140365) (lf 51132727140365)) (node (lf 132506789404873) (lf 5903624714399380570126) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956877) (lf 3424615) (lf 9731956877) (lf 9731956877)) (node (lf 12550824099) (lf 1035951066443415580) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353743) (lf 1135020368277913658) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114734831) (lf 8117423157731438084116) (lf 17114734831) (lf 17114734831))) (node (node (lf 32437539397651) (lf 139646903238684) (lf 32437539397651) (lf 32437539397651)) (node (lf 94905178124558541550665770) (lf 1008919576832639054) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777753) (lf 9372026966613175435342) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 101165807632416) (lf 8121147495) (lf 8121147495))) (node (node (lf 12148056227) (lf 1008919575289135182) (lf 12148056227) (lf 12148056227)) (node (lf 6778593349) (lf 9371954891426951331886) (lf 6778593349) (lf 6778593349)) (node (lf 123709622460577) (lf 11812167728) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227913) (lf 114361557975096) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548899) (lf 3211543) (lf 1044938474623057980) (lf 548899)) (node (lf 1035920284480454790) (lf 1080987064931844192) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 118211393151171) (lf 8486340042399976734772) (lf 118211393151171) (lf 118211393151171)) (node (lf 134705812644005) (lf 78074720927756) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 5033385995) (lf 3457357) (lf 5033385995) (lf 5033385995)) (node (lf 97318524510351) (lf 1144013269854748700) (lf 97318524510351) (lf 97318524510351)) (node (lf 8117504253868195217548) (lf 1117005965339246646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909411) (lf 8560136005003482988558) (lf 909411) (lf 909411))) (node (node (lf 12013723795) (lf 3473779) (lf 12013723795) (lf 12013723795)) (node (lf 134702859493557) (lf 810743601041932334) (lf 134702859493557) (lf 134702859493557)) (node (lf 1761491) (lf 1135033562417643578) (lf 1761491) (lf 1761491)) (node (lf 132506789224625) (lf 6936804516513626652694) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 33537050976269) (lf 138550143131694) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091061) (lf 138553901432934) (lf 16980091061) (lf 16980091061)) (node (lf 1117012018962432152) (lf 8486529217773582450784) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 13872496543863466033208) (lf 7010591500505180471332) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1089541) (lf 3260709) (lf 127556100358206) (lf 1089541)) (node (lf 15637749927) (lf 1080990363332509798) (lf 15637749927) (lf 15637749927)) (node (lf 5973352521) (lf 8855364995867386429492) (lf 5973352521) (lf 5973352521)) (node (lf 135805324288199) (lf 6936696424625011425292) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 918813498284261508) (lf 3408215) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450033) (lf 1026922976333217820) (lf 1450033) (lf 1450033)) (node (lf 114912858267791) (lf 1035953265466703926) (lf 114912858267791) (lf 114912858267791)) (node (lf 1663147) (lf 1044916484389945364) (lf 1663147) (lf 1663147))) (node (node (lf 10256777044238822162438) (lf 3408255) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638307680279) (lf 1144013272002838580) (lf 34638307680279) (lf 34638307680279)) (node (lf 12544200349672228290580) (lf 9150593979034708475980) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 111830139851395718072385586) (lf 87967238717466) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1297054836503805968) (lf 125353251864630) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1144019321196232862) (lf 1080959575597170734) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 139103322218701) (lf 1135033565236215908) (lf 139103322218701) (lf 139103322218701)) (node (lf 1040507) (lf 108862791794726) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1630343) (lf 3424565) (lf 120960238452816) (lf 1630343)) (node (lf 12550791339) (lf 139654889267326) (lf 12550791339) (lf 12550791339)) (node (lf 13893214411) (lf 8486529193584326639668) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642341) (lf 8117423153333391573004) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7600842271574514024582) (lf 3440993) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1450129) (lf 1080977167783411740) (lf 1450129) (lf 1450129)) (node (lf 62127843418185) (lf 8265060181606887161914) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 96766955749396) (lf 1957999) (lf 1957999))) (node (node (lf 5972959257) (lf 117656804573212) (lf 5972959257) (lf 5972959257)) (node (lf 11511308765289616048152) (lf 1026922980225876026) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 119311441748119) (lf 1135024767666667598) (lf 119311441748119) (lf 119311441748119)) (node (lf 958565) (lf 13959299098) (lf 958565) (lf 958565))) (node (node (lf 3422904355) (lf 1080966174076698682) (lf 3422904355) (lf 3422904355)) (node (lf 103366442483872) (lf 9150512897748741242926) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332689952801) (lf 1144052860461236344) (lf 53332689952801) (lf 53332689952801)) (node (lf 140204243271870) (lf 120958090969136) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1187973) (lf 3473723) (lf 1187973) (lf 1187973)) (node (lf 15906349197) (lf 837765192095219740) (lf 15906349197) (lf 15906349197)) (node (lf 100344827939109294114947084) (lf 1008908577555300406) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803301) (lf 1044913185855062030) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10805715085) (lf 3211625) (lf 10805715085) (lf 10805715085)) (node (lf 31339638579237) (lf 1144037459110920220) (lf 31339638579237) (lf 31339638579237)) (node (lf 132505178579145) (lf 8486466146488078221370) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040911055) (lf 107762072190996) (lf 16040911055) (lf 16040911055))) (node (node (lf 18143888236565) (lf 102265185689658) (lf 18143888236565) (lf 18143888236565)) (node (lf 855787295844221098) (lf 1144027565653999694) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510288969) (lf 8412724221582542372950) (lf 6510288969) (lf 6510288969)) (node (lf 8523800663) (lf 8560136014899087638560) (lf 8523800663) (lf 8523800663))) (node (node (lf 15369314469) (lf 138552290631758) (lf 15369314469) (lf 15369314469)) (node (lf 125907571876035) (lf 1135033561612337198) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709823778976) (lf 12617474108) (lf 123709823778976) (lf 123709823778976)) (node (lf 3178765) (lf 12348801080) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335429) (lf 3326231) (lf 107764890763326) (lf 1335429)) (node (lf 2751782949) (lf 1117015861950873696) (lf 2751782949) (lf 2751782949)) (node (lf 8486430125394151096454) (lf 7600977391653600460852) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041039229124) (lf 6936642381429482881036) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11476787339) (lf 3490127) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155279) (lf 117653515976732) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898083468) (lf 1026938369496236086) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811051) (lf 107761669537806) (lf 811051) (lf 811051))) (node (node (lf 3557007381) (lf 3375481) (lf 3557007381) (lf 3557007381)) (node (lf 134702322458773) (lf 1080959578684653614) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728659) (lf 1135043458022441018) (lf 1728659) (lf 1728659)) (node (lf 1085498367919390896) (lf 104463671476246) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 88521357582479) (lf 1026919680013271092) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216705583) (lf 138555109392504) (lf 69823216705583) (lf 69823216705583)) (node (lf 1802450) (lf 9371972933313251541088) (lf 1802450) (lf 1802450)) (node (lf 136905775456441) (lf 104464611000356) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 565253) (lf 3260711) (lf 118760409858116) (lf 565253)) (node (lf 12416589993) (lf 138553901244518) (lf 12416589993) (lf 12416589993)) (node (lf 14027399367) (lf 8265105214304626065460) (lf 14027399367) (lf 14027399367)) (node (lf 135805189808295) (lf 87970325725196) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9961593105863934074886) (lf 3178841) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11216124826914795094032) (lf 138550947823644) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1071971074416656582) (lf 1144039658134208566) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7584194637) (lf 7674566191972782178324) (lf 7584194637) (lf 7584194637))) (node (node (lf 711652314142883974) (lf 3539327) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 93696104730989123407757334) (lf 117658348077110) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308438262711091220) (lf 9371972922318135263308) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 2007219) (lf 11811553306) (lf 2007219) (lf 2007219))) (node (node (lf 1297089471455625232) (lf 16911876101) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12819308721) (lf 7600896323561772761134) (lf 12819308721) (lf 12819308721)) (node (lf 69825498701903) (lf 1135043460841013348) (lf 69825498701903) (lf 69825498701903)) (node (lf 139104597410012) (lf 11140841510) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 598023) (lf 3359031) (lf 120960775323736) (lf 598023)) (node (lf 11879669925) (lf 102265185058844) (lf 11879669925) (lf 11879669925)) (node (lf 13893198019) (lf 9371972909123995729972) (lf 13893198019) (lf 13893198019)) (node (lf 66528037642281) (lf 8560172032700990390284) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3288473615) (lf 3375461) (lf 3288473615) (lf 3288473615)) (node (lf 1466419) (lf 1008923970718318620) (lf 1466419) (lf 1466419)) (node (lf 101553310987325458780586000) (lf 1135019268766269498) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584210991) (lf 7010609506107596963860) (lf 7584210991) (lf 7584210991))) (node (node (lf 12416393367) (lf 131950321729564) (lf 12416393367) (lf 12416393367)) (node (lf 16711622825) (lf 138550948642874) (lf 16711622825) (lf 16711622825)) (node (lf 118211661586583) (lf 9371954909019137376334) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114405) (lf 14764703770) (lf 16712114405) (lf 16712114405))) (node (node (lf 11476983971) (lf 138550948454458) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 8855401021365870575662) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 846758100450377748) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162371) (lf 8117414170323392626744) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1253521) (lf 3547567) (lf 1253521) (lf 1253521)) (node (lf 1062952877965000844) (lf 1144009971319816220) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 114912724082829) (lf 138550947823670) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835899561) (lf 87970459942926) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14027071633) (lf 3457387) (lf 14027071633) (lf 14027071633)) (node (lf 31339638464533) (lf 138553766739996) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353737) (lf 9371909862027747311674) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040714415) (lf 972858889681436692) (lf 16040714415) (lf 16040714415))) (node (node (lf 15944730714125) (lf 136350046150776) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155454634) (lf 1144031963700510806) (lf 104466155454634) (lf 104466155454634)) (node (lf 8120901657) (lf 9371954913417183887446) (lf 8120901657) (lf 8120901657)) (node (lf 7986667575) (lf 107762877497376) (lf 7986667575) (lf 7986667575))) (node (node (lf 1368103) (lf 1080981567239487574) (lf 1368103) (lf 1368103)) (node (lf 1026932878448541828) (lf 9372062977818008420398) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 843875) (lf 13154148420) (lf 843875) (lf 843875)) (node (lf 3326221) (lf 104466221613116) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 155653) (lf 3326223) (lf 936852082894962748) (lf 155653)) (node (lf 88859811084653856798556166) (lf 138552827101191) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687948871) (lf 1035926877187260468) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 14496325720) (lf 1876069) (lf 1876069))) (node (node (lf 1646761) (lf 3162439) (lf 1646761) (lf 1646761)) (node (lf 26941189316623) (lf 963869282075574300) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 1080976068271767606) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855486620552901755048) (lf 91268994875406) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1812127763) (lf 3441009) (lf 1812127763) (lf 1812127763)) (node (lf 93091568007182266614972436) (lf 1144040757645852700) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8855446076609906966672) (lf 1135030263882711098) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312605488510992432) (lf 127553281785876) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 51131384569883) (lf 963865986829303854) (lf 51131384569883) (lf 51131384569883)) (node (lf 16980091067) (lf 1144037461258649696) (lf 16980091067) (lf 16980091067)) (node (lf 136903762043081) (lf 9371981935014948159574) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114783959) (lf 118757993938976) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1204363) (lf 3178785) (lf 8117540274411494113342) (lf 1204363)) (node (lf 7046766629) (lf 1117018060839911524) (lf 7046766629) (lf 7046766629)) (node (lf 4899528773) (lf 8855355988668131672116) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 720652908340920332) (lf 1892455) (lf 1892455))) (node (node (lf 42333143965709) (lf 3375445) (lf 42333143965709) (lf 42333143965709)) (node (lf 131404458745999) (lf 136347495350300) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232104501263) (lf 1144031961552699446) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941707) (lf 9530228750) (lf 1941707) (lf 1941707))) (node (node (lf 98966248267908) (lf 3506553) (lf 98966248267908) (lf 98966248267908)) (node (lf 9002857884217955877012) (lf 837768497341087796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5570600981) (lf 9150512914241415659596) (lf 5570600981) (lf 5570600981)) (node (lf 958515) (lf 120956346138646) (lf 958515) (lf 958515))) (node (node (lf 104464343359638) (lf 1116991671687872519) (lf 104464343359638) (lf 104464343359638)) (node (lf 12819226783) (lf 8264952088618760306734) (lf 12819226783) (lf 12819226783)) (node (lf 6510321741) (lf 9150666047623862812768) (lf 6510321741) (lf 6510321741)) (node (lf 136904835801273) (lf 6936768496512700645414) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 122887) (lf 3522863) (lf 972886377472131142) (lf 122887)) (node (lf 3959775267) (lf 1144046255673950320) (lf 3959775267) (lf 3959775267)) (node (lf 15638012101) (lf 1135024765921837108) (lf 15638012101) (lf 15638012101)) (node (lf 9076870067985174806694) (lf 7231916387398939181068) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 113810124955787) (lf 3162463) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879702697) (lf 1026932871938015260) (lf 11879702697) (lf 11879702697)) (node (lf 1071970524325265550) (lf 138554572144694) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1974509) (lf 7231862348601457147924) (lf 1974509) (lf 1974509))) (node (node (lf 2214797335) (lf 10604306460) (lf 2214797335) (lf 2214797335)) (node (lf 66524279136297) (lf 136350046027830) (lf 66524279136297) (lf 66524279136297)) (node (lf 52232641470487) (lf 1135039061183823948) (lf 52232641470487) (lf 52232641470487)) (node (lf 1859763) (lf 103360401735706) (lf 1859763) (lf 1859763))) (node (node (lf 123705863954577) (lf 1008908577555300357) (lf 123705863954577) (lf 123705863954577)) (node (lf 12685025441) (lf 1135009372356165678) (lf 12685025441) (lf 12685025441)) (node (lf 1576329145188270158) (lf 9372026979807314968678) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 2089087) (lf 855780692532379696) (lf 2089087) (lf 2089087)))) (node (node (node (lf 598041) (lf 3211577) (lf 127558113624156) (lf 598041)) (node (lf 11879620749) (lf 125354929586204) (lf 11879620749) (lf 11879620749)) (node (lf 1679437) (lf 1135039059573211188) (lf 1679437) (lf 1679437)) (node (lf 136904835916005) (lf 120955675049996) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288604689) (lf 3539301) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 138552827101212) (lf 12550840499) (lf 12550840499)) (node (lf 132505178595533) (lf 8486430117691059191866) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523735087) (lf 8560136008302017871892) (lf 8523735087) (lf 8523735087))) (node (node (lf 12416458905) (lf 16912523292) (lf 12416458905) (lf 12416458905)) (node (lf 34638710399003) (lf 138552156602444) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076770979996205891734) (lf 9371981930616901648462) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135043461982748852) (lf 6936768493214165762080) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10773132748219717271556) (lf 138552156414028) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8338874188302428700867) (lf 8855446057362144362542) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890961617) (lf 15235022880) (lf 123709890961617) (lf 123709890961617)) (node (lf 3383707) (lf 107764488110136) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286731) (lf 3277077) (lf 118759872987196) (lf 286731)) (node (lf 127005338427555) (lf 1026943869403299936) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821735768226848774) (lf 7600896326860307644468) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076771388835266596) (lf 1859678) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1812045835) (lf 3375437) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122169870) (lf 1080962874132037660) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886822541) (lf 1008919572671742006) (lf 130305886822541) (lf 130305886822541)) (node (lf 909421) (lf 96766553096206) (lf 909421) (lf 909421))) (node (node (lf 10134659219) (lf 3359091) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 138555109081116) (lf 101716973740181) (lf 101716973740181)) (node (lf 712787) (lf 9371972912422530613306) (lf 712787) (lf 712787)) (node (lf 13577312604388730732592) (lf 6936723451720333836310) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 33537319477261) (lf 1116988374025961518) (lf 33537319477261) (lf 33537319477261)) (node (lf 1548469) (lf 1144039660281905252) (lf 1548469) (lf 1548469)) (node (lf 1117015867454570696) (lf 1135043459901489238) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 66527500640313) (lf 127554087092256) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1597587) (lf 3326241) (lf 990896377935134782) (lf 1597587)) (node (lf 11342766245) (lf 1144039658604183652) (lf 11342766245) (lf 11342766245)) (node (lf 5436416069) (lf 7896134304032744914996) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563297027211302) (lf 1044912086343434252) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9887797112474236461060) (lf 3490133) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 8781505959783715651726) (lf 927843783054671900) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858300615) (lf 1117015860944044086) (lf 114912858300615) (lf 114912858300615)) (node (lf 1958059) (lf 720657306387431444) (lf 1958059) (lf 1958059))) (node (node (lf 10256777027746147745798) (lf 3416479) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638441930791) (lf 1026919681690992692) (lf 34638441930791) (lf 34638441930791)) (node (lf 7852466197) (lf 1135024767532449868) (lf 7852466197) (lf 7852466197)) (node (lf 811091) (lf 936836688792256538) (lf 811091) (lf 811091))) (node (node (lf 1318945) (lf 112155286749189) (lf 1318945) (lf 1318945)) (node (lf 140200551866543) (lf 927837185984872494) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101305037) (lf 9372063005305799114848) (lf 15101305037) (lf 15101305037)) (node (lf 9187586568371679461560) (lf 7010609516003201613862) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1171591) (lf 3309875) (lf 127556637229126) (lf 1171591)) (node (lf 1532075) (lf 1144050653720461432) (lf 1532075) (lf 1532075)) (node (lf 1663051) (lf 9150593965840568942644) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 8117414146134136815628) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7600770206283894702214) (lf 3342687) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 132503030849681) (lf 1144026463994478620) (lf 132503030849681) (lf 132503030849681)) (node (lf 53331750412361) (lf 139654889193526) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980484301) (lf 6936723450620822208532) (lf 16980484301) (lf 16980484301))) (node (node (lf 3825410069) (lf 98965106622492) (lf 3825410069) (lf 3825410069)) (node (lf 11511308765289750364184) (lf 927843788423544890) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 103367511432038939215151174) (lf 1144052857508446284) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121131109) (lf 1044943972181000218) (lf 8121131109) (lf 8121131109))) (node (node (lf 1008894837821472912) (lf 1026922978548154426) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 104466222612640) (lf 1135019267960963118) (lf 104466222612640) (lf 104466222612640)) (node (lf 53332690051105) (lf 1135043461646319728) (lf 53332690051105) (lf 53332690051105)) (node (lf 14093884496544365527102) (lf 114361021104176) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1253511) (lf 3359035) (lf 1253511) (lf 1253511)) (node (lf 15906250893) (lf 16912728092) (lf 15906250893) (lf 15906250893)) (node (lf 51132458639373) (lf 1144052855897833524) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789404841) (lf 8559955861018387841038) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10805715087) (lf 3457383) (lf 10805715087) (lf 10805715087)) (node (lf 12550824083) (lf 1080987063388209180) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573265) (lf 9371873833230728282170) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194319) (lf 855765299369590804) (lf 16175194319) (lf 16175194319))) (node (node (lf 10404224881745549475850) (lf 139647037456412) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 94905178124558541550665754) (lf 1026933975342153806) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288983) (lf 1135043459364618318) (lf 6510288983) (lf 6510288983)) (node (lf 8121147479) (lf 7674692299359418548256) (lf 8121147479) (lf 8121147479))) (node (node (lf 15369281699) (lf 1080977169192976462) (lf 15369281699) (lf 15369281699)) (node (lf 6778626117) (lf 1135032462100693038) (lf 6778626117) (lf 6778626117)) (node (lf 123709823844560) (lf 12348842040) (lf 123709823844560) (lf 123709823844560)) (node (lf 3260681) (lf 972878680890736696) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227927) (lf 12617236540) (lf 77978150488493595035746308)) (node (lf 1035923583082487942) (lf 1117015860944044037) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023044291) (lf 8855274923874838855732) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108474179749) (lf 666609712409772044) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9597722763) (lf 3490125) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155303) (lf 102258474139676) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707800064226900869260) (lf 138552290164790) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909387) (lf 103363622961166) (lf 909387) (lf 909387))) (node (node (lf 14161207443) (lf 3506547) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 95668115259438) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134467) (lf 9371981919621785370682) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367919587536) (lf 101165136543766) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 51129237020685) (lf 138550143148078) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564735) (lf 1117024659587399792) (lf 1564735) (lf 1564735)) (node (lf 9150593986187843141784) (lf 8855464099248444571744) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 113643491687329514818043960) (lf 101166076067876) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 106501) (lf 3309861) (lf 8560181070686570725444) (lf 106501)) (node (lf 11879653541) (lf 1117019160351539302) (lf 11879653541) (lf 11879653541)) (node (lf 7047094345) (lf 9150512901047276126260) (lf 7047094345) (lf 7047094345)) (node (lf 135805324288167) (lf 7674566187574735667212) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1171471) (lf 3424599) (lf 1171471) (lf 1171471)) (node (lf 62125695688745) (lf 1035930175722176540) (lf 62125695688745) (lf 62125695688745)) (node (lf 131405666967695) (lf 1080989262411497526) (lf 131405666967695) (lf 131405666967695)) (node (lf 1071986468854513834) (lf 9932324884) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 118207768879251) (lf 3441023) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638307581975) (lf 102265185058870) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308438262711205908) (lf 1135030265090670668) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 2023669) (lf 10737680410) (lf 2023669) (lf 2023669))) (node (node (lf 10625756950164750401552) (lf 131948911968261) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12819341497) (lf 1116988373153005614) (lf 12819341497) (lf 12819341497)) (node (lf 138553499295948) (lf 9371981942711529554020) (lf 138553499295948) (lf 138553499295948)) (node (lf 1007675) (lf 114360350015526) (lf 1007675) (lf 1007675)))) (node (node (node (lf 139271) (lf 3473717) (lf 13959413840) (lf 139271)) (node (lf 11745452171) (lf 95668115193884) (lf 11745452171) (lf 11745452171)) (node (lf 13758980291) (lf 8855464075059188760628) (lf 13758980291) (lf 13758980291)) (node (lf 66527500738633) (lf 855760901323079692) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187857) (lf 3473761) (lf 1187857) (lf 1187857)) (node (lf 1974449) (lf 1117005965339246620) (lf 1974449) (lf 1974449)) (node (lf 62128917192781) (lf 8412634134196832010298) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211047) (lf 6936804515414115024916) (lf 7584211047) (lf 7584211047))) (node (node (lf 5973155865) (lf 123151744991239) (lf 5973155865) (lf 5973155865)) (node (lf 12416622761) (lf 1035930179480633402) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415303) (lf 9371909873022863589454) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852564533) (lf 1044953867785797658) (lf 7852564533) (lf 7852564533))) (node (node (lf 11208532131) (lf 1116994971095728186) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 1135020367472607278) (lf 1597507) (lf 1597507)) (node (lf 53332555800657) (lf 9396051980) (lf 53332555800657) (lf 53332555800657)) (node (lf 17114775742) (lf 11811930160) (lf 17114775742) (lf 17114775742)))) (node (node (node (lf 1253509) (lf 3506491) (lf 1253509) (lf 1253509)) (node (lf 846773498378748044) (lf 1008901980485435420) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 100344827939107644646129676) (lf 1026922976333217846) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789388489) (lf 9529671694) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11879456909) (lf 3228009) (lf 11879456909) (lf 11879456909)) (node (lf 31339638579221) (lf 1035953265466703900) (lf 31339638579221) (lf 31339638579221)) (node (lf 132506252353741) (lf 8855401027962940342330) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040911023) (lf 936830092662407188) (lf 16040911023) (lf 16040911023))) (node (node (lf 18143888236557) (lf 113260301967438) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466222637234) (lf 1008923974879150166) (lf 104466222637234) (lf 104466222637234)) (node (lf 8120967257) (lf 8855446079352376918102) (lf 8120967257) (lf 8120967257)) (node (lf 8523800631) (lf 103364830920736) (lf 8523800631) (lf 8523800631))) (node (node (lf 125906229469349) (lf 1008923970718318599) (lf 125906229469349) (lf 125906229469349)) (node (lf 918844288368394372) (lf 1135039059170557998) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709555343520) (lf 972881979761164350) (lf 123709555343520) (lf 123709555343520)) (node (lf 3195149) (lf 127555697705016) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138823) (lf 3162395) (lf 891817186132803646) (lf 1138823)) (node (lf 3288670247) (lf 138553498591328) (lf 3288670247) (lf 3288670247)) (node (lf 8486466154191170060422) (lf 7896125296833490157620) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041039229092) (lf 666609716973174796) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13624270987) (lf 3178833) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221903) (lf 123151745204252) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 1035945568885194806) (lf 1695823) (lf 1695823)) (node (lf 614443) (lf 108861181181966) (lf 614443) (lf 614443))) (node (node (lf 83417800140907063963435012) (lf 3408249) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 6936804533563976614036) (lf 1116988375703683118) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973368901) (lf 9372062984415078187066) (lf 5973368901) (lf 5973368901)) (node (lf 1085498367650955440) (lf 108861718052886) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 105014166282391) (lf 1026919677798285319) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216672815) (lf 1144050655398183032) (lf 69823216672815) (lf 69823216672815)) (node (lf 1802442) (lf 8855473106447699329120) (lf 1802442) (lf 1802442)) (node (lf 136905775325369) (lf 8560172045895129923620) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1155205) (lf 3309863) (lf 120959433146436) (lf 1155205)) (node (lf 15637815465) (lf 138554572144645) (lf 15637815465) (lf 15637815465)) (node (lf 14564270279) (lf 8412679166894570913844) (lf 14564270279) (lf 14564270279)) (node (lf 9076870068535266394310) (lf 6936714439023520940044) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 96217938927759) (lf 3211609) (lf 96217938927759) (lf 96217938927759)) (node (lf 1369155862660448272) (lf 1144016568389681180) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 936862535504150670) (lf 1080990361923141686) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7315693645) (lf 7969714097152671875092) (lf 7315693645) (lf 7315693645))) (node (node (lf 7895918115861830975622) (lf 8925708295) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730988573316399126) (lf 123155906297910) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761367) (lf 8855473095452583051340) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 12348489754) (lf 2023651) (lf 2023651))) (node (node (lf 10625756950164750401552) (lf 16912523318) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12819308705) (lf 8264979110216524578862) (lf 12819308705) (lf 12819308705)) (node (lf 69825364418639) (lf 9372063007504822370404) (lf 69825364418639) (lf 69825364418639)) (node (lf 139104597409980) (lf 127554489745446) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 139269) (lf 3408183) (lf 1044953867785846872) (lf 139269)) (node (lf 12685025451) (lf 112160789856284) (lf 12685025451) (lf 12685025451)) (node (lf 1695947) (lf 8855473082258443518004) (lf 1695947) (lf 1695947)) (node (lf 108807456308923179341512744) (lf 107761535320076) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5435957263) (lf 3391845) (lf 5435957263) (lf 5435957263)) (node (lf 3691421747) (lf 1026938369496236060) (lf 3691421747) (lf 3691421747)) (node (lf 101553901283135817486237712) (lf 9371864826031473524794) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523735143) (lf 7674692292762348781588) (lf 8523735143) (lf 8523735143))) (node (node (lf 14563877015) (lf 131950455947292) (lf 14563877015) (lf 14563877015)) (node (lf 16711622809) (lf 1144016570537721914) (lf 16711622809) (lf 16711622809)) (node (lf 135804116066455) (lf 1135032464248176718) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114357) (lf 770074) (lf 16712114357) (lf 16712114357))) (node (node (lf 12013854883) (lf 1144016568860000314) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 9150548926545760272430) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738600517712) (lf 972858890016981012) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195139) (lf 103366441533496) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1384593) (lf 3178821) (lf 1384593) (lf 1384593)) (node (lf 1062952877562298508) (lf 98959670804508) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 112713566560397) (lf 1144016568389681206) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803273) (lf 8560027918612425900046) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14027202705) (lf 3506539) (lf 14027202705) (lf 14027202705)) (node (lf 33538661720085) (lf 1144039658134208540) (lf 33538661720085) (lf 33538661720085)) (node (lf 132506252353681) (lf 8412724206189379584058) (lf 132506252353681) (lf 132506252353681)) (node (lf 9372026984762097385646) (lf 118757188632596) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 33537051025429) (lf 16912728197) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548349) (lf 1026943870946803808) (lf 1548349) (lf 1548349)) (node (lf 103972048137830297584074776) (lf 1135032464785047638) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114800375) (lf 7674737335355692335136) (lf 17114800375) (lf 17114800375))) (node (node (lf 56628540153895) (lf 1080981567373705302) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026932878649892996) (lf 1144052855495180334) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1876195) (lf 990906273875329104) (lf 1876195) (lf 1876195)) (node (lf 3162383) (lf 8560172059089269456956) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 548869) (lf 3178773) (lf 114361826410556) (lf 548869)) (node (lf 88859811120682653817520134) (lf 138552827502678) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98530627489893313900199942) (lf 1080962874132054068) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139018789) (lf 15235481688) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7379454317793767374980) (lf 3227975) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637904994319) (lf 1008905279020367900) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510062301325) (lf 138552155930678) (lf 121510062301325) (lf 121510062301325)) (node (lf 9150634525732254580904) (lf 6936768483318561112078) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3422740499) (lf 3457393) (lf 3422740499) (lf 3422740499)) (node (lf 93091568025196665124454420) (lf 1117024657037197340) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8855446076609906933904) (lf 9371954898024021098554) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 111225344864161882050265136) (lf 10066542614) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 18143888187405) (lf 1008901983103090734) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107381) (lf 1035953269224816740) (lf 12685107381) (lf 12685107381)) (node (lf 136903762043033) (lf 9150666042126304673878) (lf 136903762043033) (lf 136903762043033)) (node (lf 16577781975) (lf 990879885260718112) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335435) (lf 3211553) (lf 972881979425620030) (lf 1335435)) (node (lf 3825606697) (lf 1117018059967332359) (lf 3825606697) (lf 3825606697)) (node (lf 5436416071) (lf 9150503893848021368884) (lf 5436416071) (lf 5436416071)) (node (lf 57731273252903) (lf 792710503452590092) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887580933094851559428) (lf 3391829) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7010555477762724118670) (lf 16911876124) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929465414) (lf 1026943867054456886) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941675) (lf 127552879132686) (lf 1941675) (lf 1941675))) (node (node (lf 1237015) (lf 3539321) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 918833290633904180) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6241853509) (lf 1135020369485873228) (lf 6241853509) (lf 6241853509)) (node (lf 974947) (lf 10067099670) (lf 974947) (lf 974947))) (node (node (lf 104464343359630) (lf 138550545784884) (lf 104464343359630) (lf 104464343359630)) (node (lf 17114325167) (lf 8412526041208705155118) (lf 17114325167) (lf 17114325167)) (node (lf 6510321693) (lf 1135039062526001248) (lf 6510321693) (lf 6510321693)) (node (lf 1121531563521933528) (lf 96768163708966) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 188423) (lf 3178801) (lf 118760544075846) (lf 188423)) (node (lf 3959775243) (lf 1144046255808168048) (lf 3959775243) (lf 3959775243)) (node (lf 14564335817) (lf 9371909858729212428340) (lf 14564335817) (lf 14564335817)) (node (lf 1908841) (lf 7674638245168773726220) (lf 1908841) (lf 1908841))) (node (node (lf 113811198697611) (lf 3244383) (lf 113811198697611) (lf 113811198697611)) (node (lf 132503030849705) (lf 1080976068271767580) (lf 132503030849705) (lf 132503030849705)) (node (lf 1712209) (lf 1144046255204073526) (lf 1712209) (lf 1712209)) (node (lf 16980484325) (lf 8117306064141126238228) (lf 16980484325) (lf 16980484325))) (node (node (lf 3825410071) (lf 95666437472284) (lf 3825410071) (lf 3825410071)) (node (lf 66524279136281) (lf 16912728118) (lf 66524279136281) (lf 66524279136281)) (node (lf 47834326425623) (lf 9372026965513663807564) (lf 47834326425623) (lf 47834326425623)) (node (lf 1728691) (lf 12616957978) (lf 1728691) (lf 1728691))) (node (node (lf 15100813471) (lf 1008908580038639674) (lf 15100813471) (lf 15100813471)) (node (lf 12416589985) (lf 7600977388355065577518) (lf 12416589985) (lf 12416589985)) (node (lf 1843297) (lf 1135043460975231078) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529118) (lf 104465416306736) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 598057) (lf 3227961) (lf 15570108510) (lf 598057)) (node (lf 15906250917) (lf 126454441230364) (lf 15906250917) (lf 15906250917)) (node (lf 51132727140421) (lf 9372026952319524274228) (lf 51132727140421) (lf 51132727140421)) (node (lf 128108608659657) (lf 9396011020) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5436088337) (lf 3359079) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 1144031961552699420) (lf 12148170915) (lf 12148170915)) (node (lf 123709085573321) (lf 8855364999165921312826) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449731119) (lf 103364025614356) (lf 7449731119) (lf 7449731119))) (node (node (lf 14563942553) (lf 16911663111) (lf 14563942553) (lf 14563942553)) (node (lf 33539064487979) (lf 1144026466142371916) (lf 33539064487979) (lf 33539064487979)) (node (lf 1108004270018969750) (lf 9150666037728258162766) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2023543) (lf 7674638256163890004000) (lf 2023543) (lf 2023543))) (node (node (lf 10773348921001831055364) (lf 1144026464464650316) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1613893) (lf 9150593962542034059310) (lf 1613893) (lf 1613893)) (node (lf 123709890961569) (lf 11811971120) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178761) (lf 891813887597920312) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548875) (lf 3293461) (lf 990895278423507004) (lf 548875)) (node (lf 783718705347707014) (lf 1035951068658057312) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 118211393167559) (lf 7896044232040197341236) (lf 118211393167559) (lf 118211393167559)) (node (lf 130307766132933) (lf 15571116136) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1812062219) (lf 3391821) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943849737030778894) (lf 1116991671687872540) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306960629901) (lf 1026933971449659446) (lf 130306960629901) (lf 130306960629901)) (node (lf 893003) (lf 8560117990604973473806) (lf 893003) (lf 893003))) (node (node (lf 12013707411) (lf 3391859) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 1144050653250650140) (lf 99517816152213) (lf 99517816152213)) (node (lf 680003) (lf 8855473085556978401338) (lf 680003) (lf 680003)) (node (lf 132507192074449) (lf 91269531746326) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 51129505521677) (lf 1116988373152940039) (lf 51129505521677) (lf 51129505521677)) (node (lf 16980091061) (lf 1080990365010231398) (lf 16980091061) (lf 16980091061)) (node (lf 1008925627905540248) (lf 9372062999808240975958) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543863466164312) (lf 91270471270436) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1597603) (lf 3178789) (lf 120959030493246) (lf 1597603)) (node (lf 11879653543) (lf 1144039658134208519) (lf 11879653543) (lf 11879653543)) (node (lf 5973286981) (lf 8265069185507607035956) (lf 5973286981) (lf 5973286981)) (node (lf 131407277777095) (lf 9395453964) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 13758472331) (lf 3539285) (lf 13758472331) (lf 13758472331)) (node (lf 8781505959783715618958) (lf 963872580610506780) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858300559) (lf 138553498271798) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859787) (lf 846758097832853524) (lf 1859787) (lf 1859787))) (node (node (lf 84023517546404981246148614) (lf 3359103) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930775) (lf 1116991674238566452) (lf 34638441930775) (lf 34638441930775)) (node (lf 6241689621) (lf 9371909871923351961676) (lf 6241689621) (lf 6241689621)) (node (lf 811059) (lf 972865486348091418) (lf 811059) (lf 811059))) (node (node (lf 53328528777241) (lf 112155286749191) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200551866527) (lf 1008901980485500974) (lf 140200551866527) (lf 140200551866527)) (node (lf 16980386013) (lf 1144052858850623584) (lf 16980386013) (lf 16980386013)) (node (lf 1121531562716496056) (lf 103365233573926) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1237127) (lf 3375413) (lf 118761215164496) (lf 1237127)) (node (lf 1400971) (lf 1144050653250650119) (lf 1400971) (lf 1400971)) (node (lf 5302231115) (lf 1135030263480057908) (lf 5302231115) (lf 5302231115)) (node (lf 62129454243881) (lf 846753702068322316) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7600842263877932630150) (lf 3375457) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1450153) (lf 1008919572671741980) (lf 1450153) (lf 1450153)) (node (lf 62128917192783) (lf 7600977394952135344186) (lf 62128917192783) (lf 62128917192783)) (node (lf 2072813) (lf 91269397528596) (lf 2072813) (lf 2072813))) (node (node (lf 5972893717) (lf 9060139036) (lf 5972893717) (lf 5972893717)) (node (lf 94300641405253634983526424) (lf 963872585442574394) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103367511432038939215151126) (lf 8855401038958056620110) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 991349) (lf 13288128538) (lf 991349) (lf 991349))) (node (node (lf 1335331) (lf 1035930177802911802) (lf 1335331) (lf 1335331)) (node (lf 104466222547104) (lf 8265069182209072152622) (lf 104466222547104) (lf 104466222547104)) (node (lf 53332690018385) (lf 9372063014101892137072) (lf 53332690018385) (lf 53332690018385)) (node (lf 115457101795695841518534718) (lf 972874282844225584) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1384583) (lf 3391803) (lf 1384583) (lf 1384583)) (node (lf 12684927117) (lf 139648580960284) (lf 12684927117) (lf 12684927117)) (node (lf 100344827939109294114947140) (lf 927843783054671926) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835915977) (lf 81373390077966) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11879456911) (lf 3506535) (lf 11879456911) (lf 11879456911)) (node (lf 837768498751226002) (lf 1117015860944044060) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 132505178595473) (lf 8265105217603160948794) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194287) (lf 104463537258516) (lf 16175194287) (lf 16175194287))) (node (node (lf 1270030489893355530) (lf 98966650789940) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 94905178124558541550600218) (lf 1117005967889727566) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901719) (lf 9372062995410194464846) (lf 8120901719) (lf 8120901719)) (node (lf 8121147447) (lf 8117414157129253093408) (lf 8121147447) (lf 8121147447))) (node (node (lf 125906229436579) (lf 1080977169327194190) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681079912863791333380) (lf 8855473078959908634670) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013430876934635680) (lf 972880880249536572) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3293449) (lf 118759604551736) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3277079) (lf 127555966140476) (lf 1138821)) (node (lf 1035923583015338118) (lf 1117015861816655968) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023109831) (lf 1135009372758818868) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307497435301) (lf 5903624713299868942348) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11476770955) (lf 3359055) (lf 11476770955) (lf 11476770955)) (node (lf 97318524477583) (lf 112155286749212) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132620) (lf 1144027563506122806) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909355) (lf 8560145012202737745934) (lf 909355) (lf 909355))) (node (node (lf 1220629) (lf 3539315) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 837765198806204462) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 1135039059975864378) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587504) (lf 7010609507207108591638) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 51131384569877) (lf 98964972421172) (lf 51131384569877) (lf 51131384569877)) (node (lf 34638576148527) (lf 138554572521584) (lf 34638576148527) (lf 34638576148527)) (node (lf 1117015867454455960) (lf 9150612004428334268512) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 13872496542763149099064) (lf 7010609514903689986084) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 172037) (lf 3162407) (lf 108864805060676) (lf 172037)) (node (lf 12416524453) (lf 1117019160485757030) (lf 12416524453) (lf 12416524453)) (node (lf 7047159881) (lf 1135020367875260468) (lf 7047159881) (lf 7047159881)) (node (lf 128108608413863) (lf 8117288045344570212364) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9961448974183116652550) (lf 3473751) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 62125695688721) (lf 1080966172666970140) (lf 62125695688721) (lf 62125695688721)) (node (lf 113813078204559) (lf 1117018059967332406) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941613) (lf 6936696429023057936404) (lf 1941613) (lf 1941613))) (node (node (lf 118208171548823) (lf 3473791) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855654) (lf 112160789856310) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308436063285182484) (lf 9371954907919625748556) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 2007267) (lf 11006148634) (lf 2007267) (lf 2007267))) (node (node (lf 1297089471455658008) (lf 131948911968263) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 12819341489) (lf 138550142484526) (lf 12819341489) (lf 12819341489)) (node (lf 53332690001999) (lf 1135039062794436708) (lf 53332690001999) (lf 53332690001999)) (node (lf 139104664527069) (lf 8117540261217354580006) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 204807) (lf 3506485) (lf 127557308317776) (lf 204807)) (node (lf 12550758563) (lf 98966650126364) (lf 12550758563) (lf 12550758563)) (node (lf 1679563) (lf 9150611980239078457396) (lf 1679563) (lf 1679563)) (node (lf 66527500738601) (lf 104463000387596) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1140973581) (lf 3490145) (lf 1140973581) (lf 1140973581)) (node (lf 16174686377) (lf 138552290164764) (lf 16174686377) (lf 16174686377)) (node (lf 53331750395921) (lf 8486421110491804434490) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523751535) (lf 7010591491709087449108) (lf 8523751535) (lf 8523751535))) (node (node (lf 10268893333) (lf 125353251864604) (lf 10268893333) (lf 10268893333)) (node (lf 12416622745) (lf 1080966175754420282) (lf 12416622745) (lf 12416622745)) (node (lf 119311441649815) (lf 9150593980134220103758) (lf 119311441649815) (lf 119311441649815)) (node (lf 958517) (lf 14496235546) (lf 958517) (lf 958517))) (node (node (lf 11476967587) (lf 1116994970222804999) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 9371873826633658515502) (lf 4765294659) (lf 4765294659)) (node (lf 53332555800609) (lf 15234859020) (lf 53332555800609) (lf 53332555800609)) (node (lf 17114710206) (lf 127555160834096) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 1384581) (lf 3522875) (lf 1384581) (lf 1384581)) (node (lf 1062952877965000868) (lf 1116988373152940060) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 100344827939109294114897932) (lf 1035930175722176566) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789388457) (lf 6493974567954688507918) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14026940557) (lf 3309929) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286629) (lf 1080989262411497500) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085556881) (lf 9150548933142830039098) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114718415) (lf 114359142055956) (lf 17114718415) (lf 17114718415))) (node (node (lf 33537319477275) (lf 117658348478550) (lf 33537319477275) (lf 33537319477275)) (node (lf 104466222637226) (lf 1117010365936238678) (lf 104466222637226) (lf 104466222637226)) (node (lf 6510288921) (lf 9150593984532266614870) (lf 6510288921) (lf 6510288921)) (node (lf 7986798679) (lf 855771896439357472) (lf 7986798679) (lf 7986798679))) (node (node (lf 15369412773) (lf 1008923973335646294) (lf 15369412773) (lf 15369412773)) (node (lf 8412634141899923931268) (lf 9372026949020989390894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013430876934635680) (lf 104460249186366) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244301) (lf 7305766440476973973564) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3195163) (lf 108864402407486) (lf 1204359)) (node (lf 3825541159) (lf 1144037459580928096) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489772093574) (lf 8265060178308352278580) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8707908163813707907236) (lf 8559955859918876213260) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 909820592747806859) (lf 3244369) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 105015105904783) (lf 125351036895260) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232238784583) (lf 1080981565829988406) (lf 52232238784583) (lf 52232238784583)) (node (lf 109412288176133264657432618) (lf 114358739402766) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 83572884127876) (lf 3424633) (lf 83572884127876) (lf 83572884127876)) (node (lf 9002857885867424759972) (lf 138550143336494) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973368853) (lf 1144052856300486714) (lf 5973368853) (lf 5973368853)) (node (lf 1085497268139327664) (lf 114359276273686) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 105014166282383) (lf 1035926879268028468) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325103) (lf 139654889455742) (lf 12819325103) (lf 12819325103)) (node (lf 14765670602) (lf 9150621011627589025888) (lf 14765670602) (lf 14765670602)) (node (lf 136905641238745) (lf 114360215797796) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1220741) (lf 3326247) (lf 13154107460) (lf 1220741)) (node (lf 15637881001) (lf 138554572316784) (lf 15637881001) (lf 15637881001)) (node (lf 15638012103) (lf 8486466143189543338036) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394278) (lf 7231862344203410636812) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 113810124972175) (lf 3227993) (lf 113810124972175) (lf 113810124972175)) (node (lf 1450159) (lf 927853678659469340) (lf 1450159) (lf 1450159)) (node (lf 8781587041621250719886) (lf 1117019159478976566) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175177957) (lf 720657310548230164) (lf 16175177957) (lf 16175177957))) (node (node (lf 963853893275631750) (lf 136348368306183) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515577) (lf 125354929586230) (lf 1515577) (lf 1515577)) (node (lf 52232775721031) (lf 9150621000632472748108) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023635) (lf 936852081955274778) (lf 2023635) (lf 2023635))) (node (node (lf 10805829785) (lf 16911876103) (lf 10805829785) (lf 10805829785)) (node (lf 12819243169) (lf 8486340039101441851438) (lf 12819243169) (lf 12819243169)) (node (lf 1576312652513853518) (lf 1144052859119059044) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 139104597278908) (lf 101166881374256) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 204817) (lf 3424567) (lf 14496284760) (lf 204817)) (node (lf 11879669901) (lf 113260301500444) (lf 11879669901) (lf 11879669901)) (node (lf 13893197963) (lf 1135033562014990388) (lf 13893197963) (lf 13893197963)) (node (lf 108807751456828358694338600) (lf 108861046964236) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2214731789) (lf 3424613) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 1035945568885194780) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461298454544) (lf 7896134307331279798330) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7449927759) (lf 7969840197942238478356) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805780629) (lf 136348368306204) (lf 10805780629) (lf 10805780629)) (node (lf 1116994424494424216) (lf 927853684028194892) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1108004270019068102) (lf 9371972923417646891086) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16980549861) (lf 15570108442) (lf 16980549861) (lf 16980549861))) (node (node (lf 8338730055520019054755) (lf 138552155930629) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 1135024765519183918) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738600517664) (lf 81370505003028) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260675) (lf 7231979461982978293816) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1646737) (lf 3195205) (lf 1646737) (lf 1646737)) (node (lf 1062952877964951692) (lf 837768490630152220) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 121509793849485) (lf 927853678659469366) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905372803241) (lf 90169483231246) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 64325524299797) (lf 1080990361923141660) (lf 64325524299797) (lf 64325524299797)) (node (lf 8855446076609906966728) (lf 8486511182484352008250) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1974385) (lf 990873288190951444) (lf 1974385) (lf 1974385))) (node (node (lf 51129237069845) (lf 16912728199) (lf 51129237069845) (lf 51129237069845)) (node (lf 33539064504349) (lf 1080987066475348064) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709622509769) (lf 9371972927815693402198) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130791) (lf 108862389141536) (lf 16712130791) (lf 16712130791))) (node (node (lf 30239724199971) (lf 1117010363385823239) (lf 30239724199971) (lf 30239724199971)) (node (lf 1630279) (lf 927840484519755828) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 13959454800) (lf 1892579) (lf 1892579)) (node (lf 3211535) (lf 107764756545596) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 155655) (lf 3195157) (lf 972880879913992252) (lf 155655)) (node (lf 96218610196643) (lf 1144031962157006934) (lf 96218610196643) (lf 96218610196643)) (node (lf 98531217785703672605851654) (lf 138550545137716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304280644) (lf 14496522328) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1138699) (lf 3260743) (lf 1138699) (lf 1138699)) (node (lf 34637770711055) (lf 1026919677798285340) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323533) (lf 1144026463994478646) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052579047833768) (lf 7674638246268285353998) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5570224147) (lf 3482023) (lf 5570224147) (lf 5570224147)) (node (lf 103916265447603) (lf 138554572144668) (lf 103916265447603) (lf 103916265447603)) (node (lf 8855446076609772716176) (lf 8486529196882861523002) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510795824) (lf 87970996813846) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 33537319477269) (lf 1026916381478387758) (lf 33537319477269) (lf 33537319477269)) (node (lf 139100906021045) (lf 1117018062517633124) (lf 139100906021045) (lf 139100906021045)) (node (lf 136904298930377) (lf 1135039061854912598) (lf 136904298930377) (lf 136904298930377)) (node (lf 1144050661371723990) (lf 120957017227296) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 1597579) (lf 3244321) (lf 8560262132181328658494) (lf 1597579)) (node (lf 7046832169) (lf 138553767010404) (lf 7046832169) (lf 7046832169)) (node (lf 5973286983) (lf 1135019268363616308) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798918) (lf 846753699786342412) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81000833945388945089052676) (lf 3424597) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 139646432886812) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364581849158054887438) (lf 1035951066443415606) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1958115) (lf 675621314274443284) (lf 1958115) (lf 1958115))) (node (node (lf 47832447000599) (lf 3187075) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772796967) (lf 963869286907691060) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241853461) (lf 9371873843126332932172) (lf 6241853461) (lf 6241853461)) (node (lf 974931) (lf 127553416003606) (lf 974931) (lf 974931))) (node (node (lf 855771900802154638) (lf 138550545801268) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 17114325151) (lf 1135006073821233198) (lf 17114325151) (lf 17114325151)) (node (lf 53332555702301) (lf 9372026976508780085344) (lf 53332555702301) (lf 53332555702301)) (node (lf 1121531563521933496) (lf 6936804525309719674918) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 319495) (lf 3260721) (lf 120959567364166) (lf 319495)) (node (lf 1433771) (lf 138555109187704) (lf 1433771) (lf 1433771)) (node (lf 15638077641) (lf 8412724202890844700724) (lf 15638077641) (lf 15638077641)) (node (lf 62129454243941) (lf 96766418878476) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 113811198828687) (lf 3277151) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702673) (lf 1117004865827602460) (lf 11879702673) (lf 11879702673)) (node (lf 53331750412365) (lf 138555109081142) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676941) (lf 8560027921910960783380) (lf 15906676941) (lf 15906676941))) (node (node (lf 5972893719) (lf 95666571690012) (lf 5972893719) (lf 5972893719)) (node (lf 66524279119913) (lf 139648580960310) (lf 66524279119913) (lf 66524279119913)) (node (lf 52232641372183) (lf 1135043459230400588) (lf 52232641372183) (lf 52232641372183)) (node (lf 1108019663920054450) (lf 990896377800671258) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 15100813465) (lf 1008908577555300359) (lf 15100813465) (lf 15100813465)) (node (lf 855787295642878112) (lf 7896125293534955274286) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 53332690051161) (lf 9372063008604333998182) (lf 53332690051161) (lf 53332690051161)) (node (lf 14093884496544902529086) (lf 107763951239216) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 79791760605869320014184452) (lf 3277113) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12685025421) (lf 131951999451164) (lf 12685025421) (lf 12685025421)) (node (lf 44535388872717) (lf 1135043457619787828) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803303) (lf 127552744914956) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5436219409) (lf 3408231) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 1026943867054456860) (lf 12148170899) (lf 12148170899)) (node (lf 132505178595529) (lf 9150512904345811009594) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194343) (lf 7231979442191768993812) (lf 16175194343) (lf 16175194343))) (node (node (lf 14564139161) (lf 16912539676) (lf 14564139161) (lf 14564139161)) (node (lf 34638576115755) (lf 963883580558852174) (lf 34638576115755) (lf 34638576115755)) (node (lf 1108003719927611542) (lf 1135039061318041678) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523817079) (lf 96767761055776) (lf 8523817079) (lf 8523817079))) (node (node (lf 88255274414891845003001860) (lf 1144026464598868044) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5167980613) (lf 1135030263077404718) (lf 5167980613) (lf 5167980613)) (node (lf 123709890896033) (lf 15235153968) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211529) (lf 108863999754296) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286739) (lf 3162391) (lf 120958896275516) (lf 286739)) (node (lf 8486285992611741450374) (lf 1080987064797626464) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 8264979113515059462196) (lf 127008023060679) (lf 127008023060679)) (node (lf 134705812644037) (lf 5903597691702104670220) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 2885804043) (lf 3440973) (lf 2885804043) (lf 2885804043)) (node (lf 97318524510375) (lf 138550545121308) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132676) (lf 1080977167783411766) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 892971) (lf 101164599672846) (lf 892971) (lf 892971))) (node (node (lf 14161191059) (lf 3424627) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 139654889193500) (lf 103916265447573) (lf 103916265447573)) (node (lf 679955) (lf 9150620990736868098106) (lf 679955) (lf 679955)) (node (lf 132507057856721) (lf 96767089967126) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 51131384602653) (lf 1116988374160179246) (lf 51131384602653) (lf 51131384602653)) (node (lf 2072765) (lf 1117019162029260902) (lf 2072765) (lf 2072765)) (node (lf 1117015867454570648) (lf 1144052858179534934) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 13872496543863466164280) (lf 96768029491236) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 12751454270) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 1144039658738401380) (lf 12416524455) (lf 12416524455)) (node (lf 7047028805) (lf 8412643138097551884340) (lf 7047028805) (lf 7047028805)) (node (lf 131407277777063) (lf 6493974566855176880140) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13758505101) (lf 3359063) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959233624260750) (lf 1008908577555300380) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405666967751) (lf 1144037459110920246) (lf 131405666967751) (lf 131405666967751)) (node (lf 1859755) (lf 936830091722440724) (lf 1859755) (lf 1859755))) (node (node (lf 10256777044238889312262) (lf 3383707) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 31339772698647) (lf 138550545989684) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308438262711205956) (lf 8855446073854818779212) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 679987) (lf 990879885126008858) (lf 679987) (lf 679987))) (node (node (lf 53328528777233) (lf 123154362794038) (lf 53328528777233) (lf 53328528777233)) (node (lf 140200551768223) (lf 1026916379263418414) (lf 140200551768223) (lf 140200551768223)) (node (lf 16980353229) (lf 8855473108646722584676) (lf 16980353229) (lf 16980353229)) (node (lf 1121530463204868280) (lf 104464745218086) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1368199) (lf 3391797) (lf 990906273539784784) (lf 1368199)) (node (lf 11745452195) (lf 139654889250942) (lf 11745452195) (lf 11745452195)) (node (lf 5167996939) (lf 9371954894725486215220) (lf 5167996939) (lf 5167996939)) (node (lf 66527500754985) (lf 103363488743436) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7600842271574581174406) (lf 3408225) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16174686377) (lf 1026933971449659420) (lf 16174686377) (lf 16174686377)) (node (lf 53331750395977) (lf 7896125300132025040954) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941709) (lf 6936768486617095995412) (lf 1941709) (lf 1941709))) (node (node (lf 3825475609) (lf 102263641554972) (lf 3825475609) (lf 3825475609)) (node (lf 11511308765289750265880) (lf 1008908581716361274) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103367511432038389123694614) (lf 9150548944137946316878) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131061) (lf 1044949469739221018) (lf 8121131061) (lf 8121131061))) (node (node (lf 2617548835) (lf 1035930177937129530) (lf 2617548835) (lf 2617548835)) (node (lf 104465954111648) (lf 8486430111093989425198) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332690018337) (lf 1144052859924365424) (lf 53332690018337) (lf 53332690018337)) (node (lf 17114775790) (lf 118759067680816) (lf 17114775790) (lf 17114775790)))) (node (node (node (lf 1646727) (lf 3440955) (lf 1646727) (lf 1646727)) (node (lf 15906152589) (lf 95661135872028) (lf 15906152589) (lf 15906152589)) (node (lf 100344237589254090412032012) (lf 963872580610506806) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835915945) (lf 82472901722126) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14026940559) (lf 3539303) (lf 14026940559) (lf 14026940559)) (node (lf 1482805) (lf 138553498271772) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 8412679170193105797178) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718439) (lf 8560172037099036901396) (lf 17114718439) (lf 17114718439))) (node (node (lf 1270046982567772170) (lf 10604306486) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 94905178124557991190806554) (lf 138552290820174) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526963769431) (lf 1144052857642664014) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800679) (lf 846764697184600096) (lf 8523800679) (lf 8523800679))) (node (node (lf 12148088997) (lf 1117005965339246599) (lf 12148088997) (lf 12148088997)) (node (lf 112713432342723) (lf 9150620984139798331438) (lf 112713432342723) (lf 112713432342723)) (node (lf 123709823844512) (lf 12617277500) (lf 123709823844512) (lf 123709823844512)) (node (lf 3326217) (lf 120958627840056) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3293463) (lf 8117450202418946539582) (lf 1204357)) (node (lf 1384489) (lf 1117015860944044039) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 9371783757939645825076) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134705543946405) (lf 6051198665889813790732) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 13624254603) (lf 3457359) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221927) (lf 113254932594716) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854107422429315212) (lf 1008923970718318646) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811083) (lf 104463134605326) (lf 811083) (lf 811083))) (node (node (lf 3556974613) (lf 3252619) (lf 3556974613) (lf 3556974613)) (node (lf 103915996881045) (lf 1008901984646594606) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728707) (lf 9372026955618059157562) (lf 1728707) (lf 1728707)) (node (lf 8892402629997261095088) (lf 103364159832086) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 51131384569869) (lf 837768495663366196) (lf 51131384569869) (lf 51131384569869)) (node (lf 69823216705591) (lf 1144046257351671920) (lf 69823216705591) (lf 69823216705591)) (node (lf 14765670602) (lf 1135032465456136288) (lf 14765670602) (lf 14765670602)) (node (lf 136905775456473) (lf 103365099356196) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 303109) (lf 3227943) (lf 114362363281476) (lf 303109)) (node (lf 15637749925) (lf 138553901228134) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 9371873829932193398836) (lf 13490512069) (lf 13490512069)) (node (lf 131407143297191) (lf 720652912501719052) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9961593089371192508422) (lf 3490135) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1369121227842846736) (lf 1116994970222805020) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 131405532684431) (lf 138553766740022) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194661) (lf 7305631310497920057364) (lf 7584194661) (lf 7584194661))) (node (node (lf 118208171532435) (lf 3506559) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 113260301500470) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262308438036) (lf 1135032464113958988) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 2007251) (lf 11140382746) (lf 2007251) (lf 2007251))) (node (node (lf 1297089471455658000) (lf 136347495350279) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 12819341473) (lf 1144009971319881774) (lf 12819341473) (lf 12819341473)) (node (lf 69825498701911) (lf 9372026978707803340900) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104664395965) (lf 118758396592166) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 335879) (lf 3522869) (lf 990910671586295896) (lf 335879)) (node (lf 12550758539) (lf 10603642908) (lf 12550758539) (lf 12550758539)) (node (lf 13758980235) (lf 1135032462503346228) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642313) (lf 7674728317161321299980) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2214731791) (lf 3514795) (lf 2214731791) (lf 2214731791)) (node (lf 16174686353) (lf 1144027563506122780) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192721) (lf 8855355991966666555450) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211023) (lf 101165002326036) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805780631) (lf 125353386082332) (lf 10805780631) (lf 10805780631)) (node (lf 16711622837) (lf 1116994972773449786) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415255) (lf 1135030265224888398) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980582645) (lf 120952588042266) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013838499) (lf 138550948438074) (lf 12013838499) (lf 12013838499)) (node (lf 5570650179) (lf 8486466139891008454702) (lf 5570650179) (lf 5570650179)) (node (lf 53332555735073) (lf 15234875406) (lf 53332555735073) (lf 53332555735073)) (node (lf 140204243271870) (lf 7010609525898806263864) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1646725) (lf 3350935) (lf 1646725) (lf 1646725)) (node (lf 1062946280492531852) (lf 138550142418972) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 114912724082885) (lf 1116994970222805046) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835899593) (lf 7674566188674247294990) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11879587985) (lf 3359083) (lf 11879587985) (lf 11879587985)) (node (lf 33538930286613) (lf 1117018059967332380) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178579089) (lf 1135024766324490298) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114718383) (lf 8117540251321749930004) (lf 17114718383) (lf 17114718383))) (node (node (lf 51129505521691) (lf 125354929872996) (lf 51129505521691) (lf 51129505521691)) (node (lf 103366643826858) (lf 138552827691094) (lf 103366643826858) (lf 103366643826858)) (node (lf 8120901705) (lf 1135030265761759318) (lf 8120901705) (lf 8120901705)) (node (lf 7986798647) (lf 104464342564896) (lf 7986798647) (lf 7986798647))) (node (node (lf 8412526037914533249156) (lf 1026938369496236039) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026930679425286276) (lf 1135043457217134638) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 827491) (lf 12751495230) (lf 827491) (lf 827491)) (node (lf 3260685) (lf 855787289602146364) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1335431) (lf 3244315) (lf 8117504245614475083838) (lf 1335431)) (node (lf 7046766631) (lf 1144037459715145824) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489704943750) (lf 8412634130898297126964) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003056068993060733092) (lf 81373255860236) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1155085) (lf 3260753) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 126450682740764) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523106831) (lf 1117010363385823286) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958125) (lf 118756785979406) (lf 1958125) (lf 1958125))) (node (node (lf 810731505810817156) (lf 3449251) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 1144009973467955246) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6241804357) (lf 7896134317226884448332) (lf 6241804357) (lf 6241804357)) (node (lf 974965) (lf 972859989193064470) (lf 974965) (lf 974965))) (node (node (lf 105014031999119) (lf 1080962875541815348) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819325087) (lf 6862999539014284247086) (lf 12819325087) (lf 12819325087)) (node (lf 1720522) (lf 1135033564967780448) (lf 1720522) (lf 1720522)) (node (lf 136905641238713) (lf 118758262374436) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1351813) (lf 3440943) (lf 127556503011396) (lf 1351813)) (node (lf 1400875) (lf 138554572144647) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 8855401024664405458996) (lf 14027399365) (lf 14027399365)) (node (lf 8781695141208057757862) (lf 90169349013516) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 113811198713999) (lf 3277145) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879702673) (lf 963882476215304220) (lf 11879702673) (lf 11879702673)) (node (lf 1071971074416656526) (lf 138553900974134) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16980517101) (lf 87970862596116) (lf 16980517101) (lf 16980517101))) (node (node (lf 963857191877664902) (lf 16912523271) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 31339772813353) (lf 126454441230390) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232775720983) (lf 1135033563625603148) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023603) (lf 972880879511109658) (lf 2023603) (lf 2023603))) (node (node (lf 123705863954585) (lf 16912539702) (lf 123705863954585) (lf 123705863954585)) (node (lf 12685090993) (lf 8855274920576303972398) (lf 12685090993) (lf 12685090993)) (node (lf 1576329145255452750) (lf 9150666050922397696102) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 139104060407996) (lf 846773493277622320) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 335889) (lf 3473719) (lf 127557845188696) (lf 335889)) (node (lf 11476967565) (lf 117658348077084) (lf 11476967565) (lf 11476967565)) (node (lf 1663171) (lf 9371981916323250487348) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487591464) (lf 114358605185036) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3288473613) (lf 3457381) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 1080981565829988380) (lf 3959873587) (lf 3959873587)) (node (lf 101553901350691461164236816) (lf 8265069188806141919290) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7449927727) (lf 8117414150532183326740) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416393365) (lf 136348502523932) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 963882481047224396) (lf 1531963) (lf 1531963)) (node (lf 972895731106496662) (lf 8855473096552094679118) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16980549813) (lf 90170691190816) (lf 16980549813) (lf 16980549813))) (node (node (lf 1351717) (lf 138552156397644) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 9371909855430677545006) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600452128) (lf 15234924564) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3514795) (lf 7969849224932702535736) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384601) (lf 3227973) (lf 1384601) (lf 1384601)) (node (lf 1433647) (lf 918833285130780700) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 1008918473160097846) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052579048063176) (lf 6936723447322287325198) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1543675923) (lf 3375473) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 1117019159478976540) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8265082710607389065360) (lf 8855446063959214129210) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129454063665) (lf 120956211920916) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 33537051025421) (lf 810743599364210734) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107381) (lf 1117015863494377568) (lf 12685107381) (lf 12685107381)) (node (lf 136904298930391) (lf 8855473100950141190230) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130775) (lf 936836689732173856) (lf 16712130775) (lf 16712130775))) (node (node (lf 56628540203047) (lf 138552827101189) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687899719) (lf 963869282075590708) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859779) (lf 15235416144) (lf 1859779) (lf 1859779)) (node (lf 3244303) (lf 108864268189756) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p37812 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15fc3d251cb8dda0b2438a46198bf61d64338861891bf241c46f40b7808602da8e4c6db0c4d1fa648b87e900cd471e45081b310ee20aa8c8d19100cd46ae0dc91ab0af5471645c880f924e203a8e1c589010946860b191a0921b24ac4868730a38306cc8d4d1a91025201e49488068377209c0dd51bf81fe04aa8dec15b027143e60d887f3a1f21fca8ddc41b098546e62c491b789f602128dac39b1785467663c919d199546ce16e82df180d217648f885ca3631d4c487c91f121e1cc2427c92b109d46be3ff88bd922e22f28d6c8230ff7249c3fd51ab917a46a648b8826a34f23ac438510f8eea152c8878626a34b24a43f951a382ca468607b8084a33f0e5c8cec3991769466e07c8084a3331fcc4948810a32f0f942975195914614ca8c8d1910fd1464e45e9191922e22728c7ca2b145e02128c6c0ef0109462e0b3808485af0b5c16a8084a3130b0437682aaa30f14441f08416a30b1bd422d87d723071cf42cb51758b3616643549174a30345c42ce86b30a32145c1268249005d45fe3c086ef0fa145f63d9839711a922ce48f88b2a2f703ec042517990f221d242fc85f11d7241c475510d8b42165a3e3c7b3072e4432394c7b10f8e1ca41b451778b3e45d639e87d6911b223449588ce912b24bc44a51118bf244428b9c76f0db61f128b8c6ad0e8216728b7c4030c4d42ce8598370a2db1afc3dd516b8886021289cc2e9227145a6411881b924e206a8b3c8290fd71fac0334865922e2192434c8c910d10eae1d587d4a2cb18d434251638d821c4a8b0c6d50f8923e637687188d3b23e434e515f8dd21f3a8adc5ad22b61a8c3df515d8d86116c8a0515b8b5a42543de51598f061f3a8abc527204945562648706a2a709441ce8374a2a3031c25f514f86e21cfc3eb47cb8f621f2a8a6c25706ed452e03e80810395452637087caa28f1ba43ea51458dd643a246ac7730f911f7e3ef88d4a1ff019c87f83508b1f15ac2a6458b8b1602042c745658f060e843e9455f8aca1cf42af51438dc61ec43b9839b0f8d450637586b2a27f117422c802ea27b1ec43b786db0f8d18ae2fc862a91ef08c4115861a8fc71f8c47b869ca2770b241e6513985d644de230845f005d44d622b8453005d44ce1c486cd04e944c63238628a25f23a4499512d873e0de2895c7710b761f12448c907112144a62d891278d961efa892d07111fd448e36790e8a2431b5488fc7b10f8d44767bb8eed030a395288dc0c704a20ea4155484384a20aaa3f0c7e11085446641f88e9923e23a288bc2410511445649987c4a2270e3c85d5111880618aa887c8eb120e22d2886c2df06d1442e12082df06dd4426285854aa20f14442cb47c58f621f12420c9071081441610686f30421440e027820d0de64322880c34f00ce43fe43387eb91fa1faa87ec3d9083118be027862f052e083a192c03f0456074c0fb431b86361ce41924293809e08b4149820ca1f7201c87cc929104943de2888598a1eb03740d8410d821e04343a350f385c60dc2878c73f0e8a157286cc635087a436231bc5fd0c6e1aca877c05107be114420b50ed845a08ac13a50eb886e10e424750e984961aca873c6f108a21aca86bc24721ad436602790d8a1cb013c1178084a1c708941a450e18162437e12386cf21bb115435950db80fa01ec03490d9842200b420d50d78de60aa286ac051087a0212869cf8b0dfe3e02868c3b91ecd433e05886cf04e943361dd83c51f8920be494882ea19308ac86450cb87763eba864c04f03a60842863c293218b013c11682129107249c44150c38ef642fa860c4ef010942fe37b83a50fa142f61258376a1771b143ae87ba9b870d641ad80849b5f111c0424d7f921e247c4374d3b873e42a265dc10b02412fb603c858c91f7224c34e87df11f52e36285856b0a9524b657e8b8d1b861ec45f6839319761dcc69d8d7f0b6e1f2449687e30b4a0e7c6d74d3b9a76370a6afc6f9098534ee28885c520f2167c6af84551a7542e628890790b3e42ae22f841890d724bc4354bed95fa2e345f68dc2a1071ec416f877306de42043e34d3b89fa34ec26385b920a5140e84885da89fb13f403e850297db1ec42d290b90fc622bc49690ab17da167c22d8d5f0dc2420a5f6d0ab0f6214242888d7f0ee215ac3e2854d0dc21b8c0928d5f17da031c0d450b9a15236be6868dc11b5e42da6dfc4c7089a11c26d7cdc11232228c42687490eae1d7c3ae8dbf18b636bc3b3857306fa0b7408c878d0a72181418250b78d9a428a85ac6a521671ce43dd50b186f242be358825504ae41a6834859e8823104401750ad898e177a855c5b90b6e357c83c8d7ea153092c1c08374a14f1b341c7827886db1ec41cc86e304821f2c840836ca14b04642995083a1061f12851c38f0f7542861718322a13f068c14c81a0a13b15ac2ed509b8bf6186284cc813122e1ffa84bc4550b39425639b859ca1270d5c18f5091a0e22332847c757211542363ab87bca1171b343dd50898a22421e22d8596a10b116c2cf50838ee632ea840c93110db24ac436507f85ba0da283ec4c70bb541ee221868691371fec493889aa0f3116c83bc5110b3d41d61d387d4a0e70f6421b875907ed41c6497892ca0df1f7c49b506d8e8a0dda835c5a30a5d41a628b8519005d419e1ef841e8d0316d42268403094919fe33f80830d01) (ReplayFast.packedGroup 6 0x1b142d687b8a4bb1b2c3dc525b8ef61f3a92cc775126a496449942c3858e0b0c042525991d622cc485854b0c8a15a43d65257874a495637b87d4a4a7181c928c52f11562382927c6cb0b5e1ee2340c4c70d0149361c190baa497116c2d68596a4931b2c3dd52438dea456291ac56f20b948c607c81caa40f21b448952058b56165a900c23b0d0547ae16882cd010947263a685730f1946fe1f58606a37315bc3c651a184820dba8b7c77b2201443e07680ce89771aa425d510b87b2106a880c6f50f9d43860a79100a1a315b43c650cf8096490a85cc2bf24611ebe00d87aea10717e4887507f89f246e2497c03b21c124ae01d90ce92531dd48b7492780a242e248fc39721051a0636e8680923b17e491a49178e7a481248ac18723d5244e3d9907e922301148df490b8bf24722483c6c3240d2416361920091fb08e48d048f3872a442a46ac7b111a9048e01d812291cb0eec86846078bee181a08dc0350235189e2fc862683cb00dc0f241e7806e079a0f1c03703c50fb601c83ec815300cc05440a580660292053c033014d02ae01980aa825b0114096412b808a04aa098c045026104be022812e8253011409440b5808602d205cc0430171080e0238202840b011c1024201808e0802203c049080d10260248408880b0124202440b8092102a3e4c7b10f9118a62fc8628914b24ac45248db9256236a3f6c92f0fd9235e49788e4915f24bc4574859925e2162009c8fd002520e647e8838906323f441847f791fa1fda423c8fd108d200647e8800913f23f444f488791fa221a442c91711e521fe48b887e906f245c41b4813922e204a404c917101121e648b888490c321e4430485790f2215a45bc8d7116d22ae46b88aa9127235c449469d920e1a7246ec9071209232e48f891c90a3247c42848a7923e229a464c91f11b921de43b88ca918321dc46048a190ee2282444c87711110b8646482e091eb232447a48499192212241dc8c9107520ce46488328fb724a43ed487d925221f240ec92910391f6649387d89187249c4614835924e20d2398c9150e61212e48987308fdf244439847ed92161cc2170c84b05c1019e3f780668fcf1fb403347e58fce019a3eec7e500cd004e3ee80128fb71f6c009522f87d61aec3a88473013e09ec0ef860aa2631b4c2fc9130a2931ec48a443698f660da21b7c7b306dd0dae3d9836a8f9b1ec43e646098bee1822305c5f70c1542ae02890aa895701442555219809648ba90ac5ff243146f602691bca39f17f48e751898d8248528c3c051230d44ce12391888c5f08b431751038456440a882c04f220923de2fd88f6a1fb014487e512b849644ca88dc6f922354366370912aa0cf08c486c420d809e0832107c04f041d08460278210842b013c10a441b80a2106a20fc051083d10660288418882f014420b441d80a21072300c05120cd084e0278212816300ec05841dd8c0207721f1c5ff07c5048601e8120823b00f408e40cd80960332068c04b01a1190e2fe8642997700f465d413b809a04ea09ec04d027904fe026813e819f012c06740c980960322065c04b0195047e01e811e8273013409c5247807a048a30dc5fb0c35187e2fd861e8c8317f4320463f8bfa18fa31ec5fd0c7918ee2fe863a83ef00fc0fb43f580820fd21f9c04107e50fe602083f887ef01041fb43fb80820fea30ec5fb0c3918862fd8620a467012c9195073808241ca922c45b0d651f663ec8012a487032404c924181361aca91fcfbb0dfe3eca91ec1ff0c963eea91dcfd51f9e1e2c7de43e1883617fc1f08746a4731abc12b82550e8e14562898515005d48de7b990050bb2402a91ac6db0c5141be3d886e109521f3444cd06f113148ce07784ad245d48c612380ef01ea0aa48648276895712ac855522f8136032a916c04b009e0aa2915cb6f0b762dda914c0510abd489e2fb85f91b6148963b787711b01488e74b82831f5d488691085b90b6e3542910cd570b7635da90fcf3902e6391a90eced702e23cea90dc77f0ac21cdc3d451bb8dc61b6c5f847af804e11748dd47ad8f5a1ccc3d75219887611041f151c38b0e470a90bc171030a38a275bc5890be539a675c8e69093e3ada90ac6eb09c61c62909c6eb09da1c62273c6eb0cf6139c38951e586ae0c6a43ac87510f24792908d07111b1482e2fc86df0eee482a907c1c5079d48363228714a41707fc31452098ef6457a903c2d304f9481639b85510f51480e88c8288a3f317f48fc520185a6092c13b51ff85621c528fecf971dca0be47ed507f848241fa8fdcebf02f238e28fcc6670efa473a12dc25b0d6547de8f681f923eb0ac414451f39d7e47c671c81791e6547be37584e90e3147b63338f298dce1c5244bc907112d38c68f58e3102f23ca28f5c171030a389a8f4c7b304820e541b451e5927244f230cd1e50c31479e1d1897aa3cb00ec01f82c1048e09da8f1c84d05fd18664c8803d007e18644d291e186ae474e1c5831a8c33474c3338a370dbe19140208619144e17dc01d803f05a609dc13e823f04960dec4eb87b305ba26ec3bb81ff072a18a48d38368a3bf1aac38c4d7f9afe1cc28eec6eb09d21c4a8edc11912c5476637487d0a3af00ec01f87150d5609da8e9d1d323ab0b4c38a51d3807600fc35582d304ed474637483a70fa1473e373863ca13b168c84e51cd8efe)) (q (ReplayFast.packedGroup 6 0x509e36a86b909a61c02a12c6cb2641502636a87670ca2502488f542384ea09ec16880b0a843117c1fa5283926a24cc46f88cb0c121e3c0ef9282a83f1cfc18e540fa81e24d2a0ec2e321420c740af811ca83707d436482749203236c4805377a6ee24caa0cc6510c1250543c754178ca2181aa0ac8db12354cae46f932aa82741c488f541184fa09e40f4824d005d503e46e8702a81b42443e2540b8a221d1a97cc6c925f150268928700925b24b46cd5407a41607fc47788610675501627e850701de130aa01c11102261e743cb8746a6cf06049c741338052008c0999366a80304349f453ff81ae06c29fec2f903c54d0e20d841721de4d0a9fdc1590f421e6c9fcc13d27ef044c0888746a7eb024c07480b1270e03249f9c4510df24f0a9f8c40527df222440153ed8de60a9a984c69f0d52124a24cc68326121a22248c4990d461242246c48d08fa1aca8e3c0e5238e13629f5c11b069221a440653e982ba04729f3c62504054f96364861aa7c70564117835c907b1894101840b111220f29f0c80f0251183601980e10fb91206306848107e94f7e0b180eb22d54f76387870d0d654f6e189811ea7b3178c38c44c19112206225dc4bb09814f5e2ec905ca7ab1a1c03f8592a7a703ec28353d180f2164a9e7c4850a0d4f3607a8504a79704a40078200a79310f420e53c78dee0ebc3ea53c58d3e1aa424a53c38d9e4c6a9e0c5471e414efe0b28592a77b1bfc83253bb8c8e0fb29dcd35d023a16543ad810ca76f3f4c2e88fcaa76b10a43f453b38d461ac413a53b18d9a4ebe3af87c0a75b11e424386b2a757088401b8045028a1faa9d4c14d01fe150409653a789620332010c02101094e9647587eea747184c1fb53a18bc616329cfc61103ed4e76115820ca737155409e53998a7616329cbc7a306b94e5640088c6905b20d44165393906620329c8c3d92216198c1fb538f811202dc053938da34a1ff29a2c11b268a04aa9c5c10302da04ac409881ea713022c05287f182da206c3f85387812603a40654729a0e221ac39453858f661c9434e8871126a1ca2392c7250e5a4e0e88f908106d14e0604a937f81ea02c2208c13708214df60a1936b02061ffc409812aa2d701048b5537b8c260fea9bcc5110ac14dde465878ea6eb35fc48953738eda1dac65053718fda24629b7c10302514db606c80d71ec94dae04680b69ceb039406d8e74a6d321dc40c53678a2a15829b2c76f227a44bc485428b84820a2a885c43722154d8e12486b2a6c3232c499535f839e078a9aec161248d4d6e1258374a6b305942c6807d03954d5e2fb9284a6ab0e0c85b935384961ce41bb535185d60dda9a7c56b02324d362858532a697055c09f534981d6033a9a3c11b268b201c40853438de21aca9a0c6e30f994cfe3af838705c61eec3528376a67b0b6c08c8300a6770b6c9774d29898e34a299cc2230fd54cde35587d0a66b1aec98c53338dc62f8a998c7670f914cbe36683890f75335e67284c719ad4cb60ef83e50c414cae0ef8608a6531bc43c284150c754c9e16d890ea57f0e0495f53258ebe1eea8a7c3a107064b4c8a787baa64703dc0e553218ebe0e343dd531f848e09e298ec24705554c6e12386b2a6330fac305531783ea0c8a611cc23098e30c291cc2e3247243ca98ad13f0d6549b63b0926ca62722944985311857a0ec2968c7d30faa1cfc968530f8f0a1d1a95ac6f125694c36363876121354a963ac92a491632294458530b8ef61f4a984c77d0c854a7e3ac929ea60f1df497e52e7873a4b9a982c77f25f94c0e3bd92fca60315b42a652ff8ada14ba97ec75b06ae1ea297dc15502714be60fa861aa5ef44bc90552f58f0a18f2979c77725e307fc905885f90be0cd2977c5f90eee243a976c2e306e54bae194890e84af095c1ba52e98c8a18f2973c25125654b968b381b0a5c7020c03f85948b1f142c2c750938eb6424a970c6b104f14b7e16f836aa5bb056c09f52db98c60df468a52d9845e084a96bc07b00fe072a96ac6450c35453e34f86a5229d4b4e39987390fa24b463558370a59f1f7c49152cd80f2141a965c2e3063d4b260ab8138a523142c94852c783ea4b163648620a5870e8495e52c18ee215ac3e490910bb94afe1258370a323229c465890f0a660bcc3c844dba322136a95ec24b25654aee0f48274a40b115490252b989c24ade2d585f0a54b1df495252b5882a12e2959c37f21e54ac633187a4a55f0f741f952ad8f024aae37787cea4eb0e7493a52a990f22272953c64507fa18ea952c663253b18ec320869f0de623dc94e820ca54715a43c652a18de618ea94fc77d0cc61e943d3856906b2152c1fe863b0c821a7c882929d83a6186a94dc3d9082d4a6635d856b0ea2142c2d183eb0a5e11b444888a8a52f16c492e52958b0e19b43d2529384620832948c56d0a954a3e362875d0f714a36494928b8f1a4a2646b8918a50f3e0c7be85411e0d4a164868930a5070cf418e52618d8a4982940c159027149fe27585f2a4fb13f42639052a4f71d2c324878ea4f30aac156824f042149de0af811ea4eb09441b8527386fa244a938cf8b1f061e2c7b442b98fce212415c526f8c9246fe35d91bea4db07d418e526b8452087448e526987d640ea835c3eb0ad6142c3a8906aa4cf1f6c3fe5265825a498e40787dca4c31d7484d525f8eba) (q (ReplayFast.packedGroup 6 0xf5431c54b181de024ca57c485016152b600d8069016152ae86d811ca947024c066540982ce10ec2ca53e1902a04aa9e7c6b728114e6e0ae92468c7314f431c4af38c96194457952f981aa1faa954c7fb0169494e3f981b2a3574f8441151658c92192c6c9511b90d6213286dc02301613a860a1812a9d3302c4011811e9ce71aec1f59252929717ec2ff83f691eb23d43f349499292252c0424dd7887e0fd25b4c2cf047a1c52526caf7160a191c57f4a2582be491a504c43f01ea120c2834875873221d448949fd81ea4f3a32ec7e90cb927ce19282a693df03d427f49d588761e924dbc5bb16d1268e11a81f69337111c38880fb0a0926363ae87c0927b1b543b3911e92771d8497c4007808a001c73746398862173424e84052552136230bc69f0d4a0aaa307c6c921350c660ad939a80ab056c2aa805388761642003c00700923a6c02985551d3e015418c8e6d0c723a6483983d900b21d8430786171d4918e618c8e6d00923a6c02985550a523a7a18cc05500923a6c02985551d3e001c0238e8319760c6418a875b0ec239f474780591d3218e4752823122c918e63c58605144901661ec83f680ab012474d80530aaa3a7c7518007008e3a0c041840f087a10e421b90c904223a9474e8e991cfa00a42e686050a5239b465d93e90ec217cc504405380923a6c0298e9f00aa020421b813d1d32042c2948e6c80ab014c74f80491d36011c74190671d4a015409e815702aa05647368e8f0f5a1e2c4fe85290a4e15ac74c8ea1142e0f641f9847f0be50156003802b021639b402c86170ec20fdc02a4617800e011c74193e31d1e1e2c4d1852905f23a6473e861707ed01660248e9b20e601562948e9880a7012474d80471d06419c752800702b610ec09e859102161d6c83987a10eb239b474c8e8f064a39f417c86051335001e0238e8300923a6c6eb800702b6155421d813d00564fdc31c841a800f011c7418053045e08c43d68e8f1d3e3a943c5822d1bae012474d80071cf2016474b8157136e01542ad93f71d461f4c09c8a4d038a0e5c1cd8a1713aa26342dc911b13dd01560238e8300a608bc11887ad1d1e3a7c752878b000e39e40ab813f13fa07142b589f280a7375c0248e9b008e3a0c0038e7902ae01547478053027a00a49fb86390421014e0238e8302ae012474d8dd70ab6014c9fb81db02720844a52840f1ce64f8c0e083c1061643947498e6d02f624ea02cc157033604fc09c811100a501560038e7902ae011c74180491d36375c02a80590ab64fdc0e0813880b304f486d863927ed015e22d84be80ab001c73c8157008e3a0c0248e9b1bae0154108802903b6014c09e40559d3e011c74180491d3601346eb86350c72529475293f70f1604f449e840f0109014e2ac855b0e8d001e0d580471d06012474d8dd700ae15642ad874727ee076c0038211042a01fc116822f02720e8c1e7400780923a6c6eb855b0ab21d1c29d8e9f2946011c741800700a6015431a94a51d4a01643c58e8f27c60bbc183830b1d2639b40dc818713ef2094403811a80b3014c02a80592355221645e865c80af3a7c0238e8300923a6c4fb86230c6a18e4a5280571d49197641381b880af375c9fb94a3008e3a0c0248e9b00a6015402c805729563a3c3c5813d0102055473681b90a52209c74c888507b2197430183f6a95705649f1813d05ce044c3a349f79d3e011c74180491d36442c74c94ab2192419c73e861f1d4a18144fb856d144952ae83394ab02b21eb2a55c13d20ce00a43d694a9845e08424f9ce9f008e3a0c0248e9b13e615b450b94a522163a642948e6d294f042c0aa813ca94b18d431c87a4a947173c7514fa3850e3e8aa50c22d04761902174c1f7064a08dc31e425585d209541b852938c864a4c31d549f8c4208dc84d4bc589a613345e2549d8d9e09eaa0bc74b282d526e07c80fb079950362b98767281a1772a4cc04d009606a24a3c947128a294ca4bc39f216344e4858549588aa16ac2cd51398e8a44e2a49c3a1228d52462f981c70392523433d948f8e360f143d6548d9b86021433e87aca86b0faca1a54838afe1dfca4184fb09f2370c3d487ad0e6e199c255855ca9071aa435185f30e321c4c0e39482a9171dcc88f5489805207da997c757265d521e37386670e2552164008820a8bf1ba4a2f5325870e4c92a41c67b05ad1c7616b871b8e3a1a7c38d54818d8213cc389547f8bf224a2a3ec75722d951ee16d87790fd951e63c187d2a8ef105499494670ace190c8de823128eb00a410654738eae493aa38d4450e014a3636b85f90c964a32a37c159027d51b627e9052a8d70e849855139a272167aa34c5110ab9519e20a87850ab906ee3f481baa8cb0ac41e85463a0ee1ac41bc54618ca21e32873c5fd21cd517e1d087d0a8bb24cc465878ca8b745e449c911ea8b3115483b545788b612e2a2ad4150f19514e3c692890c4d5146427891aa89f16b4a26c38f0d9a1efaa25d11f0d2a0da2a24c8511196243c180851d0f21511e3c794459196240aa21c7850c7551063738712a87f06fc2c085f2a87b1ba48ac543b8f1614baa1cd361223d49fe0e1927ea86f4abc1f983d90ab950cea198472a86b181c236943391262382179c2f30fd950c622183faa85f0b6c3f6542d8cc61eaaa15c40321b216ec49a8897094950a642e8125066d) (ReplayFast.packedGroup 6 0xc2e0af830a800b012400253eb82964faa41ec42910794a363ba928ca7f717f49fd52c18b6e4b021f0c05107c1516e3b9945aab8b054cae255b3886256ca8e0c103238116fe04685bea6cf036c9b354e5811a5392aa0c1432a8104ce0398132a7ff053c9ff52fb82164beaa15c6e128554f5622493d4a80f1ddca0347258d221c92a45c6d52915466e026919aab1708e4ac551278b5e449aa6dc14b29b5539e06d94e6a9db036ca7654e1885e5382a6ec14729b955ee22f957a96d31b0c5b4538f81aa4e3a9efc23d27bd4f9e10f93e6a7fb08849fe539188864e4294ac77d252949ee3b4927aaba311042c849298dba24a2addc15b2ba156d621e95baab4308dcada4481888e1202abec43d2b414e7e11b939eaa070594a81553988ae55f2184c23506114e5e11e9396a9df110ca7754f7846254e2a5cc44129ed4d7e10c935ea82f1adca0b547f82e652e29edc15f27b54db636e947ea4d7036c9b64e7581ce39d2538c76f24d524763b7891c92230504488490b8ede242a479c7b311e5048e0ae8122928f251c53855c781d2571a003c043000d016621b8058a94703a4a51494b8882252a963c761258d4a6e21b929a895710e4255510383a6440a87ec43721f9578637c80c7055d516e1cb945b0f8d567e173959ea63f0b0498f55dfaa5618eaaeec247054d576e1c785af0f7d5766345868f2705575e2248594abab115488355d388aa460a8c5c239231557462ab813cab9f243442d8334ab93057cae4555b87e6556c1fb55cd8862039c3ee55cb888a1642478c87d11e157267099500ab8f024c9c386f9019157163c5834eab871e1432055c1808a051c3f455bf843e18140e781e4ab7b1d6430d54cf81da0334a6792408543094c1509240ab7718d420c55b98d4612faadbc6f909794dee221937aab6b184c0fb402189e613ec01083f2ab67173425084d8ab631b0c38b489b91361362ad7c6ab0d62130a000c001000605b2ad6c7f321e956ae34f86ab04e956a64238828ab4f1dfc2b355a581de03326d7c23b1b5d568e07c8506ab4318b42578418aa8b03d4aa2559f85ca00ba9cec1d3273956761ec94caab3703bc27f55998d821aca88dd11b0601466e0ab919aab2f1e0c8ec55958dee0ebc3e85593889a11b2ac8c757252d563e39b873d0f51245e2af877f122e1572ac6c4390831562e11a83c104e554f69b581032a794f463fd880f016e002409442ad80fa4f42152c2ad0d560a924c6c6c5131924e649c87caab1321b496f5583ab0655b45c055878cce1eb2ac2c6cf091d07ae0f581dcab0755b42d28a6aab03057408e810f0b3955ee28b859caadb55b4abd557f8eea15b4946557d815a093404e557b8b420714abccaef0b5255ac6995157a2ae3baaabbc241123d55d69108dacaadb1694ab655738dce18eaab8c73d0e6e1e92ab7c4030c92420aab6c5a10b462b24ab5c4550b3555a60b6881b1009559e21583d5093a5432ab2c7eb117e15eaab1c3f32a560f6c25c5561869a557ea8c8128a9e7105ca79841aaabb022406a80a6aab71b1c30d555984be1acaaabc01103c955561ea9522aaa71274a9145c98b9216f2aa8c1cf0401553e9d680b0aa9b00e421587eaa4a7494c053554b88760212a73c08d29cd53ee0b9803301ca050ca7d536788d24d9aaa4c79b0f420432aa3c46309b1551624180b0aa8720a40d954af81ea52baaa0c171036509f607a8485270224aa139c2730d4a09f2a9fc089030a01848d283e7014d54f684c8128aa770594a6f539782ce4e5aa9cc635042127de4fb81b2aa6f05e4a925535887a106a307c60f03ed54ce0789531891202c2a97c1670f4611242c851aba35606c2a96c0f1016143ee08d90fb036154ae1ec843707e554a624184fea72b11042c645bf81b612842e480b7272a16faa93c0e108ce029aa92c08b014d548e2128404a383050c8e0812aaa4308f4042551f828a08a4a8ec1292a370d3ca8cc869102d545e06a846709424e3aa8ac08901aa02daa89c6712a231af438a550f812603a4058550d8a8e1012a85c23721a954260858318aa0f42649b555058dea1f52a81c4450bd2164a9dac0492769005e00b801d01095406086811ca9ff109424e84d8a9fb01e403e8594a9f7011497254f9921a239c31554f789120fca18ac77f0efa106a184c30903ed0c2e08f830b062a1d1aa7ac4eb238553ce378863ca9e3025404b86b2a9df184c1fa54ed894202da9d1c443274553ae14380b4a9d3209c0d854e7893e02daa72c2830169538e0cc93f4a9c30f543128406a9bf00ec0788084895b12b425986b2a76320843fb80a6a3bb0e449d8429b8d7a4772148c29105361acaa6ec5410255536e08082f90235184630883248fcf1f9c4348348a9b300dc0a38045086a4ce2a6bc1430206470409454d5865a0d22a69c027019953460b0811c97db01f45f641e78432073c0f34005910e1fac00284048cbb038c32e54cf81320a440664daf81f636baa66c039085a1faaa65c43f08fe0fcaa64c08d0169384e18a8a24922b245470981751c31531e3af875d03ed428e36687352145531630488db91b6239a9bec0d726f9530e23380e10155530617b814b023552fe0a080ff025152f62fd85fd18a231543258c52a97703a404980c884f700fc01d827aa9730374a5bc08b014952d60b08594a9670554085811c8c73)))) (q (q (ReplayFast.packedGroup 6 0x5bde35f87b8adbb5b7467f4d339a6616a457756bbad7641dab7ac03f007a0c8a9c2c6e1089a4e120aac33d07d61d3446488a7263246fc0ef878b0636045429c413b82aa04eab32c4150f0a1bc494955df8dce577a917c89111be17dc35d9665245d484649e92112ced577e33095df213550ce35d83eb0d7e1bb4160931b048e112c9d9827903be027ca199318a86302fc15243fba8620fec21f8712ade7243c16f9326add707fc31556d98f625baab63c7b310da5b62b41c6e3223d45c6b63893a8b3b45c4b41859cad3f05dcb4f56f1944a3bea4dbc9b716e55b9e37196e6addf1944a0b85250f195bb637690deadd321bcb7456eb8e4a1cc448791792dd324cca2547258d321c92b73c6e117995b968058ffd0a523b92afac6ed2be95b8e2208594adc3528c0d056df82322abab6ecced19be55fc67e56db9fde289477f52179f0e485c77f5327981e4c9c6385177875a45dab6cc72d12195a0e28b85192d061acab6bc781239d5b562288492a5ab077c3ae92d4a68f03fc0a09346a4c7498c0954e238322388ab69c919285f1db4a1756d18ed65b3e9b890d0a6371b34851931aad9b11041fd48fb91f6564ab65c7832b295b262d185730e9a59dc328919711be1c9c490878ca4a3010401f8620a32f1d341f592512ced1e563a688a711961e543c886450e4e465c84d56678a16599a4fbc17113ed4c062859300ad8f191486856c5919658aaa1dd1bf07d650eab61c56d2d834344b5fd6a50a5d5af6330893aa2cf098c18d433981c61db4b15878f0f22470421a82270af20ce40d9804722cd5aee89b96b98d5a1d1a89bc2e5226d44c63ba9130ad6f567c3a356b58a1659c2396c6990e5a0da27ecc6451fb15ace2bf93798efe4de2b58c0810a015abe30283ecad5b10cc3f456ab87d6564ab54c11913515a9e37c84bead4b19141f2909aad471df431d56a18f1a146ca0b569f82e214cab4ec04f00a2190a41cc6b104ed08061008839102959463699650ad37020c1075699903a05aab4bc76d05b65122b4ac6d30c961da431456938f0651a2b48c6c90c391a4e3498470ad1f46b40d95253811603740b99252ad1b040408d5347a68e04a24fbc101029227dab45c64b0ed21e3a415c877105559c62fc9670ad130434090568782e611c2b42c45b0b3521564558854ad07094c127802ead031324ac9567f88b64542b3ec52f2cf322ac42550d18e9a4342b15c74d2c554bfe28592feacbf1d34b3c83010a4e14b4b2f8794acf31d34b3c567b8dae3f62b3cc85310ae237c49294170a4a1e52922c6f9248959de1f59416aceb1be425c50d18ed64342b39c08100fe1a22b12c6b70ca21c027ecc4c90e01240636b86510d6e0fac264941712021c0276fcfd9144a3b7aa11c1f52cba009ca115623848e5894b11910304e9584e31e96130c8559c63ba890ea2330a2488c8628a5d3210446e82890e0607e4974566f8c9636c2b36ccb72cd7191449d41dd85ca0772b34c6ef0f0218f2b33c56d0a65599611f869cac9f1bd4b2754498e9a5122b31c44107e5077612481dcac9f1144b275661807e00ec139565fa82a505a980c76b26015976963893b2cb7110c1f956598d721adc69b53178ec24c5ab1fc3eb2c7d437636090dca64f1db4993565782323b52b2ad57f16010e1612582e3070a0ddab29cb071616192c58051558dae4552b28c64b0e05593e27084bea15f42bc89c8376ac9b16642cd87450d620ddab25cdcb2c9336d43248dc0ac8f19446e2517786f21aac3589176ac8b1cf42cf564397222d140ff8b1ca8331adca0c5641a9e202c2b1fc6b70ca2505c4808702ac7b1fb446c563b8d3e1aa4247563988820fdab1bc6632c6b1df431e563382323b621edc3db07e558c603388a109b158be3ac8663254a186c30f843707b21b1c1f9562d961a2b94b15c76b0ada1e42b14c0830b21589e354859e91af235c47f562584f2543c152562384f2543c98e5621809a012c0d3561faa56426c21e949fa93e1a1c84d561d91ee083ab0dc7690da6192c31492890f1d55fe3a6957eac331de42fc840329f2212c19988b70a9d585e06381a4ac2b23ac31551518df245421d4c25107520de2995c6510e961adca07893d056224d49958274ac2710f4344561185a6583e3618718a83f1ccca0f52bb84924aeab06c0bd097504ee085813aa26f1d1417391370b3d582e2cc859b0a321184017560988aa448a0eec1e903b9430627a90c0ac0f503c49e82b3056a24d4b038841008e010c146401385be0904498801310da0dbab03c93d126a237ca0b89331196503c32887672c021e340a994cd10ce438ab02c6eb097d580e1258274ac031944affd3771279480e0ff9203021157f635f91d90e661eeaa07c6d50d6e24f4328940eabf71dec3e8485f83fe217cafcc649241557de376824705821b0c153832504e947de8fb91f8abeb091c36186b2abe710f420b55f18ea61944af151458d86116c8a255ef8a224812af6c7bf0f7a57ae34f87330fa1511ea238702abd300941249422a1671b3412590b2abcf19448db54c58d6e191ca628108a36f0e6caf1936112790f5e27c91b683fb1ddc0ff885f0213191c9054091838a0e8c1e64013926a24cc34e885d121e024419a810907ae07f4009882102d9579619e83c8abc70d043b6878ea9f317e4a7c402180820082ab0c1452ac1) (ReplayFast.packedGroup 6 0x11c25f0d3250eba37cc3c4838d24922f84697d2c72cba24ec0fa907b004e01ec11d970497c34c941c6875d24921b14963965d03ea4a9ca11952b005600b435592930e7e507c98b83550239217e0db839705be37cc9928a0b0ebe0e3442f92492b2e24d446f88eb1a5e5a846c8916524161b349538be09a5f364c697926f1b35565e49e913d1b35282e62490f1188d217e0db839705be1d9c6f987b3264a1e243af838d24921b348ee91d90b424a9c505858b10be565c49e96a112665d0c6b8559785be1d9c3d98d7317c6465412086e3270605ec48f4a0b8bfa0e5c16f87850a221d1c17282e72b9a24f4b508a0b2b2d57365089597ae0241da953c2bd2c4547665758ae721e35a8449e4df38f124c946afc6bf26420e3c16983cd0792058c4e4c35d138f08d4ad58b68938b07fc437885d0669270e1c78dec90bf1e242c585f71be615b46b8485592661f3220ac5af068b0e3cb944327871e0f320dbd3250e9a31c43b681b70f8645fc67e832719fe192ca3c8ced0ada495c3ea8bbb0d3e482c99088eb2e7624841a08792864f4c940db87c318e21d3435f91d92bfa565c990873306f633b4b9d96f7155e142c2b6834105b6168408c8854836f31c4992874d1a0a0c9c1cd8bbb036e1054676850b068a5b7422d859c868b33f436d8c7107362eec5a787b10d7e0b241a293212312303c66f82db0b7658622cec6f92635105667e86db18e20e6c5dd8b4f2e8a33441a28cff0c961ae420a89030e021314264967f19bd1056325876d11d2232cb4a832b0f1d0d1635f82c90dda1c5438c8fdf2e96111c06384fe836f31c4682832707362eec5a787b1138a2724992874d068a33b4285856d082a33fc0db85bb19be116cb3f80c71abe10e42ce850701f2585a2cec45b0de61b2c2d7859c836f142cb9e89331166232c0db44158de61db435f82c90e2a4c84b938645181e33ec1a085f72da61e4a1a2cc711a0a0c9c1cd8bbb0de617f45a789c513924c943a687890f0a4c9cbaa85112e8a337c207952b19a21b841a28cff120233ec3ae86c5082a1d1c84d89030c8a232caf19137181d0d1635f9614864f34143d88c710eda271c4e193250e9a217c67f893d0daa24d449988eb11ba232c878853b254e33f42fc864b2d165a5448595e30f1a0d141a18327181e5a84487838d19f614344c685af19a21ae43818701099257344419522a64f031cbac52a78f6224f449990f1126a237446f86d51fb24c92878c8cb0e9a1e242c58ced0a1615b48688df30c8a1944993893b19f53f662fe87890a225d143c28cd12cee33ec3ae86c50e8e105494e90f10ace056caeb441599a21ae420a952b19be3f6484d4fdd889a1c0495384a490bf341499286bf1fba33f442f8bbb05921bb48e58719088e5d2c0778b4f018e13fcb85c4550b5e5b7e84a924e9fbf01ec05d927890bf31c435f9321181e0b6c1a0876d0e9a07fc42f833519f6216c85d884f06f65b7c1804fdd98e24c9435f9321181e0b6c1a087b10eda1d343c486e71fba162c676850b0ada37cc7ef890d2b9e246c0fc87930c8a1c5431e83bf0e6645b27eec6e70bfa31c499286bf2642303c1a087890f0a2d3cba2975519a254acaef8cfb07d63f74ae48aaf02323b9aaefc6bf0eba577ab0ac6e70592472c38c86352e1613fa992d3252c2a340a0dbc76d0ada58ac196854c836b06d402e81b6ac2b32b4bae96150f660b7c8a38da51aee45fc6cf974f8bf25d3abafc6dd2c315d7665683971b5958566568397072a2e046d696cb17cd458e2719162916b585445a575b8bfa1bcc86f57598df24ca420a8d5f2b5e12ec22882ab088e0b249e957558f0a14442b3855d0c7604d4aeb5325aeaa4c92babd50f04ed5d56ba8902d2ea751642d957518b4243daba7c64b2da15d36a2c85b321ed5d2e152823124f15d260ac813cae4f1af4b935747888e13faba1c74d2e8551563d98d5917d20904b925417848e506a992c7891aee162cb8a50f38ca25154a0b4387870e43cc3529324ae8b11542d79106ae87142c2b68df3121d49be3a6926eae8307fcb4a5463a272518ab9fc64b0c4d5cf63b39160ae77303c8a78c4eae730b4c8c456d18e9a5b42b9bc7b30e9a2a1456c82dd2da3142cb6856c38a165b0ab52c8cb114e1d3429c96a50f195cd619e83cead831fb445189192d815cce1cc893ca45f113491748e38d7e4c8462782dd15e20df408c97290b4216bc69a82d328664c645f488d911c60904435885706d20c041c995e491f30b2447c5731a7360f3ab97c76b23295cb62b6850b0e9a229c465972d0a694e0e1cc86e304824e0ab96d6a521a146563a6850b0ada1fb48ca42f18ca21adc3b3874d126a24ccb5088df11961824178878ead4319442fb87670f621d3449a893311be232cb50890ea2a3031c37c91512e571ac415553198d764c648df81df0c8a56ac38a57298d7e1efab93c6610e295c96372844d0fc52156299885506015c8e06381a6ae4346a4097571f84524b92b8ec6ab04f1504e3719412ae37131425457198d7a426ab8bd4a303495c562b69028ae271b0c13c57118db618aab87c76b0ada142c45988cb0a964a9c868570d8d6e1a72b85c0bb05495c2607580caae0f5bec60e5705816209cab81d1070d524562b80c6b108be118413d802eadff1d7430d56fd8d5241dab7dcc49099230b2b7cc7830e8d)) (q (ReplayFast.packedGroup 6 0x303e3a696c296fb0e9c59d4b7b8d2232b230dc74d0bee186a594c34102320df47694a85a236244a348c69122262a1258bd13710bd1a4634886cd1509238e8df850b2c791a46542869107064d4c3dd4691950a1a440db83930e9a2ca458b83a7074634145f48d990f6617dc4798d792e8a34d435d83eb11b635cc6d088d92cee181c6d3864511c61b9c1da8714962f2ca40db8b7d07622c5c5bd81b7072617dc5a787b311e62dcc5d1d6fd22b12df634881b7074a2e0a594c691036e2bc41d38a60950b06dc3488b81074e36b2539c5f711e51a468c286cd230a1a441c190bb14e62a1434881b7073e2df2542ca73230a1a441c181b707260b6c5428c49188e092c9954a85a642461242fc5fd10bd29ce8c2869107064d4c8b64691a30a1b343484a0b83ea4b1c24482728d23303c16f8691230a1db40db839326422ca41d18a7307e2282c5428ba29dfb21ac4894a73836e0e4c53991d9150b2a149c14b29a30a4c8460786911dfa42ec1bd8be116513bf616f8b7c99f71bcca214c1d8f0a2ba2607c691230a06dc1c98cff127a24d449988df10a233ec60e8aaf0e9a0dec1c68efd181d33ee3a686c50d9633ec6688651237d30760db83930d2233fc49e89331196214455791850e9a3074607834105b657c4af1811906064b5467d4ced83be5bfa60ec1b707261a4467f893d1266232c453893511ba23ac46f86d5230a1d343af92490f8233442d0967719f62d3c1d18bbb2e8233f47ec96c319d92a161bd90ba8d23461435f93210eda06dc34883a3183a2a141784c1d977629cc1f88ba2950b461435f93210f621db43a687891266232c60e858b150a575c285856d1c065bca542cad9150a30b61a0962a983b461435f95db183a191416996fd0e291a468c286bf0f8606dc1d891cb0c8a4c843d8876d07264cf460e911f0d2230b4a1b95d72da20b7c5a755d798720fc46765455a12a1ee2a1bd737155d30b60db83930eda447c3709437036e0e4c3b6911f0dc22d3c83c83f1185950de83c8acc983b461435f93210e9a24d449988df1196578c60e91bf2226311a99ec6ed08aa4c6a8c2c1b728aa1f0ca1b87b10eda06dc1c9874d1a064cf46d282df189a24f4b5091851266365c465838b03ea24ec32295ff0f1a0cf42b4926d0636507c3a294b30ac150de0db9455286d573635d869ca86f50dc699876d036e340c57782df17020e8c5f382410dc60bc49c1891f126605ecba688a71ea635daa1bc1b7286e51561cf8b80a86f5154a1b86c10eda11546818be715de4cf46cb82df04821b8c1789383189a247c499876120ee05ecb968d76a8ab1db40db874d286e5152ae1c3412b2f04641be830091e7090416f876d0e9a142c487886f11e60da40c1817b23295156acb850928a9565e3d8959705e22f9aacbc5f71266243c16f8d02a8ab11542fb87b1072641dc84296e7223e24cc6818d7705be142c4875437836e0e8c5c0533d9a060fc457748dbabf2236c93753258dce5c9c33087850526473a98bc74d2ddd4c3e22d964522014a763618714a50709e4b088715088e27ba939c6e72e4d2df60db839316fa43c45bd50f38e9a0fac87951858f12162c0db83930e9a36b46d28d77127a142c2b691659266380c48750278ec23b7a804c6e72e1d3d4e3a696669dfb0d0499e4df382323bf2653c2eb06e5322e1c09152836f42a40db4c0182323bb254dc16303950bc61cd9682836f4c948898a9b264a0bc46579479192e15b428587890b1637cc654917f194e192c3b485f9036e1ecc3a68ca50cfe409c60087ed121a2364473967726da31fc64585af230930061b082dd20120e346004edf8ada1d34b604d9b857a505a54dd32522262a6a6b8c44b0b3d2ba684d952b25392a6e992838f1b3616843c48ae90b1606dc16f876d05e237cc3d98a9b1b3235c4573917f0ada19fc6c885f922ca4654804817b1ea52a6e9928d9b0b5e16845748a9b05e23b7c8cbc7d30e661eec34f87d4a0f71b349904edf9af234d4285856d232d366e992838f15d22a6c0db82df0eda0bc43d993250e9a57b46cc8d790bee194428596ce95d32a6c0db82f1264a51e46cc85f70d6e0e3c57485af1a6a59dc46c8d731b271b349534d73a0f25152574ca9b036e0b7c17893252bda42246cc8af11ab219444808d3524921d7c627834106fa0464b2f8ede95370bc46f981b70f12369c8bf94790cfe366c2c58d7322ca15b4813839516fa4f1c5f1461bac7a59da1f8c37d17c10bc6992838f264a186c1788ca50d8a1d746f98ca9036e49241f88399254e2eb242fc511261d0fc654d8ca5127a24c443692a7175a0fc49398c0087e324f449988cb0ece1d34b2e92c7127607d41f886452bfe43443c6833d192e15a4a0f943685e34c941c7861b1be632a436a81b7264a0b6449e8399175a449c63f963f05621b34b1142d98ca21adc3b3874d2d420bc416c8c010ebe4a0a30dc1b7072e1d9c6f993250e9a217c1a08be106f60df46c9875d0d8a4924575893d2bfe4a9c49986450c96232c84d861b15d258aca95939d2b862b626c9c85f036e2f841be839705be37cc8ec4be186820e5c16f87670f665ba4392969690bf06dc1cb82df0ece37cc992885f0eba1b145f08c49127a24d44998931150a2244436838f131a49242d08c1d254e1ae45d1938311e605fc0bd972d187241dc83c844b2df6) (q (ReplayFast.packedGroup 6 0x1d345718a7715aa2b24285856d0b7611348378fcd1c020a0cae743f187a21e2442296190b56131427483d1067a0f341cb82df0f861ec43b6874d076248ac5bb8b6f16c6142c370844d20de1f34059893310ba59c419a8b9103f2435a19cc2470551004e0db833912c20e5c16f876d0f120af40098239077228941ae816707e21a641be963287e35c545714013872e0b7c3b6874d07e252540094339872e0b7c3b681b70e9a0ce40e28a6b1da6142cb6c837d165d0ce61cb82df0eda0f441e6833d12ca0e8c19c83f187e21a663a68c630d32310a19cc1b7292a0ce24b2c39705be1db43a68b9514d63b4c34cc50b0d312116afe81670bdd056601081b7108a0b4c0ac8961838a4e6c1e289c882b314443c4896104720d74040858102b20b624b0d5ef0f861d341e582bd0762004c4b08b291bc2491a4b0c39705be1ec43b68c2718c62e9c35c86d5127a1a6412089350e561a74225907680270e5c3d8876d151e2c1c4b28961159229dc1a086d5127a1ae46f58012908b00840db8789108a071c4f18da106ba08f438d85e7220e3b2e35186a90e2936864f18a73838e1f0c9a9946493c74e6c0e381c52bde14441cb876d0e9a1e244e4833d07760d7411a823d045e29cc4f192f51b41278e152950f04e527265358b29165d21160db95ef0a2200843c483d1079a278c1d188451392378628880810b0204d416c4a8586fa2e9a422ca25067a0e5c16f874d067236844228c6317e64b6c5424845872e0b7c3b6874d127a57fc34c89351266191444888cb108a33ec9948791186a1ae42d4851b2d01368619e92d91b4237046318bf325b604640ff8eca86730e5c3d8876d0e9a2c1c4b2896114ee2b2436a893d04821ae448f8933002621744658de5067237824f1c3cd07a21f0c1d8926d26a605644f1526d8f120f44af7926d06ba08d4117824704e656aca1bd50f055150ce3c286f30c7929ce53992f5ab564bd2936c78904fa57bc04085810be641e42804da18eda1d3449e95ff1266192c4228c5c94e71e2458396532bfd278e28880810b020b662af85610f0a249a13ec07b00f20d72010c1b70f12278ca19802104fa071416c82d3072e0b7c3d8876d0e9a29cc285856d1b421a645f98d4311e616a46cc85f91b6a37049368a41147a24ec33291eaa4db0d54364965d258e07d4a11802d2a56507c35592928d331ec449e96d9126624c4487886d0d3237847ecc17506dd368658390f1127a4d846d04a738e9a361c69590f10d7235ecb358fd885b316ac90295fd0bde1cdc3a282d884fb50cc3e183b12aee0e5c16f87b10eda1d3449e8df71266243c2858b76804306dca19839705be1f0c3d8876d0f12519419e835506a650dc0e295fd0b56585c13e926d2cc2586427c802107ae4b1c502899314e628a2b0cc71b2a5e17ca13ec5a10e9a361c6a1850b0ada36646da893b283607d4a97824d04e609f42f956178e9a43c449e95ff12661914465962b127635eaa1bc1b70f8650cca32835306aa0cf41cb87b107620f340e49437172a2ddc4bd897d14d62c741eb808511e61c6c3348673244d50de1cb82df0f621db43a690f1127a57fc6fb89330c8a243c49d850b1af550ce15e8091286e50cab0ac6c111f157f62f795cb0be1510e12c82650d6549b63b6874d12c6259c5648a7707ae1c6c2f986450ad24bc43c98b0112421b9cb9388df237e2be24f1c1b724da57bc16f876d2886278cabb81c505a20b4c5838bf30dc609049c1891f02ea05fc83b8e392bdb118405855db82fe38e2abbc2d31729278e93695ef0f861db43c4946506aa0d4cb309577038a576caf684f900420f5c963804d00a2259c51489e30abe16a41f585e3207557b6361871b2c2217cc35586e70afa508c34255db85be2c1c5f986e304824e0c48f817502f641dc75f8313276555de3e19465067a0e5c16f83b1079a3f140e48b950d8647bc0678e972aee217449982f1223e575e3708bd2aaef0cd41418b1ca88706dc15e926d012250cea2183552865510e04883d1038e50ce5ca9353848e598436186ed11f2472c13a922d26a547668ec878ea4db57bc288839705be1f0c3a686d521e224f449a893311ba2174465944328660cf4a3282b12aee278c4ef8d37226e49b2abbc6b922aa1c0c322864b127636c49948d5aa8cb0f441e481c50761510e15e9437872e0b7c8788091282e2e22a19c6fd0eda1e2419b87912d1604942b485610f0a34bc6d85413857a02429a9c23707ad4cf61e8829307954b56279871a950b046454252a98bf24e9490551d98c8a0f5c38d5185881e18ea8b8c4f30be1446e16480909fb324f449a88dd0daa57fc381833d28c93b4e62183f115c53686571917115f136662fb83eb2cf935e60d081a30746528a6b9ca6b108a2cba67dcc27108a2b2263fc6e32aed31263a6878915220d04b164c478e6e4812422c8cb10ba21443b6874d06820b6c08c95f12bc65a2c3c88337060619142b4812503be15842af87330f0a54ac30f8db0894f1e142b040a1889a13248aa870108e2089c32280a3014233ec15b83fd108a4aa42534b7d8b7633a25bdc6c70ec2303a16cc35502c20c7a0dbc1b7071e2dea0dbc691036e0b645be8cae85b32dec34881b707261d343b390bb224e329463f82d919521afcb9485a105a650cc98c8bad2826236216ccb7b0d2206dc1c982d91279) (ReplayFast.packedGroup 6 0x24d4448815903ca350c58386bb210a50ca497cbe1002624dc3ef8935112224a40ac8af91a6e36d42699659210a49ea42cc6450f165854ad841e5872e0b7c8784155848e004c2e28be1072e1db40aa913d10b21b0c594906f248a17f45c8415582b224a40098be1072e1db449981e511960554bad8d732392091c367975b0f1224bcb0c4d7398ae317432491c882ab24cc46581e51252004c5f081590eda35cc86b86b50d8605548e489370fbe24d4448892917c2194457c95c31a6d05568b28d431b6a1d340aa50d783ca24a46b989331196217415e801317c205641cb876d05be4aec8e482bd048e09e4a8782750eda191486f96190bfa1bcc86b94f103f202c419a80f1067a4cf242cc93d2c2e2162b0cd649265659baae1cbe1002624a40ac96190ca2134cae1927b8b4e17146ad84fd0b7249eab0ccbe100260564a199617a0de2e52a19c5a70b8a359c27e85b9098e49ee6df90050316177a86fd50f0dda1c5c15480f5219202c42fe94f083cb1d3c1a0892900262f841cb876d05be24cc42e88cb066a578c3c881f9043e19142b781e515c62be4a19927b160124a649496171266232c009876d21be586449d8645239158660098be10eda0b7c5d38a8f0dc64e0c63f818302ea5864a0650ad8b7242b2b0bc01317c20e5c3b6893d223e45f41788bf30d3246ec2db866126522f7286fc74f0682004c3b6962d126524a60ac8d9b048e1b242fd8be1072e1db49229623186a1b8488f893511d6585c22a96ed21be318c3798c5d0bf2192c49490771885585eb0b92a6ac471b2412385fb248a004c5f083970eda0b7c1a0874f2c4658b646585730f21588e49996e9223e0df43708ad4ac3316e42db8c3520f2310aafbc5a302a935ce0098be102b20e5c62b8c271ae6318cafb961787462cba497c2d30d9e091c13a81ef0d9e0b4c4978278ac2b13142ed55a9ab5206c20aac8cb02a94c563759314abaf575c5f555ff808e011419d55d79ab6570e8378b88aaef07d43649495284657a435894bd849a41a2497c6ed239623e422380f50d0a17f449751d9867a0d4c1aa91d8a8cb17dc35d869c80272f840ac835f0025518616993818d8647ba9bfc6a9092d1a763d986e304821a720aac57302aa1e42993c74f2bc5079649988cb10ba21441cb876d05be0d043a7837d264e0c0419a83372706079417f5363a6c659929a9c74b28c14c9e1cb876d05be0d043a7837d0f22232cb744fd98d72134c97a85e10d363f6297ac4d30bc2062c23851658b4616945624c1989a630628a4c645063e1cfc5744be197c2116c85b8c318e6e167a5f0d2f5264e41ec5f04c2f836e15cc3a6876d0f120b7c3d9853b0b6e142c2c5916522f92f860db874d02b2449c85d83970d9a1efc8a4839705be30bc5f0837d15a243c45674c2f986243c4617532782b245b439b912724da167a83ec6bf264245b4169907d07a2271c13e94c7004a092405890a6a29315cc2d0876d0dc216e48a49013281a4174499893726ba232c3ef8f010f22176c0c38341098e29fa97ac15922b549b636182d30d621aa4230827926fe5842927c35507ad45c6361907d85a609ccad5907ca2c70e8c6c95157848e09d283ec27527025842101c4c7040507962b781e5102e2442837c0c707460af437c931c83cb073c0f242038b4e080c6df4efd85923b4e1d1920e9bc313ccb0a4965874625926ecc64b26d9080e0b985de83cb20ec419820324f607926d0c3a3264d35ce26993ce925f53c44974b278b7241f20acc38b02b1216649e911f0dc2359a0accb27071e0564348876d0e9a15cc1bd839705be5ba4465878d0c8a5b642858be12bb24e0c3c4885918c6310c36a893d21e2192c49a94bd18ba224444b88dd0de64ca454790df186a16940508c26964f0e2c5934cfb8dd6458a594d17d2e9a4882593c38f02b21a443b6874d0ae60dec1cb82df2dd2232c3c6864510b229ce36191ca93c716e426685da92c31afc8e54159871e0562492c5ad038a17bc2f895fd088a01e4398c501188e493a396ca5f13922c9a347c6e10b761f320acc1590e9a0dec1cb876d05be0e2cb6c850b1da505660ac896114d505664b0838b02b257bc1bd839720f21a3c59789c9109a3bf458e468f8dda1d341cb876d05be1ecc5b186c32c2216a48e584c50c8a2cbc1a089c910a6213442b889110d624943e3872d0f262dbc34787310a36564a4e4c74d05be570a4b0c38b02b20dec3c4896110b22596169920f038a1bb412382a727c6068a4b0c38b06f60e8c42cc76d05be4e0c5f08ba68d331b8caeb4159872e05640e283b707820e2c9cd8a6b165e0d04b2b4159abde14441bd83970eda0b7c1c581590daa24f487893832dd257645f0945b126a24c462b8cfb151e2e9c11f869b112221b42fd86c90b524b7c9228d73186a0e8c26496871eed05663a6876d05be2c1c63183412b2e213442c886b066e244c0928b9517e602461d181a280433b9475f81751d65004e0db802102b2004c169809087e316ac8b84091872e1e2404881c5038e4e6c1f883bb06ba020c11e85910e3613a42f3922b22ae40aa1f8ca7301230e5c16f87b10eda1d343c483d1067a28941f88091108a58642d085ab098a13a42f1869912c20df408c95971bb221348ca886b12262f724b0c3970f622e9c6218c3511e615b42dd8e008d330e5c16f87b10eda))))) (q (q (q (ReplayFast.packedGroup 6 0x31143f6884d1391259645388cb181d0fee9908c44868b1b1492840a197462ba41fd83450142004c3c48c6b06fa2724a28884d0ae621ac0db9165173a25945fd4ae980260d145288a4f01421d343b686c305a60e2c5178dbd28b2352c936931911be24845ce874d220e16cc0e291ba945f0b4c1c592c703ea506cad58907049a5514b0843fb868a004c58743f987d658f21b7c6610c390d161b785a1068a02821b7c36f002602848b186910ae651441fc86bf26422cc21fcc36f0142004c3b691630d2215cca2891132e8a0fe42b986bf0f124c8462c83eb0826317c37390792eaa0fec61b840f2072131c2ca903710a701e427f44138c9249bca0a91c887f31afc9908c2886df028435f874d00261db4ba28acb26422a441a0836f0d2215cc3c8892111220fe48898afa87f30fac35d963d2c490dbe56585ad2af64a3c1fc926915f502860098b0306de02842d485a52c32352a050c36f2e9a02841b78bf481432ba41b7801308261a540508761149e294458b46958a22116c84494670bc64ad2209cb030826514457495ef06de004c3c48d2f18d5104e57495ef0a2215a49788da10f0a1574209965d01431a5451786b906de2c0c0098d6f18d61b5c1be89c910a62134448889711ba21ac8b280a117f536869788ae90d2a28bcaf7836f1606004c3c48da1288a57dc2fc86d30c961ae4009876d05be1ecc6b78c6b09920d04a2495c2abef004c6e454458f1257bc6978ae8a5e315a457486952bde0dbc28880130eda1e2416f94671b92192c8378d2f17f631ac1ca834125e134be1c58d2e9b430dec1be8d2f18d52fd60098b9c95d31a54517836f002636f4009890120f235ba517d5ef06de004c6a5469586de004c6e7436f96060dbc2d2944f036d0dbe5fa8b030026458c348857328a20dbc34a8a2f2bfe2cc2517c76d0ae643cc0098b8a8d2b0dbc009974516c90dbe5818bf50eda004c8b186910ae65144ba2836f072a28bc6148ba90d72134c87991d918b2317c3ae86c50f0a2ba46d08645186e51148e4436f96062fd416f876d0026458c348857328a25d145178c290d72134c87991d918b2317c3ae86c50f0a2ba432291c91242232c46e836f0d2a1c02517cbf50eda004c8b186912e8a1e241c6875f2bee591435c84d323b258cc5178a2b162e36cab22c38d2bee004c8b197450f1234e4b19c6c52846597469786ab08265d52afbcbf50eda004c8b186910ae65d1435b865121e64d4c49088dd2c2e41e469353af871a4eba8b1c5ad21ed2fd6581801317ea16a42d296191a892fd658180132c661a442b9945118ca0e343af9249172e57dc1ca916317e957de0098b032c661a442b9945118ca0e343af92490eda0b7cafb8db70d8a41e46b496452ca523ee22688faaca73514263836f047e508ab22c8cb0f1d57de0098b032c661a442b9945118ca0e343af92491a8a1d343b683eb0d7657dc447963d20f235a2b1ec4c72b2558ceaf785ad2af6351494783f924d236dab16c6b72c4719449a99445a88a585a60ec0790a012c0e0098b03161d1e3e364874d07161e3a581c76d2e8a588c348857316122b2c35c84d321e62bec3ae86c523b22c0c60e86452392248446e96172c4b41e456b5623ae8a144492585ad16122b2c56b928f12022beab0cd5ef036d4766369864b23b10dbe43788d106de0da40ba85e0a8a31d343b68341139251443c856178dae13343805615872a2ea2affc6c5264157a646591c8ab87240c3805471811a4e2aa19c3a722fd4dc63b6864b2e824d8e94491c8a1bf1b143ae85730e9a229c46590dea68b0f94949c64524c149ee5c8864b1729498e3c191e9874e1f4a8ecd471239146ee8ec83d0a2fb1e441a08c6aa2cb0b7c8f451558fda246c45190dfad7e472286bcc591b3230a26b9c74d0ca236646a24d7198ca316469bc5f726e24d4a617c0ff26892f86120836896531ae48aa49dd8dae1334b12478f8f1207d449d92c7284634bcaf486452a561aac123878f25260cf4a0f492f84920832494c17518fd21661ec83f48bbf191453942f18b665a12101c5b720b90566266870682ab134c35c8706820f1b54380401382aa004c5f083970eda041c49e911f22fa0bc43688699237616dc5f9845b0bfa2f743619362820f1ecc16f893302b21d2c3b685f7121e142408381e588aa167a0acc10708aa24cc453815512522f843b682df15f22fac9c18c7f02f6060c83b8f531af5041e49988cb00261db416f87b302b217dc3a5890f0a12041c8e44159926e1f7c49988a702aa24a40098be10eda0b7c57c8beb03ca1d342b985a5270631fc284817b0a65041e3d982df12661db45f080131252055449b87df03ca17dc3a5890f02b20b4c1cb86490caa194c59482031796277469f938318fe1b9c0c181070b724214692420396521db45f080131252055449b87df03ca421410141078c8a56c4262876d12662174aff89370fbe21642ef85db066e06b40d7856f020e498a101c2df072e1aec1018935125e2f4a101c5b90b4e24d44488dbf098e24dc3ef893110da080c2ef818b06d52ca63b68be1002624a40aa89370fbe079449a8a77159224be6b8946483cb0b7c57c8d3717d6169c9c18c7f02ea42148568d5a82b324cc3b682df0f660564284851103ca17dc3a5890e83cb24a400985c517c230bc6bd4159925e2f8400989370fbe) (ReplayFast.packedGroup 6 0x1a5e0f685f907f6495c956907b17e20e546fb83a71721186e9568d8083db0fec050874d0eda1e2416f87b3121a1fb448d88a30c361a442c5857323921e44297834103da1a5c5d0874d121a246c8e486450ae62c0c95686c70dd21afc8ea46c795d2249234bc3e50c8a1db416f87b317ea498461d86970c92181461e8c5b1f3d07b616f874d0f661db43f688a30c361a442b98533022a243448d91c90c8a1e443c480a10b16243c46883fb03da1cb436386e91c0a41642d984630d82472c3898715098a138c24294cf0bb617847308e9f0b6a06149c746c78eda0fec3d982df0e9a24343c480a10c36162c348857312361e448e486450fda228c299811503da1cb429783e5165627243b08b790c3e1b1c5ef90c90b6649ec7da83a70656408a595c5730e9a1ecc3018d37175250cc5ca472d867a1d7c1c69321063e1a7c39f87ce83db1d343d987ed114615cc297890d1236472432287890b1641ec0f68d870dd22dec70290591af616cc30290dd0d823e7c12c871483db1ecc2b9838b03d9186e16f874d0f661db4486891b07f6186cb68962b06821cb45958ba1a55a31743258c630dd241d45974b2b8f660b7c3b683fb0e9a2434b68891b2c560d045d0864516062a1c5958961174a23ce1ca88f296572ba462886ef20ea2caa5d0c6450ada1d343018d990c924ab44928c5318411cb616f87b30eda186cb6883fb20f61cb45d086e920ea31245c44ba18f660b7c3b683fb0e9a186cb6887ed114615b4297864507ca41ec3968ba10ec23b7c30f869f17be41d493d4ba18ada1db416f87b313932ea4377907517111cb6322856d0e9a180c6cc8649255a34fc6298ba88c370fec16f874d0f661db43f6884d121a246c0508d2f18be186c39689c924be30ea396cadb15061b1485d83412bc60dec3228ced05fd186e05083fb0f660b7c3a6876d18be1fb4426861b1ae21ba483a872c8c371ecc3b682df0e9a243448d890f10de028430d95f1183644a494b837b0e66459485f8ba09ae330fc4e48ade9a5f1ecc3b682df121a239c5bb83a720ea4f1c8bf86e917ba3604ba08d8698bf0e348ad4c5b864a5b5a629c6e929012dee35e8b7a98931af48134bf58eda0b7c3d98c4306821e4448d8e0312192f7e37787810c7a42fc9ce4ba98e9a5924ba78d371b6107b63a68d371af61d8448687ed16f2246c451869f0f221e34299833d0c8a192c08a831b1b0207cc0f687810c7a42fc1064ae98c961924629492598a234dc62d4697987e34dc61d43fb80260284492850b0d2e0fec6c785730a3a1afc99081b7188a16b41a096da924b2ea449286970e9a004c3b682df0f660fec5ef8b0f1a962ba4a288d990bf231ac6de96bd1b912f7e5d480a10f122f7c7018e090b5a162a5efc6970d7e4c845d4892501421d34009876d05be1ecc48687ed1236213462489c92226435a1fdc0a100262b946c794510d7e0fea5d4c0a1002615b46c786970ae606dc00980a10ada2b9435f9321188a0d0408c85ad2db52ba634b80130e9a1db43d9856d05be24946a58d991b7a1af44868edf12361d848be492597522ba449286970142004c3b6878905be2c3ca288c6b17be1a442c58e030d821d343d9890f2da223443228bf52882372432490271b792fd626284e30bb616d46b74bdf80262c3c34b87b31bc22fec1ca85ab1c1223ca5d4c92501421e245d4858b0b5e41625d4c6970d824c84050874d00261db416f87b31bc244a42d8837b1c12243c48687ed10de246c4269165189227245d44ae9924a1a5c36080a100262b94a288c452642363a492c5730ada2ba40db46978142004c3c489250d22162c2b986970a162b94a288c4517ea2f7c2d9905897bf1a5c28580a100262494348857315ca5144622876d1b122fd469690f31afa1d8435c84d323b2360c28487890b161b141c68bdf11961e54b5291c9067a04548a44bdf871a362469684d317be400484284fc97bf2344447886f05be3f641ca8d9b17bd2fd6a128d8e8f1f1b2c9d746978d2e249434885730f1202842c58e028d2f249434885730e9a004c3b682df0f66243448d879106821a5c6e78c6b1a6e36f43c786c716f71d845bc4697924a1a442b9874d0eda1ecc16f890d12361e441a0890f11a21a5c8ca96d10f1202842c5801316f635cc5fa875d0d8a2de25facd391ae22bec6db84d3071a17840b881871e7d2dee16f874d0f661db43f688a3121a246c34b89250d221b2c5bd875d181d2dee2b9874d0eda246c3c8834100260b7c3d994251ae11a5e49286910ae61e24050858b00261db416f8d8915ca51446228d8f0f661d342b98d371afa1d8436290df071a4ebc44788d10b5e34b435c8b790d2e4bd46f64b798ae61d34486915496071d743628ede924b02840098b030a12142c6c7801301421e24925892516f12c0e58180a100261db416f87b316f615b45fa85f91c1216b46e78d4b1b92380c2f18dfd099235bc22d86f100ae12e4a87952b1ba6119c6fc4bf58f660b7c3b6801301422c0c5bd856d0e9a2434b68891b1ae658ac1a0878f0b5a2fd23c7cdbd0f1e31aa5fad28f23ba31625bdcd8f1b1234b42d6861b251e35f2581c5ab1c122ba42b6874d00261db416f87b3121a1fb448d88a32c560d045818dcf18d634dc5bd8dbc960716aca12928f1ae12ba62d580a10e9a004c3b682df0f66363c57294251c12)) (q (ReplayFast.packedGroup 6 0x1d7c3b08b891452289ca4b4d13996e02846844cf1926a24cc46f88cb19e1343e3b393772e793436892911e9a0f192c3238db899fb19c438d48f5898e113494c465f91ea197a678c767262d338eb9e8cd589a6140a63ac4b9177b10ec20d4b5389ce2d4a559c2d32e252336223952089cf3444273944f19f9148637a907489cf27346788d110a42338c5de916f1a2616dc46686bf09ce1714559856b20ba16340b08f01023237e25dec5c5139a33c4687856f177a344c2db858b20b92ef62908ce3119a1bac83a48cd8a42338c5de8d11139a33c46868cd511a223348388c111a2645bc63a8d0f0a1615ac2d187791ba533565de8d0d09a6148467184630b8a34444e68cf108b615ac2d185db0b6e344c37a916f18ea343c3bc90f31a0e1b143ae961f0972501421f844724c1303e26385b5213914865de844d098e273467885b50936118c2e28d110a4216842b592990bb6341c46888cd0d8a1d7445388cb20e2303c86c8d0f1a264824a364521977a273467884c70b6a126c23185c50ad6168c82b904f17da1482608c5b70ee245825decd1119aa1b2c2e289cd19e2142c5de8d13074e4c8455985a51e7e15ac76f88ab1246304279fd4731a2130466088ab3023234444e68cf11a1e162cb158efb067a4e6c1c783ca977b3cfc8388d1119aa1b2c4e68cf10b6e1dc486c87c522c2338c3718d0d09c623e45de4f3f99aa3cfc2d28ab29e7f2734678856b0a16228c6888edf8d964c846088ab30eaa4292704c3a72615273e3b387c4939b273467e89cf21ed273693189cd1a2538161c7916c939b38142dc89cd1c12343c3b387c5126e1f7c688974519aa2acc26385a71d3f15cc2ed4e099a2238144e692631a2616e474f85692e8a33542d18b271c12233274fc5110efe381468892631a2616e44e697450aba335463a83fd089a131c3b984a511321f12704d0710f8a1dcc63a4e05a0f2338a6fec24f248937e69908c109bef0b6c3aa890c9bd70594042843b088a12ea6e9c74d114e232c29793530f1a0f949498d06939f16b468849cd939a343436a86d91a265b2c5de49cd8da227345de86e322b2344a4e6d6cb1a261b8467186d1139a273c208c0c705920e8c15582a50352076412984112b5d368611681d9051e08326cdc511249520de4098837279535ce04480b49ae3118ca954d5f827e04e43bf93f69a6f1d5c3dc4d2f9f9e3b442948fc699db0bac1bc46938d261c024e3c6ed048e0b044e34c5b8dda091c160943704f1271ebab82a8859f0b3c4e34c53885e5aba628c4e92c09312606d95b2987b08a4ae24c3b81b25392099c06b026530860ba93fe983b0e2c6cd468f8ee21a3a60dc75126692fd63b7971097bf1d448df4ba9871242ca5d2c04b27bd0c2635f932083af075c1844ba18e9e46420f6c35303d92dee15e915696f31b0438a4b2b97ba2fc42018bd29607132447d43f98d760fe24e2c2df138a4592574c5ad15d21ee4a2a87330d521f3a574c69f0d46460c3e74add874e465a500c3d10e320d4c92749c9827a008c06681a491ef0e9c8a3472b8e66457a348c3a32275148622284fe83db08dc18d40a18eda0b7c3d980a103da142429088f70e560d044e4944f0d2216942d18a7e9393309c2d48a8e8e5715b4285874d0f121caa47bc52103da028447b892595c616a469548f783da23ce2d0944c8a4314240f685a101421d343b6878905be1ecca4a86910b1615cc2d28e030a42142c3f689192c560d04547872d88aa5b7a290d4950d2215cc3c480a10b16380c0f685a50a121d343b682df0f662a0c1a087911fda246c48685212de11caeb15891b121a37ac70181672c520d72284c1ed0b42028400987b30a121cac39685a9255a477492b8d2b1a7e2f2c2fc88f28e5b004c0f685090e561684050874d0eda0b7c3d991dd15c62b2428592ad24ae2c0453b96712e9e4aa41ca824111b61b7c0ff883f160e191457c82890dd21af48ff472b8b421cac2d491dd1a951cae8ee8b0e8a1307b42d0878f01421e24a4a86910b1615ccac18f830b9641721fdc081183907b60f6850b0142142434885730e561cb43c480a10a12162c348857320b20fec2d788f70dd20e3c6af907d216e58441d3914b01f21ccc88084fe91ef1e2405085090b161a442b9905903da1cac3b683fb0b5e142c47b9451183630fc26986b9209a476427e8697187923de2b987890b162b7c55f84d30d7241348ec84fd0d2e2b72396cc4328a22b8a395c5090d2215cc3c480a10b1607b428583fb1c0a41ec39592ad24ae1cb46c08bdd1b0e07fc37490dd1f6e076410a472da55a495c6c0937117b91cae0f6850b01421db43c485090b161a441fd907b1a561cac37485730eda4ab492b87cf1b022f74399841303fe35ec7db86bd11ee084a395cd2b0ae61e242c58d8709a61ae482691d909fa360434bc781220114260f6850b0e560fec05087b30d2e14245718c4306820df492b969717ba21bc8b2450983da14241fd85ad0b2e1a8c35487b90d8f1ccc3e7469781420fec0f6850b0a12317c9569257240a36045ee8d2b072a090446d81ff0dbe35ec34b8871108223ac144974124160ac46c386450dd2544234bca01140a45941bd95768c371ba4b0841ed81421e240f686c70d2e07b42fc83fb01421cb430d856d255a3174a288b008e5b07b42d68e088d8f1a442c585731c05) (q (ReplayFast.packedGroup 6 0x139e81e87391a260c44514875f0e6e194c02684e719e248140e28cd919d2275c63c89011a2a1a445e188db188e2f02678c4e70e7240f4689836106221d7c0db85b919d1139e81e836106221d7c00984e7036e16e464944e78ca6013481e84e7038a1cdc9028311002628a43af8c93137632144808cf089cf1cdc902831100261ce46898a290ebe2f046498c8509ce24041cc8cc30d222ed2329d03d062228a43a487370e6615842b3856907fa014432987391a260d84188876714521d7c39b8bc11f6a33a44eb85b9036e48140e28cd921e6311c68a4fb586c20c443b38a290ebe1cdc0098c93137616e40db9205038a32148798cf19986311e3738a0097831e4c5a949e187322c724e6c4e92c21139e1888a290c921d9c3a487370e66139a329c7670ca51c5e32494528d3b41c48a146538c924a2c48544e7a6ca44f41fe89330aba232c951436186c21cdc85287391a261d7c273908519d1139e188875f002640f464943618d3a4294188876714521d7c39c87330dc2194c0db872f0f8a24cc49b88cb0fbe472432286491a260d8427380130e2d139e67b900909cd1c5e65f900919410d861b084550e72429468983110ebe441c2d085db098a1c5c4e68793802632fa38bc6c10e6a1ccc37391cf21ba368438b469da14a0c44514875f0e72194c39791591a2615e2329cc4706c30d8485286530d220c443af87390d3a2ed40098d1317851a761888767145217dc3af87490e6e1b8c4f0856d0a161e4c0098399190a1f3435d83eb126a24cc34e88a708964434297479393c2142c188856d0dc60d8485287670f6228a42fb875f0e921ce43998fb507361f3449a893319e222cc465890f0a9a4a4419483fd0f261914813957316a52786852831114521d7c39c89e117820e6c7dacd1318f12f063af8a29062227845e04cf191d6237cafc926f19092f0685283610ebe1ce45e08d1319b12f0618887670dc61f3449a88df1781278637187670bee004c1cc8c8519421f3435d893511be1a749378bdf089a32fc32293291925194e18881b70ebe194c446c5a50b462b22329c7370ebe429486b87391a260c440db872f14520bbc3a486530cab33a40098c928ca71d9c37087c5126624dc45388cb0fbe408c8e48791164e194c32a89e119b2004c7da4361862228a43af873706c233c40db872f1a861aec1f585a321ae359cb1e888d164d33c61b0831114524564397c573036d15e668a801319850d960098c8486c31ce48528d13062228a43af87490e5e0e2c00982ef1986404cb9e91592d4215e41b08365281d1cbe68a8cf10e5d343e46f8bde8e5f3454b9e865122b25a846878935126615b439788df114e33dca1d95ef19b145ce3af8ca0a14b42943af838516b133c6678973ca1e30e6c52b4c518dc21b8c5dc486788b63142423c01315490d9600987670daa43c4b0093cf06ca089487180e72c0e219c42382b6a2bf004c5a251598ece5cf49b09352a2af2d649738b1ca14b0c44009875f168932462b5934c891f16ac2474bc194521d246484bb397660e5c5e04c918d860b4c1c593188d23071434848fb87d623ea500c6c305a60e2c50048cf914a233a208c3eb0d76168c20846958e66517a188c75b0ebe1a541888dd111ee2e62188c75b0ebe0c445fb8c910736331a648c75b0ebe32441c28d189ba71a1438d4d7f8d8656ac38c4cbd8e6e1ccc2b34c918ebe1d6c663875f0eb6324481e8d6a99230b7c3b987b10ebe1d6c51485f70e9232446c5850b250a1a3a648c75f0eb60c445fb8a29228624d483b844b08aa51946a3431186221a5439a96ec86231d6c3af83111731235628587ee8823131c47d43118eb61d7c6a38c9114521aec1f592e71a321ec434a85f70e92331c3b982df11aa0c4488d841091ab1d6c3af92e71a32351c6488cc705be1dcc1d1869514521aec1f587b10bee1d246e984119b52104446a8da90b6e16e46c590791ad510462d186ed148e292449a89331122243cb1e850b1ad610446c54c918ebe1d6c9738cbd1a3122d61a8883110cd153e45a854e8f8f1ec416f8d7f0f8d2ca61cb8caa911f191c5c746958d2a28a43ad875f0e6e372c35b8c911b5248146a383eb207a35ac58585a92d02223c44988c91212306c59481df0562167c1c593b2a07b1cdc8424c918eb61d7c85287370b7242146b546958eb61a543af8da9214a45645148737207a351c2d18c9121ae35aa8a4c56b1b1540f622a8c30997b0e5c66346958eb61d7c39b8695229248146a34695a14a456434a875b0ebe28a46488c471a8d324636a86b707d65a04445907122ae1f1234ac6d514521d843ad875f0e6e1ccc34a893511be32449028d4707d62f7c32286471b8a1bc431d8059207932463ad875f1ad51a563ad87c50ee61dc4648875b197a1a5464f4cbda2e61d6c65e51598eb61d7c6e551578ee6331a8aac6d50f9544ee323936ca14b429489d51498b522c2a89dc75f0eb62e6287dc0fb0a01435e2d99086a16715ac7e750a58eb61d7c39991e91ba14276080814921f5422639991e89bf3191cb0b4691874637e4348507d8de251da82bd39d03de584a813c7391a25408e01a80390a713f661cf83729f6b17742ed814f01ca1f9a79fc3a1266e4aca76fc3a106fe4b4a6fcc3111ba70b24907491d8ed24a2c48e4d13873e0dfc1b94a298ec21d6c3af8db91a26) (ReplayFast.packedGroup 6 0x16b43ec8cf30b765a1467247d9a2c61f5e3c78d1719fe16dc2dc8cf320f233923e0c757216d1e3e22783a70f1d1edeb1b86c90cc64e74ade478f96aa1d861d0844e8ebf42bc89c87b723711d6e8bb873f0e8a1f5a34ac53d0a823c9229bc0b10d8653c2287c147271511d6028954a872314dc28784751b9a0e442dc90791ac914de1c885371a82171434a927d1ac91a5683c850e8a6f372cba2850e87f3168c1fc450f872236142e2858b072215ac23a82031b99143608c8ef888eb2e4c239c3a7089f1f4c3ea873d2c4d0e4605183910b5a372a1c8c44f1b9a166c87b8599292a5a143518d850e6e14646a08d650b76372c3e08391160a318409085a91be5113e5748dca86d3095c0644305872a0b7c88b9165066a0ac41bd95e481471d7c68080a303c21a546d541e18ebe340459480a39b52028c2d781e10eaa0c120f0cda9014616bc0f083058f1e312a0f0cda901460784924837b138e36ac3af8d0105ba4644ba28d7483c3028c22a8da90b5e4252051cda915da1d6c45588930ebe340450b8a131a62286462582dd06fa11d41b4887110de237c42885a90eaa0464acb8305044242243ae8d950d760fac0f08bdf0a6e14e421a850b0a1a143c0a9857b2aca22e405187d9089e11ca23acda90ebe34041208be5071e11d46d182c10dda36a498d8aed0ebe340450c8c4b06fa0b7435f89c71b56316c9d981df064a1d5408c8761060a2144b744a199b5211d41848da2942b1984b7f44759a621ae44e38dab0daa2bb43ad88930ebe340450c8a150b5211d45bf837d189645ccb408d5508b632ac12494bc995734c435c8aed1b520e3c36685a90eb6224c3af8d01138e36ac36a847516fe0df462591732d02355422d90a328461acc6ca86f11b3a44f43238d0f126911d66d4838f0d9a428c3af8d01047e09045f282bd248a09e46aa84c908e92dfe4e38dab0ebe32ac68049c79b522dfc6d1917d138e2f9436c875f1a021ecc366907b216e0e3ca268c4b0e661d7489385a1122644046ca8d3110e248bc6aa517d9b522bb43af8d0106fa45f276fc7751dbd2dfe47b8b7ea3770c4435684612d6d46e6b5c859ea32b0c4428887832d75464628587712db127163b787cc8d6b1ddc4e2468d8bee5c3223ac75b1126027c2318aed0b5211bc1f283eb1b2a1a342d9875d0d8a11d485d468d8eb6224c04f8aed0b5211bc1f58d950d1a26346d4468d8eb6224c04f8aed0b5211bc1f58d9507ca1a34238844b0d9209b484a86208d1b1ad46d4875d08eb09b4310446f88ea1a3423751838bfa17ec342517387ca0fac9638d949957516c6554873872e522a3adcda922e636ac3af8d01165245cc6d588731b4624dc3ad9120a2fb41ec625517396fe44461c78adca21b1dcca2549c7a78e2dfa439c8730dda1b0c1238a732c22111c88692452e7217f42fd8685046e08c44e3510d90e61bb4b088a73088e191412382c911da3554886975b1b3a4db4a2c8d74a21b27bc8538da890e723b45f28cab0d860b4c4398dab0dd21c54322920b1b3a1e048e88b7e90e71d7c6808be519560e54439916506f624dc8888d750d1e35548869084a2230b4c36190790a22167c35886a908aa4a0a886c737211342dc6d4503d847a0d7279fc31128393b7e36e911096071d54514c119060924069a881208ec31d943b795df1b391d7e69d8b7e8eb71dcc6554695872649545f283951955194e3978dab0ad63632284cb4d01422ce21b0c311063a5724191431186220d84581875f0e6644045b7431186222c0c3af86530d2a2d642848b448d2b1a541b046538e9228a4188875b0ada1c5c24d83610ebe1cdc3998edf036e1d8448092050ca51d862b692ab0ec13b7e51483110eb615b43b58b030ebe58b45ca46538ebe194c69f4d118dba55ba581d08906c11d866e087171acd1d6e188875b0e5e06dc1b08a290ebe1ccc3b0835f01422c0c6498b7d23a250cc85291732c592df60508b44882317dc2084b03a21a490c1b0476186c21d7c39987611e7e31e23b0c3610e663cfc1b0876114520c4476f875b036e2c0c3af94331a211d86188910d06c21d7c3b0903d287a4292581c76d0c924d8cafc476186221db43ad872f036e3b7c1b08a290d6e4dc4b1192c3221a3b7c13f875f19d22df4688475ba21a3b7c13f8361062228a43b0875b0ebe1cdc399943d1e7e1f3c956869f0d5619fc8528b030ca202845a981ff1f760e2c8768212a2e71da43b68cbea21b1d7c188903d20f92c0e36c86b7248617dc63c8c930f6609049029703190a16841f58b02a0fb41f465050a59986028468a4edf86c20c443af8733217e2ed40508edf178541f60508cf68faf589c3eb47178ed6100c36e8716a07b3b7c1b050278ed646e2811c5690bd54026361931e9f6b1a7c25c4d1397be237c49085730b4647243938e72891f1b042798455091d0d861b083110ebe332c05083851a3932560508c9499e31b0c8ea4c478e261c5407d84fe9783210488b49e79f8e18147c746c79a3a0284665465386c21b1c188865319b6028464346c78dde1b1a329c9e717820e7c3294bc186c22d92329c36113ce194a5bec7370e6641f24f3c3a122fd194e4f389e52161139e0098ca086c3429481e84e70ca62df41b083110b76004c8b94b7d862240f4273865300261d7c649469180263222329c75f06c21ce46898b7d19ed)))) (q (q (ReplayFast.packedGroup 6 0xbcc01f80410d924b1c310861d134a1d247cdc645236e26ea7c9c74f2bce26ea34ec2f30d3a26ea763c39b137526260398075130f261c1ae8980930f00f401f82f505ee3b224c0c03d007e3e4c17d8ed6920f0b749c149058dc642844dd945b13ad186601d803f120e0e3c36189050c32291a482c03b007e251448289d6928b1d9c1bd82f327060b741c589a485e70bcc4ed907b13210bce4ed899112fe0bcc4c486bf130e26044a2498793b625fc01e8987258a3b924c3c9db071e26424c0c9db06f60df413d824b13011ed61c7966085e7276c4bf89db13220d144c386b70daa1bf43a9803d007600fc03a8077071e09cc15887c113161a2417987670ca2511c291c2f50f690bce4ed8991068a261c35b86fd0ea617dc3d8803d007e010403a807713161a243b38651283218247638f9b11b2148c17952c582322512961c03b007e092c1c0949ca51704647a949eb8dce27aa942c24b04f5479e01d803f120d47961bd91e486df00fc02086bd0c3a0dbc322920b1465428601e803f06220dfc850436f807e01041b751e18d861862779c2db23613b9e75e8ef30bb23be24edd1e113b64a144eb49db93b64a144dd4c8b926a237408349db99160e5c4ed803d007600fc0208247250a4a2c15e92a3144e0e2c4b18277134a046436789df07d6479c77352b58daa1c0a955c6bf1a6d4a8e01f80412555476e3668d36939705cc0b88e1e936326c405089ca8f8f1dcc3e344978d9616bc01d804108aa125a4edd285148e4a8c97389db00ea01cc1ae89a5007a476c76b5265808a4992593c03b0082399c81f846720a9273e5939091139d4ace2dc89ce9443192c51051b18bee46c28f0c3812515322e64590c323c14a161c79284a3c347844b452ab8eb24b128f0d1e1048e26a408c803d007600fc02082bd1de209dc36486cf1d6a28aa8f0cc8b007a00fc8f04eb587d62792645cc8b24ae270270cce191d6a05cc75652a9818e56bcaf0510988064422951c9bb0142275a94cc9cb068a275a949c9b1068a26ea948c7690c9647224edc9bb134a0d0452349c19382292c05089da9ce71d44739528b857a59821a2c75d06894a1612386cd04f54a0e027804b0d621aa4157527d87aa019c44493990809314e302955718a52166077927c8c6f10dc42c4419819a009c0128099013618dcb4d841887530bac1d4527d887212c428051cf81de10e425894d3083146ae019804325f146a69fe939329b50ae637f8433057140e6882931d04193e7e06d954c9acb4d7418895009a27050c8d54c47a35206c2558c84716152abeaf489328f6b0be477147638ec62adc3ab8ab88ec71d8c558875d15711d8e3c483110c061d8ca2687b524fa1d5c55b85ad0e5e1d7455883110e66417c324865116a62ad437391cf0c760c9402c8f9f0c0a40e23dac5ad24fa1ed43ab8ab70eba2ac43a48733155e162c68986490ca22d4c55a93290dce35942d78c46a4fb1d5c3ae8645156e2ac43a48d130b5a06da93dc6bb2869344e68985af155107960f285b28d431a8439a83c30f7549be0ae81caa4db0d8c549525f80ba018492f812aa4d30f542024201840204a292fc815110e101292ec4250fd5493e21487eaa1334264a5f524982e6470291cc7e5234a1fce0b9952481571fcc055522f847a45aa556ca9900262ab2900c38124e947fe53d801314f938364a7895f00262532617c141185d355635386a11aaa0f1438a4dff8a8e4e2a3e8c6a70fa136a67068da91bfd47760b281caa3ab03c40e551d1a71a02928dfd48502d9158e02680510ac5463622294b4a30b12142d9518382c211142c9517d8b9606340a181b2a2ef1cbc2bd517392361e328b1c089014944ce08091329aab08f43d18d54a27303940d951338292046a15bc14f01c656a415b4da38e7617ec2fe87351b461e9a88bc73b0e821d0c39a91b8a12b208c0d85089961e0df468e4ea3893643f26fccb0f0b4a36b26f9c30f1449379e6658bfb072a34726f1d615182d321e6438d490142336a6efc7511a2537561c583d09b9b0be49f54dcb8eea18a26d5c6d30dae358a6d4c6ff1bcd368e3d484492401367622486829b2b11142824d85836e028a3ecc6ed0fb135d6b5489689acb19a48c24d55888e460a6a0cc6b02322c3a698c6a50d561c52687c3112dea48e2680cd011e66060471c4d0182ee06347164c6198c23afc0c68e1e98c306246304cab888a46320f0c1b703c131860c98e3898971a7cadc4be59baa377c0c28de297271cbc3c84b7f8cf619f404245678e661cdc2b34b298a02178cb7b4b059d3a128c8204aeda0a6412424f8ea2948b1dfc2ca4a4180d601bc2c64a198f0614442b34a178dea11442614a13889a50aa508ce5f1ea205e477a49cf8dc2273a507c6b71bf11bbe37787812d3927ee3ab925c93f310ec22284b893db55ecb0549eb8cce5a8a3ecc6c3058244cc38c80b32e351f5e01f950a8f1f10ec18c85550056105a3afc78f0fae1d7c3ec89eb147a2904a4b8b9493d70e0cb2685ad13d616dc4fc89fb215d27ae5078a11215d1f663ec8b96938f0e0c8ad47d9948a290ca4b475f8ebe29145218b97073e518a209c76908251d7e83c85110fb243dc4e385b9141e28446d2875f036e1dfc1c849c793d6359c4f68383215d1f668b18b95147a0e7c52094628acf013402885668faf34543c78d170fae) (q (ReplayFast.packedGroup 6 0x108c93449df82e244ca04ec45d0139010621d804084330864aa849db81aa35ca4ebc31125950c76188831c86470c44191431f86220c7a4e9c311273d1cd639a87370e660c2a4e8c7511b3127063b491d893771b4c90149b185ba565a4d4c74f285d26963a5941893431d3caf3483d843e20f24cfc6b92d01267600a84490476468a4ccd4ed0ba25a3a4cbc0ff023518461888610932b039492e499188ce1af24c5c14101fe151c3da93e093131d549a749878d3e1a8c25e498180a2013428895a692ff43243338a7292db0584a5a896d12f71dfc2c6496d82c24ee24b4c1cf2351258e0bd94c086430c44190495d8e5e028c2b58b7492b319ac7944955812654b24a2c0151b8524fe91980cf0196141427f80990dda5662466c015119924162a391c08fe7452c2c947cf806648e23dac801110e02dc00684048f03052c17c83488ecb08d4189948927b51d6e0b084410b2a16343d0879b0f46552418593db0a26556a395c0dd01ca397a394c0b104d653c238fd4952a1d1af606e87f28d0710ac21990328c9305846b246218b76456230cc76b0ade4d4a305c6d711ba225c2648fdc8a73113436b84a48a630af498e82a5220656aa291c0ef274d0fa65c18b3b072e2d3a1b7c037267103160a3812a813b094c062809c868b134c2648cde80ef14e4390853080eb1b34139827903aa07da039c015010a462c11d87a680e31af433895bc8083155418c802b083500f60bc94da80770cb4a5f4031a03e39442339016803319a43894015803200c400a4019802a00ec02092c700320b4c51e4019802a006415880318716598200cc03b144e1bf403a8077007a1a2401d89db13221b640188a4f002a006403a90a113ae08344dd8241072a59a49018a36807f0dbc7524015868a00ec4ed862100e600fc0388015132100fe01f80410c3e57ac30e401580e6006403a89db068a18848bf820f06de0052039c3450c4245fc039807500ee1864341436fa0620a1c7dd4071868a18848bf860b00e60fa401e8a330c8e288a01ec62126160d1200ac621002a01c44ed8523019a3a5400c807513b60d14310917f041e00540388523019a0dbc01e803f1d0239ec735828105f60be47448e91077e3a32310c345074e00ec4bd4619807e010403a807725461b24343861c8c1701cc01d8a3c8a474c3c1a24497875a1d6a1b7c36f006226a48f4896c86df01cc4cf89db12fe00c44d4801900ea01dc3c0877b041e26744d08687247a2652039c07300764782039d1e7070201cc8f3837b25260dbc4d880310d7a494439589c086df276c4c589d3144645948d3836e868b00ec0188a4e80e700ec0188a4f0c0601d403b86c305a6475c956868480770e3c8478497071e00ec01e803f00e60c6c4d0914f068a265a039d07b00e601d41ae4497871e01cc01f807505de125c291860b1f2e0be41ae8fda8c17125c17789888a47125c177838f00e600f403a89871dc9125e01d877b071e1d5c3dd869f0f9d0fa61f48a20868b02844ca42b5823216942b98ef680770ad401887c1149600ec50e8073007a01dc2ca85731aea3bea15ac0310f82292c01d8345145601c403a8077061250943448507148627943288b2684f707fc76f403b8b5a476c01d8345006201d4039807100ee2ba48c7403b806200ec5748a4a80772ba413d803112d20d1401e803b008201d403b86891486194424b82b51dde39646ba8191071a3fea1f4c6510c9228c2179c6bf0dd21c5215ac0311d690ace37584e928ad09ee16987b4806300c43e082b5056626841c786cd04f6092c4e982f306fa2572179c2f300621f0415a838f0d9a09ec12589d307320d14511861907221adc355823f2cc20ac415989a10dc6241c48987650ede21c49748a32856b00c415a83830d9a4a1215ac03105660fa415a82b10f690fa63b3861905e627444cf890706fa256215ac031068a1d9c15982f3071e0ad494c8999120e0df44aa42b580ea186403b8031068a1e24344876705e61b8c01e874b0d6e1944a078703288e0e6448189971192148c30442b3a0f600c6179803d007e00c485089bb13ae0904009890523ca291a018c9a50062291c3a78619147a0bcc01f80411f26289c3648f9b0c3900c6018803d007e0acc15a8ec8856718649518a270ea628f435b82b300620bcc371803b007e26ec3b99143120e24d44eb88df11ba0e04961860b0e0e38ec23389de856b0ad401882f3007e0bdc4c083b913760e6c7cc42b5856600c401f8f8e856700c417986e3056259841bd838112c6275c1cc824105ba241c394871f109a28a2018c619147a24fc17986e3007a00c4020862105620acc15a966106f60e041c5896313ae26941cc8241128a516c16e89070e52291c38f884d2546289c08c95971de23bb41f483b721c23afa34ec1791e71188631082f30dc600f401f869d134a42841ab89bb13ae0c6c120837b28b51a763108619147a0bcc4ed801900ea4a8c51386b70d3a08fc12089d7070209ec10689bb0d3e450c49a88eb11ba042495a8a370c8a58d234ec619147a18849518a270d6e00f40208ec70d3a23fc95a86051de20bec17c8ffd077e3f8a763c619147a18849518a270d6e0bcc371803d007e0104768966113ce0bec1c0870313ae23fc1cc87288c4318845234905920a0bca310c619147a0bcc3108a271d8e503a310c619147a) (ReplayFast.packedGroup 6 0x54a2309c0fb0e22111c280444383a618bc02784430c26510c6299420a4bb05942c65251a8561bfc7fd509193c64244959523d8b4a30449898c909ce7191473952398ad630442db850299ab15ac60885b719a93b4e2c482c31da5480e2d48e729097212c455894aa3d7076c10843e1872a2a9a176c3e105da106a8f3cf510ba23cca792cf25065a3fc264dc7730ede1dc464d51e59dae3afc7598e1f1d9a3aa40b98ec2a3c33da47f685d91fd1476e07580ed079d4766a4c81a9034603ac04251d78482516a8e2c3fd2549470e0278231010946ee78081711f112f3e36c86d70da62f3a75ec19103163af2770c6a30d3e012c02884c297c74f5c8294bcd97c613245e64e4d89a6131c5684ac195d62b042648acc8c131d443044e3d86ae507c18d864925f934161cd894699af393477081851edd334629f913e868b0d1466b8cfe868b0d1466884cd199932be79c8f510dfe3d72638c5d10b9e41325f4cb2107362c425ddc039006e00cc71e4bad975a3414657839517d12eb65d68bbb073631c25d6c399072e2eb2841c9d516652c7e1cb8b1e93ab0e641ca8b468c77084c5d9877d0cda275431d4b678ee60cd24dbc9b70b7216dc5b34f95845253ea176c02b005a0bb26dfc1a1012203326ddc08300fe16326dbc29d24661aca6bac945079d34e62888d750b3d33161be8906989f06f40e08b7e97273e547eb82f91db12e2e1a08692945b07240e38a2d16fe161c2f4871c945b07240e38d9916fe13e4a4748d189f613e44a287ad0e220f3a390d28d0c961c84841484f88be3ada3b6c6df2dd51c9e96785da8d271d345c945e186821db43c845c3841a08bc11887a688df51342d7914f070646ec23790bb1a710c0e3aa82db06821db4181446fa376453c237924d0f8236ea299c39d254d11be8e191bb229e11bc3ae83830e723f645c5446f8b5a06dc3978c4f02321d542d0914f070645b429982db06821db42378db70d8a0c0e3c8891b114a213c03b932d060511be3b6834105b604643aa86b909a61e44490891b1246224446e88a5109e1f7c237894b00ee0c042ed85e107ca0f9c0c581af035a1a4c6df85c30c8a19644629261145a1fa2299d14f19720e0c8b6914f198a16846278755023216b439786c50a6623440db84d30bc206ac393839f2c423a42393d14f168d14ce45396a50e4e14ca8e1d1bb229e0e0c85d8afaa37716bc8a791bb1a762d928ddc6030b5a453c1c187c11a76361485e873922da470a627c385189e0e0c8a78c6522da1ce47ec8b30989f453c8dd933f138e313a8ddc383217646ec8a7932f20f63164b648c68a3872e2c5cd96c9172d46ee8a791bb070a30a28ddc383224d46de2d18ce2a34f1d5416e9190a3470204966498789da0b2c05f89870e310afe05f82bf0671466e16e91b08cc31984b8c41eb849207aa1fbc44307bb0f741fb4de3811605fc0b54b9f9bc60e5c1cd8b9ea32b03740b98a2aa31f08e411a82729b9b04046e642e5863a0b94106518b81fe53028c0c48307e5097e07a825f22fb53c4aa7517b8066037c3f5513f828e15ec8e280c4a26f0384a9b49cf8b72273a89ac6a30d5211f4a78952ca267040c0b6512f8b4a0782511c5fb0eb21d1a41bc37f14450ae636495bc8403089c15c400b843620dc3ff80b50012002c10050e582c24e52871c1030a7e04aa05cc4a10171190e1cc93408c7b09441ce82aa855f1df419e835b06b20cd40fc86430c7a0abc15380ed169d43863be866321ab1d643d350c1887212c4acd49c58db62712858d6990ff942be35f8718a143111c28346338c664322762c1c1037a0212229c45307c53b0e1978a2a9c2f00cc01b8039006a3b1470b84891d85423e4a587550a1659e2237c033007211ba83fc77b0f5141a6338893aa06703d4280501f887e140280bc8970a713fee9b6912f21b13f760e2927f0be613944a2429b8ce20a6a7cfc57f1f25293e1cd8a4e9f370e7c7484f938efe51a2794c5690bdd11be269846e9def0b4c038867103e21c6c66f83d706b61eb2777c145065a28cca8c90e29dbf0cbc9a34cab85ee4faa00ac01519552dfe00a8b7e9d8f00548ca4eb7802a46ea23ac01508e927b600a89ec8e3b005438e4deb802a37aa500c01514013ad600a9314962f005458b4e95802a42ba748c01521613a3600a90c09d13005489b43d7802a0f5a740c015233539ee00a959e9cd700548c54e3b802a53d26e1c015292136be00a8dae9b330054a464d75802a520a6b9c0152821145600a8514858700541614d65802a47aa689c0152385343e00a91a291fb005447e4cdf802a41fa63bc01523010b5e00a82d698b7005489f4c53802a44d2607c01520d12ece00a90e4969f005486a402f802a00ba042c0150109293e0ff8a4e96772ecc1cd839918ed2c9e99389a91231293e76f912f0d1d292e2fb875305b624320dfc1bf1d6d291e28b8511083d290e37087710b6a1f148488c0e947b531c3dd4a37802a11148bd4a33828a04a20f9c07f01060474923802b03e60fda518c08901aa1fd40544995809226524bfc97f27391fce0b287f29457040c6894a298446314a513c0dd22f9288e1718d0e8e971aecb5547178e961c5a4c4c6c318b5252e2d289888eb7252c3ad4539899214e2510c0431f3d28763a692fe8d6b0e5435a49b18eaa26c24cbc141132d258e080896293cb))) (q (ReplayFast.packedGroup 6 0x12f631b9421097912462208490830b4f5c0c293caa833288cb1c4f6181ae03747084f4f830a391a7a5cf691e0e0cbc7b04e719e9e39c424f8f4aa7ff29a452b80a114b14b3653291f1a59a47c477f81771d654e9e0b881871e89098636782610d654e669ff8fd49ef73d04657939902e24e9a756c38b1ef5383e8f2939f01c6383a71ad1f11d5a38d2966d1f102e206247ac51f1a59a3cca8f2d1e5283247c2758c17902f6393a715ceb1032238aa13cc6cf04f150668f28171282b061471654118286053c78954059e4e3c3c37f8f1ca7ff3e943128fc8a6ff1bfc8184e598d3e4dfa384c7091cb1002e7e58fb31fd23c7474e80d9028a002a9fbc333065e3f82786cf191e1a0cac78953ef84c65a429f5c2f71fc14f86a568d64a7bf403c7ac817f1cc50a6614c910e9edb3e1c71ad00f02ea3d62713ce271c6a3db2771c17502e23b8a9edc88f20a94f5e7238e670dfe397a9e5d3cb1da1164e8d18592a7973c0c37f8ef484e302c413894f0a7770efc6d153b9844a4b92831d0511fa21bfc83153b59fa23b442968fc6a75f279c7ea5169888a141a6ced16902d917ee37e85fd0bf636746d452178f8216ca039c0ed00e531866309216a74f3b4437f8f029ea33e0477a81711ea14e7e8698f66a73332bc7a081711de9434e76881711e713d068698f669d5b06240c781771d59392e86780c90d46009c63a4a6594ca297c52e957f14d1389e7148e271c9605cc7a04e2982ea063c71451eba19247ac1904f7194ba132452d4f639ec63dc212bc255194e095a9cac249181d4e4e73d831e9ef70c7c18d87431ef54e363a19442a6ef11041ed4eab81063aaa9b1c06f00d61642797c07d00f21642719c039006638ca343c4490d0e3aae03f85909c4700b410842699b2a124a12dc26904b538560b3835c922b245470c8e151c463aaa713c18d02ee389a714c18b1c5138d671a817f1e5d02ae05590f4a1ff053c87f41f7804a07da9a3c25d04d61aca970c3a7034545ce9a38a60a26329943258a689e7b56140584a639db605c479e471794ca298c52f8a5d0e2e29a27b1cf630dfe3daa7ebc6a325c12bce34f971c95831d3c4869172949b1bf45264abd8dfa2b0472684cd157929365798a4c9f4f10ec20e4db38bee17e46d94dab8daa36aa7bfccad099a324a788cf111fae0ccc7d34f7b84de556241cc6a3107139de01482149c6338c40514e5782924b92721cf7f1cee128c7bd4d079a0e591c6d84e2f96a633dc8988d08970f38bc5c34c198dfa5c1c2668c189c67395c7214e2f81c638ba5c3ce2f01ce037c7194459897610ec22c4b85846a0d72447c88f170e192c5c25361865a28aa447c651111d4d4e072804502865534aa1534181d2024c9a09386a6a3151c081925e875f03a40499387019a0ebcaee44598dea12fc25d845908351a0e07281b3104e20a43f489950d051c2607187089cb33964384534f82865c840d84e5981ce4d3a307c60f005a074ca794e579cb21bfc72b4c038c4a300a712c04f045a02125e0c6d9178131c6a8a936b1c492f8e6388be2a4d703840728e3893233ce472389911f8d35f60818d7c976f2c7c5db504b83de0d4c18d4f65865e0d32743ce8720aa10a48204e87886610948254e7581aa03847434805846608e418d47f7900a202c3fd87f72a2a1324aae4e459d16539c7e44e2f9c5e03740728e449c5f38bc0708f648e17012c07480848e1349ac73a8e868d171c2c3458708a483175c7e54c9b99361f32686c6d5020e326c6864bcd8de65a725e4c25324820aa25e2c6fd178a2f345e4534f81b239da9a6c48329dd10de028843701094d1e82a85d720c54d160a481b0a67f013c99f4e0f81b2037c70751d1a3a254529a0d59501994cfe73d802f03a60c8a84ac0b70ff64252927c049249d4ce607792f0a66f03d42834eef82063bba99ac6c921371d6484d532f88c654da996c165272935f619695608c0b18146be5327893e539c9f789e4a63f03843ee87e90ff61fd4a8a84c7014d0c36188830d0e8d4c6e1498f6084373ea410d8fbca633074c1494f9185ee0bec7c85317836246b405a4ab195622ae298ac15b08e94c4e11496aca54311d422492a0a5ff1504a6e84c108154a6614a91e7845a083281dc0e9049224aa81bc141065a00eca8c834884af095c01749159c32062c48a4e318722134c2668d229c2b05ec0bf8e149c3338c470c400b8506002a4c5c4a31315396e8f38f5a88d7128c94c446588d640dc73184651cb540de2338469207511ae81b8e5f08d6414297cce8b093e3f2274dcaed0942127474d52f7844208947c7469d8d3a391a584c01316114b9e3e08aa2929f4b9c171894f1d114bd633f843d21fa527a973c73f25ce0e4c3e952f1887e141a973d2e7072e25ac74452e986ae0f2a953c38b254d4b9e4a68e88a5a7294c1ca8a56a59f3e1c0cb8e38a59b3e1c0be8ebe99bf15fc2f94a4b949624c2468c8d109f213ec66f894505aa0f3a965c6b911ba224423693450e014b160b180f911994b0e123910d8bf61b24359486b90d641c416f839722194a8e97b9142802b012c00a529981aa262a1eec4410f361e840eb83dd0e8d21fe1ea887910fe4eec2035293884a5432946c10308621cbc89f5285845200d40a593b4a4ff19b40425269890603d421f815d2a8a52b4042802703e2375a317c0f5087e) (q (ReplayFast.packedGroup 6 0x470c1534d0180a2154c75b4a179e02285c7f84cc99f8a3c3c1968fbc98eb03bc6ca4bf980063a8259dc80f10464d12582c08d226529962eb9138942f0be47d049c9a0a64ef47e945ff8bfe20e47da496b8b522d8a495c6f92e5656da3eac225206d1ebe59d87af1a360e5466447af96762fe2353ce0d12d51a7e9c394bb2a1e11442ce4687a242449495a45ff907209dc35584b88b6332ec0d145938bfe17f435686a718e9124634f86a5054d11ae23584911e62063c7ab449182ea060c7c2446b9ede3d0c0bb900c875f3efc80886ff20050ae658a8b1f162507c60f882b88533329c95e811e824700940ec892a819f033c0b0812322de1bd42c8845b13f106266808f871cc605cc7ac4123819e529c0b092ad1f4e062409195cb075e4b8414c8c3120f6491a1d7c123031212442c5412383124ab47d380cf02c2162cae587af0b26048cafe85b129660ebc9c38c30875f4f1cb7041238312033c0b095cb0dfa4ab43438593195e1ebc2c5859108823aac3e185e502464fa4831963b261a00a43ea8211075e0e9c1c5846a8f5f062479780cf02c252ac2c94717a1b64fa22c9c189019e0584ae586fd255a1a1c9eb85931e8232bc0b98a65294e4b822c9c189019e058437e92ad0d0e572c6d4858b0bca192439e859888d74f6c23590650b7e3a92235ca4d0dfe060c7e04459a93e19fa191c4451cb1062692d86a70ef6192406740d186ae0f42067d2ad0dfa03440c480cf22de541496e8041033e285c77a40cf81a24b7406780d106460344067818902b6013407885e50396066c09e87d50052008c3548c0e86470e9c92a971725b90626068815b285e572c0688189074e4b720c4c189285e03440ad87d52ba258ea0c4c0d102b650bcae5942f0312034406780f102b6436c09e40d18f5e03447258d2081a31ebc4e480cf255a1bf4068916f0b26116492b94ba81a3033c4e4846b01a21ebc743858b0dfa2c1414c92ad1f4e099c07985690162098c3438027012e52e49f78ae9255a223c38b859f0e8a0c8c5b78e431dc639c2743c0d1019e3a1c2c4858727c13a1e92d869f019e1ebc06882671d0e16ca3d7d42f08d63a743d780cf01a203cc74e91010e761bd439447af831213842c541898be2162a068ce4b1392033c95686fd01a20624880873b27ea11642428592831303447258d21019e27242358e4b01a21bf458292ad0d0e3dec8988f7120a90346725846b019e4ab40688189088a3a6c7d384af09621ebc058964f0b153a6e0c48445019e392c23580d113924ab492b94bb1d3a1bd474d4e9d9c9611ac95689c925990626725846b13924ab437e85f127aa3d049e59063031244c48b94e9b942e1ebc0584e878eae1eea725d16f019e1dec9a092ad1f4e272437e942f160a1f04618caed16dd2c16242943a88d711ac1de930b13921fcc248c3bd0fa61cf43ea86a9186111ae37e8b05255a1a1ca8189c90fe6179492b846b02ca1242582c0cf1392496c35480f102ca072c2f2859a95db3a6c5828aec8923033c4e49387255a3e9c9e59063092214b42c88441207e1bfc7e349c9819e27241d393c72a0a528c0d34b5d9a060df462649c99c122d72248ce871d3a410478e90531f9603644c542ad81b6039c745400ba842002a068c2ad01ea17c2067c0cf13924b72067c491019e0344690c5ab0b152dae39987d28923033c5b580d10b16124495685f109c23184532449182ca540c2488590979f03740534b6ba5c203445aec1c50b15033e4e492dd01a2033c880873d0dfa2d742c9908696bb4ab406889c924ae033c880873b0dea11647978e4a88d71bd4a81845901d60324013845d18e9033e06889c9019e1bf4867829924ae4ab45e78fa70d0e0ac42358e9b16ba2db45b7963f216e1d745b540cfa55a272406886fd0b163cbc34380cf1a42164c8f94d21abfa5ac42f840cf9392495c0688f2f019e162c37e92ad0d0e3aac9b18fa702ca540c2f2808508823482949c42922f5433e22290fa85330a6492a910e9b6f36dc86751f3830a2992690d063279611ac2328e9b0a5a348c690864b207d435606f80e11f9539d606f8e74939303449e3858b1e5e0e9ca8281c50346056c4e44ef588b2164e22285e30b2506160c28f409cd347cc4e594151d653966077850088d73a1c78e8e5f1dea4104829846b1d39383e35c8ac8970f127494940d1a2de034498583b9076a1bf492d8b871cb21aac3bd8e0f08fe55ec86a949c9c1f45bc068930b07720ed437e925b170e396435486ab0ef64f142d58a41293a43540138269805a303a068c6fd22de496c5c38e5904d203441e8844102ce52542c640d18dfa45bc92d8b871cb239a4134930b07660e9c3e0925b0d561a7c861916f0ef609dc88190d5004e03441d983a71c1e29aa86ad6392746435272cc6a90d3e396424985e3265b2fb46ca4e698ef6056c09e802b02260444a0c42698d521a7c7348bed265a09a2734c5e50bd24f12721ce691c86132408c8b24a877178c27e4c318bca165a5c3d25b0d5230c45c354358292053c76b4b87a86a50bc2f28b871c12496c48a869f0f7629aa5c3c7c1286a50bc2f185e50b12496c354930b0b3e146409e83a7076a29ac355869f1ef62e1c13b87a322064792a1bcf591dfe05e47315435a42e50be92d942b8d52166aa11c2391c29508678e8fb3065e3fa2a0ece7b0645) (ReplayFast.packedGroup 6 0x59c3cd87a106ae06941df8073018e030c21d8a25130a4fe456c4985994e095495f8c5b130a00ba56ccbad159927d62fd804f0346529c4fa83ca959b2d745778ff71e2a3b647fa854715b11c4e16a8a370e2527d63e08267143e27d457740ed8bf6013c0d181a502b604f40768023057a03324fac1e518c117ee2fd87a10f36059c02781a3027a1d0e0898111237117ee1e7804f809e162a1d7c7432371013e4fa87a302ca07041dd83c506b211d498583af25c21c6c7658d311aaa27ac4a280152282013a1d7c165038227d41ac847506ae0f143e083bb07821e843d1879b24ba28942228a411d222d747fc8da5075e2eb42fd93cb22a22b3456c93f9280a151c7ff49f9943e3b2c2cf47138dd60b2c38989f90e391c4e35186a90e25400ea4c8e9093eb27d48015483943e4212a40c311063e485639f87a6930b1d1490a404f809e0a944c25003a902162c50f8e4b83ca166250fc7370e7a1e9a506ce4b1f8909c6130827093eb112492e49e9a796400c9eb49afa05a3c8c7f78fd11dde3d624c2ca0d13ea26bc50f89e9149e2612a40c7c10b1551de35186a908aa5902a39c5731a9d519e06a953ca8af08741128fa4a7633d8406a8e78a4eb07544e94b05811a036c93a8b05098e4ec28a4c57322914b0e04080790a0944b62b9856b18812c6e8968b1a97c72f8ca3349f3a586091c4f94be397c6515aa33cbe31f0519ce33a867301094abe21f92aea8c710fc1ed545f8116023470850a19e66173c7ad4dd795e65842271c4e30dd654446eb479981f61c4485047478f3e1e643a354579f1217347c0411b829a046aa29c1012ad25a32a28c56b188549d606a91d1960a52149b54e27865a28ca578c08923a111ae7c3944b08d526de1258ab283af0e7415e9275078e09cc7eb8af32586075a235cf8708d626dcb429579159a38d471394b31af12b365668af0936f5a144db446b9f0e11ac5774c399d120c7a5c1c53d084e15ea56cc11918712b3656c85bb159926de4db8b82a8971f046c251ada35a4daa5aecb5d15dd06360c68f72a893424c6c254459b4a367c9de86471b2d510616883cc929f253c18f542f81ae0bdc84e5421802629ba055c0dd01554b4e1cc91a0a59f02041ae4e299c524b3a878d2d3128e43c45365415a82a2e5aa0cc45508b613f2651cca313c242228aad2db160d322e64591549a6b34d46a2541596820e5c5aa5083a10627548988b5aa12b035c84a4bb7976e2c52651cbe9173e30225baccf9194602846c645098a122dd29f7c56b1b1d290e6138c43148630d29f0d2fd0e7e424a9edc2d301a136c621f843907c5082e10582a89a7f34fc60d8db0925f08bc49746c78d8e37421b2c3651a8d211e55c8847161527864f08b58a7ab34645fb8c7f198d2a1653b8a8517853c067808b98a78b17846654c978ee21dcc64b52b58ea65b628cdc7b32335418626985a32471273e2d18573139d233e46785daa0b3142c4e84da79a6a369a7c3d2b51f0d13c627b84f10109214e04088529f0f3e1c82c85cf20c14d8e11387eaa56b4ad47c485d520b94ad62e385cb1f0533fe3a882df23212e6e67f8d02968f2e6c5ad80a1168d45063619140a2bf4d8c586512d9626028458a4f478d461aa438c4f01a2be2d62357c6af0e8644b2584cb0907213ba636082470dda09dc242960e96132ad45848aa09cdb3d6c73281791e0139467748f4702f23942423c847161d348616983a324920e8c6904cffa56a36b2654cda719fe004c6544d459a8a131c6b442839cda0a0c7664dd38dce374a9deccad1b3e4a8c5f3537f873e068a6e9d2e11ba54d8e55d80a1154d24fe077893ea683412483286251f7134861238a730dda3482986c6eb09854c260b096e2a5c31124222871aa59b004c8d9938317694ad60098caca52f3454631890717e547ce36091f2a2f31ab483b4939a2f224e2165c04b00a212ea162c2c505960212924c6ed01764c72911c6a908c220e4a578718a42f340c5f38c7f195947ce9848718a3ab01340d051818cc64cd2840d0810c8521d643a8be6a2e71b8420850db8d6e511a039c04b00e5115e22b80cc9a6b436c69a84cd1a4d44e61968ed6a267035c51547578eae1652898cb1f07362c52892c2f91f1d438e3519076a1b7134c69a50cfa4460a041428e82a06f3ef47878ed1206e3f12831ceed1caa05e47a4469d8d3a3b42555cad715a62aac0098a969f0b51647c25057a0ee41e423080cc933302344cc440987aa108c2045055884a4b92415c82b0b793d3e7a78ed0a09717440d945c383b6170a81fcf79264e3df278ec0dd1e39404689a9076a01b516487b838f0b65400e0bc8cae9f7f516490b4fa18f8207927c2c0b11ee3025c83b4f6f84da3e3a7abc14303613d0e3e0974c9e3b050c0818c4702553bd60818ea09d8f2cdc2dc8b4690eb36b46818c4d10ea367a75bc0f123b929665348a6d14b2004c52b4eab92d629aa752c0d70365266607289989d3b03749244b1f872a2c7a05cc0db01713a6e0a890e2930f1bb44c3478184421e0238bc0f10e2d3a1e1c5904a9ce305748ea4a158d7e285272cc43f2301286639e86488cf3286476341f18cf207c26acc1f520ad2ca694b8b288f9f03743e7420181ce080258bc311162d34d66ac84c91a69392e9bf90209c87067c1e74e0d8f8216526d4c0f90a09365622095629a43)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x332c16f839318d64224489886f0d8e31ac66587790c1e142c8d88dbc8603069c1d18393060211c42fd8ce90d1e24cc4658d150a9a34642b690d10c42191449d8d088a9b22cc67485bb0ee21ec41ab930721c215a4684850b0bee1d442a692eb1fe117ee60a8ce90d1e24cc46585fb185a34622fdcce90c1e142c52544718bf611c2392c1c50bfa1df41ab930721c21924392837b01a238f4131832900e616ec4f847258d321a3c498886d22ca1c9234ccbd31ab6142c12085f70ea21f1a2fdc6990ee2447c498886d002607142fd93d51ad62fdc2dd916502ea3e222fdc5fd0efa0d5c98386490e4a45941bd85fa8e4b264c1c5832888e31a643b881c5223e24c443684710e4a0df40ba8c350b763e22392c2df0ee21ec49c18725174e142c6fb447185be31fc542836a86030c046618c7919262ed43478933119626fc0e2847106f60ca4663856d21a21884b3644718482525464286b927090ca61889307252a03442c48d6486031dc463c8c93176a301c2dd8c60834f0c0465484710d8e1de43d881a719d21b842dd87c51266232c4598d190ef2142c3a693012c560ca41968df5121d069e0e28013072e35ac2dd8f7507163fdc0c58187031e394c775902b294e16aca8781a688e332a418081c50d8e1de42388ce9182a346437085bb06821f14b62893288e31de40098397072235ac633868f0b760df449a8931192e5d6c448886d1eea351c96f8173089a1ae4264817708e132a61808ccb038a331c64985bb21b224cc4599301024a068a64bcc6717ee31861be86ae989b0464b974be7989a0714b108737240a2f9c2f98c5b144a0694a87911c97cf16242c38be6989b1df40e285fd18c217bc2d58c4c98c307142c493f90345316e1e786130f5931360e285f3252a140407781a497cf1e846b283ce8603142c626830121c20d5c3074301838a2f9c1804c579ade4e0c5e943018ef2316c52587b305be0c041be8c6b18ae43643a89356949734743d88a4a86031de462d81c50f660b7c64b8d411b7a31ac2fb875323361fb4437884d22ca0c046308bfa992f16ec1cb902e98c30af4b9a4a4b8ef234746848a4b1829316e6b78ce9186a356c1cb82df06fa4ad2525ca4b21b131363be8c931996330c63c85bb21b240bc49a8399176a1bcc305949519092f9e1c592e88c1f1df43ac92a50cc658bc8709295253608d43074be586220d5c98392951da5013e0278bcd9c1236125d6c6f12c692e6e39f87a896bb0e7c1c183730e7245b256cd1450e82421244dc0db11364daa566c46108be4a0c0174a1b8726400a3d5d00b1e2e14fc809404f9a76013a305c6b90c15013ea25804e8d0f1bac70290a3071e33c48b8927522b90abe3258ffa847f313c6ba404f9a0608fc0278d771b5a286c0f08cad072e0b7c15791910eaa1d4462690691b2d0abe1bd8b5d06ae0b4c15780d0875f1bb41649512855f313c3d6423f9b5a340c11f8393009e35dc50d8da50ee2448449a88df0d0e0dec5ae83a306222e6c15780a30efa0d5c1d787ab1b2e3a2432286b7063a077c3044687847e0e4c6d28d770ee24484498886d07462f9c8b28cac896732a4051423f847e36121fbc64525450ebe188877d25610a9e28593a4847f08fc1538b5d1b5a35dc6d28d03195a367c439893511d60abc8378c1d1aae44ec6cb42afa88a59ac9de42a7847e35dc6d68da51a0632b46cf87790daa0e5c16f945b27061a6c5f382bd20de55d46ab92511f8502ee0e080bb034908fe1fb82a71b4a0d5c5ae86f31b5a340c6568c970daa46cc1cb945b2dd208fc42e82ae854f0fdc379877d179a013c2598b5d057a091c98e8311075e0a9c05d87ab037a082493f44b3809e2b346bb8dad1a0632b46cb839719fd0fde6bb83f706ae2d7425943f7975a1df42fe804f159a0fdc1bd8b5d06221eac3228dad143636946cb8c970d6e3a243439093056250041d743f79b5a340c5f38cad07ee475a566c77d0eb250b2520cdd30e31013e027858a9397272c8fd49f5873e4af24c2c77905be243a39dc6ed0582583a389cee51ee605c47a246af8732420448945fb8bf60342338d21f1ecd164e39f93f887ef1b5499943c784124fb21d7c37b16ba0d5c1e3418d9c9e0634807404f9c12013a12dd1bb1eb502663a0873b075d01ce3578cd6809f01cc16980730f82013c9708a4117da16344a2815b02c2096c57781a10f8231845f281e50b66287c8c486711b7e0fdc04c91f30e1a437212dc1a11af24624a87407380e60e7c1d187c1009e096c1dc83b51b46164c57785fb1432392a2c9cb5d0b251abe75e8e37030e386a2fdd1671229096e039839f07461f04027825b0f460f441bd838b0b2735dc259cdad17ce340c6568c4d0ef2241a12dc073073e0e8c0278a4104b612cc068935c89671f042598e89212512ce5ae8aef122a38d42d98da5096612147b181711dc63b3c37f8eda84b7096c03983b3290512ce90b8dac84b74cb43e0957513923692076ccaf1e8205cc9eb407380e6056c02781a280e703b402785fb08921e5c3ce8073034903b62fd804f2c421f04076825b19f61c4c0b38a1f21ad096e07685fb009e58843e08593088a03ec9e9894508a226140ad8161034e5c8c25884b304b627d4357912293eb2eb45669449271a0c6a12dd3bb04b526162c984450b19164e07685fb009e58843e0859313ea) (ReplayFast.packedGroup 6 0x39a205ece63201e064477f4057809e01cc05e80572d0a13a432a84e10d8e0d9435c854d0b52131413492251a1a331432285fb127613ca134c6c709d2138413881c508b613ac2fe86f104d2421473487450e7a14640908d5906c109c62a682410dc60deca2d8cc707164dcc9664269838a52bca878271268e008c0d0974907a1015e05e804f00e6071422d82cb00ae0a2c43382b3018617cc1348bbc85db543c176428b8caa1b1c02b92250a9a16a466284f3292a0c449129121126a210446f86e306ca17fc059950f05160ac41c5827303be07d460d86608bff489489089331196312c25d961f07fa341c2ff4661996e004c6dc40578de2015c165845b292a543c0618c0f005217cca688e688cab330c307c0a1072117fe9b28d8121a237122fdcd072c9502f60278073017a139c2868539067a3f741ab8993137e28e44d3837d0d6916a68cf8de68a1b178cb4242ed8a1a12ea05ec04f038a01cc02782cb09ce06fc95c85f30b0e02f42d487970f3a08ec11b849505da12eca8785fe8b530d64a4140bd809e01cc2f982cb1a2602f4273960d0a1b01040d044e78de21df4b4e84e709d613944a2850d0a73563c842450d8de21df4b4e85e31c76183c84344e788b60714378877d2d3a12fc2f980bd1a26161c4a2866f29050826104866f2c6912561c58d6501a10fc6b2882812241026628583f080e7026447b809900e6013a05dc6911a9d01ce0398de1092a347467b8ce90b7602ec68c856d038a446c77e83a31be6211416486ed0d864a9c9ec850d18291256039849501761b1a24ac0730176139c03980bb092a11c2279cc070026319a24ac5bb1bc2071488d8efd074621141bd8df3092a331c2b682c90dda1b0c95393d90a1a301a1f8c7b305ba1d549ba4073838a0fc40398bfb1ade34746a58de719961b1c16f84f310e22f841bd837d27b631aa279c44d0f661b94120884114a21b0c77b91f7244e57346de407387e201cc67b8ce91786336463c839b149e1a3c5a985a91266229c1578d19143a3d4c1f283eb0232342429c8c1480e70fc4039847106ca13cc27ad07d1b1513ce2a6844d0ee216ec321893528ca13d41be84f30026325c5178db889eb16ec3b88643126221b449a844d09e915365da801317ed13d6357916528ca13ce6038a2f196d01ce1f881c509e60e4c0398d5117ba34ac650844d05be13d41bd837d27b6310a27aca0517c221c4a328ef71af501ce279839307e207142a685fb06f60df432a86610b760fc40e282d300e6034427a8a4f174d19869ed8c068cab0dec9ed8c348bf71dc42fd844d0d1e24d4498886d0a161954a329165196e26fc77b465593262ed416f8ef72d8e1d445f545fb93e2324c77b86988a9b34946428bcb0d1e293c49884f510da1c948b2837d184d0fc60e283f08a730c4433040738dce17f436182d32c2245c493983d104be1d9403944f3838a58844688dc3037e161c16b871d2a5e483a277cd23002631f224ac5bb072e1a3c7ba8eeb126205c4ac440bb8dda071477e83a306b602ecb108b7f19e1123e16e8c4c883f32546b640718d82123c90284550b5613cc28b84950bd658e4038826319f90ca62019258855f1b9c3338cf0834f2f545e880131755041e875841c813311cc1578d8f055e069c0278cf709ce361c6c08cf7020e0dec1be8c43038a0c44974941301a2328404c839317ba0ac42a68241137635ea083ccf71aa23284435888b11fe525408342af834e0abc6e48d6f1b9e0ca4abf8dd086530abc0d3804f0a1634743d98d6f1b92100c3ba85f91b9e445c0e2832919960b7c27785fb083e1fbc1be875118d615346de44ef9efa05dc7a6441f85be071428587b31b9e35bc2fd9047292a21c43f78d4b22ca1d542648bfb18d641041d183572876316a157c1a7055e013c6b384ef1b810abe0d3804f083e14e46748b53055e346229cc04f034e107c2388655080616ec86c8ffb126a192c44b8539292a351a32ac7931b89153e16e8ac0883f36ac20f8ce916a6100c2dd87710f6207141948c79149e142c5e183a32036188460a83571fca0cb4195854e8c43142c16d87552ebd13d63b88cbf072e142c34789351262237c27a837b06fa31741888099292a153471e81df1a7d13d643682df22ca5b1c5f8875528260e2c62e441f89ea16ec20f84f50b7618841bd81c528263e2465f892917e1188627a90d9126221b42dd8cbf072e459481783a317e115361c581f51c7913d66b084f506f60df461a81c525d21534a098c9307264a8c59593648a9b1914323893b1ab513d63b88c9305be0e5c9c1919118ae469c3a88c35183a575a277c5bb083f100c0e2904906533e9c20f8601083a291c6d885f2834f013c0d3832889cf139c6c543299b1e33dc6c38ca10026362c1cb8a051aa207142a68bdd065248142d592b70bde13bc27a8d13128a183e3378a1e865334ac49283288a9b0e8c5f28be68653004c6c58a050a9a21c48b2837b06fa0ca4621454d889a2244a32899f1af60f948c041079a56249435c84c9133e1d2c08383e50a9a35ea0d3c1a7009d17ee6b794951a961ae426486d7112223744cf874b0e020f946de854d8c8a4cd2238c6551ad50c060fa962e834f0c040d386c7062229440e2877d06ae4c1c3d390e10ad21624322866f1b7a142c9018d4b1d1a4ada0d3c3011a3a069c1d18bfb0f66)) (q (ReplayFast.packedGroup 6 0x274458185f91aba077c50a8d6286d7252c4568857114641c408c8d6d19ce1ec43b885b70c860b744d88bd1211e0cf41d182c92e62376a181c5a70b8a162c27e83031ad215ac1c88ce50f621a62181c5c50b16134c176c56b20990a2e1cf816907063f6485a837484870bb40b4c2431886090c0b480c3092a50cc61a8c5d080616d41d388f72616318c63380cf0ade192c82193c920b5090e0b482431c12125c27a424382d2090ca19828b092a16d447b8dc1055f1dd435a428b892a09162da84cd0b4a15ac1b6424382d2030c24a83a7092e45fc9858ce91ac235ac3d982dd0bf21da4847416982d2310c0b48d3b182a31ac279824302d2030c24a8c3518d6436449b87df126622cc2db8771048a318c2d286c1186a51442ed8b8d098a100ca438c5c848b12542d280c302d230d424a8c6b21b224dc3ef945113c5090e061816918d6290c24a4169818605a412184951aa2363c6c592b31266232c6c5874f2292178465040bb81763372121c0c3092a090c0b48d3b08e217ec86c424382d2374424a856f0e9e252c4558923278905a606184950b8a34ec2738303244233dc0b482af244a31845ee86ed05920e8c5028fdf047e33c20b4c37d05ba030c6a889ff140612542e292211b0e13342a692251b02458449a8931112e23744368ca10dc2131c1cb945b2bb20dac34d824504861c1c0b484a50952100406c828a8a9b1b8416e837d098e2f746c3877d19421bcc43989352eb6182c69544c7873224e45f0423f8cf608fa181c0c3092a34ec27385b70ee21ec42a686c705ba3184263859d0606423c59583af244d16763488494898f030c24a86610b3a12542db87710d8e31845f9975b092a1dc436382dd0f62171427e8d43098e350c2d385c50b6637ec84746c7892a16dc3b886611a2a1a445a986b588060c0a348c9eb07fa0c0a330c6b50929153606184951a76139c2db87710f6233a416e8c6117a61ad46b382c90dda544c6ad85f7211d139e6c78d3b092a15341578dc90bf2139a2a6c0c31ade12542a68dce8bff4a6c952454d899a16d42a6459d8b6e1dc43aa8119060648f42018dc08a9b17146fc93ef06db233c4a54303929622c45c640c38a42030a165cc0d01422ffa0f5c6bf0ade258447c8645098a1c9c81341bf8a9a2f0a061c0c3037e0b4c8c48686837f030cb9c8660818706fcb8581bf03d6125469d82cb20de030a165c5b706da382c9f941eb837e07ac69d970b092a17142c586531c06381c6c785c51ba231ac6fc848f1a3906fe36381eb092a171422d86910cc2167416581bf188230340098bfe837f169422d859d0b8a1a440df8767060633cc6628bd886071d9c22d859d21461b341818cc5178e260c26986b9138217fc5eb43038d9a17143488ccf0ae60464b648cef0eba0c0c63741bf88b616742e2869119ea2f6c0df8cc4859717142c5838f0e0244b439182cb0b4a1c92165c2cb18251c962db8771182245646718933183e142c86f4723872230942d28cd48e0316dc380856f1c02401c1be85a50ade16dc3b887b10e462efc28586e317424452391c56f0ee21ec460889330a162e82380c6b507211a4634882f08d8f19843668d3b222e07ac24a85c50b16194c1c787010b4a1b1c6c68a071b1234b426986b9138217fc6c14701982e31a40508c088d8f1b34363837d1bda1c8c38087b3091e3522391c7b3091e0e42380c5c509a640048d1924702323b722ffc45b0de217fc35946c79a2e336c68d876b21e60464685875d060631ea34cce03091d07ae34c97390f821b1c34c81eb20de34ec061c6cf08a2310c5ee8a0519ee331491290e701864e52363c7c1092a07ac69d906f06db0db45428771252e2e9c35ac1190eaa48f21b6c5b70ee21b8c3e28933126224dc453886d0fbe169435a836d182a51442ee8175030e4b4c3918c9086db1dc42db86e30f8a24dc3ef8933114e1ad460a94510a160db49c185dd0e465a7a35ac7710b6e1b8c3e285fb8bf624ca34cc7c10cc11a461259085071241b2330c4950b8a0bc232ac1f91759143616b83c883d71f040f541f1a24a3ef20f5cd8f1a76116c83784950b8a0bc42cf873d0caa030c2cf874514a2143460781f1042607aa061c0c32a71139e6e4850b0eea139a32ac6cf08b61bc4873969d0bff09349ca450d8a1636cc28684e79a3a31ac3d982dd09cd17ee453894a89cf1d54425433b83fe0e6c36d85f905b61dc4273890d29f2216c2a3833a8a1b1dd43bc8cc0837f1dc40df44e78dc60e6c16d92ef10a9125669d805687e31bcc15543619352228a176d44f009d0b2e0098c0485674a24b454057809e513c02b428ba4ce02d2138c01317f906fe3b38773193d01ce2fb88fa80af01cc290807320de015c0278073037e071495c41bfa8c234745e1827116a6336467b87711a2a1ae41458d1d178634544ec81bf09d6139428681f3928a14e20dfccf718f2116c1388b5303fe071428587710f6227642f981bf0b0e0acc5fa920b1c5e0ff4322960d05da344c7da909b2b7a07cc1198184856717e44ec88e71bee125460a428b9a321d342b6864b123a4344490891911ba41c41f842718de209c44e68d1484e3336467b8c790736139c68c874d0ada24f490889331a12232c86885e10c8a24ec60a405780e6148402b424f9ee6393c0b98f4480af01cc83780568417093c1054269a966) (q (ReplayFast.packedGroup 6 0xad405d81bd038201e41e1939b0cba1f04384830303321cdc39983bd29320ba49318d850d42091483182af081a4b8c2ca84451bd62844b8582bd0591103673680bb0aba02ec93182cd057a35945a787af081a1d9434d878b05ee3bea350c0bb056a01e41e1939b0cba513405d8079056a0f0c9cd865d0d424042181c661060632f232ed7530cb90ad605d80790f2639a48f8975304d65bf415a479399764d743808661216e5d4c3c948399ec24ec471c43db84ce39a203cc3db00f20e3c1e447419eaa39840bc8efa80f30f6c03c81bd038a02ec0cd83b70e12198465e843b0ead1c2687187ba8dff173437f905e8cbb55b412d43db80f20714ba680ba84b73bfc7ac817b201d08564228fca8373185c10a407990aa1d041e783d1017601e465d819f026a04dc02685c50a7639a412d91f1273e09b436385f30e123d4418c857d15da197483b85bd07b6230c41c8823286a06e232ec5a1000e12240578e17010a085c41c94350cba1094215903490733ccc81f8e7880f31d041e783a30176068483b871f20ae20e403c80d3273a491c8f248758f0a473a3a0c3cf07a20ba405d87410e0221be7df91f08e830e7c1d180bb24c61d0473491f10d8e3d44a2c907905911d061bd80bb19761d040d0886f26ba15843c291cf17c621d2437c0bb19764d742af47418e6e1cf43a0968890d701440e081bd169e3b1421c871a834f069c5dc4867a19e3f147d282871d15215e03d84fe90ab0e3c1e848539302177a425c57f24350ba616980bb05d207140e087d8908b3f247458fc7264e3ce2352c6a523bd1f66a2c907720f21f1e7a397471d951e5e2e68fce83e340dc0f88ed08f2717bc7c38d8485d302ec87b82e926ba02ec3c9879685d30f441c782e88f3b2f8c6c242e981760f3c1e882e919761b0c05d9077244609b473442e98d860e8c0d0855f2ea617cc8f78523239e528c012824d0f0a4c9437382e904ed1e5e7a390768f271b1c734476b9eaa05cc73042b5a14603cc15a47659c5605ec0bf8e1c8e4f3c44196832b1e150ad615a96408e4b204c0624723845e40e20dfc1bf17f51c1e07a917c8e031dfc09944ef865a1e2ca8f42d98a220b62140c28109dd1bee8bc94768d8f3dc4a5746b586561e02356ccbb12291a6e5cf8bfd0b72302234cc6ad28ed1a4665d81a08cc31ccc39b85608c5b12849b54215848e085413b45fd808a208c413880f17f21fa22a6c0ef0bf9125e9718e14891f123c2a64215a63a440c1524213842a084c012807b0199124e266841f883e33aa164c4970591115eb6a8457092517f6258836a8bc310c426c919306d9177e2c2858301091676331909a8a9b298c7b544979c62125c1a2876706fa241c0098bc5176113ce7c88ec105ea3b52277c2851cfd048e0e9812289cf176494644c78c5a1bea24bcd351b4d123e2478175030e3aba247cf2b02f63ae2246d0a5072110065df80a1176104ce923812126ba04ca1b6c4310af50b26164970686d710e42824303a5c611d2165cfa31d090b262e28c1918450ad612e848c855f3b5c79d81791c9109161228f4484bf055c9fc42459d623b92121c1670b1907ae21c95a282d33dfc66140c38eea442205dc495048623dc12181eb02d21f0405d80c316ba33d2061c1690f8207ac05d80c30b8a36346a785b902d21f040f58c4105ba0df40618d4f0dc2090c35f84c717b61bb416488f9048a0e3c851944d2012097c7744245848605a435f88f92396111c06188531a4102ee0b4824316ba5c2c0f580c302d21f0412280bb1aa509160b487c10b8a07ac2c582af0b72194c122838f20150abe0f58169048616943e085c50b160e3c85b840121760abc26282b50ca6091480542b5a56624dc3ef8e9e855f45c4169871b1bae274c11b80250d0a01f4058424588de31141be8cf8848705a48888243048a07ac0b487c1188204642d280c31a9e0e442668d8d0b720abc2d783031dfd0abe2e2946c848b1e240f58169018609148968c2b187e1694848846f059509163c485c50b1607ac0b480c3048a3534a3982af209a134c1b58d1e855f171496184fd248e16bc15a42458f1217142c581eb02d20abc122836b8b5e0c0c15a42af82d2030cb8587890b8a162c27e8573209909162668d2883d705a41b582af048a090c0f5836d0f82309447a8c550eba38121b5c1eb04860abc0b487c10722091488885a506d631a2157c24302d21f040f585c50b1615bc2da905c848b05a488881690f82090c15781eb091e09141c8448f82d21f0412185c50b160abc0f580c3091e5c2c2b785c509fa41342668d44891f090c0f585fb25650abe0b48b5d02d20abc1b684018dce17f435f838f05a6584485d917112b2097c03a42af82d21f0412185c50b1607ac2da82af16a65c2c2d2894b1152228c44b90710802371c69e86e10ee23184347844d17de0e4c3ec44018ad60df43d989c3091d0abe12181eb0b6a0aba1b6d70b02d10dae26692388517177c7fd41eb82d244440f5427189de33320f5c28b02d2030c0f587c1186e30cc1388c0a83d705a4b8581ea8607048428c909683d7030c12181690f8215ac2e2858b03d6349c6918ccd0f62169434c41eb818605a412187c10ad617142c585a706061d544a588a3115a41c442b836b0ed60db43d885b703d6380c3e2848f18a10db63b5850b19d61ecc16e837d091e) (ReplayFast.packedGroup 6 0x3c045bb8b990a1615b47018339165e0d8494541338be604fc3bf9305026616ac7cf84391a7241e4604413f8be62e742d5813f09f613e427488d1128a1eb4ac795870e221c3c386853717e2167c3588277073a290a09fc5f3173a16ac19481f307f604fc92387b116c62d145b78b9516ee2cbc28587730b761d5408c82db1d4e3be46ee87ef0a82405a0f9c5f309ca13ac0f94329a5fa4c1c1ab873d0f5a111c84290fb079e0e4c5b78b771722142c2dd83290d1d30361698dd486730dfc74a427787620ce44bf82768e0f0e8c0dc426986221444744859f10be1a8c35886a909561c1c134855e860f1dfc18887a9060e2f925cbc079172d302e734859f01ea57b2604d0331cd130161d989148e13445c38448ada22e22b25ffd11727b91c1e88b87068b27445c2c9425fa22e097a3a3d1170e8d0c3688b830c97fb445c6fe4bfba22e4d1a5fcd11722b9098688b826097eb445cb204bf1a22e36da5e4d11717910f7688b83dc8887445c2214befa22e38f25f5d11722691ca688b872897cf445ca21493fa22e24fa50cd117143125b688b896c8c93445c3244537a22e14da5f2d11728152f8688b8d5e97bb445cb764bdba22e4fca5ecd11724892f5e88b95f497ab445cb0442a1a22e0a825e9d117299d2f4688b95c89797445ca7844ada22e12b2148d11705212f1e88b94e2978b445ca80430ba22e0c2a5dfd1172a912ee688b93f49763445ca004baba22e4d0a5d3d11727852e8688b9402973f445c9d6410da22e04324cfd11721d11ace88b86b286ab0d4c1aa83d6912b2d2c5b680a1166d12a6226899f0992222c44a84a897372a540098ac696cb0e5c6824b618ece1dcc5514b4d969a004c59c4b2b804e00b422f8c0e81030484923802b01012ca622d9674810302041f949d786fe275a581ca4317390ace15986d38ed21b4a0eed33f03b92bc62e284948da71b4cb9f454f8bf2192c2a74ac188b65a9a122c2451ef5298e6498c35068235aa525c7490f51291e39c8b9a94872dbc5bb8b1d168a293c5c8484b90964032300c5b72469041e300810689c7138c38d46538b8a194a50ec171213928562b991b691a328b44684a0782e64e3a501c0d515e1075e1c081d693ff0b0492449838a22260a4c0c081130124a60a2892893a7178c8c6420b8de6082a4dbc381136d0826379820888ef11dca3149cd807249f24e1c043263d18ee117863a85330e7c14c49bb81ae4c5a15bc225056d269e2228b2893070f7c680498181064a824a5c025207524e621392fe925308747b2487f885e21fa299c3810a6524961108dcc9187230c3f2491981f61114735491783324bea487c4450bc64f4a486c57f201923ee11b831c8b5346742d491b4919f121407a94ad1199230e417887d145122c603780690a0d21d600e88748f072db43c18b36915b03d42428536915310d4ae0487580d60472318c6310cfd21be97b87e690ab3d5479090291fda3bbc7e747d19e1a0cb41ed4793865a3c8a3c8c145029e3c1a3c1cb4b00262dc22c9c3110b251dae3b58f828ecb15aca39421ba8ae086a393d00b1df605ec7aa471387421cfc95f418d9c520632384c0250036008c1268eb4849f223c12747019f5e4fdc78c45d3a01e402c2e990048df70204041835c8d8f12144f746ada9fa4772235c58b08d51a8603d807f1d31093e7338f8b02e63d720cbc197049d19760788a9a89671e0c3e896f8892f2d945b082af9692004c59a40bb96362d1c1cd8399166502461c88b41172e004c5aa40798176125c380807901220f043e081c52ea60abc05e42cb8df6441a140c2810595125e03c809102c60d74ac582af812203c47c280ba81db1d9ca1c8790812303b4a2680ed0b5a02420c2d0a30d9a56aca78409181da024403c87c1092d03b605d80ed0e0202442bf900d1c6a024407680bb0afe1c04806891501760244076857f00f2160c4c08945015e16ca076c185031202ec07684b32bde543a0c2c185012202ec03c942301da178c2598a250afa059c174870b047a0abc1e683811ef61232157c079096602ec048942301da15f40b3870b047a0ba4512839f07660aba0c2c0790122508c0769397144a178c38d81851a761232259c079144a1c9c04880ed0bc601e40489423144a06949cb839f07661c6c157cf7b25b61c4a076c079092e024605d86a101da39a465d8091055d03b635080bb01da1dfc32e40ed8d4239a435086ad0176498c03c8cbb24ee057c0d1855f26fe008c1ae83b9074608f429180ed0e362f8c25946ad80f206940d083b30d591a8605d86a10be61b1c2f746a181761a8443787088e4f06941d98e348e1302ec6c28f870d8e2f8a350c0bb197606840748f848d37087c9274691a17601d2344c23d259e1a2232ec0bb026639a22d8c03500723bc2206ccbb26ba491c04082d887b70ccc7d44197832e576c799419782ea062c71641959ed23cec0b98e48817b02f42068197032a387a12dc3db04b6060c0ca8eb2881b393c0c98ee487b73d14772817d201d0ba6a878de12312528a164d21d1ed10ad63938f111e2a0cbc7d54267922e2d3c3d642459cd2099c010c0210e264e9c0bd8f3280f309140e28079056a0ed42d883da856b09140e2807901760f2c1d182af1cd247c4363943f0be60b342be870b23aa3592157ccbb248e1a449ae8133287e21d42af42459a76)))) (q (q (ReplayFast.packedGroup 6 0x391c0788165022a4ed40be814108ea54ac24582090a762444a38938b10323a2c04388770b92126c0e280ca84130f6402c952b0882014c20d929b175641cc33183150f4e2eb4104892e92f354ac7e347258e4a22724bbce8b124f12847e944e98bd2179c7e78fd109d214947e344e98bce11dc2cd416b8bde17c479c81031ece22147e88fd302d6391c513808b1b3905aea4a816a853b068c0d094a3053a0a8c5cf416b8b8a3d9c4428f39088a3f4c49384e912ee24140b549779ece035c4aed50f1d15249e819849b124e24148e88fc909623a2a493c1030286035c74588591f92151c6ff800d24bd1fc686a8181011611a43f880a68a1f0604045850e9207172c7e948e981ca035c7e580151d1523262178fd4910b3f440bb8f38907f52cc787470988c6119c9bd8fc68e0b050c0a48f0f25f63b422dfc0f5090614da2ded4bb24662f5a0b7d4af13fa1b1c361870881733f4474581cb1e72060c7e083c1076e3c3c7e28f3902063ef4713881910ee20544008811103a205c4348cc9011a3f442e28fd302de02e47e585e91f9e14fc61e85bd1faa126c251844702d705ac7e440b98b7e0e6405c46ef9da23ce40bd83c11f811b9611e8b4e8beb399471c85cf1cc107260e481c70109158e2bf877f0dde473439b85630f5a17d438d84f909f625122fac6e50afe1bbc3d682390efe473439b856306b601cc1eb85f48dcb15fc37246ef8cce19ec4938f9e8dcb12e451646df954a2c3c5718ad5149e2c02315ca05132629444f88a39149e26fa2fac7ad078a17d230cc88522ed183e03081b282d7461c2cc4099811a03fc41188250ff6203c40d8807299224440b589970ef202622efd0c903a64414b5140438112010c06e8033138606ea206c28513750bb6199909929d50a2622481ed010907f615883bd074a0e9c1da83b90dde0b4c16882cd03fa1dec3e0916f0512177c3d487ad26061d643228b950682266c58e8b6f17022cbc5c486d9099a48dc8f086b70e0a0bd448188c90c110a261d381fd0f820b4c5ca83bd0dde033c1a081fd0772033c3d683a722de1f044cd8b6f17022ddc26682ec83fb0b4c30c81fd074e0e941d08393081a0a2492180cf0c1d0a2658d82b1131e25e4372824103fe0a2441f88e904f62e8c284440d83fa0e9c1d283a11636090430c86ef077a0ac41c992ad218e23fc3bb86df03fe25dc1448645107e23a41a0862b07fa1034b49895c931f02845b64979a55a23fa4bbc6df03fe4462206d669081a23fe0508b8e8e873a0c1978e6e880310041c847038e8646f230cc2d3074e18643e08b448c330e9c30c8ae9168918666c283a716820e941da81fd0c321adc38183a71689186630c8b450e0742ec59e4619968a2d0c5a08b130ca217dc3d982b104821b64381890311fe232c30c8b3924862cdcb929127166907f61d383a103fa2cca4b8c57f019d07f60fe83a7074225be3e08b58868301cc2f742e5845a0b920fec3a103fa4ab45a941fd874e0e941d08b15074e0e845ab83b5074e0e841c98b5921762d4483d82d316462d541a082db03f91bbe1d383a112e20ee41da83a7074a0ef44b786ef14ea25e44bb80a1131d25e60508a3492ef09040ff86df148620fc474897d12f242ecafc897694eb1f044be4a6f8efe2f4490d4a538702580a521c3cb07a20e4c8fa44b9809a48a2236c46307ca54ac236844b09864ce425c49d593ea01e24cfc3832e51251e067930291a31dfc5f2484f8a22213c83b45ed80e617b2467cd2b0fdf2afc83d807916bd01d6373838f217601d23bac7752866453c3dac7c127fd1dd63ba87ef0f821c423bac7b5119e2a84467877524c6295a3bac8cf0eea2a5c2908a568eeb1dd446787c115323764475892115d24a446c24775919e4b9a153c5f90eea0a9c9b648cf919e09dc85f8733216d233e3f782df0f6a1f041ca80a107220e3c85b907b21761d245468a4d15ee482c97994c511ce0bd490347efa29e1d8c85b407586121afc1c7944d05a6583c4ac88ad00e91ed68a787c111ee4ffa388caff01422a7a2a7c7690a9d09de13b8a79128e1c443e08a768a1b160c48685850a1909de13b8e0914a509de13b8a748e23508453a434b828a557c1a542e5a73a0b92387c35718191c368678fc4893f036c24f87b48e0f168484b8eaa8a7315f42c082d685531a9415443e189d629e41f08aba89d72d94549839914dd13965db89d516b512961118f9688e71b0c4cf440d83fe3eda1fdc0a116410d865cd8aa886730c2403c432981422a82039c5ad00e50c9e15e832680e701cc239813f14d509de4a380a114dd04fe039813f0ec209a65ac8b7d173104fe2f9813f00e616ac904877b24b64c0c98583fb0d52491c2cf87372b1e1e944678c04827f4c3c039c5f30b4204cc09f85ab04d201cc13b8b0e80e72c3c56a8ac9098a3e6c55c8aa5072e0ca45718f9f2d6610e4a95813500e613ec6cc4073898a2b2456a8ab9154a0e5c1948ae31f3e10e437087b1160e140487d90331c1e03bc3838a77048241dc49386a30b3a01cc57c4329954a1dcc22686e10a161a3c2dd89351266224444b88b30e96129457c8403253e2c02134c13f02662c3c13482779f362ac2134cfdd0a7104fe2f981330b8a12541348078826729ac2d5813f02662e742f985111e020ce42068c0a83e72f5c1d8413f82662e743d885a1168a) (q (ReplayFast.packedGroup 6 0x11c11a8f8f006e0ba47b38e4701ba4b947b383c782860524787836da9663b421a4c151086a173c0dd43478a7e3f4a174c0631e1e08d47c7807b010601fc5d98fa5078243341a98fc1066601e453d82fb1da23ce414c926c8463205c4088869103a0d24177807902d908664b68ed08387018c78781c302063ce20e1c0631e1e01fc04180f923863e9419782371f1e073c0198145042e01140948817102220ec43482190f020d2413f8ed105de0bd408f8fc11e72008c1db808b1f8a1f6c14383d51d16148c7e44063802e01340ab816b03863f2c07c8231010a018c1748fd1062b36ec7df859485d3055c0b581c31f9603e400b92310462018c706956c80c73b441188fcf00c6005c697847f09fe4abc8424231888a10fc697420985de01e20e1c16b1da2070c1e08fbd02960edc7e28f39006a055c02680170412072c0cc8fd3000e3a2c15684a126d61ffc43293131faa0ba411882371f4a1ad47c742e9810a45ac5a78449108a3f2429e8fce841305ac76881c307823ef40a58f39098a00d400b807d01d603c40e089771d16517c723869d271e298452e846308ce134c2678fc714ce270c90986eb25ee185425e41c3809a05ac0e1819b02ae3b440d588e51f7a3f0479c81390056008c9c982f702f629520e1c16b1da23ce47e0817b02023f141b181c303323a2c1568fd3011a1284858936a83873f147e08f3902ae005c09c934b0222044c1b981c3237212cc2ab83e90f2e3f4a0e1cfc506c605ac768817b0ec505e61398af31fae27ca0b5c10b27d102e62ab85510615014e06b91ad1d49005e02990f7002e3c3c02980b91f9e056c026813d005227b2065d1bf016d02e605c8ed10196005c78781c525f5053622391c28197014c79440b980a6018e2938fd080a7014c7e785e50bc63f2c00b8f0f29663b440318e8b273e17147b380e5029206cc41291a50bc63f2c2f28f67002e3c3c0268b2b0e3e16acb31899080c73d9c7e98f39029205c44cc4053802e3c3c026856900e6179c7e980530a7614f47e494a7002e3c3c79c8fcb08623f4c0ab85691da200d40a680631c8e03c45e380071d160ab4250936b0ffe1fa410b84371a5d018e01a80171e1e3ce47e98fcb02ae43540bc8063038606640038e8b09424daca8b87ff1f8e1fa410b843680c7005c9a58f0e80a7018c00b8f0f009a15a403985e70172014c79c8e47002e3c3c0ab8fcb1fa63b440a681010ad234bc0658e8b01d6066404590d5006625040b5881f02d905ae21880171e1e01342e28879117a1fa41b68217086e45ac7e48fd5093a193c20540cb8942280a05ccf3900c6005c787804d0ad201cc2f38fcb08623f4c2e28bc7000e3a2c15684a1011a226c05b87ff1006202445e88a110ee13742e086b90daa014c7688035029a1fa41b6968d0e9a1d9c32c8347288d018e00b8f0f009a15a403985e71f9610c47e985c500c62f1c0038e8b055a128479c808d113602dc23187ff2a5a008c9f48ed10dde00d40a68fbd02f63f0413692f70fd1018e34e8053907e005e092806302d6005c7e585e31fa63f3c29f8073009612e40d08974802f005c05c806302d621d40394017802e3a2c05c80631ece05847e98f3909424df429d85471f925344324843b00a600ac18a40178172018c7b380e502d6171402580cb1772543c074807326ba12240b083851f8e3f4c79c801700ae4d4c482821708ea3f2200bc06302d6032c05c950f09123f1c01c804b00e64d7418894d1021a03f40b080e91ece050c29d857d0aa604ac00b8fc9102a085c4ca40cb80c6391c33880631ece03940a185c5036620948d280cb2a4e029c7e384632a563f247e989051e71032e0458f388173018c7b380e502d616840a185c51bd2379476880ff0172391c7a781b31046209440791a5100e3a84a5f89970a161de416d87550fda228c8b18e8b009601cc2b494c30a5d02e676880631ece03940b585a10b8a37a46f280b91f9e3f4c79c954113ee05c441191c1120a535c3fd85430a923f2416d875508761fb4451852f26a6085c19f8fbd02ce1c2c10440b980c613142b485f280c713a47e58f390206018c2f28fd31f9e14fc0628811102a469440080b91da234bc0658e472a661224049952b1c89032e86a8179296d02e603185e51f9e3f4c29f8f390206031440a88010b8a13a47e5815d10ea02e472390d5019603ac104c62d1d15032e2188147008a14fc062880f0c1a085c40a889f227e032c2338fc7086e45ac7e48fd5093a193c49c40cb842e53fc26f8fc90cb22d3c7ea40b980c617947e785c51e72040c7e9853f09d23f2c218815d248e0c445d893e90046031440a8887113e204443e8817106644fc3c4952d2a66118c7e392c71892559c7458fc905d218c47ea923b14520c4c7c7406389d217ac0658ed102ba3f4479c810309d23f2c2e28fd30fe2391c078841b1f9210ec23a83c700c614ec05c82092a1d02e679c81251d160ab48e884950171082621d90ef08ea024c79e86cf04110f1e7e5849b09423a2ca878bb92946067412383c721fa42acac240638206172446288c71026227c400812b00c601749b584d91d16118ca87441b8206109424e85470b9223144638813113e127c0958e8b00ba551ca8740cb9fa213a47e58fd301963f2424e85470b924da448840cb9fa23ce408184e91f96149c7e78fd30fe2) (ReplayFast.packedGroup 6 0x494c3e7849b09963f2c1b586c112b2516420e40438002041c10b807b0106005c0f380071d16027c7b3814f01ae010c27f82e90936391c33895151fa600cc02987ff0ffa172c2e787e91fa23f3c4b6806080873d9c06b814f042e01fc03d80831f960a7402180b1055a008c24d936b0ffe1fa401a811d1da1010e7b38e470ce2010a156cfcb1ece053c04680170162009c20b853b055a3c3c2aa8fd31f9e2f8ca7691af22ed0ab606b814f02063a842fe881518424eac7b78fc0813f079c74580070002041c10b807b0106005c0318f0f028a040c04f8e470162009c04a82e91f960ab41a784170a7604ac40a954d12f10d3e7e582ad020e018c78781451d160cf424d953d065e33247d283b7189643b2174d33713de12bc29b409f820e018c787814500f6005c0008217010600cc06a809f1f9613fc24d952b2a2a3f1c3ff81c311921fa204fc0d5013e00cc08380631e1e05140008217053a1f743fd892718e10a76215897883cf0004083833d042e01fc00b950f2182391c7e5803321aa079c7b38063033a3c3c7e28cc9008a05140818e27102e2054434954d0fd60d3c7e384310f125b8c7e741e78002005c8608fcb020e085c03f807b00da0ba4a87921f029e005c8608e4721aa00cc7e592530366254c233882703764c4c7e384d11faa18dc3398aea80c35674768953f1f8d00060418fc903ce3ce40008f67020e018c78781030432205440080611c8e0a747e8950f078d0a7600b895502de3a2ca738fca80c33ce401981071f9200047b380631e1e040c10c8815110e05140f3807b0106005c14e806121aa13fc24d8fd30a8e10144f283d307e63f1a14ec049042e01ec0418017249e1fac7ea8427084610947e78fc71f965b3433a85068433018c7878145025600f62a38fd280033f240248107042e053c0008e47243e00cc06e803d20aa3f2a01ec08300da01ec03f8217020e3f240f38f390002391c90f80dd0066012400b85071fa60a747ea82370ce63e3c01e842708463f3cb668fc6807b0374019814f002e06ec3f585cf10163f3c01e8218853b041c0a78049042e10a49724001800201ec041801702de3e147e5804f0bb210da000c8851fa2041c0a78f3903ce3f2402482170106005cb4289ef1f96490421280e5091606ec411881b0001079e7e481e7053a0fb479c44bd89063f1a1f6c0631ece2214083814f1fa2118c19e821707da240c0318f6724a606cc7238829113e12cc7e3842f1f9653fc7e944b3809200e421181ba87db018c7b380d71c863a2a14ec1e71fa2118c7e481071e1e05141f68f67110a3ce40818fd30b96151c6ff9253120a003472380e524be3f2c24d829c886f36ec7e743ed83ce3f4400b872d2b050f1e745808d020e3c3c0a28fd3035237fc0c18349876e3f020f3cfc90092041c10b81e71c8e00cc1a48f6700c63c3c0a283c71f96435421287eb0fba20543fd8f3929ce040c7458e27033a3f121e3c10706923d9c0318f0f028a079c72380331f920cf410b807f0106005c23f8fc707aa3ce408183c701aa3a2c0ce8fd31f8a151c92f849b1b520fb47e78d2f0e5e491c1778d7c87db01fc0418dbb0b2a32f433e877f0f4d0f1e2118049042e005c3f5881529ba04ac7e7853b1b750d260f38e4708c63f240248107042e053c1a48fcb08fe3f1c21187cf1e710d2606e80331f92012421283492c620ba62e88fd283cf118c7e48107090a12247e58fc7078e3d9c0a780e505d2079a1e3cfc907aa041c0318f0f028a0d240f38fd326a23ce21a4cfc905d312747e941e7809210ac01c82170fba220c03f8083002e5554b1889cd2165041e10b807f00f6020c7de8bb3046a08f47d28f8f1faa073c1748f670692106c0838fcb03ce3f241e38463086e12247e393af07aa0fb4440887b1076220c9f394e104fe126ca5192f8886f4e647e580e51f1e00dc7d28047002e3f4444292410376050c0a881491e1e3f3c768810b0eb61cd49d7963b0c3e18fc6c843c79f9608f420d82351f1e01ec041807f17663e9410b8f39078e039401b80470fba1feca73895c83cf3ef41748f67020e3f2c072823d0692106c11a8f8f006e01ec041807f17663e940238217086e1f9441781e72a563f547c795bf1f8d079e7de82e91ece041c7e58437046a3e3c01b8217047a0d2420d807b010601fc5d98fa5008e03943f5882909163f540f3848913cd122e7e8888514c9079e7de823d0692106c11a8f8f006e01ec041807f17663e9402382e91ece041c7e580e5042e10dc3f2882f03ce0bbc03c92e4886f050c0a881491e1e3f3ca848ed0820f3ef411e834908360ba47b382351f1e00dc03d808300fe2ecc7d28047042e005c2178fc7275e10dc4f793cd0d8e118c24386fd16f23f444ac86ed29463a2c06b848b2b1a041c1e983ed0a4a21f47e787e50aaa050c787448b9faa3f249cc83d50cb623c41f644379f7a08f41a4842f046a020c03d801705d23d9c21b8507090e18744fe88851fa24ebc7e985cb15cd10de3758b68885f005c3178a090dd616fa20dcfd5002e10cc21784291f963f1c7e4862f14120f6427143499f7a0ba43388fd31f7a0ba47b38e4701ba08d47c7803700f6020c03f8bb31f4a011c11e8fd5042e0d247e7841b085e10a47e38fc907b2005c11e823500fe020c2ca87a12ab5106e10b8fbd00f6020c03f8bb31f4a))) (q (ReplayFast.packedGroup 6 0x56c13082311f7a0a742c6890d07a10a760e1803d1f9e1114224843b1f963f547e48991250a1fd2130c03d1f9e056c00b8d850b2a11149db423182b61e845f041f19c8e07c401e8fcf0356005c22082311e1e056cb71858d0aa224341e8827303ca42ec1ee4231807a3f3c0008705002e08c42c5853b043108c601e8fcf0882070c0008705002e08546dd824321ca3ef4768823102623e9487c953708c65b341f990e11c4508c6081808b102220740b6421981164e2a10ac10300021c1429d813b025507c601e8fcf0002005c7e8888514c2168c52d8a6b2baa27ec2c541c3807a3f3c000801701ca037406b8fcb1c8e3a2c22292330386166a09dc80f0275070e2de89fc8277208c87a40b3a7e24daa01ec1ab00023f4c01e853b0a7e3c3c09d939f00023f4c2e7801714c100f67e985cf002e000401e8a608087206440788c11046183c8bb403d802e3f4c2e7800116e615a401e90d314de361201ec1ab00024bec9cf40019e7202cc74581f11f96010c7b381c31c8e037401e91a500023f3c10a8f0f0286005c08181730d7a118c8608fc9188e53720f8c0011f9e085478780171e7201fc7e941c3838602cc745950f03e2206446080011f9e010c7b382151e1e050c00b8f3909ce3f2c21784851f8e3f4421685d522ed07c610a8f0f00863d9c77a8f38838708547878001068e3f3a01ec81100023f3c10a8f0f00863d9c79c8e9b1fa500060218f67007a4edc01e80b31d16000400a816102ce3ef476880b31d16010c7b380171e724e7c7e985cb1fa2070c8608463090a391c06e86bd234a07c20e1c2151e1e010c7b38fc90a8e2444617881105ee0be48d28fc103863e3a01ec2151e1e02cc7458001002e08647e5801502c2059c7688fbd046200eca5f8fc5065e3e9414f8261122200f47e4426181de43042a684b10d821062118ced101663a2c0218f67101e208c11880dd1c8e024c21794af276908c610a8f0f00863d9caa08f3884333f4c10a8f0f04323b4401a80431ece03940a18045002e3ce49cf9541120a47044138fc90a7610ec1218fbd26263b0c7ea90671f4908667e98f3902c2010c7b382151e1e050c00b82191c8e3a74929853b08ce43947e34219842a3c3c0598e8b00863d9c00080e90e1611d42208fc91f8e151cab384c11de908561b680431ece045410a80e501ba3f2c723842f1a5e010c7b3800102b623a210ac2151e72010c7b38171268908560218f67029204547e98f39002e209c45e82151f9e34bc2e785270e5e3f445c18fc92a56118c24492531c8d08560598e8b00863d9c7e9819f0002005c0ad80151f9617440db80a3009e24341e640b381663ce20f3cc47122102ce0598043034252cc0f341f1904a4d120f3c0431ece3b449cf80d7268a3b44021939f020202346ce41c384da51fc7234131865e050c9b7404380863f4a030c07904ed010e0318f0f0002005c0218fcf02ca3ce408180611d16012c0758015033a11d40428fcb1f8a3f2422085471f8e559c44488191c4e24440988fbd1da20ccc9f48e131f4a00a45df810d29521e142c5406180863f3c0318f0f002e018429d85471f9210ec92e40618166010c7e78061013f1114220843b042901860008ec500c602cc0d48f0f1e72040c0288fc90946018440a821907763ef2030c801110e5454a7389e51c8e3f2c2178fc68087018c787853f028e000400b8f39020603144088819103a23040de807f1f9603e403083bb00863f140d483c10b8e3f047e883631bc652c472340619f7a005c0318f0f1e7201fc7e580f90a7e06f408180c51032230440a8887028e15a4000804300c2171c7e083c91fa20674745809f087e10e47e38fc9020f128c4f2409f802e02140b784b912a205fc723407f8a7e1734946406180c63c3c29f81bd1e72040c06288191182051c000801703820edc0218fc523b217342778fcb088e3f52021c569009e45dc25c84210109000679c8043020e005c030807f1ece018c78781450206027c027853b0256206446080011f9e4a348bb8fcb085a12f2000c07f1ece018c7878103020e051400b809f009e14ec0958811100e01840f38000813f01fc7b380631e1e040c083814500c2010c000809f0a7604ac40888071fa6070c7e781e78aa6079c1db8fc112c6192476841e7820e0cf410b83c904da19240f8409f80c2010c04f8fcf1fa6070e2e385cd1fa212147e5409f802e36ea03fc0610086027c2428fd112060184021809f09063f1c01c8485110a01fc74580d7000e041c0a78001042e005c02781bb0a7610b48e08fcf0aaa3c3a04fd3b70086005ca2c804e80ff041c0a781ab00c2010c000833d042e005c03f8fcb0386027ca5184b704c20f420e1c0e5002e11f423d8fd1110a3f1c2eb80390856254c0dd409f820e0cf45d382a3079d01fe04984790a9a2f5c29140618086118c0838e4700c23d9c338814f2b5a1af2030c0611c8e022c083833d042e018c0ce8f0f1f8a33240a281030462389a030ce47011600cc02184630002041c10b80071d1603540308f6700c63c3c0a2810300fe46ac3f488150fea389c0538fc502fe0d2203fc0631e1e051406a807f00f6020c04f8fcb08663f548e18fa5065e249ca9e409f802e027c7e3847f00b23f449479582813f070c46440619d16001c723804308c60004083821700f6020c00b814f140e) (q (ReplayFast.packedGroup 6 0x6c25d89f1003b0dac00dc01f003a006c02697451161013600d801d009a0ba42f184b8809b006c2f484b88037013400d801d003e01a403796850e61013600d85ad0039006e00d801f00d601a40378505039601b4b42401b803a006c00f82a300f20134a1288b0809b01e42e2838700ad00764be94990037007c00e801b009a179c17683b70f7d013600d801d003e0a8c035806900de072c6d480791dc24c8200dc01d003e014400d804b00de01346d495a308a20ef41db84c32d0a52bc579404d803a0a8c028804d0b8a17a42af849512f901b6151801b295e01b200ec2a300d600741c1811f00f20dbc1c7897c870701ac00e838b023a0dbe15189151c6a1214a56436d8776563a1b5c05100962bb21a3c38b00f101b643a8e68803f007c036897d13aa0a8a036c06d0f8201444f58347054601a402582d312fa23dc03c870f038a1f64315834fab5e2fe2036c01f12fa23dc1a78a50803f0c2400d801f00da42dca26838f05a6531c6bf94af0d210d3e4df89d9002629221a5d05d0d2a41221a4c5030f890d1e12382c10dda48b2176c06900de3b84365850085d317bc03482ed05d21ee477089a6860f3eb41978fda85d301ac03782e885db01a403792ab1a6e5644770850080c73eec0a2806285d3159c2c842adae7a1d9c55742a392ce0a8c3ba87c10d4d0a8e4a189670f82257c1c1846f00d601a4036806f13ea2d748a98949249a256c4a682771342255a14fc7472079056636b8158853b1ddc3b642618ece517449e42498c961b4c46b868a84630c4473d91b884371b3c12486b2842b1d54b5a41f1951a01e459641c389121c5a0d5c6f90c7902765e5809c83232434183413b8e06155c96e41299b0a1f045c040b985ce0c7a04fc1772381026608580b90279018e10e832f24c900f60278e70802f14ec2c54001807a3d9c0318f0f01323f3c0a380450002005c04f8ed102ba39c493792311c8e034c0758fcb00663a2c21881291f820f041db8fbd1f8a332409d811f1e7200ac07e9467146613bc24d92f9102a3f54ada821b235504ee177831710dd04a601e8f67002e000404f8ed11ce2391c094817f1e7104a600b8001013e3b44530803d1ece005c000926f01d63a2c0ae92311f9639c472380631e1e2c1479c409f807a3d9c00b800101323f3c0318f0f013e3f040948e4703222984139813b05ee3ef454d90cd0776034c0758e8b01120bb47d281d30e4504ee08a8a55185e4f842b78a688253027c7e08001007a3d9c00b92d701323f3c0318f0f01e219747de83c902520cbc7d28123027608343d6839d074a06aa09dc001007a3d9c00b865d1f7a027c7e082f7022a070c18d813b14a9070e000803d1ece005c32e8fbd00c63c3c04c8fcf013e3f04094832f1f4a0f24308939d0c660e741d287a90357296409dc17b1e7104a617b80ff0e5e0d2a04fc03d1ece018c78780ff07820edc7de8fc51992389c40b88690f023e3c136803d1ece0f041db806319923c3c07f8fbd1f8a389c40b88690f023e3c723809f1f9604ec0948e8a827700f47b380631e1e03fc7de8fc51c4e2054400808901aa0bb44ed8fa504fe4e72094c001007a3d9c00b83c100c60edc664914b01323f3c787893f09623f4c2af853f1671027e01e8f670782018c1db8cc91f7a3c3c07f8fc51c4e205c43487811f1e20448d280991f9e13bc7ea8f390e1244da04cc03d1ece018c7878001002e059404c8fbd2462072c8a58fcb01d603c47458e4712da3b4407f809f03223f041db8fc51c4e205440089272a29027e000803d1ece005c8a581650b2a027c4869358813f00f47b380631e1e05940008017229616540e580f11c8e03ac74592311f9602647de8fc104e60bdc8c58edf0fee3e944bf8a668133005c000803d1ece02647688165229619741e08e471f8206442ca87c114d502669f48bbf0d5900f679c803d1f9e000438281ab002e070c04c81750ce2434c5dc935d1f82534400383171be625b40118f8f1f7a01f42108441089202c401b82211f8e3f5423188c2813300f47e780010e0a005c094809902ce04ec787810303e2162c2ca96e3281214ec2228fc71f92027c0958fcb07aa4e1c40a849b110e548a0f8c09902763c3c0818045007a3f3c0b381290386000438280170f463f5420d81f1048614ec095881506de3e3c11a870b28e23a2a0f8c129013200f47e787a31faa111422092e108763f2c7e38fc90002005c5308bb914ce3a2c97c84d329ce21fc3ff413b807a3f3c000823104c1026601e8fcf0002026478792fb04c23b4409d890d25b902667de81c3007a3f3c0008705008a0264210844108923f1c7ea80392e3d02660e18fbd26c204a401e8fcf0002005c6f2896d1da204ec1bd8bb91d164d1404c8a2a82773ef40e18fc105ee2872094c03d1f9e000400b8e470252058497d8f0f02763ef40f882150b1907c601e8fcf084211142248fcb1f2a3f5209dc001007a3f3c09492fb1e1e040c7238705002e0a7c0418421088a112421d813b1f963f5475094fb0446087c29d8f8f1f4a177c2c5412983e2391c0e1803d1f9e0004382829d1e1e04a414f84451f9643e44c8429f807a3f3c00b8215048504a67de8ed11c8e000438281c300660a7478781f11f8e43e4a9b83e729d20114080880910261fa44ef833f02510a7676881f1007a3f3c0d58001002e) (ReplayFast.packedGroup 6 0x1664a5786310c0240142da80db26d51856089810b04b62fac2cf45419fb6087411282290442110c7d68fc1202a3e5c2a08ffc8c273f041318f9688873f6c11084431f2d168e0398630861b3e5c1868cba8a0f52cc01044b188fe5b3485d85b28583149c80742bb81f2141ca878e4f09623ffc8098547008a040c095881505823f6c24d84b11ffe404c2a381030256205444389e51ffa205c42486fd2a1e0aec3cc9015085210141e985a28577393c00080df044a0aea160c4cf00da405400082272525073e074826304ba09ac7cb84ad2946184c13f82c1052a405480f88591f5a3ff47ff81cf2b7e20b49f3460b81ca038c06b90051f823a4c15bd50f0d9e11e412e84ad0522528a149c1d3273a0a4c13f82b70001110e7ed821d044a08a47d68fc1202a110c01593a282ef05dc7a245a3887e0fca248c49116f50b9e173831c8b23109c2168fff07b23ff22a0c591085e402c07b823302ba042c3eb836b1e2e3d14a3a8fff200a0a542a093271d25164621783e52dc901be119806e8aeb120ca874567888a17a492e45438efa1e142c844c18912150a204d4dd098210222a1c0f10bca16cc3e08f850b1512ae522858c88131504204448181ea012a0ecc3d92afa1204a7b863503b212ac359423b84760ba2254c0e5209510de22293a086db08b403741d5888210bcad08237005a075421b827929dd02ce25180b286530b0c12386cf04f209d405781ef00950c8e93180cf0c2905660ac836d161e0c8c1948ab086470db40ac8b0f09520e240ac85330c7a118c37e832321b22b8c1fc84fd0b6618c42dc904e87f30714193834086471684446956d0c6217bc2f8857f06462b8c1fc81a489530564299863d126a24dc44888eb0fbe12a4ba8877f0d721d2cac98af907ca150ca34933507fa1914331890b1601150e2b4857f13c618c2254c93502b214cc31e84630dfa2b8c2dd8a1316021df4305942b0c7e414a206c1c506810fe61c9868e86db05641b684630b66150c1c4436d82b218f423186fd06da13f4318888d20a10db61fc8159161625c492d930b0d5217bc1b6859687f314cc0ac9703255a595457141598eea023e3e085330dae18f435c865b161a513c31886370b4619c457b83f90ace0fac4458891112612a483888d31212023c3e589e3215a05642ba840c8ce318c42d1844d0dae4b2c49a8b6122c1196ea27838f0f8214cc22686d70c7a18c432d898d0b424b2c49a92b308de457a32dc6310a665b244e78afa8c7f13f4a1d85fc8a672b5431f87890cb62aac32d8ad715aa18f423186cd249a34ec2998acf21e24f3a32dc77515a9193e0e283888c7b132456a863d0c7f1f04569463d89922b542648463157a2ba456b87670b5a13149478acf204643ca31bc0a30b722b4a319ca1b223d18c6a258aee800b039424e80048c5f040c668462d848209da315c6e920ea0e22300c60115c5187628c802e8c031dd43004615838a150c2f7460f873e0e22300cae5155a1f0457045fd8bce01ca2f6d35d273617ca2efc7c103e117663e0915e8553106427680bf130e419c15445d7a0be3c9c29f906480c3018483d8bc28bab1e242e0c58b0c0101860308b1489e313c448685830b0a1e8c00f949b07d911760e28cde85db02b417640ed8e5e03b215fc6f9057d0936126845d0d6516fe62c96c9185116f667884472c21159e3d891728a9f03bc5f845498bc601ca00cc6e709f200622a1c1c524c6033c03945398dd6483229bc6a5099e34c2297c51121ee167c2f18f46864f0c9c194cd3b07110c9ea27857f064e4ab44234327864e50f42bf944f108d0c9eaf7857f064e0e44563832911e615fc62f8a8d0eaa366c2d68ad3251e11342648af7149a49ea194c57f16150c9e193832915690c9e2bf85230e2257bc32587690a4602843a685690f1a248446e83270a5e1ae4b3d8aa50eea366c56b452f95921dd456543278c961d342b480a104c20e4c1cc8277071207141938aa48a471d8c85b8ab88463498c118451582b611ea1c4ca6b046229b4a2781290a2a29742dc83888a2b14541188a6d07130e2413b86e3289e41ec52a87c114d21d9c3e2893311962e2c52b4515a89e04a41188a6d0b6e41e452f43898f6a0e24128839d057a429c34f853084631dd4535410d821a49da00dc01b04610a2600d82888683006c1a041c980360722286c01b106d140e00d85ec8a03006c42744f1803614321aac01b06a913a600d85388267006c099413f803604fa039c01b00e5139e00d8b2a84af006c12b44e3803630e2268c01b1231133e00d92c48997006c762423f803608fa25ec01b09e10b1600d82c48973006ca0e44af803628b2245c01b189d11f600d922e88f7006c51b4437803654ea217c01b1339106e00d88cc8833006c5bf43ed80361c721f3c01b14010f7600d8b1687af006c74a43c780363a321d2c01b1d110e1e00d83d68707006c735436f8036537a1b5c01b1b5d0bb600d8d7285d3006c8b542d780361452161c01b05850a8e00d8d64810b006c689406f8036343a036c01b11f901ae00d8c7680d3006c16b40518036314a026c01b181d00be00d802e8097006c042401f8036251200ecb450f822d149218b39019e453c5998b430a1615b434b8b43167e192c3d986fd0a9e417c59095ff0cfd006e0258051003612ec00e8973054601e483d804b00a2))))) (q (q (q (ReplayFast.packedGroup 6 0x4c54220844508923ffc7fe9005202a012401c813d02723d14014868300a6089c10f8e931f824a647d64037800a402c0088f73002a00dc02a843b02b600340088f73294e04f43c780411dca3d1401580230222044c5d08543175a27dc51193fb00360c948fe403780223dcc00a8005201605ac0ad800d00b23ffc0248037200a1094a53813d02723b947a2802b0366471c01a8053104620a423181bb1d26220c44f9663042e13747fe83d508ce101c727864d0e16112480a403780223dcc00a80052016178c09c816b001a00447b981b31046206ca538086802b03940599004800b00442b4834100223dcc0a88569001a016480981b71b0a529c77296e50a4e403c00a8fff084e14f45c188b9117e220c44f840b080a0f4ca6580052009005694d910b20e64e44a528bac801b00447b990130292005480585cf001a3ffc2ad8559006e06dcb728cbb0146042c188830b0f5100de80980111ee6005480585cf029214ec02c803708c6019c802848308fe0634318406782a203940db85e0806f0034a958ffe801b00447b980152016054480985cf029214ec02c842722ee22e445d8883234a27942028ffd07a6003401b9005087e0fcc7b98463090611fc727818d179d00de29d8059002a402c21380111ee605440a490130b9e45dc45c8883081610141e989e51ffa22fc44f800581ca001426e84d90c9a118cb2d9014802b15547ff85510aae056c0a4853b00223dcc8098037027200542e885cb200a403c2228595016a038c033842309623ff2033c7890092056c0088f7300ce40543d1836b1fb6000411293b9041243fa033c4450092056c0088f7300ce3f6c04c84d11dca008400082271cad019e322833d00ce1e9c188807881c703743058e4e80cf08a4024805900223dcc03393b911123f0420580fb1c4a18947d640b58292056c0088f73202604e400a85d1200a11142e5900f0aa204ec3ab81e4802b05240db80a30b0601640088f73039e40140948f450a0e014c74980ef033e00540718fc107060f2a00ac1cf200a056c02c80111ee6141c0a485551ffe155c2a88037036e3d140298e93002a085c07780a3009202d40dd84b3201e10a47fe901508fe106499c41cf8a7615540e78ffe806f00d401b830d1dc9073e140816b8022141a0a4c0111ee6073c772814902d617cc2aa8fff200a171429d85070503109402c80111ee6404c25491c71046118c44195552a463ff41e99662839f05ac00885f30aae19220b5c011068200447b980b30b8a178c80780b5802205ac29d8139016905ae0bb8f728273056c0088f73029e05247ed80991dc902ce07180dd01ae02cc7e08e4f1d2613840e740b580b200447b99013105606ca02cc0590b8a00447b994b31dca052424d8021016a02cc0d9882310361524043cee51e8a04040088021201e14b47fe816d010e022caa28e4e816b004402c849b202640142f9849d0c69016602c80b5009e01640088f73202617442e790052016111405bc15b0b1902d6a59801100420e2202cc0111ee6404c02c80b52016173c09440b580b2126c80985551ffe127425190051d26111449f4059893600447b99013026a01642e885cb0b9e4014807900b088a154431b85951d2631d4a3e81e480b304d40088f7329663b940a480350936404c0db80a300b2155431b8fff1d2612748028021016603bc00a8c750366085c20c8829249e405202cc77f1dca126c80596e50a4e403c05a805921fa41cc95840b5a0263ffc2ae849d0a26532c80240b381c6037406b8fc11c9e3a4ca8794a308f2121c148401182d602cc77280111e8a3ac40788f848023193c008900b016a401480985cd0c6102d6059801101f204e405b80b5033204dc9f480ca816b04e405a423982de3ac209cc5e7016f43dc059c0b3269502d60ab92308167004480590130332066ca5380b5016602dc802811581f2032eb728477087e11fc97884ff2a564c3205bc5cd009d02ce80580b50bce02ca05ac2c11dc902ce2e28f451dca04048058e93200a10c406d84a126d6226c3ff880308c6202445084dd016601e429996e52a5612ea059c2ef25da015c08d40118022071496e80110bca43da008c15701960fa40088137246100461f484451d023d1406585570aaa14ec0ab9013027206640cd8e931ff218dc00893e91dc90046749808d01f211147ff81150166000414280d9016a00443ff8429101240542678289046e3f6c03c94db1f2d02ce7ff8239085e2014712806f29423f6c80a8fad23fa0cac6014011806a3a4c0468217009202dc05987ff00221fa40a58fdb047a08e41179015050220f47d643e99e8a032c2aa8fff0a76404c8028425093a0fa40cc81371d26036ca7393270166127c3fe8ffd07a6231c8d285c9201e4fa42608ee51c9e4cbcb3143e9a026032c2aa8fff200a127421280490aa2155c29d8157237a4bec01581111dca00d41f483bd0002039c30a8ffd13ca22241dd8fdb0a82052c0334615888258e4511859487d3404c7ff9005093a3fe4a3c837307d218f430a84ba8c7b3b1c5b883971695032e0ab813d01964b7230ac0eb23b9032e7a286151c9e022c0858ee51d6203f480981990336329c74980d5019518de809849b094618d63c78ffe819718c430085b50195185608980fd00463d148098eb70332066c6538e93011a18540b688211002) (ReplayFast.packedGroup 6 0x38c7a280051e2e00e40b78e4f011600ac77281411e3a14ec5f6858b21f2029c23185b328fa45a201cc445006e403c01c8f730c62172c8094039888a059407c8595003e3f6c01c844501f20594025900f006e001478b802b1dca03fc2ca8789211a00ec7d68edf065e47f4a8f8237202900ee8e18a1f0e0d00e60b28445006e3d140028f1700563b940a0859500723fe40ce8e9328e214ec2b340398f12111407c81650096007c10b80051e2e00ac77281411fb600ec196951a806f3d140158ee50472096a015cf450023001478b8103005600f480280370022159c0028f17010e402a008c011201600ac01e9005006e159a008c815110e204440e881710d2001478b8103005600f480280f9006e05742b4814700723a4c0298011201e179c02c87ab033a013c14c8ff90c0201e4177805b0096085c1a994d51fb5016e188802b033a3fe42b480050f56404c7fe803d200a00dc78b8447087240547ff84ef081202044f28fdb0c463eb424d85b90626084c7cb861f278e1812008c811103a001478b814700723a4c0088053800a3c5c081803d200a15d4727808b00a6403c0c0816c80a700f4802843f005603e40028f170bce11fc15d84fe8073001478b8103005600f480280f902ba023401c805b01aa03647278fc106d6014c7fe843f0906551402586a1004e24ec1fa4053807a4014015815d06d6405440b88691022001478b80531f5a02047ff843900da3f6c1978c3c810318942044053805600f480280f902ba001478b80451c4a08b421c8fff07aa10243ed8623039a083c14b828f173e1ca201cc08d000a3c5c0a3881510022044081802b007a401407c815d008a532413f80531f820dac80a94d91f2e08cc025843f08723ff47ff803907aa102434d87db0c463eb40e6820e80a7001478b8147100200ac01e900501f205740228c3b1f5a053480a8435044e5364a6691ab1f2e3ff49348e4e807b00ac01e8f4501a603ac749805300cf402c0028f170206404c3d584a12a0e0312029c02b007a03c472780eb1d2601f47a2901309424d9c033900e807b00dc015803d00a64fa42f2810f1f42162a029c03d1432166201ed00b0862001478b804500a6051c01e8e4f0c1a203c7a28103010d00f6029802b007a402c0028f17028e3d1408181c31ffa02047498a21102a021e3d580c48103402c01b802b000a2ee40ce935b20261eac30085cd00ad014e01e900b0056057410b805f0102393c0e18ffd010e118c0299015169e3ffc31c9012810f1c5c0154081842e00ac0ae808708c6119c7fe808108860ba418984a52029021e02f900b0862001478b8f450206021c04f84df0f561c9204fc0992015021e805808701331734809408780be402c21880051e2e3d14081802b02ba404c3d5862f018a196440a93e9202a227c2a086e529fe3ffa01ec03d201610c472780e1201e11a426285d31e8a0604a9287f91142136424d80051e2e1fd44098103006e53747ff929b002100f626285d3006e00ac01e871727d2043c90240598bce48c201bc0371ffa0164805842d000a3c5c0a3853b00563d140819013018a205440c889f1182021c8bb8525201e179c80280990e2e118c6248e93038a2ee204cc02b00b2402c29d80051e2e3d1408180c5103223040a380371ffa10b404391770a4a403c2f3900510224694727808b08ce038405440878a76016480580051e2e3d140819013018a20542af80371ffa10b40a3802b02ba01142e285c70b9a403c80292310872132c0b782171c9e45ec8d58fc11d2601a42a64059806e3ff429d802b000a3c5c02c843b088a15f47ff90052026559c24e8879118a172480793e926ba043c0f2805da1c64c8202cc6490056019c80780371ffa14ec0ae80051e2e154c25590131ffe17a41ea9005170e127443c88c50b9100de29d802b000a3c5c02c84411e8a040c033900f006e17142f490052026021c2a98fff093a172446288c710f2204c44f955302560f4c02e966308c653fa043c64900b100de01580590882057401b406782ba179401b4059800a3c5c80590130abe0f6402c80672996401403f8f4480cf0164002900b0a7600ac78b900f00ce393c2878f4480cf19843de956d1ce10166002855f07b200ac02c8e4f038639642f540598b8a0014330855f201614ec015815d1e2e54ac7a284630206031440a889f0a1e403c2f39005178a10c407084d90f0a3a8a02ac7dd101e0312029c2270446184a015cf73202600ac2e285d10b9e4014805844512d900de2558648805700ac0948037036e028c027877f0c9100ae01b8161000a3c5c7b99013002a014c29d811d0c9200ac07e8f450aa63a8404f91c11ffe20548078197110e178ca5c90051ffa1274aaa40539ee6005401b901302c2001478b8f73023a1924015802301fa3d140298fff120a151c0bb81971d42403ca5788152972401444395671ff9014e21d8543177901060028f172a5e419c1834037868200143d5900b1e2e3dcc0a18129009e157c01b8041200a10e4ace816f1ffa393c21680dd0c3101060028f1720161eac0a180e50862186201bcf730c6205dc80740118a4a3ff2006c0111ee6404c2e7900b0ba24014222800d0b8a02da002c00d00223dcc80980050ba2172c2e79005201e402c0ad8436800b003402c80111ee60014805815b02d600dc5f68dbb0b1a)) (q (ReplayFast.packedGroup 6 0x2ce1de83c50786019415e808b016502063bd808120fd02ce1ed8f12815325bc5ab408ba3ce431412a917f22621392040c42f0f4d019615e803f00ca0bdc0204065865a0f0c1e283bd00ca275c5f492d1166101961e183c5077a02041ca8b1f22fe2c44862806481030f0c1e283bd16460b94032c0671e1900fe01f8081078a0cac76b403f9d9a00fc01e83c3078a0ef404580651dd9022e07b81571c4a08b40e5807905ca0c7c8f5873f0e8a164c20789810ab90196032808a813f0e5455d408b878600147598363078a3b5c1de8da106ea0c6c76482f514f902061de8eec80cb0af49ce403f877a00fc776405ba1761f04192809e807f3aa41e29138807b071c01e82bd038a03dc1e283bd007e1f0498582cd010a291c95f8065248e03dc04287ad047602d201fc3bd007e5134054403f877a179405980b700b600fc8a38080807f016c05b80b30bca0ef401f93e516d6020201fc05b016e02cc2f2803d057a07141e183bd22b60204a82917f221e43140029155150a223c01f4081838e00f492382bd038a0f0c1e283bd0176022c05381f080b7099411980b7038e00f492382bd038a0f0c1de80b928f2016c9648029147a098c040838880b70ef4a3c82bd273a179433090b700b502e61e1915b038a4d2c15e939d077a113c02dc0b70166179401e82bd038a0f0c1e283bd00b502de1e183d681670ef485482bd01ee02cc1de917f038e08ec2f2803d248e071405d80b59dda40a4294901881670f0c1de82d30cfe42ec054d0a9038a09a202ac0551e31016e0028ca300b6029e7f090290f1640c204fc08b03e102661b982eb2591022e2798b92810f3d240bd8eec81030014036cca320c500f683d806d077a4af41e283c3038a019c15e81c70b8a03dc1348789007a047417382330392021421080651e323d24817862f205101be1888bb109c501b61de844e80cf4bec05c92c880cb2784272405b998e1ebc3804055865e3eba029c15906c101061e1802a807b4f84a4081ed010900460088039aad6543a008cf5903120044a1b819d00710046a1b81891cc605fc008803d05de0c3c48b83c3135d00f603c80388077166439e8bb0807303acb4292192b0100d625694a2805700d400280e31ee5001601a80051d26036c80280d3002a402c0158ee50a4e403c2f380ca800b00d40698015201600ac77280050126149c80795312dc9001600a80051e2e00ac77281411c9e1eac7a28eb1043100d600a900b007200d404c9004806b00d401c85c5002a402c01590130b9e171c7b98115201d00d600a900b0072404c2e6900501de173c7b980050f563c5c0158ee501fe050401a8045018a205401e87eb2dca10fc01d403d802a15c4805403b842e110c0b1804a8073005400287ab00aa014c01d8041007a227400a900b000a3c5c0158ee501fe5b94293900f227e1cbc03985e72026401402d80391d25016e00a900b00563b940028f17131631246b88ffe80732e9401c40558076010400a900b000a3c5c0158ee501fe050401a804500a9014e01d8041002a402c0028f1700563b9407f8141006a011402a80150056110cb724041802a402c0028f1700563b9407f814100ca10c42168435084e16448028ffd202a3ffc01084cf1fb60104096881710d2014c8fe85770699014ea77934d08fe02f2020c0051e2e0cbc0ec8fac807b001478b802b1dca204c00a900b01fe031201dc0152016001478b802b1dca03fc0a080351be237bc01d852b0a3a00f47ff84270082202440988bd2b82046c9d4857b05b62c9c4d483430446478a020c02b1dca001478b8141104e227402081b31ee5010600a900b00563b94293900f008240142f3863080833d1400a900b007a3ffc213802b00765b940028f171dca03fc0a08035008a404c033849d0c5e3a4c26e80c51272205432587eb202a2e94221403d802a402c0158ee50076149c80796e5000a3c5ca9584630912393c7a280ff2a6e4664062403b802a00143d54039a02a089c1e28fc0802b001478b802b1dca05046f88def006e171401c8f73002a00ec01e81b3104620944078807122252fc4cb853b0a161d5416d833f28f63f6c426952f05fe088c80a403d807200ac010403b807200ac010803700723dcc00a85c5000a3c5c0158ee5028200d402281b30376208c01d880f200a24442f1853b2026403c2a3852d1ffe3ff4a9584e1253500ee01b80391ee600542e280051e2e00ac7728141084a10cc2158fff202a3ff41ec803b0366208c4078911297e14ec020403b807200ac70c94b91c6900e601b81c5071200dc2f2802b04b500de01b80051e2e00ac7728039088210ec7ff803b1222151c809403b9ffa40140028f17102a221cab39012807300dc80280051e2e00ac77280ff028200e40b2925d0b2a14ec3c4812b102e2054434803d1fb600ec4948fad06da00041128350807b001478b802b1dca050401a804500da1e8c000901501ce10cc9b1403b85de001478b802b1dca050401a80451fb647f4037800101ce08943f5954d08663ff40ea901480733d147b9802b1dca05c401b900501ca001478b80ff028200e429d8b3b025500e67b9802b1dca05c401b900501ca001478b82431456001478b8f7300563b940b8900501ca3f6c9b08ff9065e3eb450e829323f900de01c8445006e3dcc0b280f9062a012a01bc445006e) (q (ReplayFast.packedGroup 6 0x3f41b783c10776001408280592b56046a02cc079000a0eec02c82a501ee42a408a80fe80b301b4078805901fa0dbc1e0800502460d7433694a8820b01b407880590dca03f426780f706de0eec03c8005020a0c940e9861104de1994b0e892b1861041607b83c1077642a4002810500560a9403c811599461c34542410587764c2c07e835c80b303dc036810501fa0f0403c865d000a01641e083bb2152045207bc0fd078242ec07b41158056289408a411babf61bea08ad155279605ec657405981e201e402c83c70162008c08f825a820b01e4036865d07820014082871b25aa0e1c11a9170820b01e4036865d095e40f207bc07900da197407883c1225204540fb80b080db03f41ae83c101ee04141dd8079000a289407f8af326b657ec03640fd80f608d403c92d701fa04561e08005020a44a40c280b081fb0d64117807907820eec0028115215203f4a5d802b10ce2a1208ad58b06b904161e087c1231e0d7207fc3c1005503f61e083bb000a08d4117849081ef00141dd817880c7175c79380631fe503be0f584c309f9039e47f8b5281c70fe47a140e1a0f2516406440df86c22b2a06dc38f00550356257850309f613e400f406985a612bc2d085ef0be213ec2c484191d9601a42c38597003e287a034c7c100d2178c2d0856900e2158c06a40698b0e1624034856315e2179490485e30e3654bc39d83cf07a20e041d840d595c62b2428582d319fa1c6c7398af88197039c06f8e5e8033032c54880d50ece006454780db2496366c2d6873715065bdc2b68a8b2e164a3c53f90f3150d036e00c90790c6203540658a910baa2a0a06ac1f10f822a3a00cca8f0bbe006406a8a7f1502032c54889cf0c61006606a8a7f151e056454586bf0b5a5bdc39987490eba2a1c06d845f21ee0fac35d85f701962a443b3815915162a0422686e10f622a0c2dd850b0ada34445448019082e55cc3228bdf11b2238483888af0fc61fb4455868f26020d9c198810503a20b8429a880d132d036e06a8a7f151e16b40ac8a8b0d7e515206aca8f01aa513c31840d5951e177c54785af150203544cf80cb15224acc49a88dd151627749268a8681ab032c8ff8a9081970e2406585211501032e118862b1516033c065840d0c61032e53d93c704ee08c454185b50ef250cc544840304f623b445b8b8c81932b240ac8b06818b0d5c169838b07a2016c257920904fe03141d889d705c605741bb92310d4903161c5835705a60f4424589f88177077c8b840b98a2e0f8a05bc0f50835012607f8caa808f01240238fb0816b1ce490a40b38b52379a053c7390b85027e3d9898481330014435408ba0f61a42040c38f1b250076290801c80fb01f44c040658bc617f202dc3c9000a0f2a02ac85304cd00fe3d8833a807b1d0c7474005877a00148bf803f007a0f1415880550a4251e402d807906220204169907b198e330c0b48cbf1942324c201824880b700143ba809880ab001401f805516890016045800500b600fc5a24005877a2ea41e1805b01ee00f493787c1000a0ef415e80bb010d016e045807900ca41ec02d4065877a4af202dc08b00f20bbc0de805b078600fc01e83c5077a32b415e82cd05a60a8c1728421137a26e4661919d1fc23c647d78145043a1f9c26b902106d611ec03280a7198d022e01f8aa5077a2ea401f8aa701160af4275408b807e1f0455183c321762a74158940f05a62a8202dc05b0116026601f8aa481170f0c1de935b057a016c16983c30f8242ec01f82b1154e2a745518aa109d6503a033c5bf18c9016e07b803d02ae072c03c83c3078a52cc27140419e4a40ba01fc067007e05741e283bd1976047c020802900b5019e04580f7007a00fc0ae81cb07860f141de956d023a52cc033802905ce01042d991e72eb64322045c03f20f64e6a033d02d0f263fba032c36b08f61eb2020c7d10e0100fe01f83c3078a0014032804100ce05ec79b832b1e75019e1de83c326b60f141e18065129e001401f83bd013e45fc3ba82bd05a609dc8aa83950ec629f45a9808105fa0bdc0ff961b1615010603283c300820ef46d0806701160dc404c809f857a09dc5b2809e8117076c02d406787860f1403c82bd05c90196033803f078600141e283bd1fc20bdc020803d010e3d2431880651e3230bc04c81a9205e0a542db808a81330ef48bf82bd218901961e283bd1fc20f0c00282f702960664032408b85ca2a42033c03f078600141e283bd1fc20bdc0a580410e0206640438f4900cb3a5c046945280830f0c1e283bd00ca010412a80990e02016e15e91e680830af4032803f007a0f0c07b83c5077a010485d87c1039647740ab90b706220b4cb3980a700b607c49f582b480ab0ef41e19196808301941e283bd1fc20f0c0158065007e0f0c1e283bd0082019c17b8b22808300fc0208065077a0b7c0458055016a07e49ce91e71f320734059880b10624ff205ac2f702963ebc10e8f4912c62034434835100262cc202ad17f218a0154a3c934a81670bdc1588963234221c41698bc118c5022e03283c3078a0ef4033404180ca0f0c1e283bd00c2022c0598041150a019e172806700a902ce1e1802b0f8200fc17b90b7062202840f8408b80ca0f141de8fe080cb0f0c07b83c5077a019415e808b005602cc9648023022203241b98fa91e763a3c1b1828700c1) (ReplayFast.packedGroup 6 0x16b44cf876300265ca41bd86bf062200643ae87390e6e5154225807b04ee25841c481c51dfa17bc0b3829e80f70e64489887128ca007203ac08f08c61a1c04786bf010e42dc18880190eba118c03387c126aa1d8c054827712c223e4223974700f601d434240a98c621d9c371890707320dec88f893511be273c2318acf0176306a047d0b70eba019c043808f289e18c406c80da811f42dc3ae8737010e019c3e1808f0152492c31840db939e2b4206cc7670f862bd42098ddf125a19149948adf0b6e41ac45188ab20e222bc4918aa126624c04196869281534184b64907915b5019e03380d908de1762033d44d0b5a512c033830900f211bc06c87c1168d019e06c806720f62e5a033c0a901b211bc043907b071e42ec01584632d92019c1be8d0a81b31dd406c80f715d2036c03c838d15b9036e05484630f823614301808709ce036cb648b4081b71afc06d40f781b202a42378087255a495c07b806111b62d4a07bc0a1010d036e95687c10dd250f4169914705e642bca9a84470a9e1a141a7885681b311bc04380db071a57fc09c8add01b1036e3ba807908de021c889813901b302845a840b386fa00aa054c46f015202ccb858cda81675c2c059838d15ba2d22059c7752e1601e45a440a981525c2c83d877501660df406d40b380f22c92054d70b08de1f046434087ae16021c83d80b300f24d5405440b38f82021c9aa8ab6810f021c3e0838f20f600ac1be81f0810f0d7c3e08775158e2c34a2685a10b5a028c04386870722335483c8600810f1f04043839102b25c2c56340878f82021c55b8b5d0711021e3e08087082a2b1a043c7c115a61dd458686e10f620c24231838f22e242ec1928af7131218b4208405380a604b4584405da1ee003402e81c1037a071404397530606422a043c7c1038a5d3202ec38f078200344258347076e51e469d8846801b071400281c10332066c04382a501660034a3c811f00f227d40c888670fb241e4280945921ee18fc0d3855b15d9003605981990336001404382a5001a0174a3c815480bb066c02d807913ea02cc0cc819b000a021c152835728f2017443381be80bb0174059c1990336001404382a5016601e408e40b3837a04f40118029000a0704059804d0d323f5a059c9f5038a06640cd8005010e00341c68147054a02ca043c19b033200140de814d0782021c06c94a7027a164c014802306424e74864815b07e1036607b819b03320014115939d01b2432207bd4b3029a021c1e091d281b303642654087837a066c0a68101078200340cc81c5000a070407e8cbb02ae021c8648a17022604dc07b804b040e0542089c079027a0ea4089860100f2048c3184087800a06640cd800d037a0404043815682b71ac4026415780f2055669d83e082034f1c8bf9479020105360a6819b02aa45fc96c805a82ab0534006819b038a06f40aa87c12e9a04f40898e4a82ab4e740aa822f27c608340168025296612e20aad39d29660c6c03c900309d6457a0a8cacd20ed048e2db85b5210a2b5a07bc08301b25bf493c40d98c2e1bcc1058785081e03dc03e82d70ab9021e10583f10d62094c026400d824601e40a8835701b2066c0e294b31b0a021c006415181b2066c02d4123800a06640cd80d9029a09dc0e0870d00b608bc9ce820d024609ca0a6c19b033214c2080ce7702790366002819903360f040a68079197603f40008fe11e923a5c77682f9020203647cc938904da39520a6c19b0332071400281c1029a1a6422d845502a21f1c318845b283240bc74b8e5520421284726938e82a3053422a81c10d3207140cd838d0b6652ccac18e50829b0c442cf90770e7a097a0a3c7d322ea1cf40f2401d967a2a7465b801d067232ca09cc01d196623dc59e401d828e329409c8cb9167a498c64c801d191a16d406783a7261641742b78cb4828f04e465c8323167904e659e8cb70f8232d40a38c99153a01e462f94251902329409c814b8b6e15bc6714147828e24d446e87c1196a5d1454e8c8100f21ae462f8ca509a6509c4e08645139e32c49948c8c828f1f0465a87670daa052c0a386332e8a0e4c639973301022eba0a5cc99182234ec02b8a9c828f1b5489e911f19621dc464c83dd00f22a7209cc5a7196e3204a12807881db131477385d10b9a3aea04ac34117c6013a029c0531611022e83d808b05a6513c04582b1003242ec3b3833d0c621b343df85a1012a2bd436a8693124223748938155158502563a7876701da1b5404a40ed80561d9c39786931242246c46f88a5224e2b141f58c1b05f601da04ac65121b5022e04580190e9e04e43c4833d2256422c366827304ea1d8c3df8095048e09dc371839901da171431885a3225202c41938f2e811742ec11a808b134600943c4827d224e02c209cc78902c604e400283c120f6051c35f8537170a09d20a4c0f117e9051e3e187890272058c327907b078242ec1dd833d06ba1a2496b81471a762c220a3c019217600ac3b386cd0f76491c0a38a9d0026400c3b141478ca2269417d8f028273193c09c92d71a761e24558413987121e240b1835d13ea2ac2096c159159504ae77682fb1f31047e152811d90ce09da08dc4190e3504561c4805982c60162082c4e7003503fe06a87ac81fb01e400c40f784a62f2415082aa80db06040be8e1e80b301e40368bb900da)))) (q (q (ReplayFast.packedGroup 6 0x111c24041dd82c211ea0b3c44902ce012a03ac14b05be056200dc61d00350096012802903b9007600e807480c700740314225803a48aa064c01d0191088e00e8b02843f007436f4219803a211a10bc01d08e104fe00e813e842300742bc420f803a09a2106c01d2309082e00e97528413007427a4207803a0d92100c01d05e107de00e8e4a83e300748a441ed803a34ca0f5c01d12d5079600e8eaa83c300740f241db803a455a0ecc01d2e99075600e956c83a7007451d41d1803a2dda0e7c01d19d1072600e8d50838f00745b741c3803a2c720dfc01d168906ee00e8b0a836f00746dc41b3803a35aa0d7c01d1b1506b600e8d18834f00746d2419b803a2a920ccc01d1601064e00e8ad4830b00745644181803a2c1a0bfc01d173905f600e8b0e82f700745da4177803a324a0b8c01d16b105be00e8b9082db0074663416b803a2fda0b4c01d1ba1058e00e8b9482b700746c34159803a330a0abc01d1b69055600e8d6682a300745f9414d803a373a0a5c01d1a29051e00e8dc0827b007451f4139803a301a09bc01d165d04ce00e85b2825b00746924123803a350a08ec01d16c5044e00e8b888223007457c41058ee64e0a080c01d194503a629880e902f1039e113865e816f402453980b70e75036607e8b2301fa036205dc087017601043b085088177040495687610176039cabf930f1129040600e949304d1039e0738b3e81ef0074b21406d80da3acc0c98e2c81df1bb439d8b9f201103b63768419058a1c52070c05d25ad0076a27801c813f142c3a8809e81bf133464540db85ba5b1a06cc3fb03e1031e6a78cdd0142322205dcb4101422d52043c087173102462d5968480e71cf484240638af2373a020c0910a2243dc2cf807317d600147eb806300a643dc03285110b3e1aa4351809100e6001438c83b7078202ecb5980408177014c05d851121ee16b42cf8ba300ca1aa4351809100e6001438c8063282a0edc5838beb25f6418a05dc09100c615944e390f721520f5c1db813281230244054c38107ad02465d180a900c615fc029809080832d041c880a10ebe0102031c05d00c60d04054c4e90a5d018e03180a9064e155c2808078815301741a0406380a634ec93196b3161201e462f848c80a7014cb5986fd2bde144484290f70b3e2e8c2d680650d46018c039857d26ee02a41c480bb048a4d74324831113061e14a4f824f17720e14576878281770e2437e80bb00420e0413440bba6ba1924188878508b102a6288859f2bde43dc37e806300e64ddc2be86a90d46019484280532d66171429d81a12a1e02a405d80c700f20c441d2885f08b1031e87b86fd0b5a038205dd405195e4f5c74e8f408153068484f8bd280c714442cf84610d461bf487b908500a65accaf785e5094e19842af82d921fa587c97a808308420174a9685e500ca0e24b84800513d250147198caf27ae17b49f4817f020639d4014888f005608441878062813b0f5c1db90a880a7014c87b85ad0a2242141c4859f08c2019497d809d015204fc66f82450b0246f42ab8111020a0a7c7a882c90992298a054c05321ee57bc288859f08c254b497d85ad210a0e24032809d16de1324508409dabde014c87b85ad16c5014e87b86fd20ee11845d184e70a22421403281372bde34ec02e845d00e6014cadd801b00f1023e2d2812881171dfc280403584d6097401a40818efa190203dc44717fe12b428240759432392a033d237091e03b40c3817b1e5a1734798401d803a019c03c807480cf01ec9aa808700ce5c2c157407b810e019c9aa81b7139e01ec23187c30f820244343878280f71f049aa808700ce06dc3e189cf0f0601d42d3814b20f22d3200ec385003901860a08200803b021c03387c103c20c2418880750ece5094897872f003a0184040808b142a5cf48ac893319a61b144b2907900f5022e033808706121f040f08075003a018404585c119e5022e03380870ece0c24a1287c100ea44bc397907901030d141a486d50dc2339203dc067010e1fbc50a8cf280c301d400e80870f82019c18494250e5e1d340f087c30ebe16dc2dc807b01022d4c32593712522098448e806112420e4c0fc832b11ba0acca1383fd092e4aa4138408180ce1f040f085b90b6e509404088cf20f209c2040c08700ce1f040f08075061200743af85b70b7201ec397912f0e9a0e34b64808121763382040c0670f82078426986b9010e41e43788cef0d8a0204030839b2286098449a8645112211b493040818de2116c5fe809d009901ee636907918dd007604387c100ce0c24a1281e1002601ec2db85b901020074467907918f90076033808700260e34b6490bb0039020604380670026327483c8c8e80f7021c03380130f820c24a12872f225e0784177876700f6320c5a089b51366273c647845b0102190c3e2933108021b441c9967f018e03bc0d240818e5e24cc49b88cb0fbe472434985db0bba10cc11484d5035a1f9a03dc08700ce0c4417786d5142a0ab4b9e9159281a26ac4d686590cae24cc00e81af035a1b143f3879480eb5c2c03a8067010e0e3c85b82d301161ce41e8807b136e4534a96407580ea2b14366838f010201d403387c3010e1f0406f8a95049649345b2932b1585020603a80670f825c2c1b0970b073a020203dc06700ea1f041b04075810e019c85b808f00ea) (q (ReplayFast.packedGroup 6 0x1c6029816f004605fc3d880710f5a0d5c0df813705b60e2402c807303a203541c485b7027e04a2039c0712ae201040fb4071837e01cc33d81630cee044c35b8645004605fc029816f0ede17e43d880f503be1d440388609298a04dc46f81db260a0b7c46a81d081eb01c409b835725fa0e2ca0f40b3a402070a038c1bf00e619dc0898751088e10f40298f9305b619140b7802302fe1ec40e8850b054e00fc0e38071038501ce0df802302fe014c0b786db0ede01cc3d6958f148e191405981d101ea271449a88eb26da372c31381c703f203dc1fe86f901fe04dc1238bf9183a0e2c47d849881ff01cc05981d1004605fc3d882db00a605bcac780f501ab03544e240f5804605fc842822481671eb4322958f004605fc029816f0db61dbc3bf93050ac21ea409b81250eb20b6ca0381130386447c49a88df11ba2f7c08e804117b62f7409481c7141e058a039c05302de0cf41ab835b003e04dc16d80730c8a1e7c97981c301660d6c5f0937881670b0c322802302fe014c0b786db0ede07440598c9b224208940b186eb055102ce011817f0db624d4475936d1b96071c0fc82be80e70d5c09b82db004605fc029816f0ede1ec403987590f4a1dfc0e880b302c6448406ac215126501ce1ab813705b60cf4011817f00a605bc36d876f0f62044c3a9807303a202cc0b191210c8e24d449988eb10ba4cec3138545066d02ce00f835b00a605bc011817f01fe0fb409484f709da16dc08e81c7138a22643404073aae20d5c09b82db003e0d6c19e805302de008c0bf877f0166058c1f680f500e626dc0b840b38ede448449994290ac101ce1ab813700e60ecc6f98c01071101ce1ab813701660e22029c02302fe4c1c09b80530f5a0cf40df877301aa05c41cb80730a1607449948041038e04a437085b90f9a24cc42889b10711037e0df802302fe0e4c1cd823904a2070a06ac77d00a61e9439c8381217901ce3be80530f4a1d6408985f7260e04dc0df82db004605fc3b987ad067a1d243d88ef32b9e24cc0fc912123f2058a029d307026e008c0bf87b10c8a199c331816302261adc03981bf0ee60b6c06a9121126a24cc46f91b104962f7c285811d03a2014c36790e70252021c0e340d580e606fc336866f004605fc1c9839b03861bcc06a835b003e0b0c421870b01d6075a06ac07301770e4c52392be810f16e406f4073a60e04dc0b882dd0cc6044c3a9866702c61adc322802302fe1ec40df8773072e448449a8933126e237c8d887df0c0e142c28d851f03a2014c83c812913c6071a011c02311d621040b5816302da070c36c81bf255a05bc07b87772e820424314829d010e044c32283fd0ef651ac985916f0eb21e9c0b88393038e4b64120828d09464d02011c16d038605ac0b1887100e604a41c4802302e206fc8b2837d026e2e8c4a380ba80e705ac0b18073099a071c269811d08a21bd410d86cf049a0132039c0d510e20e240c18171032607442da81c700e644040e3419382da070c0df916506fa19e409b4183924205ac0b183a128d645fc043929102dd035646980d50bb615ac5d181d081ab171406a416d8dee0eac861820e82d7524c904820e827f04fc2f740238742008a0b4c37d07110446523844901690356047838881931714020849480d301a4300407189ce54d4594406981aa05f40b5819b019201a40888c1d12760c04038827680d3148c0cd8069030221cc499809f8bee027a064c52300d206040b580d5003205a406486cf033621cc49982df0f6605b413b975b042a06620b6c7710a76087c285919b022217fc2ce41698032066c2918069030221cc49982df02d61dc43d981690a1608548cd819902221bc43db407187ee0662034c16b01aa1b0c169806902da4e04038824717b105b60cc853b043e064c145827681df091c077402f8d9e4aec176802e82d7035410c4013802606ea034c77d00d103561c4852103260e9c011917f033223dc704818108061b7431885b5037615bc390406980d201c41c482d3074629cc4ff823e80e348240be819b0ee60b4c318852304ee0e2407186010b6e190c49a86c311d647b40cc821f0a72482a034c5230ac601c4300818524120b4c2b187b302fa066c3b882df00d2044414d83af24e6087c13b406980d205b406a8a4b02d505b62b4905882d717dc038818501aa1eb432288e282d341bc1c440a38a4602840cd40138712004c69d85228027004c0cd406b8266166a02bc08702d6015c11a8521035a06cc1d3802302da028c1ca806b00ba06bc06785b503e24092035c2b100f20e2c1d383cc80af01e41c2806b0b8a010402b406b80f20e2c15880a3005606b40b4839904821ec403c838b0db205b48a1891f126a060c0ba88dd00d606dc346844b20ee4b040d7406b8d92506c49d86ab0d62191403594271416081a011d2550045069616183ce80471714a3c823b0fa61c4c02b914722fe541412181c50682008c2f18fa704ee091457e81ff15a22bb410981a4848b171402b8aa0834b3ee47d8849d1f65008e1a085f1034a56940d180232b75090e191823ba61602ea0c7cf6d0306063c799423999da4a0211bcfe128de3c6211ac3ad257a01e2117c0e30711025e00e8a190bca1662036c06d23e203c405880970b3501b60369436845b0164327422b81ea111400f4227ab5609cc6bf82cf253a) (ReplayFast.packedGroup 6 0x3fb44e99169286a118c0554059877200147b483b500560164724818b01ba01c40d8943529665042038cf691c9203740c58825234a01b6a5b8f3a80b3098c1da83b900b2459c18e8111148e01860b082a280b301e41cf81fd00d2038c10c405180a20864002805900c2063423580f30595018602c8051043200140cb820d004200743ce405980a20864064820e80a33cfc17383b92579011e02e8068804f3fc42e88f68803f007c9ac8019004734ec0344019803e162c01180790032025c0e080270716016a01bc3b709c5009e00c8165076e0a24a404023a6b2007e05485e50082025c034949500d9006600c85e50782193c04b825a8033059400c80f9088a012c1ac8019088a4efc07c816501c2012a00cc01f004e1fcc1e0803700ee01440b2801f26460004013809700e20eec19e87890f420d5c1ac803f0032012c23a8421088216c4011808100b2011ca5d83690196040411b9031141a3bb4865901d028218940734059a696000438d833d10ce01640309405247e0ccc0bd4023a73a56ac31d401981d6006408f90f1273a008a03bc027019e0eec8bf805100e2059400f93230e3601dcafd86f52692018203bc027003e1fca030d2d910ce2c62028c3c1003e009c3f98357003e059499183bb00a1016611b902120623bb40228060804f016401383c102ca007c9918071077601dc976807d22fe490c96c934910cd01f6841816526461c6c506816280ef1c6ca3c8077141a2c6203bd2ed0571016602c802702ca007c99183bb23ba03ac13e87a10f36047c05388d080a319740bc4027804e0f040b2801f26460eec074802702ca014404183590b2901464298e14804f059400f81cb06ae53f200fc05d0b160eec0b281c106b2007c01f83c100d211d42208ca704aa095c0138051026602c4232818480a3014405c4073835204cca51845680e311240b287a30b29014e0f88d84807f0d5c02c403186fa04da011c12b00550056029801505a64b8436191ed0046161401f873b0dda42e40764023802a0b4c36191ed02de01f403881290062008c0e88073023a5ce4077822280e7008c0bf83930b6e271449a88970d02071c22d8ad903e5005600a807102c601cc094802302fe074403b8c10802b02140e1805300fa01c400a807305de16142c182a300020e249ae837d011e046477f81710266092c3678bd504f2294c88195c705050216029807d002a01cc018839d02d205c203ec07300620e4c029802302fe0dec48681d10702469c0b840778bf60e22039c13707160e24038813700e6070c062816300620e4c029801500fa03440948569004605fc16682d110a607440478c11258224cc0c388a7247a01dc3a883e5258e044a03ec071026e01cc0e180c502c60d5c188812900620e4c029800502ca452c8ee923101d603c413981f502261adc03e864512f61e9a03ecfd715e6008c0bf8087097e071a039c07100a60e241ab838b057a0f440b2914b23ba12ac19480f10c9204cc05e40718062014c2b4802302fe1ec42bf85890b0e07443b8850b054600fc1ce81bf02e20b7c039813707160ca4a0b807080e700c401f81bf073a05c416f80530afe07441c9856907121d540b882470a16008c0bf87710f620df406d89310d1e071c37c845b01224434038c11d03ca2744089403f804600c405483b08063014c0188071026e00fc3d1838100b501c61ab837f00b500fe029803f05de0e249ae8c00807f00c40df835f004605fc1cd81db026e0b6c0e1825100a600fc0e8856900e601c403e80b506f101f6011817f06b21e6c042801f025201f4059407385b6008c0bf81d10ee61ec40e3822521b224cc2858621116646c42a5816f238a044a038c2c7017e06aa01fc02302fe00c40df80530a761dfc278850d0b0a24342c18163026e016c00f87a30f420434069949b027600fc1cd81c3058604541e6403f9dda283478c8117023200140f38f768063014c011817f02e206fc3b9839700620d5c1ac835b0f4604dc03881c3007e13c42c1885302c6241c1bd82a32936283201fc03f025205c40df802302fe0e5c0e885b7205d00fe03881c300620d5c09b80530f460d6419e8171037e008c0bf857f045a02140e8850b0eaa00fc0b7807306f65102039c2df072e1dccb6386af10b6089432a8b6680e300c41ab813706b60d6419e8171037e0b7c011817f072e1dcc02980710afe08b42c3808503a20b0c2858755079a0decb63885b12622d9c34781f92862071a038c07100a600c43d1835b06ae05c4011817f037e0e5c05b82bd02f2058c1158a0c80e300c402987a302e2008c0bf81bf072e0efc4868a7302c62834222835b0b1900c60b881bf00a6016c1bd8071038600c415e83cf23ba05948a592d706de476c0dc403182e206fc02d837b00a6243403881c3004605fc1cb85890b0e06942f485e5205e0e24112809103d61be4560811d1b2a543c018407185be008c082817e80a7008c0bf807101aa014c05d807080a701c4011817f037e0e5c0b880df26f2008c0bf80f5037e0d5c09b82db00e604a40e88053016705bc3b785f90f6202ca07ac0710726016c07a813703a2008c0bf80730252014c0b7876f0bf21ec40df82db0167423c1c4407380e602ca07ac071004605fc1bf80d5837e0e5c0b840b3837e291c038802302fe0e5c1cd80b302e101ce1ab822d0681))) (q (ReplayFast.packedGroup 6 0x2ce2da85b916e901be03781f68163004c2718078805f027400a804f099a004c03c8385003e01fc042802f0162016c01f87650926080c06340b1802601e40028455016100be00a8085005e004a058c19d0d9e54e495d804c805f01e4002802e81431bfc4e4402fa10a139c28c802e813f085c20f409d80ba005203fc07f08aa167c39e91e9002901fe1008015179a01fc26984cd025901a603b81328027004c0548068802708c40be822f0025012e04f834b1e3614fc8224041838a0052011c041002a03240114049814205da022c049008a012a03fc061002901be39e806f0145011e814902f20423d2403f8f18804f005404e80470162400c051806903c20c4439e8bb101664084013906281670274027902f0b9a40a204ec01500ba02c2023c0b1002a06a40ea8011013a011a045c079002902161c583810145018e39787ae80bf00d4044838b00c6000c02f808b010a140a058c1a30029028e05180148157167c2cc80a797d63f5a051c07900d2028c07181ba814b0e9c00a409f87fa1a549e0834a8137574c5e24015815200541074009844e002204cc11b001102462de8008811f11cc004408d8e1e0022045c355001102261698008810f22b4004408594820022041c0990011020637e854c80fb1bf4a0c407b9566002203bc4bd001101d62458008802f005c00440718c360022036cb79001101961f3800880c728bc004406191ee002202fc2cf0011016647c800880ab56c40044051a3120022024c66b00110116334800880871bb4004403d8dce002201ac6c3001100ce360800880631c6c00440298b4a07b2013c0650419005e1698d30801f08f40b3400380060f42004c1630302002403c800f029a0e14108808b0721003e33c800982b200240b1838500f20602004c16302b6052c004814d00c60e5c1c8800f002e069c0c0802704020552013c12300f21a3c49a88970d02051c18088f502ad005e0b18af10301003e0b1800f092a0602007c009029a056c23180630722052c03a800f0ef216dc1cb87c9126e1f7c49988b310ba24d447581d3027a15ac04f858f171a4b042ed8157024e0ff40728425254a051c06184db14e207ec19a400f8b4a0602004c163074e45fc0a381630a4205540ad83a7029600249e3815080131b743bc827b03fe239c477886d0fc22184182400380b6009c0018233006207f41dc8029073e0b44034813500aa0862001c043004e098c16982bd000a005c3c8823300620ed401581fd0772012441c8003006a38e473c80330112280c052849b0fea2024409918b025e3afc29d80091f16003c94384c72be60f7c5f3400f88920182004c04504524c4c4548f8103ba3e0a001c04504c63d5c411880f106a0024708803d269e28cc9e88003001e126c02c853b043a0814972862307fe108420e8e5c807b0cbc02c4009904a4694411880f014a00240448a33273a00f2024c043004e098c15e82330062005c1da802b000a014402f806d01ba1cac716939d1c820cbc0988049101e387c41181dd0bea06d2036c02704c60014028926b00be010c12c826505a20af400b8791046600c41da802b077200d47998f810092040c2568ebf2a3a03340ee809b24e20d0403d40518086009c13182bd0062005c1dc800500a200d471c8f33020652dc8cc8a3280a301447168ec300b34e7472040519eae20948d28823101e0294a3f800914660cbc9ce8f368087009c1318005002e1e440188f071c4203740d88825234a51fc7824035a6323d2a014c0310711009e018860f0086005c1da802b07720014013803500a201640368f09065e3e3499e802901fa0bdc0908ec880db005c0a78031076a00ac1dc800505ea088406c878906a2218c432882f104e078c9af90f50362073406b80e5267a3ecc72082b7007901660158f071ebe3d2c0a282f504424cf406c81cd0f1222d40f140518062005c1da83b9000a067c65d80511e663d7c75f91a912d2073498d40518056053c02882f5044203643c4835110c6201c417806d03c6073499e4035804e00c400b83b50056001401a819f1976016403e80519e6a39f4a178ec8806b0ed401582bd0062005c002807700fa3c2479a805100e246540728e3f006a3e7203ec2f5027101de7838f331ebe051408182f5044254743c480d880e33c245158f3480db078c9af800f29823b3202ccebf1e6624947af40519ebe3c2473e91331e6900c61da802b000a00840cb805100b2010c12e8901006205c202cc3b5000a098c0cb4051876a00140cb807904c6010e1da81fd17de0142013c1fd2621005e1da802b077200147b4801702ea3cea00bc38900b20ee40028f691e76005c789819f1d1e3fc406b808d004e010c84a936b286a1ffc3fd810b294e21e441183190a7606d47f385c5020e4c247f140438936128c3c78fe6804f0ee40028f691fe23fb41a085cf0c61005e1dc80051ed2050c0928f3b0712005c7248ff1034235e401380431046203c77a85471fce12dc25a8bfa80870ee400b8e49000a3da40da84a90b963fa47f7848505a6243a013cff11ed2050c7f683411d36173c29f8042802f0e241dc80051ed2005c0da8825234a3da406e806c802f01641dc80051ed203741da802b0316009c7f4807105aa3fc42e285cb0b9e3fbc7f689d30a2a3b5ca1a8f13002e079a038c0fb0b8a3fc42e585cf1fde) (q (ReplayFast.packedGroup 5 0x1aa002c0010016001474380150996001c1f785170106114a003c001000a3a1c0058015037a01dc038805d010a00649f08035001201ec05680070d6600f43c380250035001e3548e87000d002e00280850041002600580090d621aac000808f011a028a005c0090002005403a80168013000404486b10d5600140548085014600240328e35122a36140438ead0266019c02a80af001d00260518e8700021aac00a80078122132a002c023002a000403c800702be0c3c1898005078a0022002c079000e0d5c6c2803300f2001c0008353000a057c0344007800e01e44fa806f0061001e00e803100f227d4000800b00ba0704006806101120bbc1db802710aa018c002815d00f20c440008043000e01143c38bb0800f00040368132800b001c00280111ce201e4188803a80230104003c00521ee529c00a8039034100160c48005002a01e4188815d0135001600a818900ba001400394a703520edc9ef400b80ea1eb2003c011000b008c014400180460004052800a8003002c001801f000e0014000925500ad007e005930f0006002c3b08d85003e005401585b524c60822015c0030016005493180cf00a6417200fc00b0ec201240e7400b80063614005801500f20c44003807d0b3641dc099859f090a540c39e8bb11cda1d0432985b7007d002e0038015001a001403c808500160eec0d4802b03d20c4c12d80a7003e0304026401f810a001c00280030016005403c802d001a017400f83bb00560c4c3938063008d00ae0d482732766024c4a5804c801700bc0428003000e005402e801f001a00146c2807900b60c740ce83a303de4e74265802b001500be00a83a500f100b64ea801480570004266802b087a0282015c04b0059001e00a89d5000636140158007006600bc7a8400780063614051802b0266118c23f8485032e39a418b8037061e2eec2fa876b032a42840a981731f123de47af842d0442001c0408f7d0a7a00fe2b9820b035d001e0038e7910721fa4518402b810a063c015402d89760722001c085005a000c1ab808a805b00fc0168005012e563c055402d802a008401f80b0804b00b40124037a01a460a019c01d17c500be017813280630214001402f805e004c262801500f200c40199305012900ce00e802f0026008400a84c5005e00c400980790322013c00e81e10e8a396c1ab832104da272a018cd8517c607642c5402f805e4fa408781f6805f0014262802f00fe027400a803100a206f40e0803300b202640098079070a013c03980370166027a039c033038206f400683bb08fa01ca01bc38505de003400f8005006e40bc0318fcd204a3c7c7f587d51df1) (ReplayFast.packedGroup 1 0x1300020014045800300be0104002c00b000200d4004808500f6022c00281490d52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37812 : (runProg 6 (evenMask 217) (s37812,get4 s37812 0) p37812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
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
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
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
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h62 h64 h77 h78 h86 h91 h96 h106 h109 h111 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s37812 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3386,Z7754,(R u1 Z4 1)⟩,⟨Z938,(R Z4614 u62 62),Z938,Z938⟩,⟨Z1777,(R Z5320 u91 91),Z1777,Z1777⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6677 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z172 68),Z3639,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1134,(R Z4788 u78 78),Z1134,Z1134⟩,⟨Z1962,(R Z5448 u91 91),Z1962,Z1962⟩,⟨Z2714,Z6969,Z2714,Z2714⟩⟩,⟨⟨(R u1 Z392 1),Z3827,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1311,(R (R Z4896 u62 62) u78 78),Z1311,Z1311⟩,⟨Z2079,Z5569,Z2079,Z2079⟩,⟨(R Z2880 u64 64),(R (R (R Z7171 u64 64) u111 111) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z661,Z4198,Z661,Z661⟩,⟨(R u96 (R u86 Z1528 86) 96),(R (R Z5040 u15 15) u62 62),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2275,(R Z5809 u62 62),Z2275,Z2275⟩,⟨(R u121 Z3036 121),(R (R Z7478 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3446,(R (R Z7786 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z984 4),Z4674,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1818,Z5358,Z1818,Z1818⟩,⟨Z2611,(R (R Z6763 u64 64) u128 128),Z2611,Z2611⟩⟩,⟨⟨Z237,Z3696,Z237,Z237⟩,⟨Z1174,(R (R Z4809 u78 78) u91 91),Z1174,Z1174⟩,⟨Z1986,(R (R Z5479 u62 62) u91 91),Z1986,Z1986⟩,⟨(R u117 Z2738 117),(R (R Z7033 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3862,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1338,(R (R Z4937 u15 15) u91 91),Z1338,Z1338⟩,⟨(R u42 Z2143 42),Z5658,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u57 Z2917 57),(R (R Z7286 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z753 u77 77) u111 111),Z4302,(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨(R u96 Z1583 96),Z5199,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2348,Z5846,Z2348,Z2348⟩,⟨Z3094,(R (R (R Z7565 u64 64) u111 111) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3540,(R (R Z7822 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4716 u62 62),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),Z5387,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2663,(R (R Z6817 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨Z321,Z3732,Z321,Z321⟩,⟨(R u86 Z1212 86),(R Z4842 u78 78),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R Z2028 u111 111),(R Z5502 u91 91),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2782 117),Z7086,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z3975 u15 15) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1398,(R (R Z4962 u15 15) u91 91),Z1398,Z1398⟩,⟨Z2198,Z5702,Z2198,Z2198⟩,⟨(R u121 Z2942 121),(R Z7358 u77 77),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u96 Z792 96),(R Z4366 u91 91),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u96 Z1644 96),Z5232,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2426 u15 15),(R Z5864 u62 62),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨(R Z3209 u125 125),(R (R Z7651 u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3579,(R (R (R Z7850 u64 64) u111 111) u128 128),(R u4 Z154 4)⟩,⟨(R u86 Z1110 86),(R (R Z4744 u15 15) u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5412,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2693,(R (R Z6877 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨(R u4 Z347 4),Z3782,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1256,(R Z4873 u78 78),Z1256,Z1256⟩,⟨Z2058,Z5536,Z2058,Z2058⟩,⟨(R u53 Z2820 53),(R Z7134 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4041 u62 62) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1448,(R Z4999 u15 15),Z1448,Z1448⟩,⟨(R Z2238 u111 111),(R Z5745 u62 62),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z2981 121),(R (R Z7422 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z873,(R Z4507 u62 62),Z873,Z873⟩,⟨(R u65 Z1700 65),Z5292,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2480 u64 64),(R (R Z6345 u64 64) u128 128),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3339,(R (R Z7704 u64 64) u128 128),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3415,Z7761,(R u1 Z12 1)⟩,⟨Z950,Z4651,Z950,Z950⟩,⟨Z1789,(R Z5326 u91 91),Z1789,Z1789⟩,⟨Z2582,(R (R Z6697 u64 64) u128 128),Z2582,Z2582⟩⟩,⟨⟨(R u1 Z176 1),Z3651,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1151,(R Z4794 u78 78),Z1151,Z1151⟩,⟨Z1968,(R Z5455 u91 91),Z1968,Z1968⟩,⟨Z2718,Z6980,Z2718,Z2718⟩⟩,⟨⟨(R u1 Z405 1),Z3831,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1316,(R Z4900 u78 78),Z1316,Z1316⟩,⟨Z2083,(R Z5575 u62 62),Z2083,Z2083⟩,⟨(R Z2884 u64 64),(R (R Z7214 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z665,Z4238,Z665,Z665⟩,⟨(R u86 Z1535 86),(R (R Z5045 u15 15) u62 62),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2287,Z5813,Z2287,Z2287⟩,⟨Z3052,(R (R (R Z7487 u64 64) u111 111) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3472,(R (R Z7790 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R Z4688 u62 62),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1828 4),Z5362,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2635,(R Z6775 u77 77),Z2635,Z2635⟩⟩,⟨⟨(R Z251 u22 22),Z3712,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1178,(R Z4814 u78 78),Z1178,Z1178⟩,⟨Z2001,(R Z5490 u91 91),Z2001,Z2001⟩,⟨(R u117 Z2744 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3868,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1344,(R Z4945 u15 15),Z1344,Z1344⟩,⟨(R u42 Z2151 42),Z5676,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2922 57),(R Z7297 u77 77),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z757 u77 77) u111 111),Z4310,(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨Z1593,Z5207,Z1593,Z1593⟩,⟨(R u42 Z2366 42),(R Z5850 u62 62),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R Z3101 u128 128),(R (R Z7587 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3550,(R (R (R Z7831 u64 64) u111 111) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4724 u62 62),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u68 Z1864 68),Z5399,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2668,(R (R Z6838 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z328,Z3756,Z328,Z328⟩,⟨(R u96 Z1217 96),(R (R Z4847 u62 62) u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2033,(R Z5507 u91 91),Z2033,Z2033⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7094 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z3986 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1415 u32 32),(R Z4967 u15 15),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2208,Z5706,Z2208,Z2208⟩,⟨Z2946,(R (R (R Z7369 u64 64) u77 77) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u96 Z804 96),Z4396,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5251,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2456,(R Z5868 u62 62),Z2456,Z2456⟩,⟨(R Z3234 u64 64),(R (R Z7672 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3586,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1117 86),(R (R Z4748 u15 15) u78 78),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1939,Z5416,Z1939,Z1939⟩,⟨Z2698,Z6886,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z361 68),Z3787,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),(R Z4884 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2064,(R Z5540 u62 62),Z2064,Z2064⟩,⟨(R u117 Z2834 117),Z7141,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z605,(R Z4046 u78 78),Z605,Z605⟩,⟨Z1469,(R Z5005 u15 15),Z1469,Z1469⟩,⟨Z2242,Z5749,Z2242,Z2242⟩,⟨(R u57 Z3001 57),(R (R Z7443 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u86 Z895 86),Z4528,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u42 Z1726 42),Z5297,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2498,(R (R Z6491 u64 64) u128 128),Z2498,Z2498⟩,⟨Z3353,(R (R Z7722 u64 64) u128 128),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3424,(R Z7766 u111 111),(R u1 Z17 1)⟩,⟨(R Z967 u91 91),Z4660,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1802,Z5335,Z1802,Z1802⟩,⟨Z2601,(R (R Z6730 u64 64) u128 128),Z2601,Z2601⟩⟩,⟨⟨(R u1 Z193 1),Z3675,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1158,(R Z4798 u78 78),Z1158,Z1158⟩,⟨Z1972,(R Z5461 u91 91),Z1972,Z1972⟩,⟨(R u53 Z2726 53),Z6999,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3839,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1327,(R Z4921 u15 15),Z1327,Z1327⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5579 u62 62),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2904,Z7238,Z2904,Z2904⟩⟩,⟨⟨Z669,(R Z4246 u62 62),Z669,Z669⟩,⟨(R u86 Z1544 86),(R (R Z5049 u15 15) u62 62),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R Z2292 u106 106),Z5838,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3075 u64 64),Z7513,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3493,(R (R Z7796 u64 64) u128 128),Z35⟩,⟨(R u68 Z1006 68),Z4694,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1836 4),Z5369,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2647,Z6783,Z2647,Z2647⟩⟩,⟨⟨(R Z276 u78 78),Z3718,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1182,(R Z4820 u78 78),Z1182,Z1182⟩,⟨Z2010,(R Z5494 u91 91),Z2010,Z2010⟩,⟨(R u117 Z2751 117),(R Z7066 u77 77),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z519 u15 15),Z3882,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1353,(R Z4951 u15 15),Z1353,Z1353⟩,⟨(R u42 Z2158 42),Z5690,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u57 Z2929 57),(R (R Z7304 u77 77) u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4346 u91 91),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R Z1605 u91 91),(R Z5218 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2388,(R Z5855 u62 62),Z2388,Z2388⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7617 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3566,(R (R Z7839 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4732 u62 62),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1900 117),Z5403,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2677,Z6852,Z2677,Z2677⟩⟩,⟨⟨Z333,Z3760,Z333,Z333⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z4855 u78 78),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2042,Z5525,Z2042,Z2042⟩,⟨Z2806,(R (R Z7117 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z564 4),(R Z4016 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1420 u32 32),(R Z4973 u15 15),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2219,(R Z5723 u62 62),Z2219,Z2219⟩,⟨(R u57 (R u42 Z2954 42) 57),(R (R (R Z7387 u64 64) u77 77) u128 128),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u1 Z828 1),Z4406,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5265,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2463,(R Z5872 u62 62),Z2463,Z2463⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7684 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3594,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1122 86),(R Z4770 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1948,(R Z5424 u91 91),Z1948,Z1948⟩,⟨Z2703,(R Z6930 u77 77),Z2703,Z2703⟩⟩,⟨⟨(R u68 Z371 68),Z3794,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1290,(R Z4888 u78 78),Z1290,Z1290⟩,⟨Z2068,Z5554,Z2068,Z2068⟩,⟨(R u117 Z2844 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z653,(R Z4068 u15 15),Z653,Z653⟩,⟨(R Z1495 u125 125),(R Z5011 u15 15),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u42 Z2253 42),Z5796,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u57 Z3011 57),Z7451,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u86 Z903 86),(R Z4548 u62 62),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1741,(R Z5305 u62 62),Z1741,Z1741⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R Z6567 u64 64) u128 128),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3372,(R (R (R Z7731 u64 64) u111 111) u128 128),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3430,(R (R Z7775 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z973 4),Z4664,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1814,Z5352,Z1814,Z1814⟩,⟨Z2607,Z6738,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z213 65),Z3686,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1163,(R (R Z4804 u78 78) u91 91),Z1163,Z1163⟩,⟨Z1976,(R Z5475 u91 91),Z1976,Z1976⟩,⟨(R u53 Z2732 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u42 Z459 42),Z3858,(R u42 Z459 42),(R u42 Z459 42)⟩,⟨Z1334,(R Z4933 u15 15),Z1334,Z1334⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5584 u62 62),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R Z2909 u128 128),(R (R Z7264 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z736,Z4290,Z736,Z736⟩,⟨Z1568,(R (R Z5054 u15 15) u62 62),Z1568,Z1568⟩,⟨(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),Z5842,(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125)⟩,⟨Z3087,(R (R Z7538 u64 64) u128 128),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3503,(R (R Z7811 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4704 u62 62),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1851 68),Z5383,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2659,(R (R Z6792 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R Z306 u15 15),Z3725,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R Z1207 u32 32),(R (R Z4824 u62 62) u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2024 u111 111),(R Z5498 u91 91),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2756 53),Z7076,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z540 u91 91),Z3886,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1366,(R (R Z4957 u15 15) u91 91),Z1366,Z1366⟩,⟨(R u42 Z2162 42),Z5697,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u121 Z2934 121),(R (R (R Z7342 u64 64) u77 77) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4361 u62 62) u91 91),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1637 96),Z5224,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2409,(R Z5860 u62 62),Z2409,Z2409⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R (R Z7631 u64 64) u111 111) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3572,(R (R Z7845 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u86 Z1103 86),(R (R Z4737 u15 15) u78 78),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u117 Z1909 117),Z5407,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2684,Z6861,Z2684,Z2684⟩⟩,⟨⟨(R u4 Z340 4),Z3775,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1235,(R Z4869 u78 78),Z1235,Z1235⟩,⟨Z2052,(R Z5530 u62 62),Z2052,Z2052⟩,⟨(R u53 Z2810 53),Z7128,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4034 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1438 96),(R (R Z4977 u15 15) u62 62),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2230,Z5737,Z2230,Z2230⟩,⟨(R u121 Z2974 121),(R (R (R Z7394 u64 64) u77 77) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4416 u62 62),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z5281,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,Z6129,Z2472,Z2472⟩,⟨Z3317,Z7693,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3620,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1126 86),(R Z4783 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1954,(R (R Z5429 u62 62) u91 91),Z1954,Z1954⟩,⟨Z2707,(R (R Z6945 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R u68 Z378 68),Z3806,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1302,(R (R Z4892 u62 62) u78 78),Z1302,Z1302⟩,⟨Z2073,Z5558,Z2073,Z2073⟩,⟨(R u117 Z2848 117),(R Z7164 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z657,(R Z4112 u15 15),Z657,Z657⟩,⟨(R (R Z1499 u77 77) u125 125),(R Z5028 u15 15),(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,⟨(R u42 Z2258 42),Z5801,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u57 Z3015 57),(R (R Z7467 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z917,Z4606,Z917,Z917⟩,⟨(R Z1763 u106 106),Z5311,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6625 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3380,(R (R Z7740 u64 64) u128 128),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3390,(R Z7756 u111 111),(R u1 Z5 1)⟩,⟨Z940,(R Z4615 u62 62),Z940,Z940⟩,⟨Z1782,(R Z5322 u91 91),Z1782,Z1782⟩,⟨Z2560,(R (R Z6685 u64 64) u128 128),Z2560,Z2560⟩⟩,⟨⟨(R u68 Z173 68),Z3642,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1135,(R Z4790 u78 78),Z1135,Z1135⟩,⟨Z1963,(R Z5450 u91 91),Z1963,Z1963⟩,⟨Z2715,(R (R Z6970 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u1 Z398 1),Z3828,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1312,(R Z4897 u78 78),Z1312,Z1312⟩,⟨Z2080,(R Z5570 u62 62),Z2080,Z2080⟩,⟨(R Z2881 u64 64),(R (R Z7172 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z662,Z4220,Z662,Z662⟩,⟨(R u96 Z1530 96),(R Z5041 u15 15),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2276,Z5810,Z2276,Z2276⟩,⟨(R u121 Z3037 121),(R (R Z7482 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3469,Z7787,(R u65 Z28 65)⟩,⟨(R u4 Z986 4),Z4682,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1822 4),Z5359,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2613,(R Z6764 u77 77),Z2613,Z2613⟩⟩,⟨⟨Z243,Z3707,Z243,Z243⟩,⟨Z1175,(R (R Z4810 u78 78) u91 91),Z1175,Z1175⟩,⟨Z1995,(R Z5480 u91 91),Z1995,Z1995⟩,⟨(R u117 Z2740 117),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3863,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1339,(R Z4938 u15 15),Z1339,Z1339⟩,⟨(R u42 Z2145 42),Z5660,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z2918 57),(R (R Z7289 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z754 u77 77) u111 111),Z4303,(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨(R u96 Z1587 96),Z5201,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u42 Z2359 42),Z5847,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3098,Z7568,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3543,(R Z7824 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1041 53),Z4718,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1860 68),(R Z5388 u62 62),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2665,Z6821,Z2665,Z2665⟩⟩,⟨⟨Z322,Z3750,Z322,Z322⟩,⟨(R u96 Z1213 96),(R Z4843 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2029 u111 111),(R (R Z5504 u62 62) u91 91),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7087,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z3976 u15 15) u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1403,(R (R Z4963 u15 15) u91 91),Z1403,Z1403⟩,⟨Z2202,(R Z5703 u62 62),Z2202,Z2202⟩,⟨(R u121 Z2943 121),(R (R Z7359 u77 77) u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z793,Z4393,Z793,Z793⟩,⟨(R u96 Z1646 96),(R Z5233 u62 62),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2427 u15 15) u45 45),Z5865,(R (R Z2427 u15 15) u45 45),(R (R Z2427 u15 15) u45 45)⟩,⟨Z3211,(R Z7657 u111 111),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3582,(R (R Z7851 u64 64) u128 128),(R u4 Z156 4)⟩,⟨(R u86 Z1114 86),(R (R Z4745 u15 15) u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1924,(R Z5413 u62 62),Z1924,Z1924⟩,⟨Z2694,(R (R Z6880 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨(R u4 Z351 4),Z3783,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1268 121),(R (R Z4874 u62 62) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2059,Z5537,Z2059,Z2059⟩,⟨(R u53 Z2821 53),Z7135,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4042 u62 62) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1450,(R (R Z5000 u15 15) u62 62),Z1450,Z1450⟩,⟨Z2239,Z5746,Z2239,Z2239⟩,⟨(R Z2998 u106 106),Z7424,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R Z885 u22 22),(R Z4508 u62 62),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1706,Z5294,Z1706,Z1706⟩,⟨Z2491,(R (R Z6346 u64 64) u128 128),Z2491,Z2491⟩,⟨Z3341,(R (R Z7711 u64 64) u128 128),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3417,(R (R Z7762 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z956,Z4652,Z956,Z956⟩,⟨Z1790,Z5329,Z1790,Z1790⟩,⟨Z2585,(R (R (R Z6706 u64 64) u111 111) u128 128),Z2585,Z2585⟩⟩,⟨⟨(R u1 Z180 1),Z3671,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1153,(R Z4795 u78 78),Z1153,Z1153⟩,⟨Z1969,(R Z5457 u91 91),Z1969,Z1969⟩,⟨(R u53 Z2721 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3833,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1317,(R (R Z4901 u62 62) u78 78),Z1317,Z1317⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5576,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R Z2885 u64 64),Z7217,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z666,Z4242,Z666,Z666⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z5046 u15 15),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R Z2289 u106 106),(R Z5814 u62 62),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3072,(R (R Z7488 u64 64) u128 128),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3475,(R Z7791 u111 111),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),Z4690,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1831 4),Z5364,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2639,(R Z6777 u77 77),Z2639,Z2639⟩⟩,⟨⟨(R Z254 u22 22),Z3713,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1179,(R Z4815 u78 78),Z1179,Z1179⟩,⟨Z2004,(R Z5491 u91 91),Z2004,Z2004⟩,⟨(R u117 Z2745 117),(R Z7053 u77 77),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3875,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1346,(R Z4946 u15 15),Z1346,Z1346⟩,⟨(R u42 Z2152 42),(R Z5678 u62 62),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u57 Z2926 57),(R Z7301 u77 77),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z758,(R Z4321 u91 91),Z758,Z758⟩,⟨Z1594,(R Z5211 u91 91),Z1594,Z1594⟩,⟨(R u109 Z2376 109),Z5851,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3102,Z7588,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3560,(R (R Z7832 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4726,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1871,Z5400,Z1871,Z1871⟩,⟨Z2671,Z6844,Z2671,Z2671⟩⟩,⟨⟨Z329,Z3757,Z329,Z329⟩,⟨Z1218,(R Z4848 u78 78),Z1218,Z1218⟩,⟨Z2035,(R (R Z5508 u62 62) u91 91),Z2035,Z2035⟩,⟨(R u117 Z2787 117),Z7097,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z3988 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1417 u32 32),(R Z4968 u15 15),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2210,(R Z5707 u62 62),Z2210,Z2210⟩,⟨(R u57 Z2948 57),(R Z7381 u77 77),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z806 u78 78),Z4398,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5256 u62 62),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2458,(R Z5869 u62 62),Z2458,Z2458⟩,⟨(R Z3235 u64 64),(R (R Z7677 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3589,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1118 86),(R (R (R Z4749 u15 15) u62 62) u78 78),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1942,(R Z5417 u62 62),Z1942,Z1942⟩,⟨Z2699,Z6899,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z365 68),Z3789,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),(R Z4885 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2065,Z5541,Z2065,Z2065⟩,⟨(R u117 Z2835 117),(R Z7142 u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4048 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1470,(R Z5006 u15 15),Z1470,Z1470⟩,⟨(R u42 Z2243 42),(R Z5750 u62 62),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 Z3002 57),Z7447,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u86 Z897 86),Z4538,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u42 Z1729 42),(R Z5301 u62 62),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z6529 u64 64) u128 128),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3355,(R Z7724 u111 111),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3425,(R (R (R Z7767 u64 64) u111 111) u128 128),(R u1 Z18 1)⟩,⟨(R Z968 u91 91),Z4661,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1805,Z5336,Z1805,Z1805⟩,⟨Z2602,(R Z6732 u77 77),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z202 65),Z3677,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1160,(R (R Z4799 u78 78) u91 91),Z1160,Z1160⟩,⟨Z1973,(R (R Z5462 u62 62) u91 91),Z1973,Z1973⟩,⟨(R u53 Z2728 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3840,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1328,(R (R Z4922 u15 15) u91 91),Z1328,Z1328⟩,⟨(R u121 Z2123 121),Z5580,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2906 u128 128),(R (R Z7247 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z670,(R Z4248 u62 62),Z670,Z670⟩,⟨Z1553,(R Z5051 u15 15),Z1553,Z1553⟩,⟨Z2293,Z5839,Z2293,Z2293⟩,⟨Z3076,(R (R Z7521 u64 64) u128 128),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3495,Z7801,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),Z4698,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1837 4),Z5370,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2648,Z6787,Z2648,Z2648⟩⟩,⟨⟨Z281,Z3719,Z281,Z281⟩,⟨Z1189,(R Z4821 u78 78),Z1189,Z1189⟩,⟨Z2013,(R Z5495 u91 91),Z2013,Z2013⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R (R Z7067 u64 64) u77 77) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z523,Z3883,Z523,Z523⟩,⟨Z1358,(R (R Z4952 u15 15) u91 91),Z1358,Z1358⟩,⟨(R u42 Z2159 42),(R Z5691 u62 62),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u121 Z2930 121),(R (R (R Z7306 u64 64) u77 77) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4353 u91 91),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u96 Z1633 96),(R Z5219 u91 91),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5856,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7622 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3568,(R (R (R Z7841 u64 64) u111 111) u128 128),(R u4 Z144 4)⟩,⟨(R u117 Z1065 117),(R (R Z4734 u15 15) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1903 117),Z5404,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2680,(R Z6853 u111 111),Z2680,Z2680⟩⟩,⟨⟨Z334,Z3761,Z334,Z334⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z4856 u78 78),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2044,Z5526,Z2044,Z2044⟩,⟨(R u53 Z2807 53),Z7118,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4023 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1431 96),(R Z4974 u15 15),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2223,Z5724,Z2223,Z2223⟩,⟨(R u57 Z2955 57),(R Z7390 u77 77),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4410,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,(R Z5266 u62 62),Z1659,Z1659⟩,⟨Z2465,(R (R Z6025 u64 64) u128 128),Z2465,Z2465⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z7686 u64 64) u111 111) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3595,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1123 86),(R Z4777 u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1949,(R Z5425 u91 91),Z1949,Z1949⟩,⟨Z2704,(R (R (R Z6931 u64 64) u77 77) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u68 Z372 68),Z3795,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1291,(R Z4889 u78 78),Z1291,Z1291⟩,⟨Z2070,Z5555,Z2070,Z2070⟩,⟨(R u117 Z2845 117),(R Z7160 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z654,(R Z4080 u15 15),Z654,Z654⟩,⟨(R (R Z1496 u77 77) u125 125),(R Z5022 u15 15),(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,⟨(R u42 Z2254 42),Z5798,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u57 Z3012 57),(R (R Z7452 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z905,Z4595,Z905,Z905⟩,⟨(R Z1760 u106 106),(R Z5308 u62 62),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2505 u111 111) u128 128),Z6581,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3373,(R (R Z7732 u64 64) u128 128),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3441,(R Z7779 u111 111),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R Z4668 u62 62),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1815,Z5354,Z1815,Z1815⟩,⟨Z2608,(R Z6745 u111 111),Z2608,Z2608⟩⟩,⟨⟨(R u65 Z214 65),Z3689,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1165,(R (R Z4806 u78 78) u91 91),Z1165,Z1165⟩,⟨Z1977,(R Z5476 u91 91),Z1977,Z1977⟩,⟨(R u53 Z2735 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z461,Z3859,Z461,Z461⟩,⟨Z1335,(R Z4934 u15 15),Z1335,Z1335⟩,⟨(R u42 Z2138 42),Z5585,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z2910 u128 128),(R (R Z7277 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z737,Z4291,Z737,Z737⟩,⟨Z1571,(R Z5055 u15 15),Z1571,Z1571⟩,⟨(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),Z5843,(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125)⟩,⟨Z3088,Z7544,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3505,(R (R Z7814 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4713 u62 62),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1853 68),Z5384,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2660,Z6796,Z2660,Z2660⟩⟩,⟨⟨Z315,Z3726,Z315,Z315⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4825 u78 78),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R Z2025 u111 111),(R Z5499 u91 91),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2759 53),Z7077,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z541,(R Z3895 u78 78),Z541,Z541⟩,⟨Z1367,(R (R Z4959 u15 15) u91 91),Z1367,Z1367⟩,⟨Z2189,Z5698,Z2189,Z2189⟩,⟨(R u121 Z2936 121),(R (R (R Z7352 u64 64) u77 77) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4362 u62 62) u91 91),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1638 96),Z5228,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2418,Z5861,Z2418,Z2418⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7632 u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3574,(R Z7846 u111 111),(R u4 Z148 4)⟩,⟨(R u86 Z1104 86),(R (R Z4739 u15 15) u78 78),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5408,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2689,(R (R Z6862 u64 64) u128 128),Z2689,Z2689⟩⟩,⟨⟨(R u4 Z341 4),Z3776,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1239 57),(R Z4870 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2053,Z5531,Z2053,Z2053⟩,⟨(R u53 Z2817 53),Z7131,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4036 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1439 96),(R Z4978 u15 15),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2235,(R Z5741 u62 62),Z2235,Z2235⟩,⟨(R u121 Z2976 121),(R (R (R (R Z7396 u64 64) u77 77) u111 111) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4418,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),Z5282,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2475 u64 64),Z6149,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3319,(R (R Z7696 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3632,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1127 86),(R (R Z4784 u78 78) u91 91),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1957,(R Z5430 u91 91),Z1957,Z1957⟩,⟨Z2709,Z6957,Z2709,Z2709⟩⟩,⟨⟨(R u68 Z379 68),Z3808,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1305,(R Z4893 u78 78),Z1305,Z1305⟩,⟨Z2076,Z5566,Z2076,Z2076⟩,⟨Z2857,(R (R Z7166 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨Z658,(R (R Z4114 u15 15) u62 62),Z658,Z658⟩,⟨Z1500,(R Z5036 u15 15),Z1500,Z1500⟩,⟨Z2267,(R Z5805 u62 62),Z2267,Z2267⟩,⟨(R u121 Z3026 121),Z7468,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z926,Z4608,Z926,Z926⟩,⟨(R Z1764 u106 106),(R Z5312 u62 62),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6657,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3382,Z7746,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3412,(R (R Z7758 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z941,(R Z4616 u62 62),Z941,Z941⟩,⟨Z1787,(R Z5323 u91 91),Z1787,Z1787⟩,⟨Z2576,(R (R Z6686 u64 64) u128 128),Z2576,Z2576⟩⟩,⟨⟨(R u68 Z174 68),Z3645,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1137,(R Z4792 u78 78),Z1137,Z1137⟩,⟨Z1965,(R (R Z5452 u62 62) u91 91),Z1965,Z1965⟩,⟨Z2716,Z6972,Z2716,Z2716⟩⟩,⟨⟨(R u1 Z401 1),Z3829,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1313,(R Z4898 u78 78),Z1313,Z1313⟩,⟨Z2081,Z5571,Z2081,Z2081⟩,⟨Z2882,(R (R (R Z7187 u64 64) u77 77) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z663,Z4228,Z663,Z663⟩,⟨(R u86 Z1531 86),(R Z5042 u15 15),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2278,Z5811,Z2278,Z2278⟩,⟨(R u121 Z3039 121),(R Z7483 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3470,(R Z7788 u111 111),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),Z4683,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1825 4),Z5360,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2623,(R Z6767 u77 77),Z2623,Z2623⟩⟩,⟨⟨(R Z249 u22 22),Z3708,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1176,(R (R (R Z4811 u62 62) u78 78) u91 91),Z1176,Z1176⟩,⟨Z1998,(R Z5488 u91 91),Z1998,Z1998⟩,⟨(R u117 Z2741 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z493,Z3864,Z493,Z493⟩,⟨Z1340,(R Z4940 u15 15),Z1340,Z1340⟩,⟨(R u42 Z2147 42),(R Z5661 u62 62),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u57 Z2920 57),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z755 u77 77) u111 111),(R Z4306 u62 62),(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨(R u96 Z1588 96),Z5202,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u42 Z2361 42),(R Z5848 u62 62),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R Z3099 u128 128),(R (R Z7577 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3545,(R (R Z7826 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1043 53),Z4720,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1862 68),Z5389,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2666,Z6823,Z2666,Z2666⟩⟩,⟨⟨Z323,Z3753,Z323,Z323⟩,⟨Z1215,(R Z4845 u78 78),Z1215,Z1215⟩,⟨Z2030,(R Z5505 u91 91),Z2030,Z2030⟩,⟨(R u117 Z2784 117),Z7091,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z3982 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1404,(R (R (R Z4964 u15 15) u62 62) u91 91),Z1404,Z1404⟩,⟨Z2204,Z5704,Z2204,Z2204⟩,⟨(R u121 Z2944 121),(R (R (R Z7361 u64 64) u77 77) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u96 Z794 96),Z4394,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u96 Z1649 96),Z5247,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2454,(R Z5866 u62 62),Z2454,Z2454⟩,⟨(R Z3232 u64 64),(R (R Z7659 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3583,(R (R (R Z7852 u64 64) u111 111) u128 128),(R u4 Z157 4)⟩,⟨(R u86 Z1115 86),(R (R Z4746 u15 15) u78 78),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1935,Z5414,Z1935,Z1935⟩,⟨Z2695,(R (R (R Z6882 u64 64) u111 111) u128 128),Z2695,Z2695⟩⟩,⟨⟨(R u4 Z352 4),Z3784,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1270 121),(R Z4875 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2061,Z5538,Z2061,Z2061⟩,⟨(R u53 Z2822 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4043 u62 62) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1452,(R Z5001 u15 15),Z1452,Z1452⟩,⟨(R Z2240 u111 111),Z5747,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z2999,Z7428,Z2999,Z2999⟩⟩,⟨⟨(R Z887 u22 22),Z4510,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1712,Z5295,Z1712,Z1712⟩,⟨Z2493,(R (R Z6489 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3351,(R Z7715 u111 111),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3418,(R Z7763 u111 111),(R u1 Z14 1)⟩,⟨(R Z964 u91 91),Z4656,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1796,Z5331,Z1796,Z1796⟩,⟨Z2598,(R (R Z6710 u64 64) u128 128),Z2598,Z2598⟩⟩,⟨⟨(R u1 Z186 1),Z3672,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1155,(R Z4796 u78 78),Z1155,Z1155⟩,⟨Z1970,(R Z5458 u91 91),Z1970,Z1970⟩,⟨(R u53 Z2724 53),Z6990,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3835,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,(R Z4902 u78 78),Z1322,Z1322⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5577,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z2891,(R (R Z7226 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨Z667,Z4243,Z667,Z667⟩,⟨(R u96 Z1539 96),(R Z5047 u15 15),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2290 u106 106),Z5815,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3073 u64 64),(R (R Z7500 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3488,(R (R Z7793 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),Z4691,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1833 4),Z5366,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2645,(R (R (R Z6778 u64 64) u77 77) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u86 Z264 86),Z3715,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1180,(R Z4817 u78 78),Z1180,Z1180⟩,⟨Z2007,(R (R Z5492 u62 62) u91 91),Z2007,Z2007⟩,⟨(R u117 Z2747 117),(R Z7058 u77 77),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z517,Z3880,Z517,Z517⟩,⟨Z1347,(R Z4949 u15 15),Z1347,Z1347⟩,⟨(R u42 Z2154 42),Z5679,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u57 Z2927 57),(R Z7302 u77 77),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z771,(R Z4323 u91 91),Z771,Z771⟩,⟨Z1595,(R Z5215 u91 91),Z1595,Z1595⟩,⟨(R u109 Z2377 109),(R Z5852 u62 62),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R Z3103 u128 128),(R (R Z7596 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3563,(R (R Z7836 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4727,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u53 Z1874 53),(R Z5401 u62 62),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2673,(R Z6845 u111 111),Z2673,Z2673⟩⟩,⟨⟨Z330,Z3758,Z330,Z330⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z4852 u78 78),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2038,Z5521,Z2038,Z2038⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z7106 u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z3992 u78 78) u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1418,(R Z4970 u15 15),Z1418,Z1418⟩,⟨Z2212,Z5721,Z2212,Z2212⟩,⟨(R u57 (R u42 Z2949 42) 57),(R (R (R Z7382 u64 64) u77 77) u128 128),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨Z811,Z4402,Z811,Z811⟩,⟨(R (R u96 Z1656 96) u128 128),Z5261,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2459,Z5870,Z2459,Z2459⟩,⟨Z3237,(R Z7679 u111 111),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3591,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1119 86),(R (R Z4750 u15 15) u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1945,(R Z5420 u91 91),Z1945,Z1945⟩,⟨Z2700,(R (R Z6900 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R u68 Z366 68),Z3791,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1282 u91 91),(R Z4886 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2066,Z5552,Z2066,Z2066⟩,⟨(R u117 Z2836 117),(R (R Z7144 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R Z4058 u15 15),(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨Z1471,(R Z5009 u15 15),Z1471,Z1471⟩,⟨(R u42 Z2245 42),Z5751,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z3003 57),Z7449,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z899,Z4540,Z899,Z899⟩,⟨Z1735,Z5303,Z1735,Z1735⟩,⟨(R Z2502 u111 111),Z6549,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3357,(R (R Z7726 u64 64) u128 128),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3427,(R (R Z7768 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R Z969 u91 91),Z4662,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1808,(R Z5338 u62 62),Z1808,Z1808⟩,⟨Z2605,Z6733,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z207 65),Z3680,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1161,(R (R Z4801 u78 78) u91 91),Z1161,Z1161⟩,⟨Z1974,(R Z5463 u91 91),Z1974,Z1974⟩,⟨(R u53 Z2729 53),Z7007,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z440,Z3841,Z440,Z440⟩,⟨Z1330,(R Z4923 u15 15),Z1330,Z1330⟩,⟨(R u121 Z2125 121),(R Z5582 u62 62),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2907 u128 128),Z7248,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z671,(R Z4254 u91 91),Z671,Z671⟩,⟨Z1564,(R (R Z5052 u15 15) u62 62),Z1564,Z1564⟩,⟨(R Z2294 u106 106),Z5840,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3078 u64 64),Z7522,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3498,(R (R Z7802 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),Z4700,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1838 4),(R Z5371 u62 62),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2649,Z6789,Z2649,Z2649⟩⟩,⟨⟨(R Z302 u15 15),Z3721,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1192,(R Z4822 u78 78),Z1192,Z1192⟩,⟨Z2016,(R Z5496 u91 91),Z2016,Z2016⟩,⟨Z2753,Z7072,Z2753,Z2753⟩⟩,⟨⟨Z526,Z3884,Z526,Z526⟩,⟨Z1363,(R (R Z4954 u15 15) u91 91),Z1363,Z1363⟩,⟨(R u42 Z2160 42),Z5692,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u121 Z2932 121),(R (R (R Z7319 u64 64) u77 77) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4355 u91 91),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u96 Z1634 96),(R (R Z5220 u62 62) u91 91),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2406,(R Z5858 u62 62),Z2406,Z2406⟩,⟨Z3201,Z7623,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3569,(R (R Z7842 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u117 Z1067 117),(R (R Z4735 u15 15) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5405,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2681,(R (R Z6855 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u4 Z335 4),Z3762,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1226 96),(R (R Z4857 u62 62) u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2045,Z5527,Z2045,Z2045⟩,⟨(R u53 Z2808 53),Z7119,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4026 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1432 96),(R Z4975 u15 15),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2224,Z5735,Z2224,Z2224⟩,⟨(R u57 (R u42 Z2956 42) 57),(R (R (R Z7391 u64 64) u77 77) u128 128),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4411,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),Z5267,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2467,(R (R Z6026 u64 64) u128 128),Z2467,Z2467⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z7687 u64 64) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3596,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1124 86),(R Z4781 u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1950,(R Z5426 u91 91),Z1950,Z1950⟩,⟨Z2705,Z6934,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z373 68),Z3799,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1299,(R Z4890 u78 78),Z1299,Z1299⟩,⟨Z2071,Z5556,Z2071,Z2071⟩,⟨(R u117 Z2846 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z655,(R Z4088 u15 15),Z655,Z655⟩,⟨(R (R Z1497 u77 77) u125 125),(R Z5026 u15 15),(R (R Z1497 u77 77) u125 125),(R (R Z1497 u77 77) u125 125)⟩,⟨(R u42 Z2255 42),Z5799,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u57 Z3013 57),(R Z7458 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u86 Z908 86),Z4596,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1761,Z5309,Z1761,Z1761⟩,⟨(R Z2506 u128 128),(R Z6589 u111 111),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3375,Z7734,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3443,(R (R Z7781 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),Z4670,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1816,Z5356,Z1816,Z1816⟩,⟨Z2609,Z6746,Z2609,Z2609⟩⟩,⟨⟨(R Z225 u77 77),Z3691,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1169,(R (R Z4807 u78 78) u91 91),Z1169,Z1169⟩,⟨Z1982,(R Z5477 u91 91),Z1982,Z1982⟩,⟨(R u53 Z2736 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3860,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1336,(R (R Z4935 u15 15) u62 62),Z1336,Z1336⟩,⟨(R u42 Z2140 42),(R Z5586 u62 62),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R Z2911 u128 128),(R (R Z7282 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z739,Z4294,Z739,Z739⟩,⟨(R u96 Z1581 96),(R (R Z5056 u15 15) u62 62),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R u109 (R Z2346 u77 77) 109) u125 125),Z5844,(R (R u109 (R Z2346 u77 77) 109) u125 125),(R (R u109 (R Z2346 u77 77) 109) u125 125)⟩,⟨Z3092,(R (R Z7556 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3506,(R (R (R Z7816 u64 64) u111 111) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4714 u62 62),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1854 68),Z5385,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2661,Z6798,Z2661,Z2661⟩⟩,⟨⟨Z316,Z3727,Z316,Z316⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z4838 u78 78),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2026,(R Z5500 u91 91),Z2026,Z2026⟩,⟨(R u117 Z2780 117),(R Z7079 u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z543 u91 91),Z3963,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1394,(R (R Z4960 u15 15) u91 91),Z1394,Z1394⟩,⟨Z2194,Z5699,Z2194,Z2194⟩,⟨(R u121 Z2937 121),(R Z7356 u77 77),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u96 Z790 96),(R (R Z4363 u62 62) u91 91),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u96 Z1640 96),Z5230,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2423 u15 15) u45 45),(R Z5862 u62 62),(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7642 u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3575,(R (R (R Z7847 u64 64) u111 111) u128 128),(R u4 Z152 4)⟩,⟨(R u86 Z1105 86),(R (R Z4740 u15 15) u78 78),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u117 Z1913 117),(R Z5410 u62 62),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2690,(R (R Z6868 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨(R u4 Z345 4),Z3778,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),(R Z4871 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2055,Z5533,Z2055,Z2055⟩,⟨(R u53 Z2818 53),Z7132,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4038 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1444 u91 91),(R Z4991 u15 15),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2236 u111 111),Z5742,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2977 121),(R (R (R Z7397 u64 64) u77 77) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z859,(R Z4505 u62 62),Z859,Z859⟩,⟨(R u65 Z1694 65),(R Z5283 u62 62),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2477 u64 64),(R Z6157 u111 111),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3323,Z7697,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3633,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1128 86),(R Z4785 u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1959,(R Z5443 u91 91),Z1959,Z1959⟩,⟨Z2710,(R (R Z6958 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨Z387,Z3823,Z387,Z387⟩,⟨Z1307,(R Z4894 u78 78),Z1307,Z1307⟩,⟨Z2077,Z5567,Z2077,Z2077⟩,⟨Z2859,(R Z7167 u111 111),Z2859,Z2859⟩⟩,⟨⟨Z659,(R (R Z4116 u15 15) u62 62),Z659,Z659⟩,⟨Z1506,(R Z5038 u15 15),Z1506,Z1506⟩,⟨Z2273,Z5806,Z2273,Z2273⟩,⟨(R u121 Z3027 121),(R (R Z7473 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z928,Z4611,Z928,Z928⟩,⟨Z1765,(R Z5316 u91 91),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6669 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3384,(R (R Z7747 u64 64) u128 128),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3413,(R Z7760 u111 111),(R u1 Z9 1)⟩,⟨Z944,Z4620,Z944,Z944⟩,⟨Z1788,(R (R Z5325 u62 62) u91 91),Z1788,Z1788⟩,⟨Z2581,(R (R Z6687 u64 64) u128 128),Z2581,Z2581⟩⟩,⟨⟨Z175,Z3647,Z175,Z175⟩,⟨Z1146,(R Z4793 u78 78),Z1146,Z1146⟩,⟨Z1966,(R Z5453 u91 91),Z1966,Z1966⟩,⟨Z2717,Z6976,Z2717,Z2717⟩⟩,⟨⟨(R u1 Z402 1),Z3830,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1315,(R (R Z4899 u62 62) u78 78),Z1315,Z1315⟩,⟨Z2082,Z5572,Z2082,Z2082⟩,⟨(R Z2883 u64 64),(R (R Z7201 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z664,Z4230,Z664,Z664⟩,⟨Z1533,(R Z5044 u15 15),Z1533,Z1533⟩,⟨Z2285,(R Z5812 u62 62),Z2285,Z2285⟩,⟨(R Z3050 u91 91),(R (R Z7485 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3471,Z7789,(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R Z4686 u62 62),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1827 4),(R Z5361 u62 62),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2634,(R Z6769 u77 77),Z2634,Z2634⟩⟩,⟨⟨Z250,Z3710,Z250,Z250⟩,⟨Z1177,(R (R Z4812 u78 78) u91 91),Z1177,Z1177⟩,⟨Z2000,(R Z5489 u91 91),Z2000,Z2000⟩,⟨(R u117 Z2742 117),(R Z7050 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z503,Z3866,Z503,Z503⟩,⟨Z1343,(R Z4943 u15 15),Z1343,Z1343⟩,⟨(R u42 Z2149 42),Z5662,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u57 Z2921 57),(R (R Z7292 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z756 u111 111),(R Z4308 u62 62),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u96 Z1589 96),(R Z5206 u62 62),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2363,Z5849,Z2363,Z2363⟩,⟨(R Z3100 u128 128),Z7578,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3548,(R (R Z7829 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4722 u62 62),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u68 Z1863 68),Z5397,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2667,(R (R Z6828 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨Z327,Z3754,Z327,Z327⟩,⟨(R u96 Z1216 96),(R Z4846 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2032,(R (R Z5506 u62 62) u91 91),Z2032,Z2032⟩,⟨(R u117 Z2785 117),Z7093,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z3984 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1409,(R (R Z4965 u15 15) u91 91),Z1409,Z1409⟩,⟨Z2207,(R Z5705 u62 62),Z2207,Z2207⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7366 u77 77),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u96 Z803 96),Z4395,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1653 96),Z5249,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2455,Z5867,Z2455,Z2455⟩,⟨(R Z3233 u64 64),(R (R Z7666 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3585,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1116 86),(R (R Z4747 u15 15) u78 78),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1937,(R Z5415 u62 62),Z1937,Z1937⟩,⟨Z2697,(R (R Z6883 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R u4 Z353 4),Z3786,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1271 121),(R Z4883 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2062,Z5539,Z2062,Z2062⟩,⟨(R u117 Z2833 117),Z7137,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4044 u62 62) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1458,(R Z5003 u15 15),Z1458,Z1458⟩,⟨(R Z2241 u111 111),(R Z5748 u62 62),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3000 57),(R (R Z7433 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z888,Z4512,Z888,Z888⟩,⟨(R u42 Z1723 42),(R Z5296 u62 62),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2495,(R (R Z6490 u64 64) u128 128),Z2495,Z2495⟩,⟨Z3352,(R (R Z7717 u64 64) u128 128),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3422,(R (R Z7765 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z966,Z4658,Z966,Z966⟩,⟨Z1799,Z5333,Z1799,Z1799⟩,⟨Z2600,Z6716,Z2600,Z2600⟩⟩,⟨⟨(R u1 Z187 1),Z3674,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1156,(R (R Z4797 u62 62) u78 78),Z1156,Z1156⟩,⟨Z1971,(R Z5460 u91 91),Z1971,Z1971⟩,⟨(R u53 Z2725 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3837,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1326,(R (R Z4903 u62 62) u78 78),Z1326,Z1326⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5578,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z2897,(R (R Z7237 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨Z668,Z4244,Z668,Z668⟩,⟨(R u96 (R u86 Z1541 86) 96),(R Z5048 u15 15),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R Z2291 u106 106),(R Z5816 u62 62),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3074 u64 64),(R (R Z7511 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R (R (R Z7795 u64 64) u111 111) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),Z4692,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1834 4),Z5367,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2646,Z6781,Z2646,Z2646⟩⟩,⟨⟨(R u86 Z270 86),Z3716,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1181,(R Z4819 u78 78),Z1181,Z1181⟩,⟨Z2009,(R Z5493 u91 91),Z2009,Z2009⟩,⟨(R u117 Z2748 117),(R Z7062 u77 77),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3881,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1349,(R (R Z4950 u15 15) u62 62),Z1349,Z1349⟩,⟨(R u42 Z2157 42),Z5689,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u57 Z2928 57),(R Z7303 u77 77),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z773,(R Z4344 u91 91),Z773,Z773⟩,⟨Z1599,(R Z5216 u91 91),Z1599,Z1599⟩,⟨(R u109 Z2382 109),Z5853,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R Z3104 u128 128),(R (R Z7604 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3564,(R Z7837 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4730 u62 62),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1881 53),Z5402,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2675,(R (R Z6847 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨Z332,Z3759,Z332,Z332⟩,⟨(R u86 Z1221 86),(R Z4853 u78 78),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2041,Z5523,Z2041,Z2041⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7108,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z3996 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1419 u32 32),(R Z4972 u15 15),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2215,Z5722,Z2215,Z2215⟩,⟨(R u57 Z2950 57),(R Z7386 u77 77),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4404,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5263,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2461,(R Z5871 u62 62),Z2461,Z2461⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R Z7681 u64 64) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3593,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1121 86),(R (R Z4769 u78 78) u91 91),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1946,(R Z5422 u91 91),Z1946,Z1946⟩,⟨Z2701,(R (R Z6916 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨(R u68 Z367 68),Z3792,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1288,(R (R Z4887 u62 62) u78 78),Z1288,Z1288⟩,⟨Z2067,Z5553,Z2067,Z2067⟩,⟨(R u117 Z2843 117),Z7150,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),(R (R Z4064 u15 15) u91 91),(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨Z1473,(R (R Z5010 u15 15) u62 62),Z1473,Z1473⟩,⟨Z2248,(R Z5752 u62 62),Z2248,Z2248⟩,⟨(R u57 Z3010 57),(R Z7450 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u86 Z901 86),Z4543,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1739,Z5304,Z1739,Z1739⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z6565 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3359,(R (R Z7729 u64 64) u128 128),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3428,Z7772,(R u65 Z21 65)⟩,⟨Z970,Z4663,Z970,Z970⟩,⟨Z1813,Z5339,Z1813,Z1813⟩,⟨Z2606,Z6734,Z2606,Z2606⟩⟩,⟨⟨(R u65 Z208 65),Z3684,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1162,(R (R Z4802 u78 78) u91 91),Z1162,Z1162⟩,⟨Z1975,(R Z5474 u91 91),Z1975,Z1975⟩,⟨(R u53 Z2731 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u42 Z456 42),Z3854,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1331,(R Z4930 u15 15),Z1331,Z1331⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5583,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2908,(R (R Z7256 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨Z672,Z4258,Z672,Z672⟩,⟨Z1566,(R Z5053 u15 15),Z1566,Z1566⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z5841 u62 62),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3086,(R (R Z7530 u64 64) u128 128),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3501,(R (R Z7807 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4702 u62 62),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1848 68),Z5372,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2658,(R Z6790 u111 111),Z2658,Z2658⟩⟩,⟨⟨(R Z303 u15 15),Z3722,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4823 u78 78),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2022,(R (R Z5497 u62 62) u91 91),Z2022,Z2022⟩,⟨(R u53 Z2754 53),Z7075,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z532,Z3885,Z532,Z532⟩,⟨Z1364,(R (R Z4955 u15 15) u91 91),Z1364,Z1364⟩,⟨(R u42 Z2161 42),(R Z5696 u62 62),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u121 Z2933 121),(R (R (R Z7331 u64 64) u77 77) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4359 u91 91),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u96 Z1635 96),(R Z5221 u91 91),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2407,Z5859,Z2407,Z2407⟩,⟨Z3203,(R (R Z7626 u64 64) u128 128),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3570,(R Z7843 u111 111),(R u4 Z146 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z4736 u15 15) u78 78) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1907 117),(R Z5406 u62 62),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2683,Z6857,Z2683,Z2683⟩⟩,⟨⟨(R u4 Z339 4),Z3763,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1228 96),(R Z4858 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2050,Z5528,Z2050,Z2050⟩,⟨(R u53 Z2809 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4028 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1433 96),(R Z4976 u15 15),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2225,(R Z5736 u62 62),Z2225,Z2225⟩,⟨(R u121 Z2973 121),(R (R Z7392 u77 77) u111 111),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4414 u62 62),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1677 1),Z5280,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2469,(R (R Z6098 u64 64) u128 128),Z2469,Z2469⟩,⟨(R (R Z3263 u111 111) u125 125),Z7688,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3613,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1125 86),(R (R Z4782 u62 62) u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1951,(R Z5428 u91 91),Z1951,Z1951⟩,⟨Z2706,Z6940,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z377 68),Z3801,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1300,(R Z4891 u78 78),Z1300,Z1300⟩,⟨Z2072,(R Z5557 u62 62),Z2072,Z2072⟩,⟨(R u117 Z2847 117),Z7163,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z656,(R Z4100 u15 15),Z656,Z656⟩,⟨(R (R Z1498 u77 77) u125 125),(R (R Z5027 u15 15) u62 62),(R (R Z1498 u77 77) u125 125),(R (R Z1498 u77 77) u125 125)⟩,⟨(R u42 Z2256 42),(R Z5800 u62 62),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u57 Z3014 57),(R (R Z7460 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z914,Z4599,Z914,Z914⟩,⟨(R Z1762 u106 106),(R Z5310 u62 62),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6597 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3376,(R Z7738 u111 111),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3445,Z7783,(R u65 Z26 65)⟩,⟨(R u4 Z980 4),Z4672,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1817,Z5357,Z1817,Z1817⟩,⟨Z2610,(R (R Z6747 u64 64) u128 128),Z2610,Z2610⟩⟩,⟨⟨Z228,Z3692,Z228,Z228⟩,⟨Z1172,(R (R Z4808 u78 78) u91 91),Z1172,Z1172⟩,⟨Z1984,(R Z5478 u91 91),Z1984,Z1984⟩,⟨(R u117 Z2737 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3861,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1337,(R Z4936 u15 15),Z1337,Z1337⟩,⟨(R u42 Z2141 42),Z5654,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u57 Z2914 57),(R Z7284 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z748,Z4298,Z748,Z748⟩,⟨(R u96 Z1582 96),Z5194,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),(R Z5845 u62 62),(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125)⟩,⟨Z3093,(R (R Z7560 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3539,(R (R Z7817 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R Z4715 u62 62),Z1023,Z1023⟩,⟨(R u68 Z1857 68),Z5386,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2662,(R (R Z6805 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨Z317,Z3729,Z317,Z317⟩,⟨(R u86 Z1211 86),(R Z4840 u78 78),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R Z2027 u111 111),(R (R Z5501 u62 62) u91 91),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2781 117),(R (R Z7081 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z544 u91 91),(R Z3967 u62 62),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1396,(R (R Z4961 u15 15) u91 91),Z1396,Z1396⟩,⟨Z2196,(R Z5700 u62 62),Z2196,Z2196⟩,⟨(R u121 Z2938 121),(R Z7357 u77 77),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z791,(R (R Z4364 u62 62) u91 91),Z791,Z791⟩,⟨(R u96 Z1643 96),Z5231,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2425 u15 15) u45 45),Z5863,(R (R Z2425 u15 15) u45 45),(R (R Z2425 u15 15) u45 45)⟩,⟨(R (R Z3208 u125 125) u128 128),(R Z7649 u111 111),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3577,(R (R Z7848 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u86 Z1108 86),(R (R Z4742 u15 15) u78 78),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5411,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2691,(R (R Z6873 u64 64) u128 128),Z2691,Z2691⟩⟩,⟨⟨(R u4 Z346 4),Z3780,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),(R Z4872 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2056,Z5535,Z2056,Z2056⟩,⟨(R u53 Z2819 53),Z7133,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4040 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1447,(R Z4993 u15 15),Z1447,Z1447⟩,⟨(R Z2237 u111 111),Z5743,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z2979 121),(R (R Z7410 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z864,(R Z4506 u62 62),Z864,Z864⟩,⟨(R u65 Z1698 65),Z5284,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2478 u64 64),(R (R Z6166 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3337,Z7700,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3635,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1129,(R Z4787 u78 78),Z1129,Z1129⟩,⟨Z1961,(R Z5447 u91 91),Z1961,Z1961⟩,⟨Z2713,Z6961,Z2713,Z2713⟩⟩,⟨⟨(R u1 Z389 1),Z3826,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1310,(R Z4895 u78 78),Z1310,Z1310⟩,⟨Z2078,Z5568,Z2078,Z2078⟩,⟨Z2878,(R (R Z7169 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z660,Z4190,Z660,Z660⟩,⟨(R u96 Z1527 96),(R Z5039 u15 15),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2274,Z5807,Z2274,Z2274⟩,⟨(R u121 Z3028 121),(R Z7476 u111 111),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z935,(R Z4613 u62 62),Z935,Z935⟩,⟨Z1773,(R Z5318 u91 91),Z1773,Z1773⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6670 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3385,(R (R Z7753 u64 64) u128 128),Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37812 ok37812)
