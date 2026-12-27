import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s26863 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506545) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 138553901154406) (lf 1400875) (lf 1400875)) (node (lf 5973352521) (lf 1022435872735952918) (lf 5973352521) (lf 5973352521)) (node (lf 811051) (lf 103364830920736) (lf 811051) (lf 811051))) (node (node (lf 10403029131) (lf 17046757502) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 9298185929530488422446) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13893165199) (lf 1022431477373730878) (lf 13893165199) (lf 13893165199)) (node (lf 811059) (lf 114362363281476) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 136348368306260) (lf 12013756563) (lf 12013756563)) (node (lf 12416508055) (lf 1026932871938080844) (lf 12416508055) (lf 12416508055)) (node (lf 53332287332377) (lf 8117459182130410602508) (lf 53332287332377) (lf 53332287332377)) (lf 139104597278908)) (node (node (lf 10478164998020239933460) (lf 117659824472116) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 1135011022429913260) (lf 9298276023513268551766) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 123709890961617) (lf 8117414150532183326740) (lf 123709890961617) (lf 123709890961617)) (lf 3277113))) (node (node (node (lf 1335435) (lf 3441021) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 9297969755648862617644) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175202411205714526218) (lf 1022407286104293408) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8389533805) (lf 6936804524210208047140) (lf 8389533805) (lf 8389533805))) (node (node (lf 774698310208405636) (lf 810743599364210734) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318457409704) (lf 927840486801653812) (lf 97318457409704) (lf 97318457409704)) (node (lf 101553901350691461164236816) (lf 15235481688) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 8389566549)) (node (node (lf 963853893275631750) (lf 125353386180708) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16711622825) (lf 9371981929517390020684) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867454455960) (lf 8117288046444081840142) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3514795)) (node (node (lf 3422871587) (lf 136351925076026) (lf 3422871587) (lf 3422871587)) (node (lf 4228259873) (lf 9372081021903331885156) (lf 4228259873) (lf 4228259873)) (node (lf 134705812644037) (lf 6789122477532624715798) (lf 134705812644037) (lf 134705812644037)) (lf 3260743))) (node (node (node (lf 188423) (lf 12080021509) (lf 188423) (lf 188423)) (node (lf 130304812884133) (lf 1035922479812231212) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947140) (lf 1022424878559035428) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 104465416306736) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 98964972896308) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 9150620987438333214772) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 7305577262904345001996) (lf 1728659) (lf 1728659)) (lf 8523800663)) (node (node (lf 10805780629) (lf 1135043454465704056) (lf 10805780629) (lf 10805780629)) (node (lf 855787295844221082) (lf 9150621001731984375886) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241820749) (lf 82473304375316) (lf 6241820749) (lf 6241820749)) (lf 3178773)) (node (node (lf 8412526040113757855876) (lf 13825343566) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55531042021443) (lf 1022425976460066828) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143297191) (lf 8117288053041151606810) (lf 131407143297191) (lf 131407143297191)) (lf 3490133))) (node (node (node (lf 1646727) (lf 15435874309) (lf 1646727) (lf 1646727)) (node (lf 91277957880799342247591950) (lf 9298086850338686091310) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854107422429315212) (lf 1022435874480783408) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040714415) (lf 8117450201319434911804) (lf 16040714415) (lf 16040714415))) (node (node (lf 14026940557) (lf 1035940073407561804) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447573) (lf 9298122885732774887482) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419557713788950) (lf 8117288045344570212364) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1121530463204868280)) (node (node (lf 1812111373) (lf 102266258800686) (lf 1812111373) (lf 1812111373)) (node (lf 499765) (lf 1144040757645852756) (lf 499765) (lf 499765)) (node (lf 139653010866382) (lf 8117288049742616723476) (lf 139653010866382) (lf 139653010866382)) (lf 3211559)) (node (node (lf 3288670245) (lf 136353804124246) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821735768226848774) (lf 1022405086275698708) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835916005) (lf 118757591285786) (lf 136904835916005) (lf 136904835916005)) (lf 3424613)))) (node (node (node (node (lf 548875) (lf 3252619) (lf 548875) (lf 548875)) (node (lf 3154468875) (lf 17046683760) (lf 3154468875) (lf 3154468875)) (node (lf 14027399367) (lf 1022405086678351898) (lf 14027399367) (lf 14027399367)) (node (lf 1941731) (lf 7674737335355692335136) (lf 1941731) (lf 1941731))) (node (node (lf 11476787339) (lf 837764097616855084) (lf 11476787339) (lf 11476787339)) (node (lf 3288719401) (lf 1144009971320356910) (lf 3288719401) (lf 3288719401)) (node (lf 62127843434573) (lf 1022431477910601798) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007251) (lf 8117504250012521594950) (lf 2007251) (lf 2007251))) (node (node (lf 5704687637) (lf 1035945571099918422) (lf 5704687637) (lf 5704687637)) (node (lf 12819161239) (lf 8486466156383682871372) (lf 12819161239) (lf 12819161239)) (node (lf 103972048137830297584074776) (lf 120955675049996) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1720444884832141422)) (node (node (lf 270353) (lf 12080513076) (lf 270353) (lf 270353)) (node (lf 8523341883) (lf 9371972933313251541088) (lf 8523341883) (lf 8523341883)) (node (lf 1013430876934635680) (lf 104463537258516) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3440955))) (node (node (node (lf 1597603) (lf 3359103) (lf 1597603) (lf 1597603)) (node (lf 97318390292645) (lf 94565516869676) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 1022420480244023328) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 96768163708966) (lf 7315693645) (lf 7315693645))) (node (node (lf 1171471) (lf 95666438012974) (lf 1171471) (lf 1171471)) (node (lf 97318323159184) (lf 8265105214304626065460) (lf 97318323159184) (lf 97318323159184)) (node (lf 123709085556881) (lf 5460875833932270125068) (lf 123709085556881) (lf 123709085556881)) (lf 7852433461)) (node (node (lf 3825410071) (lf 1135032459349426276) (lf 3825410071) (lf 3825410071)) (node (lf 34638710399003) (lf 9298276018015710412876) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832787611) (lf 7674638246268285353998) (lf 14832787611) (lf 14832787611)) (lf 3211529)) (node (node (lf 1351717) (lf 13690896460) (lf 1351717) (lf 1351717)) (node (lf 3825606689) (lf 1135043453861691504) (lf 3825606689) (lf 3825606689)) (node (lf 9003074085041039229124) (lf 103364159832086) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375437))) (node (node (node (lf 1237127) (lf 12483354682) (lf 1237127) (lf 1237127)) (node (lf 8707655931444491223180) (lf 9372062976718496792620) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793849485) (lf 1022413883576811558) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584210991) (lf 118759067680816) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214731789) (lf 918836587491065914) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286613) (lf 8265060181606887161914) (lf 33538930286613) (lf 33538930286613)) (node (lf 46734814781461) (lf 82472767504396) (lf 46734814781461) (lf 46734814781461)) (lf 13872496543863466164312)) (node (node (lf 14563942553) (lf 112161729380396) (lf 14563942553) (lf 14563942553)) (node (lf 1548349) (lf 1035945568885194836) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 7010456383720266088468) (lf 16980386013) (lf 16980386013)) (lf 3211543)) (node (node (lf 10847144904496058220550) (lf 14362001492) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 97926681079912863791333380) (lf 1044959917515800588) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1071983720075411622) (lf 91269800181786) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3178841))) (node (node (node (lf 1646725) (lf 1089648) (lf 1646725) (lf 1646725)) (node (lf 97318524510351) (lf 95665028497454) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523106831) (lf 1022420481854636088) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992432) (lf 118759872987196) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7674638256168252850316) (lf 1117004866834595916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103915996881045) (lf 9298167921729048674362) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384967) (lf 91268860657676) (lf 14564384967) (lf 14564384967)) (lf 1007675)) (node (node (lf 6241345549) (lf 117659421818926) (lf 6241345549) (lf 6241345549)) (node (lf 1024061) (lf 1144050653250650196) (lf 1024061) (lf 1024061)) (node (lf 53332555735073) (lf 7231862348601457147924) (lf 53332555735073) (lf 53332555735073)) (lf 3375405)) (node (node (lf 7046832169) (lf 126458870415456) (lf 7046832169) (lf 7046832169)) (node (lf 8486430125394151096454) (lf 1022420479438716948) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129425608) (lf 6789140497428692369440) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424615)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 783720898799976492) (lf 11611234443) (lf 11611234443)) (node (lf 14564270277) (lf 1022418280818081818) (lf 14564270277) (lf 14564270277)) (node (lf 1958091) (lf 7969930276531855818784) (lf 1958091) (lf 1958091))) (node (node (lf 1155085) (lf 963864887183458348) (lf 1155085) (lf 1155085)) (node (lf 3288702993) (lf 9297996781644673400884) (lf 3288702993) (lf 3288702993)) (node (lf 62127843434513) (lf 15235334214) (lf 62127843434513) (lf 62127843434513)) (node (lf 1728691) (lf 127556637229126) (lf 1728691) (lf 1728691))) (node (node (lf 810731505810817156) (lf 1135024762768031830) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 104465954029718) (lf 9150593979034708475980) (lf 104465954029718) (lf 104465954029718)) (node (lf 136903762043033) (lf 7231790287708884205582) (lf 136903762043033) (lf 136903762043033)) (lf 14093884496544902529086)) (node (node (lf 123156108083344) (lf 112162668904506) (lf 123156108083344) (lf 123156108083344)) (node (lf 17114325179) (lf 1135030259722092640) (lf 17114325179) (lf 17114325179)) (node (lf 1892579) (lf 108861583835156) (lf 1892579) (lf 1892579)) (lf 3375425))) (node (node (node (lf 303109) (lf 3473791) (lf 303109) (lf 303109)) (node (lf 95119232770189) (lf 9298122878036193493036) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663171) (lf 1022435873407041568) (lf 1663171) (lf 1663171)) (node (lf 7315497005) (lf 108862791794726) (lf 7315497005) (lf 7315497005))) (node (node (lf 113811198713999) (lf 918833288956182580) (lf 113811198713999) (lf 113811198713999)) (node (lf 1482931) (lf 9298167918430513791028) (lf 1482931) (lf 1482931)) (node (lf 1008921229322190992) (lf 78074720927756) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16980549861)) (node (node (lf 5972893717) (lf 126451354222599) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559987) (lf 9298122896727891165262) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810525) (lf 104463134605326) (lf 1810525) (lf 1810525)) (lf 3326217)) (node (node (lf 88255274378863047984037892) (lf 13691125836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294659) (lf 1022401787203895308) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 114359276273686) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359055))) (node (node (node (lf 204817) (lf 1089620) (lf 204817) (lf 204817)) (node (lf 1433647) (lf 7527109347266800336942) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 1022438072832983078) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735119) (lf 104465953177656) (lf 8523735119) (lf 8523735119))) (node (node (lf 5436088337) (lf 102263507779642) (lf 5436088337) (lf 5436088337)) (node (lf 93091568025198314593337364) (lf 8412643141396086767674) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995510293) (lf 7674539165976971395084) (lf 51132995510293) (lf 51132995510293)) (lf 13872496542763149099064)) (node (node (lf 1270046982567772170) (lf 123156845821996) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 8389107771) (lf 123152819290196) (lf 8389107771) (lf 8389107771)) (node (lf 1843415) (lf 84672327663636) (lf 1843415) (lf 1843415)) (lf 3326231)) (node (node (lf 15503515811) (lf 917588) (lf 15503515811) (lf 15503515811)) (node (lf 1026932878448541828) (lf 1022405085873045518) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273498665) (lf 7674692296060883664922) (lf 57731273498665) (lf 57731273498665)) (lf 3318163))) (node (node (node (lf 1384601) (lf 16644104312) (lf 1384601) (lf 1384601)) (node (lf 131404458762415) (lf 9298122879135705120814) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912858300559) (lf 15235219512) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312604388730732592) (lf 114361960628286) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1812127763) (lf 117656804573268) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759956) (lf 9150611983537613340730) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 101164465455116) (lf 118211661586583) (lf 118211661586583)) (lf 14020088513050675216444)) (node (node (lf 6241394709) (lf 11677859886) (lf 6241394709) (lf 6241394709)) (node (lf 8389107757) (lf 9298167937122211463254) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401323032608) (lf 7674638249566820237332) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3522861)) (node (node (lf 12416524455) (lf 139653010145376) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 1022438071625023508) (lf 1646665) (lf 1646665)) (node (lf 1117020816129196200) (lf 6936768493214165762080) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3359083)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 9297942734051098345516) (lf 12550758563) (lf 12550758563)) (node (lf 15638143177) (lf 1022435873004388378) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 118757993938976) (lf 1663147) (lf 1663147))) (node (node (lf 95117487743115) (lf 1035922481221517356) (lf 95117487743115) (lf 95117487743115)) (node (lf 91882494582086001678942224) (lf 918833287546896436) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192777) (lf 15235416144) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121131109) (lf 127557308317776) (lf 8121131109) (lf 8121131109))) (node (node (lf 1252013892092182534) (lf 1144037459110920199) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 3825639449) (lf 1026932872743518284) (lf 3825639449) (lf 3825639449)) (node (lf 1008925627905540248) (lf 82472901722126) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3195139)) (node (node (lf 123156108083344) (lf 123157785346106) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228358193) (lf 9371981942711529554020) (lf 4228358193) (lf 4228358193)) (node (lf 57731139018789) (lf 8560280123490093989908) (lf 57731139018789) (lf 57731139018789)) (lf 3547567))) (node (node (node (lf 1351813) (lf 11543814188) (lf 1351813) (lf 1351813)) (node (lf 103915728511117) (lf 9298167914032467279916) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132727140421) (lf 1022408385884373028) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484301) (lf 101166881374256) (lf 16980484301) (lf 16980484301))) (node (node (lf 7600842263877932630150) (lf 1008905281503756340) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1532083) (lf 9150611980239078457396) (lf 1532083) (lf 1532083)) (node (lf 1761491) (lf 6493920523659648335884) (lf 1761491) (lf 1761491)) (lf 8523817079)) (node (node (lf 10268893333) (lf 1135033558861054054) (lf 10268893333) (lf 10268893333)) (node (lf 103916399648923) (lf 9150593980134220103758) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057741) (lf 118756785979406) (lf 68725987057741) (lf 68725987057741)) (lf 3211535)) (node (node (lf 125906229502117) (lf 13825114190) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624729795) (lf 1022413881831981068) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 6493974574551758274586) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244369))) (node (node (node (lf 79791760605869320014184452) (lf 15033475168) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994319) (lf 9371864819434403758126) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898132676) (lf 1022420481317765168) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911055) (lf 120958627840056) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456911) (lf 112159112200268) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740181) (lf 102262098264122) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726246480931749908) (lf 6936696424625011425292) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 136904835801273)) (node (node (lf 2214813717) (lf 136350985551916) (lf 2214813717) (lf 2214813717)) (node (lf 4094124077) (lf 1135032458745249876) (lf 4094124077) (lf 4094124077)) (node (lf 1761487) (lf 7010483405318030360596) (lf 1761487) (lf 1761487)) (lf 3178789)) (node (node (lf 2751782949) (lf 123159664394326) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 1044959917650018318) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227529) (lf 104463939911706) (lf 62129454227529) (lf 62129454227529)) (lf 3490145))) (node (node (node (lf 1006739467) (lf 16912539772) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651750) (lf 1008901981559586862) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448463) (lf 1022435875286089788) (lf 14027448463) (lf 14027448463)) (node (lf 974947) (lf 7674737355146901635140) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 126452763508820) (lf 14161191059) (lf 14161191059)) (node (lf 12819308723) (lf 9150512914241415659596) (lf 12819308723) (lf 12819308723)) (node (lf 53332287348821) (lf 8117423153333391573004) (lf 53332287348821) (lf 53332287348821)) (lf 139104664395965)) (node (node (lf 4093812749) (lf 102266661453876) (lf 4093812749) (lf 4093812749)) (node (lf 139100905971885) (lf 9371972927815693402198) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101304993) (lf 7969822183543728963604) (lf 15101304993) (lf 15101304993)) (lf 3375413)) (node (node (lf 15637749925) (lf 138553766936676) (lf 15637749925) (lf 15637749925)) (node (lf 7047028807) (lf 1022413882503069718) (lf 7047028807) (lf 7047028807)) (node (lf 893003) (lf 7969822190140798730272) (lf 893003) (lf 893003)) (lf 3408241))))) (node (node (node (node (node (lf 155655) (lf 3359091) (lf 155655) (lf 155655)) (node (lf 3154485291) (lf 139653412798566) (lf 3154485291) (lf 3154485291)) (node (lf 7047094345) (lf 1022438071759241238) (lf 7047094345) (lf 7047094345)) (node (lf 614443) (lf 8117423164328507850784) (lf 614443) (lf 614443))) (node (node (lf 11476770955) (lf 783720902088310828) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 1035923579323858990) (lf 1450033) (lf 1450033)) (node (lf 8781587041621250719886) (lf 15235268670) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 679987) (lf 118760409858116) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 136347495596039) (lf 14161240211) (lf 14161240211)) (node (lf 12819259559) (lf 1035940071327039564) (lf 12819259559) (lf 12819259559)) (node (lf 66526426865737) (lf 108861046964236) (lf 66526426865737) (lf 66526426865737)) (lf 139104060407996)) (node (node (lf 10478164998019837231116) (lf 123157382692916) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 138551150149804) (lf 8486529217773582450784) (lf 138551150149804) (lf 138551150149804)) (node (lf 123709890961569) (lf 8560136008302017871892) (lf 123709890961569) (lf 123709890961569)) (lf 3309881))) (node (node (node (lf 1597579) (lf 3473789) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651620) (lf 837764094328520748) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893214411) (lf 1022408385615937568) (lf 13893214411) (lf 13893214411)) (node (lf 7584194637) (lf 101166076067876) (lf 7584194637) (lf 7584194637))) (node (node (lf 918813498284261508) (lf 837765197128482862) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 797232803100295312) (lf 98963563380788) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912858317001) (lf 1044959922884509788) (lf 114912858317001) (lf 114912858317001)) (lf 8389566517)) (node (node (lf 1253401) (lf 1117018060839911524) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 1117004865827897420) (lf 16711622809) (lf 16711622809)) (node (lf 1810643) (lf 87970459942926) (lf 1810643) (lf 1810643)) (lf 3547567)) (node (node (lf 11208532131) (lf 138550948364346) (lf 11208532131) (lf 11208532131)) (node (lf 4094107697) (lf 1135033558256975974) (lf 4094107697) (lf 4094107697)) (node (lf 134705812644005) (lf 87970996813846) (lf 134705812644005) (lf 134705812644005)) (lf 3293511))) (node (node (node (lf 319495) (lf 12080685108) (lf 319495) (lf 319495)) (node (lf 130304812884109) (lf 9371981911925203976236) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 1022438072698765348) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211047) (lf 107763951239216) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731791) (lf 1116991672560844852) (lf 2214731791) (lf 2214731791)) (node (lf 1482805) (lf 1116991671688364084) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 7674512144379207122956) (lf 48933972369477) (lf 48933972369477)) (lf 7986798679)) (node (node (lf 12416393365) (lf 95669054717996) (lf 12416393365) (lf 12416393365)) (node (lf 855787295844155546) (lf 9371981930616901648462) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8389369941) (lf 5903651739295679725588) (lf 8389369941) (lf 8389369941)) (lf 3195157)) (node (node (lf 1368103) (lf 136353267253326) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 1022431474018287628) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071984270166999238) (lf 87971265249306) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3539285))) (node (node (node (lf 1187973) (lf 15436128358) (lf 1187973) (lf 1187973)) (node (lf 91277957943850287122169870) (lf 9371873826633658515502) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898083468) (lf 1022438073504071728) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144045712428351662) (lf 107764756545596) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 11879587985) (lf 1035940073541779532) (lf 11879587985) (lf 11879587985)) (node (lf 134702859493557) (lf 8412724206189379584058) (lf 134702859493557) (lf 134702859493557)) (node (lf 12618104419007622332438) (lf 87970325725196) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 136904768684216)) (node (node (lf 4093861909) (lf 112161863598126) (lf 4093861909) (lf 4093861909)) (node (lf 8389107765) (lf 136347495825492) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 87970862596116) (lf 1843297) (lf 1843297)) (lf 3227943)) (node (node (lf 3825541157) (lf 138552827412566) (lf 3825541157) (lf 3825541157)) (node (lf 127008023044291) (lf 1022407285298987028) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835915977) (lf 120956614574106) (lf 136904835915977) (lf 136904835915977)) (lf 3457381)))) (node (node (node (node (lf 286739) (lf 3375481) (lf 286739) (lf 286739)) (node (lf 11745468587) (lf 138555109113976) (lf 11745468587) (lf 11745468587)) (node (lf 14564270279) (lf 1022407285701640218) (lf 14564270279) (lf 14564270279)) (node (lf 1941707) (lf 7969885240535582031904) (lf 1941707) (lf 1941707))) (node (node (lf 11476885643) (lf 918828890909671468) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688745) (lf 9298276001523035996206) (lf 62125695688745) (lf 62125695688745)) (node (lf 53331750412361) (lf 1022435875957178438) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007219) (lf 114362497499206) (lf 2007219) (lf 2007219))) (node (node (lf 83418980840614172431630340) (lf 117656804786262) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 104465954128038) (lf 9298122895628379537484) (lf 104465954128038) (lf 104465954128038)) (node (lf 103972048137830297449857048) (lf 127552744914956) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 14093884496544902529086)) (node (node (lf 794657) (lf 136351522422836) (lf 794657) (lf 794657)) (node (lf 8523341871) (lf 1035951067114553440) (lf 8523341871) (lf 8523341871)) (node (lf 827491) (lf 8117450179329202356244) (lf 827491) (lf 827491)) (lf 3473723))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511147) (lf 1116987273641623596) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893198019) (lf 1022424878290599968) (lf 13893198019) (lf 13893198019)) (node (lf 7315693613) (lf 101166210285606) (lf 7315693613) (lf 7315693613))) (node (node (lf 43433863553039) (lf 95666572230702) (lf 43433863553039) (lf 43433863553039)) (node (lf 1466419) (lf 8412724202890844700724) (lf 1466419) (lf 1466419)) (node (lf 1008921229322191048) (lf 5903597691702104670220) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16980582645)) (node (node (lf 5972893719) (lf 1144039658604183652) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665770) (lf 9372081008709192351820) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1728667) (lf 96766553096206) (lf 1728667) (lf 1728667)) (lf 3227913)) (node (node (lf 55528894308389) (lf 117661435084876) (lf 55528894308389) (lf 55528894308389)) (node (lf 1441185969646010416) (lf 1022395190134030348) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9003074085041039229092) (lf 104463671476246) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440973))) (node (node (node (lf 1368199) (lf 13691297868) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486540) (lf 7600869301964008489006) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510062301381) (lf 1022420480646676518) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735143) (lf 120958090969136) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473613) (lf 102263507550266) (lf 3288473613) (lf 3288473613)) (node (lf 31339638464533) (lf 918836586081779770) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133264076869) (lf 5903651734897633214476) (lf 51133264076869) (lf 51133264076869)) (lf 13872496543863466164280)) (node (node (lf 14564139161) (lf 113261241024556) (lf 14564139161) (lf 14564139161)) (node (lf 4094124085) (lf 117655261069396) (lf 4094124085) (lf 4094124085)) (node (lf 16980353229) (lf 7231817312605183361044) (lf 16980353229) (lf 16980353229)) (lf 3227927)) (node (node (lf 10847144907794660253702) (lf 15033172052) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 918844288368394372) (lf 15234859020) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1908841) (lf 8117360110635189665818) (lf 1908841) (lf 1908841)) (lf 3211609))) (node (node (node (lf 1253521) (lf 1106032) (lf 1253521) (lf 1253521)) (node (lf 105015240155303) (lf 1135002771931168814) (lf 105015240155303) (lf 105015240155303)) (node (lf 12322920481182758551622) (lf 1022435875017654328) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 111225344864161882050265136) (lf 120958896275516) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1204243) (lf 1135019265209892940) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 9371954898024021098554) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384919) (lf 7674638245168773726220) (lf 14564384919) (lf 14564384919)) (lf 2072701)) (node (node (lf 6241624091) (lf 123156980039726) (lf 6241624091) (lf 6241624091)) (node (lf 4094074925) (lf 8412724221582542372950) (lf 4094074925) (lf 4094074925)) (node (lf 53332287299617) (lf 8117306064141126238228) (lf 53332287299617) (lf 53332287299617)) (lf 3391789)) (node (node (lf 7046897705) (lf 15033303136) (lf 7046897705) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 1022425976996937748) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020816129425576) (lf 90170691190816) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3457383)))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 1138821) (lf 1138821)) (node (lf 11745452195) (lf 7895990184446622285868) (lf 11745452195) (lf 11745452195)) (node (lf 15638012101) (lf 1022420479841370138) (lf 15638012101) (lf 15638012101)) (node (lf 1958059) (lf 8117504229121800667168) (lf 1958059) (lf 1958059))) (node (node (lf 5167521805) (lf 1008900883457245228) (lf 5167521805) (lf 5167521805)) (node (lf 7583703085) (lf 7600977391653600460852) (lf 7583703085) (lf 7583703085)) (node (lf 62127843418185) (lf 1022435876628267088) (lf 62127843418185) (lf 62127843418185)) (node (lf 134155586912434) (lf 8117540284307098763344) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 98966046916740) (lf 1144031961552699399) (lf 98966046916740) (lf 98966046916740)) (node (lf 104465551376534) (lf 9298167931624653324364) (lf 104465551376534) (lf 104465551376534)) (node (lf 136904298930377) (lf 8117234003248553295886) (lf 136904298930377) (lf 136904298930377)) (lf 17114718399)) (node (node (lf 15033704600) (lf 113262180548666) (lf 15033704600) (lf 15033704600)) (node (lf 17114325167) (lf 1144037459111051360) (lf 17114325167) (lf 17114325167)) (node (lf 1859779) (lf 8117504222524730900500) (lf 1859779) (lf 1859779)) (lf 3408193))) (node (node (node (lf 565253) (lf 3506559) (lf 565253) (lf 565253)) (node (lf 103915460059277) (lf 9371909854331165917228) (lf 103915460059277) (lf 103915460059277)) (node (lf 1663115) (lf 1022438072430329888) (lf 1663115) (lf 1663115)) (node (lf 16980484325) (lf 114360350015526) (lf 16980484325) (lf 16980484325))) (node (node (lf 113811198697611) (lf 927840488210939956) (lf 113811198697611) (lf 113811198697611)) (node (lf 12550840499) (lf 9371954894725486215220) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229322158224) (lf 5682263784414951669772) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16980549813)) (node (node (lf 3825475609) (lf 126452897808486) (lf 3825475609) (lf 3825475609)) (node (lf 105016045559979) (lf 9371909873022863589454) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332555767885) (lf 107761669537806) (lf 53332555767885) (lf 53332555767885)) (lf 3195149)) (node (node (lf 99517413499043) (lf 136353133035596) (lf 99517413499043) (lf 99517413499043)) (node (lf 13356277955) (lf 1022405085738827788) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 118757322850326) (lf 1892455) (lf 1892455)) (lf 3440975))) (node (node (node (lf 335889) (lf 1106004) (lf 335889) (lf 335889)) (node (lf 26941189349391) (lf 8264979110216524578862) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323533) (lf 1044959919260631078) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735087) (lf 107764488110136) (lf 8523735087) (lf 8523735087))) (node (node (lf 5436219409) (lf 1116994971095728186) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025196665124454420) (lf 927843785336537146) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726248130400632900) (lf 8117261023746805940236) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136905641238745)) (node (node (lf 12550627475) (lf 125355869110316) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504365) (lf 1035953265466703956) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843407) (lf 6493974571253223391252) (lf 1843407) (lf 1843407)) (lf 3195163)) (node (node (lf 15503581351) (lf 16643981396) (lf 15503581351) (lf 15503581351)) (node (lf 1026932878649892996) (lf 1022413881966198798) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66528037642343) (lf 8117414153830718210074) (lf 66528037642343) (lf 66528037642343)) (lf 3375457))) (node (node (node (lf 1646745) (lf 16912449541) (lf 1646745) (lf 1646745)) (node (lf 131403519221903) (lf 9371909855430677545006) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448519) (lf 1022424880169648188) (lf 14027448519) (lf 14027448519)) (node (lf 974965) (lf 118760007204926) (lf 974965) (lf 974965))) (node (node (lf 10134659219) (lf 123154228576340) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 1135009369001164858) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430036119) (lf 7969840193544191967244) (lf 14430036119) (lf 14430036119)) (lf 14020088513050138345532)) (node (node (lf 4093911053) (lf 136351119769646) (lf 4093911053) (lf 4093911053)) (node (lf 103916399665325) (lf 9371954913417183887446) (lf 103916399665325) (lf 103916399665325)) (node (lf 12986944727638820388896) (lf 8117360107336654782484) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3359023)) (node (node (lf 15637749927) (lf 126459138850916) (lf 15637749927) (lf 15637749927)) (node (lf 4899528773) (lf 1044959918052671508) (lf 4899528773) (lf 4899528773)) (node (lf 1117020815994978472) (lf 7674638256163890004000) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3457387)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 12550758539) (lf 9371729710346070769708) (lf 12550758539) (lf 12550758539)) (node (lf 1663051) (lf 1022438072027676698) (lf 1663051) (lf 1663051)) (node (lf 1071986468854513834) (lf 120957017227296) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 112709673787531) (lf 94566926385196) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318524526761) (lf 9371864822732938641460) (lf 97318524526761) (lf 97318524526761)) (node (lf 62128917192721) (lf 1022438076188426328) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121131093) (lf 120960775323736) (lf 8121131093) (lf 8121131093))) (node (node (lf 10256777027746147745798) (lf 1035953267547095140) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8120639541) (lf 9150611993433217990732) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867454570648) (lf 84671925010446) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3326211)) (node (node (lf 2617548835) (lf 125356808634426) (lf 2617548835) (lf 2617548835)) (node (lf 4228358177) (lf 1135032458745348196) (lf 4228358177) (lf 4228358177)) (node (lf 107598678076773038304280644) (lf 120956211920916) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195205))) (node (node (node (lf 1613957) (lf 11543830572) (lf 1613957) (lf 1613957)) (node (lf 130304812916909) (lf 9371954890327439704108) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388872717) (lf 1022413883442593828) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484269) (lf 7010609521500759752752) (lf 16980484269) (lf 16980484269))) (node (node (lf 927837190414786694) (lf 1026919680013271092) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1466531) (lf 9298185932829023305780) (lf 1466531) (lf 1466531)) (node (lf 14430134467) (lf 6936642381429482881036) (lf 14430134467) (lf 14430134467)) (lf 8121147495)) (node (node (lf 10805780631) (lf 1135033558995271782) (lf 10805780631) (lf 10805780631)) (node (lf 103916399583387) (lf 9371954909019137376334) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321741) (lf 127552879132686) (lf 6510321741) (lf 6510321741)) (lf 3244303)) (node (node (lf 6641602578041397330052) (lf 117661569302606) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161600707) (lf 1022418279878557708) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 6936696432321592819738) (lf 131407277777095) (lf 131407277777095)) (lf 3342673))) (node (node (node (lf 1187975) (lf 15033491552) (lf 1187975) (lf 1187975)) (node (lf 34637770711055) (lf 927837186387722286) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117504253868195217548) (lf 1022424879364341808) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 127555697705016) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940559) (lf 963882479503720524) (lf 14026940559) (lf 14026940559)) (node (lf 103915996995749) (lf 8265105217603160948794) (lf 103915996995749) (lf 103915996995749)) (node (lf 1761367) (lf 7010483400919983849484) (lf 1761367) (lf 1761367)) (lf 136905574121688)) (node (node (lf 2214813709) (lf 138550008840236) (lf 2214813709) (lf 2214813709)) (node (lf 68723570860077) (lf 1144039658134208596) (lf 68723570860077) (lf 68723570860077)) (node (lf 2089175) (lf 7305631310497920057364) (lf 2089175) (lf 2089175)) (lf 3195173)) (node (node (lf 3288670247) (lf 125358687682646) (lf 3288670247) (lf 3288670247)) (node (lf 98530627489893313900199942) (lf 15234875406) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 8117450182627737239578) (lf 66527500738633) (lf 66527500738633)) (lf 3514795))) (node (node (node (lf 1812045835) (lf 17046683653) (lf 1812045835) (lf 1812045835)) (node (lf 8781442908838841073806) (lf 9298167915131978907694) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967695) (lf 1022438074309378108) (lf 131405666967695) (lf 131405666967695)) (node (lf 974931) (lf 7969885260326791331908) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 7516880901) (lf 10403111059) (lf 10403111059)) (node (lf 12416606359) (lf 9371873843126332932172) (lf 12416606359) (lf 12416606359)) (node (lf 66526426882133) (lf 104463000387596) (lf 66526426882133) (lf 66526426882133)) (lf 139104127525053)) (node (node (lf 6241296397) (lf 112162266251316) (lf 6241296397) (lf 6241296397)) (node (lf 103916332548268) (lf 9298194958719975735382) (lf 103916332548268) (lf 103916332548268)) (node (lf 15101272273) (lf 8560117993903508357140) (lf 15101272273) (lf 15101272273)) (lf 3424565)) (node (node (lf 12416589993) (lf 139653278580836) (lf 12416589993) (lf 12416589993)) (node (lf 5436416069) (lf 1022420479572934678) (lf 5436416069) (lf 5436416069)) (node (lf 892971) (lf 101165807632416) (lf 892971) (lf 892971)) (lf 3441009))))) (node (node (node (node (node (lf 155659) (lf 3424627) (lf 155659) (lf 155659)) (node (lf 3959791659) (lf 16643981424) (lf 3959791659) (lf 3959791659)) (node (lf 7047159881) (lf 1044959918186889238) (lf 7047159881) (lf 7047159881)) (node (lf 109412288176133264657432618) (lf 104464342564896) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624254603) (lf 783720902222528556) (lf 13624254603) (lf 13624254603)) (node (lf 3288719405) (lf 9298194936729743179822) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 1022425980218163268) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 120959433146436) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7748434236364146507923) (lf 138547391594580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819259543) (lf 1117004865827668044) (lf 12819259543) (lf 12819259543)) (node (lf 66526426865689) (lf 114358605185036) (lf 66526426865689) (lf 66526426865689)) (lf 1139544861982818492)) (node (node (lf 10478164998020239884300) (lf 125356405981236) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 1564735) (lf 1026943867859796064) (lf 1564735) (lf 1564735)) (node (lf 123709890896033) (lf 103364025614356) (lf 123709890896033) (lf 123709890896033)) (lf 3359035))) (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 8264979109117012951084) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980291) (lf 1022413883174158368) (lf 13758980291) (lf 13758980291)) (node (lf 7584194605) (lf 103365099356196) (lf 7584194605) (lf 7584194605))) (node (node (lf 918828891447050372) (lf 95666437783598) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318457409680) (lf 1135006070466052148) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085573265) (lf 15235514460) (lf 123709085573265) (lf 123709085573265)) (lf 7852564565)) (node (node (lf 1677910037) (lf 1117018059967332359) (lf 1677910037) (lf 1677910037)) (node (lf 1116994424494424216) (lf 1135019264605814860) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1810635) (lf 90169483231246) (lf 1810635) (lf 1810635)) (lf 3383707)) (node (node (lf 12013838499) (lf 139650460008506) (lf 12013838499) (lf 12013838499)) (node (lf 4094107681) (lf 9298276032309361573990) (lf 4094107681) (lf 4094107681)) (node (lf 128108474179749) (lf 96767089967126) (lf 128108474179749) (lf 128108474179749)) (lf 3342663))) (node (node (node (lf 581639) (lf 12080701492) (lf 581639) (lf 581639)) (node (lf 6936768500368374268044) (lf 1135001672419770412) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939107644646129676) (lf 1044959919126413348) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523751535) (lf 108863462883376) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288473615) (lf 1116991671687872519) (lf 3288473615) (lf 3288473615)) (node (lf 29140480991253) (lf 9372062981116543303732) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972369429) (lf 8117234002149041668108) (lf 48933972369429) (lf 48933972369429)) (lf 2039929)) (node (node (lf 14563877013) (lf 98967589650476) (lf 14563877013) (lf 14563877013)) (node (lf 846779546229620890) (lf 1144027563506401358) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 8389369933) (lf 6493947549655459119124) (lf 8389369933) (lf 8389369933)) (lf 3277077)) (node (node (lf 10846892702916925472774) (lf 138552290541646) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 55531042086981) (lf 1022435872064864268) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071984270166999206) (lf 6789140494130157486106) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3424599))) (node (node (node (lf 1253509) (lf 15435874311) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122137102) (lf 1026916379263664174) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695823) (lf 1044959919931719728) (lf 1695823) (lf 1695823)) (node (lf 62129454063665) (lf 108864268189756) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027071633) (lf 112159112429644) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 8486511182484352008250) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384979) (lf 7231862344203410636812) (lf 14564384979) (lf 14564384979)) (lf 1024123)) (node (node (lf 6241345557) (lf 113261375242286) (lf 6241345557) (lf 6241345557)) (node (lf 499757) (lf 139646433362004) (lf 499757) (lf 499757)) (node (lf 53332555800657) (lf 6789140490831622602772) (lf 53332555800657) (lf 53332555800657)) (lf 3260711)) (node (node (lf 7046766629) (lf 139652339056726) (lf 7046766629) (lf 7046766629)) (node (lf 127008023109831) (lf 1022413882368851988) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835915945) (lf 127553684439066) (lf 136904835915945) (lf 136904835915945)) (lf 3359079)))) (node (node (node (node (lf 548883) (lf 3408249) (lf 548883) (lf 548883)) (node (lf 11611234467) (lf 139654620758136) (lf 11611234467) (lf 11611234467)) (node (lf 15638012103) (lf 1022408385213284378) (lf 15638012103) (lf 15638012103)) (node (lf 1941675) (lf 8117459193125526880288) (lf 1941675) (lf 1941675))) (node (node (lf 13624369291) (lf 927836090164428844) (lf 13624369291) (lf 13624369291)) (node (lf 7583703087) (lf 8264979113515059462196) (lf 7583703087) (lf 7583703087)) (node (lf 62127843434569) (lf 1022438074980466758) (lf 62127843434569) (lf 62127843434569)) (node (lf 1859795) (lf 118760544075846) (lf 1859795) (lf 1859795))) (node (node (lf 810731505810817156) (lf 1117010364258517078) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 104465954128022) (lf 8412724216084984234060) (lf 104465954128022) (lf 104465954128022)) (node (lf 136904298930391) (lf 5903624714399380570126) (lf 136904298930391) (lf 136904298930391)) (lf 1720444884832141374)) (node (node (lf 6509830169) (lf 138550545711156) (lf 6509830169) (lf 6509830169)) (node (lf 69823216705583) (lf 9150621011627589025888) (lf 69823216705583) (lf 69823216705583)) (node (lf 843875) (lf 107762072190996) (lf 843875) (lf 843875)) (lf 3522875))) (node (node (node (lf 106501) (lf 3408255) (lf 106501) (lf 106501)) (node (lf 97318390292621) (lf 1144008871808499756) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695947) (lf 1022425977802244128) (lf 1695947) (lf 1695947)) (node (lf 8389501005) (lf 103365233573926) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961448974183116652550) (lf 1116988374025961518) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959857203) (lf 8486511179185817124916) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 7674485122781442850828) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16712114405)) (node (node (lf 2214797333) (lf 1144039658738401380) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665754) (lf 113257214541902) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1663131) (lf 101164599672846) (lf 1663131) (lf 1663131)) (lf 3260681)) (node (node (lf 55528894341157) (lf 123158993305676) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441185969646010400) (lf 1022398488668962828) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 8707908163813707907236) (lf 108861718052886) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3457357))) (node (node (node (lf 1630343) (lf 13691314252) (lf 1630343) (lf 1630343)) (node (lf 8707709974640019669132) (lf 8264952088618760306734) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 1022425978204897318) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927759) (lf 127555160834096) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957261) (lf 1026922978548154426) (lf 5435957261) (lf 5435957261)) (node (lf 33538661720085) (lf 9371864826031473524794) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133264076821) (lf 6493947545257412608012) (lf 51133264076821) (lf 51133264076821)) (lf 13872496543863466033208)) (node (node (lf 7969822190145161576596) (lf 11543412780) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4094124077) (lf 1117010363385823316) (lf 4094124077) (lf 4094124077)) (node (lf 139103322218701) (lf 7674539170375017906196) (lf 139103322218701) (lf 139103322218701)) (lf 3277079)) (node (node (lf 11745419427) (lf 15301640276) (lf 11745419427) (lf 11745419427)) (node (lf 8412634141899923931268) (lf 1022398488803180558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243941) (lf 96767358402586) (lf 62129454243941) (lf 62129454243941)) (lf 3227993))) (node (node (node (lf 1384593) (lf 16643981317) (lf 1384593) (lf 1384593)) (node (lf 97318524477583) (lf 1144009971320127534) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920481182758551566) (lf 1022438074040942648) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13577312605488510795824) (lf 127555966140476) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1543675923) (lf 1117005966212005966) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 8486529196882861523002) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 8117360102938608271372) (lf 119311441649815) (lf 119311441649815)) (lf 14020088513050675347548)) (node (node (lf 2214764557) (lf 125356003328046) (lf 2214764557) (lf 2214764557)) (node (lf 68723570810925) (lf 8486511197877514797142) (lf 68723570810925) (lf 68723570810925)) (node (lf 1585320401323098192) (lf 90169885884436) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3440941)) (node (node (lf 11342766245) (lf 136354475212896) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489772093574) (lf 1022431474555158548) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1049465172316979368) (lf 91270202834976) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3506535)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 12550791339) (lf 8264925065921484406828) (lf 12550791339) (lf 12550791339)) (node (lf 14564335817) (lf 1022425977399590938) (lf 14564335817) (lf 14564335817)) (node (lf 1859787) (lf 114359947362336) (lf 1859787) (lf 1859787))) (node (node (lf 5167751181) (lf 1008900883591462956) (lf 5167751181) (lf 5167751181)) (node (lf 7583703081) (lf 918833285667848244) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192781) (lf 1022438075651555408) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007157) (lf 118761215164496) (lf 2007157) (lf 2007157))) (node (node (lf 98966248267908) (lf 1035951068658057312) (lf 98966248267908) (lf 98966248267908)) (node (lf 1515577) (lf 9371954907919625748556) (lf 1515577) (lf 1515577)) (node (lf 136904298930329) (lf 81373390077966) (lf 136904298930329) (lf 136904298930329)) (lf 17114710206)) (node (node (lf 15033704592) (lf 12482936890) (lf 15033704592) (lf 15033704592)) (node (lf 139650796044462) (lf 9372081019704308629600) (lf 139650796044462) (lf 139650796044462)) (node (lf 1859747) (lf 114359142055956) (lf 1859747) (lf 1859747)) (lf 3473729))) (node (node (node (lf 1155205) (lf 3539327) (lf 1155205) (lf 1155205)) (node (lf 103915728511141) (lf 8412724198492798189612) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 1044959918857977888) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 118758396592166) (lf 15906676941) (lf 15906676941))) (node (node (lf 783705509597364358) (lf 98964972666932) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148170915) (lf 8486529193584326639668) (lf 12148170915) (lf 12148170915)) (node (lf 1008921229187940496) (lf 5903624713299868942348) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16443547829)) (node (node (lf 5972959257) (lf 1117019160351539302) (lf 5972959257) (lf 5972959257)) (node (lf 105016045559963) (lf 8412724217184495861838) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725987057749) (lf 108861181181966) (lf 68725987057749) (lf 68725987057749)) (lf 3326221)) (node (node (lf 99517413531813) (lf 138552156323916) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624713411) (lf 1022407284762116108) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 120956346138646) (lf 57731273252903) (lf 57731273252903)) (lf 3457359))) (node (node (node (lf 598033) (lf 14362402902) (lf 598033) (lf 598033)) (node (lf 34637904994343) (lf 837765195719196718) (lf 34637904994343) (lf 34637904994343)) (node (lf 121509793800333) (lf 15235072038) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449731119) (lf 114361557975096) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956877) (lf 1135009369605242938) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593222676) (lf 9150512904345811009594) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632852) (lf 84671790792716) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905641238713)) (node (node (lf 12550627467) (lf 126455380754476) (lf 12550627467) (lf 12550627467)) (node (lf 4094124085) (lf 125351842578516) (lf 4094124085) (lf 4094124085)) (node (lf 2089185) (lf 6789122476433113088020) (lf 2089185) (lf 2089185)) (lf 3391773)) (node (node (lf 8486285992611741450374) (lf 16912449620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 1022431474152505358) (lf 1630279) (lf 1630279)) (node (lf 62129454243913) (lf 103364428267546) (lf 62129454243913) (lf 62129454243913)) (lf 3408225))) (node (node (node (lf 1646761) (lf 16912523388) (lf 1646761) (lf 1646761)) (node (lf 131404458746023) (lf 8412724199592309817390) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912858267791) (lf 1022425979681292348) (lf 114912858267791) (lf 114912858267791)) (node (lf 958563) (lf 120959030493246) (lf 958563) (lf 958563))) (node (node (lf 10403094675) (lf 123154362794068) (lf 10403094675) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 8265069198701746569292) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 972895731106496662) (lf 8117414146134136815628) (lf 972895731106496662) (lf 972895731106496662)) (lf 114852565098911132447113276)) (node (node (lf 6241394701) (lf 138550143057966) (lf 6241394701) (lf 6241394701)) (node (lf 139100906021045) (lf 8486529212276024311894) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101305049) (lf 96766955749396) (lf 15101305049) (lf 15101305049)) (lf 3457327)) (node (node (lf 11879653541) (lf 15301738596) (lf 11879653541) (lf 11879653541)) (node (lf 5436416071) (lf 15234924564) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 8117360113933724549152) (lf 909421) (lf 909421)) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 8264952087519248678956) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 1044959918455324698) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 127554087092256) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835723) (lf 1116987274514333740) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524526737) (lf 927840484922605620) (lf 97318524526737) (lf 97318524526737)) (node (lf 101553310987325458780586000) (lf 1044959922616074328) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121131061) (lf 127557845188696) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429659287) (lf 1035953267681312868) (lf 14429659287) (lf 14429659287)) (node (lf 11511308765289616048152) (lf 1035940071998275660) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1117012018962432152) (lf 6493974567954688507918) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3416479)) (node (node (lf 2885984291) (lf 126456320278586) (lf 2885984291) (lf 2885984291)) (node (lf 4228325425) (lf 9298276031209849946212) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076773038304280612) (lf 127553281785876) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162439))) (node (node (node (lf 1105927) (lf 11678031918) (lf 1105927) (lf 1105927)) (node (lf 130304007577741) (lf 1026915280557473836) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132727140365) (lf 1022418281489170468) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906480301) (lf 7969840213335401267248) (lf 15906480301) (lf 15906480301))) (node (node (lf 927837190347636870) (lf 1026919677798285319) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1466515) (lf 9371972909123995729972) (lf 1466515) (lf 1466515)) (node (lf 14430134419) (lf 7010429357724455305228) (lf 14430134419) (lf 14430134419)) (lf 8121147479)) (node (node (lf 12416393367) (lf 1144040757645852679) (lf 12416393367) (lf 12416393367)) (node (lf 105015911211163) (lf 9150611994532729618510) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389402717) (lf 5903633724897170210836) (lf 8389402717) (lf 8389402717)) (lf 3260687)) (node (node (lf 8412490009117514285188) (lf 123159127523406) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8338874188302428700867) (lf 1022420478901846028) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777063) (lf 7010483408616565243930) (lf 131407277777063) (lf 131407277777063)) (lf 3391829))) (node (node (node (lf 1253511) (lf 15301910628) (lf 1253511) (lf 1253511)) (node (lf 91276186993368266130636814) (lf 8265069182209072152622) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707800064226900869260) (lf 1022425978875985968) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718415) (lf 7969849227131725791292) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805715085) (lf 1026932874152804428) (lf 10805715085) (lf 10805715085)) (node (lf 103915996995733) (lf 8412679170193105797178) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106488855) (lf 7305631306099873546252) (lf 48934106488855) (lf 48934106488855)) (lf 136905574121656)) (node (node (lf 4093911067) (lf 139649520484396) (lf 4093911067) (lf 4093911067)) (node (lf 8389107771) (lf 126451354222676) (lf 8389107771) (lf 8389107771)) (node (lf 2089167) (lf 7674566191972782178324) (lf 2089167) (lf 2089167)) (lf 3309861)) (node (node (lf 3825541159) (lf 126458199326806) (lf 3825541159) (lf 3825541159)) (node (lf 98531217785703672605851654) (lf 1022399588717477908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738601) (lf 8117504225823265783834) (lf 66527500738601) (lf 66527500738601)) (lf 3375461))) (node (node (node (lf 1812062219) (lf 17046741118) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715651726) (lf 9371954891426951331886) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13893198023) (lf 1044959920737026108) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 108864805060676) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 8926396500) (lf 12013723795) (lf 12013723795)) (node (lf 12819308711) (lf 963882476215369804) (lf 12819308711) (lf 12819308711)) (node (lf 66526963769431) (lf 8117450174931155845132) (lf 66526963769431) (lf 66526963769431)) (lf 139104597410012)) (node (node (lf 6241624085) (lf 113261777895476) (lf 6241624085) (lf 6241624085)) (node (lf 138551150198964) (lf 9371981935014948159574) (lf 138551150198964) (lf 138551150198964)) (node (lf 15101272225) (lf 101165002326036) (lf 15101272225) (lf 15101272225)) (lf 3473717)) (node (node (lf 15637815465) (lf 15435956326) (lf 15637815465) (lf 15637815465)) (node (lf 5973286981) (lf 1022425977131155478) (lf 5973286981) (lf 5973286981)) (node (lf 909411) (lf 7674692299359418548256) (lf 909411) (lf 909411)) (lf 3457393))))) (node (node (node (node (node (lf 286731) (lf 3539315) (lf 286731) (lf 286731)) (node (lf 3959808043) (lf 16912449648) (lf 3959808043) (lf 3959808043)) (node (lf 13490512069) (lf 15234940950) (lf 13490512069) (lf 13490512069)) (node (lf 1958125) (lf 107762877497376) (lf 1958125) (lf 1958125))) (node (node (lf 10403045515) (lf 810742499852582956) (lf 10403045515) (lf 10403045515)) (node (lf 62125695688749) (lf 1135002771931398190) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750412365) (lf 15235317828) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007267) (lf 127556503011396) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 1026938371845161046) (lf 1220629) (lf 1220629)) (node (lf 12013854871) (lf 1144026463994544204) (lf 12013854871) (lf 12013854871)) (node (lf 103971162662587912732344344) (lf 118756651761676) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 2089087)) (node (node (lf 1318945) (lf 126455917625396) (lf 1318945) (lf 1318945)) (node (lf 4228341807) (lf 9298185957018279116896) (lf 4228341807) (lf 4228341807)) (node (lf 123709622460577) (lf 8117423157731438084116) (lf 123709622460577) (lf 123709622460577)) (lf 3391803))) (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 90673421238057828838834188) (lf 8265060173910305767468) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679563) (lf 1022418281220735008) (lf 1679563) (lf 1679563)) (node (lf 8389501029) (lf 127554355527716) (lf 8389501029) (lf 8389501029))) (node (node (lf 918828891648401540) (lf 1026916381478387758) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318457376912) (lf 1144013269855010868) (lf 97318457376912) (lf 97318457376912)) (node (lf 123709085556937) (lf 15571116136) (lf 123709085556937) (lf 123709085556937)) (lf 7852564533)) (node (node (lf 2214797335) (lf 1117018060974129252) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 1144026463994773580) (lf 1531963) (lf 1531963)) (node (lf 1810587) (lf 91268994875406) (lf 1810587) (lf 1810587)) (lf 3178761)) (node (node (lf 8338730055520019054755) (lf 113263388508236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4094042145) (lf 9372063008604333998182) (lf 4094042145) (lf 4094042145)) (node (lf 134705543946405) (lf 101165136543766) (lf 134705543946405) (lf 134705543946405)) (lf 3195211))) (node (node (node (lf 1171591) (lf 12483338298) (lf 1171591) (lf 1171591)) (node (lf 8707709976289488486564) (lf 1144008871808729132) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082829) (lf 15235055652) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211023) (lf 114361021104176) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957263) (lf 1135006071070359604) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286629) (lf 7600977394952135344186) (lf 33538930286629) (lf 33538930286629)) (node (lf 51132995625029) (lf 81373255860236) (lf 51132995625029) (lf 51132995625029)) (lf 66527500640313)) (node (node (lf 12416458905) (lf 102266124582956) (lf 12416458905) (lf 12416458905)) (node (lf 855786745484361882) (lf 1026938369496236116) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305037) (lf 6936669407425293664276) (lf 15101305037) (lf 15101305037)) (lf 3162391)) (node (node (lf 88859811084653856798556166) (lf 139651802185806) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926090784102505085681668) (lf 1022438071088152588) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1044962122311188646) (lf 90170288537626) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3490135))) (node (node (node (lf 1384581) (lf 15436144742) (lf 1384581) (lf 1384581)) (node (lf 105015240155307) (lf 1035923578652622894) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535523139599) (lf 15235153968) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577312605488510992464) (lf 114361826410556) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14027202705) (lf 1117004866700378188) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025301) (lf 1008908578629353530) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 90169349013516) (lf 119311441748119) (lf 119311441748119)) (lf 1040507)) (node (node (lf 4093861901) (lf 11677630510) (lf 4093861901) (lf 4093861901)) (node (lf 8389107757) (lf 1135043453861691476) (lf 8389107757) (lf 8389107757)) (node (lf 53332555800609) (lf 6936714443421567451156) (lf 53332555800609) (lf 53332555800609)) (lf 3309863)) (node (node (lf 3825606697) (lf 125359358771296) (lf 3825606697) (lf 3825606697)) (node (lf 7896134315035445444742) (lf 1022418280415428628) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835899561) (lf 6493992592248802672672) (lf 136904835899561) (lf 136904835899561)) (lf 3408231)))) (node (node (node (node (lf 548899) (lf 3424633) (lf 548899) (lf 548899)) (node (lf 12550774955) (lf 139654889193596) (lf 12550774955) (lf 12550774955)) (node (lf 14027399365) (lf 1022413882771505178) (lf 14027399365) (lf 14027399365)) (node (lf 1958115) (lf 108862389141536) (lf 1958115) (lf 1958115))) (node (node (lf 7453250302387237781643) (lf 94566926155820) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688721) (lf 8412553066105004310580) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192783) (lf 1044959921408114758) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859763) (lf 120959567364166) (lf 1859763) (lf 1859763))) (node (node (lf 83572884127876) (lf 1135024762163740677) (lf 83572884127876) (lf 83572884127876)) (node (lf 101167016493206) (lf 1008918474234003532) (lf 101167016493206) (lf 101167016493206)) (node (lf 136903762043081) (lf 6051198666989325418510) (lf 136903762043081) (lf 136903762043081)) (lf 1720444884832075838)) (node (node (lf 10805772432) (lf 139650057355316) (lf 10805772432) (lf 10805772432)) (node (lf 12819325103) (lf 9371981940512506298464) (lf 12819325103) (lf 12819325103)) (node (lf 1876195) (lf 8117459186528457113620) (lf 1876195) (lf 1876195)) (lf 3350935))) (node (node (node (lf 172037) (lf 3441023) (lf 172037) (lf 172037)) (node (lf 103915460059301) (lf 8265105209906579554348) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893197963) (lf 1022431475360464928) (lf 13893197963) (lf 13893197963)) (node (lf 8389500973) (lf 104464745218086) (lf 8389500973) (lf 8389500973))) (node (node (lf 9961593089371192508422) (lf 837768495663366196) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3557187603) (lf 1008905280094470196) (lf 3557187603) (lf 3557187603)) (node (lf 941365585509941392) (lf 8117206980551277395980) (lf 941365585509941392) (lf 941365585509941392)) (lf 16712114357)) (node (node (lf 3825410069) (lf 126452763590758) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550600218) (lf 1135020364117213262) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 120960373571738) (lf 103363622961166) (lf 120960373571738) (lf 120960373571738)) (lf 3293449)) (node (node (lf 88253503491431971867082756) (lf 125358016593996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1441185969645944864) (lf 1022399588180606988) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 9003056068993060733092) (lf 8117504223624242528278) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3490125))) (node (node (node (lf 139271) (lf 13825531982) (lf 139271) (lf 139271)) (node (lf 8707709976289488437388) (lf 8412526041208705155118) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960662733) (lf 1022435873809694758) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449927727) (lf 103366441533496) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288604689) (lf 1035930177802911802) (lf 3288604689) (lf 3288604689)) (node (lf 93091568025198314593337380) (lf 8265069188806141919290) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 6936669403027247153164) (lf 48933972254741) (lf 48933972254741)) (lf 113643491687329514818043960)) (node (node (lf 1269787) (lf 117659287601196) (lf 1269787) (lf 1269787)) (node (lf 499771) (lf 1135024762163740756) (lf 499771) (lf 499771)) (node (lf 138553499295948) (lf 8117261028144852451348) (lf 138553499295948) (lf 138553499295948)) (lf 3293463)) (node (node (lf 127005338427555) (lf 15435874388) (lf 127005338427555) (lf 127005338427555)) (node (lf 1026930679425286276) (lf 1022401787338113038) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500755045) (lf 101165404979226) (lf 66527500755045) (lf 66527500755045)) (lf 3277145))) (node (node (node (lf 1646737) (lf 16644087928) (lf 1646737) (lf 1646737)) (node (lf 105015240155279) (lf 8265105211006091182126) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448523) (lf 12348842040) (lf 14027448523) (lf 14027448523)) (node (lf 13577312605488242360368) (lf 108864402407486) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1812111379) (lf 1144027563506122759) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759972) (lf 1026922977138868282) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134423) (lf 96766418878476) (lf 14430134423) (lf 14430134423)) (lf 14020088513050675347516)) (node (node (lf 4093911061) (lf 126455514972206) (lf 4093911061) (lf 4093911061)) (node (lf 8389107765) (lf 1008923971792142422) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401323098144) (lf 91269397528596) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3457325)) (node (node (lf 11879653543) (lf 138553498501216) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489704943750) (lf 1022435872601735188) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150634525732254580904) (lf 6789194540624220913696) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3309929)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 9150368781461153497132) (lf 11745452171) (lf 11745452171)) (node (lf 15638077641) (lf 1022431474957811738) (lf 15638077641) (lf 15638077641)) (node (lf 1859755) (lf 8117540257918819696672) (lf 1859755) (lf 1859755))) (node (node (lf 81000834017446539126980612) (lf 1026915281966759980) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703057) (lf 8265060178308352278580) (lf 7583703057) (lf 7583703057)) (node (lf 62127843418129) (lf 1044959922079203408) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389599349) (lf 120960238452816) (lf 8389599349) (lf 8389599349))) (node (node (lf 1237015) (lf 1135030260326170720) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 8486529206778466173004) (lf 3825639465) (lf 3825639465)) (node (lf 1117015867454570696) (lf 7305586271203111387150) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3162371)) (node (node (lf 123156108083344) (lf 117660227125306) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228358201) (lf 9298194966416557129828) (lf 4228358201) (lf 4228358201)) (node (lf 1876069) (lf 118757188632596) (lf 1876069) (lf 1876069)) (lf 3522881))) (node (node (node (lf 1220741) (lf 98965106622469) (lf 1220741) (lf 1220741)) (node (lf 97318390243469) (lf 1008900882047959084) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 15235022880) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676909) (lf 6936804530807277813808) (lf 15906676909) (lf 15906676909))) (node (node (lf 927820697673220230) (lf 98961684070407) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12148170899) (lf 1026919678603984948) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 6051198665889813790732) (lf 5839167571) (lf 5839167571)) (lf 1135043461982748852)) (node (node (lf 5973155865) (lf 1117019160485757030) (lf 5973155865) (lf 5973155865)) (node (lf 103916399648939) (lf 1008919573745631310) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321749) (lf 114358739402766) (lf 6510321749) (lf 6510321749)) (lf 3162383)) (node (node (lf 125905692598437) (lf 139651667968076) (lf 125905692598437) (lf 125905692598437)) (node (lf 14161584323) (lf 1022408384273760268) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 127553416003606) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490127))) (node (node (node (lf 598057) (lf 15033171973) (lf 598057) (lf 598057)) (node (lf 26941189316623) (lf 8265060175009817395246) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629901) (lf 1022418282294476848) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718439) (lf 118759604551736) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715087) (lf 927853682484691020) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447603) (lf 9371873833230728282170) (lf 103916265447603) (lf 103916265447603)) (node (lf 102762974708232082422267924) (lf 6493974566855176880140) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 136905641107641)) (node (node (lf 102264984453258) (lf 11543642156) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570860085) (lf 1117018059967332436) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101255887) (lf 6936696429023057936404) (lf 15101255887) (lf 15101255887)) (lf 3490077)) (node (node (lf 1384489) (lf 17046683732) (lf 1384489) (lf 1384489)) (node (lf 47834058006599) (lf 1022438071222370318) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642341) (lf 8117423161029972967450) (lf 66528037642341) (lf 66528037642341)) (lf 3473761))) (node (node (node (lf 7379454317793767374980) (lf 16912449543) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7010555477762724118670) (lf 8486511175887282241582) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040730831) (lf 1022431477239513148) (lf 16040730831) (lf 16040730831)) (node (lf 958515) (lf 127556100358206) (lf 958515) (lf 958515))) (node (node (lf 12013707411) (lf 125353251864660) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 8412643151291691417676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 103363488743436) (lf 1777753) (lf 1777753)) (lf 14020088509751603462204)) (node (node (lf 6241624097) (lf 139649654702126) (lf 6241624097) (lf 6241624097)) (node (lf 139100906021037) (lf 9298185951520720978006) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101305041) (lf 6936804515414115024916) (lf 15101305041) (lf 15101305041)) (lf 3309873)) (node (node (lf 12416524453) (lf 136354743648356) (lf 12416524453) (lf 12416524453)) (node (lf 5973286983) (lf 1022405086409916438) (lf 5973286983) (lf 5973286983)) (node (lf 893027) (lf 96767761055776) (lf 893027) (lf 893027)) (lf 3375473)))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 810742498443296812) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214667) (lf 15234973722) (lf 5302214667) (lf 5302214667)) (node (lf 7584194661) (lf 96768029491236) (lf 7584194661) (lf 7584194661))) (node (node (lf 112711552868493) (lf 1135001673023848492) (lf 112711552868493) (lf 112711552868493)) (node (lf 797232803100295312) (lf 8265069185507607035956) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 101553901283135817486237712) (lf 14496325720) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389566565) (lf 127558113624156) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429642899) (lf 125353251962980) (lf 14429642899) (lf 14429642899)) (node (lf 16711622837) (lf 9150621000632472748108) (lf 16711622837) (lf 16711622837)) (node (lf 9150593986187843141784) (lf 7674566188674247294990) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3449251)) (node (node (lf 3422855203) (lf 12483166266) (lf 3422855203) (lf 3422855203)) (node (lf 4228325409) (lf 9372063007504822370404) (lf 4228325409) (lf 4228325409)) (node (lf 107598678076771388835266596) (lf 84672461881366) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211591))) (node (node (node (lf 122887) (lf 11678048302) (lf 122887) (lf 122887)) (node (lf 103915460010125) (lf 9371972904725949218860) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132458639373) (lf 1022420480512458788) (lf 51132458639373) (lf 51132458639373)) (node (lf 1135037413527748780) (lf 103365904662576) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1187857) (lf 1035926879268028468) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 1035926877858742324) (lf 12550824099) (lf 12550824099)) (node (lf 1728707) (lf 7231790286609372577804) (lf 1728707) (lf 1728707)) (lf 8523800679)) (node (node (lf 14563877015) (lf 138547391594608) (lf 14563877015) (lf 14563877015)) (node (lf 855787295844221098) (lf 9371972923417646891086) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 68725718556749) (lf 6789077440436839301140) (lf 68725718556749) (lf 68725718556749)) (lf 3293455)) (node (node (lf 8412526037914533249156) (lf 126457662455886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 1022421578413490188) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 7674566195271317061658) (lf 128108608413863) (lf 128108608413863)) (lf 3424597))) (node (node (node (lf 1384583) (lf 15301927012) (lf 1384583) (lf 1384583)) (node (lf 91277957943850287122169894) (lf 8486430111093989425198) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132620) (lf 1022431476434206768) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718383) (lf 104466221613116) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879456909) (lf 1026932874287022156) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447589) (lf 9150548933142830039098) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104419557713788998) (lf 7674566187574735667212) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 136905573990584)) (node (node (lf 6241394715) (lf 98967723868206) (lf 6241394715) (lf 6241394715)) (node (lf 4094074925) (lf 1117019159478976596) (lf 4094074925) (lf 4094074925)) (node (lf 17114521807) (lf 7969714097152671875092) (lf 17114521807) (lf 17114521807)) (lf 3162407)) (node (node (lf 7046766631) (lf 14362214486) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 1022401787740766228) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487591464) (lf 114359544709146) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3391845))) (node (node (node (lf 9597722763) (lf 17046683655) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 1026916380069101614) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040714439) (lf 15235252284) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 8117504248913009967172) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 7516880903) (lf 14161207443) (lf 14161207443)) (node (lf 12819308695) (lf 1008918473160163404) (lf 12819308695) (lf 12819308695)) (node (lf 66526963769429) (lf 107761535320076) (lf 66526963769429) (lf 66526963769429)) (lf 139104597409980)) (node (node (lf 6241624077) (lf 12080283700) (lf 6241624077) (lf 6241624077)) (node (lf 138551150198956) (lf 1117010363386036310) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101206689) (lf 7674692292762348781588) (lf 15101206689) (lf 15101206689)) (lf 3522869)) (node (node (lf 15637881001) (lf 136354877866086) (lf 15637881001) (lf 15637881001)) (node (lf 7047028805) (lf 1022431474689376278) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 8117414157129253093408) (lf 909355) (lf 909355)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p26863 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x88a7dfc5950c2e06fc1244e2f9a62095c717432386463efa7e8c323023a0c3a7e7cfcb07523f366e6815b19dd3f2e6be81591b9d3f2634486de99f333e46c3816d1c053f1e0a481989f8b102c20883bc9f23144c7c84fc382b205b46694fc1827e04f436f4fbf864201da66dccdb1ab205ec7014ddb8a820f146c58ddb02c233f27dec18b13dd3eee75487dc9eb3081c788c38d1e2120767ac881c9e23194c3c2c6e51e211c9639287849f731a7c31386ef8dca1bba3b7c7ff0edd3ede7128d850596393a7dac16118113ece01b80390d5e3b2a7d8cdb91aa6058466b4eab9d560eb2378c6e50de13ade1038eb6845708ac30d4faf9ac6338c0b08dc29f5b00dc01a80391bd635b40b68ce69e231bbc414cf1110511ed63ff87b49f570e2c1c488a29f53351c6ab815b19753e9e7d28cd902c236ea7d2c15902da333a7d1c72307553cfe3728f3f0ddd3e860e182788edb06b43b64f9f855a0b3a7cec5831e111f8e16787e30ffe1df23b6c6a70b1618ac142820306be167411187e110221db27cdc6af006e00e4158831f05e53e660ec8c529f1f3e3c02c4d67806e00e408483831acd1fa625887908f671fa440887b29f2f1ffc3f14f958c9616da395c8090e5601627bbcf7700b13df602c8f7d035d3e263f08811104109ae13581d49f0f3e247c386de9f271f243a3c8170e8d3e4628a80769f0f051c7c3474390321d0a285c3fd0a153e3e39987289f1b03b408d4f8b8092012c1894a2186c20d9451048059022201434247cd90121f3239bc8170e6d1cce40c87329f1305247c3c0e300ed3e161c2830a9f070d6c1ab88869f03105436d4a8f86c60d445474f7f80b206c47bec75b0e513dee285872d80b21cb43e74f7985c20df27bbc72b10121ee27baceab07553dce0a580769ee304a409b84e09edf12e41dd83e69edb0c4c18580fb027a04827b5cf530a5e186c26084bf042208340154f6983160da46ff4f678cae1c523e2c8110f891ede3ed87b68f1b1e643c647eb8ffe1faa414c8290f0a1c2e373870b0cfa0caa7b2c4b110353d8e334828304f13d8607384b51ebf01d41544f5d9e4e186a7adc193186d3d6640f87d48f6320ac3d84f578d7e192c3844f5581b202da7a9c6150d1a14ba7a8c3d90b6d3d3e2e686689d9f14ec31880951d9d35260af81711a913d360fd83249e670a141d74ea59d460d1475282bf05823cca7a5c72d00b13a8e30c821904363a8a3c1c7d10f053d262df85ee8e4b1c943b447f38c8a1c22302c7f30c093d1e25f802a8e3b1c7440e4f45891219b2387c6e70e1d3d0e10d815506891f66037807303211c861f281948a37194438745178e421f62152c51700e6146a150c2a500da0a82217c62d1e8110ae217842b00553d0637386ed1e7f3c5c79ec6e70d7e192c3854f3b8b2219641f285c89e73108c77946f78d421bda79bc3930e293cd62c8859503a91fc639287f10c093cce219843100553cc6214842500553cbe1bb863b048d3cb614986689e5717342dc4f299e2a20ba793c5930b2a00aa792c6c10e111eb63ff87ac9e47153431c870288871894244841d012a110a790c6691e3f207440f87f89e1f3aa43fb47738c4a3c3c334877310561fda779c63d1de53c763228f1b8dce1c2a78cce051b1205b467d4f179e2220a2301c6e70c053c5640887e89e1f080c143825e8e23037c153460384060e2c142846d8e223c3c12f42538bf6180c336825308d91c2637387089e27081c146825e9e2320ac40d47758ffe1dd2787c7750ffe20c2396c7f50e593c3615e869301fe0c32785c3b307d10bde01c81ed034606fa176c2ed0d160bda784c0e30331028601a8239014103de07c80f70d253c1e159833e9e0b0ac41864f03806e1abc08a4e1189ca1a4a705ce091c160fd47084e0987ee10047044f01806e050c03b4eff8b22170430d4efd834606f277dc04b041608340ea4ef983de07b41234ef78c6a17b223ec47d07720f9a750cea11dea0fb41f584730766116277ac40708121162750c47d1d413bce107861a9de31964777c4230c353bb602581f100ed043607a810c8003001c00081e3035d3bae296861a9dd303d40a1810c9dcf082c31e84270c353b960a3818e9dc738743328e149dc308e41544edf847e3b5a76eced7014618f41234edb866a055a76cc0dd031d3b5e01a80a08eb720643ad479d828e065a1b5c8170f39089e0d6836b044d3b5631986b10dfd1c7e20b80768bef17dc37a881b0e4a1e14401832b0c021a122fbc5f70bf61a14195880510221e22222c0f30225089e2a083c50d4a02542c5859f0fc21c7c3b687ab044e180c2224ed380d61462768c4b709f2137a258c82b0f0912ae255806f09613b3e243841d08853b3624385709d4f0a1475342278c62089a765c2b305e915b627c856c8b53163c2d44ec9884e14ba763c639084e1c14762c6890a5d1e5e41a83af0e471c8c3cb4ec388221b6a760c2b90d253afe75487d29d7b1a8c317836d0ddd3aee15c833e9d7320b43c3c81f0f0d089e04a82269d6f0ab41954eb585723ace10a833e9d631a7418d86cc9d5f0ecc20386ad079d3ab6142865307160eac3858eab8f223aa641588289d4f062c1b283ae9d4b14bc34883449d4714bc25f84c1005506562c8865b03a617220c9c19300d60652750c3b907dd17ae0358071055117a62f480750bd5) (q (ReplayFast.packedGroup 6 0xd1284ec76b0f25426e08482d0a133149c842509783ca3d2a84ac6970de1421615c8391210a421a849c2b907220d022cfc6290b3d0cb6156834b0659424603582a6a11f0e3c10a834696ff1ae43864b4ba11e2d2c27f8b7ea11f13f427c8b62a11b18ec1bb86fea117074c18950898c5a1bca7f6c0fb02412b4e18f8fec95972b4c2438acaa10f0e4438a50858c260d1a841c63b0dfd41ae357906aa1031ae482d507f80d6043a83bc6a920ed11b6329846ca0ef41dc551507d8566041c18a82f0a0f719641f285c2a0f306b4353859ca0ef1a9455b50758ca61c3a7f6c2b11fd941ce35086f0a0e31acc37f4f378cbe3cda837c6ab0dbd41b615d81d4a0d70c7c36f427d841609f2834c6b50d25419e105861a947b189c3178a3c8b3f0f142cf506583720bd2831ca99090e2a82830c3390d25417682e8e04a0bf0da4700505d866a370a7f8c6b51fe1416e3768f170e191ef63de882ca0b318d435a85a8a0af01fc01550558c5e1bb2541c653150540463519010a0a713ec2705051837216aa827c5cb0b8941361b786a30de1412e397881aa0931cac39d504780ea01c429045398d2e14e27aec15502a60cf47ae504580de065a821c2b305e10906120861aa01f12dc8075041837240fe31b85b0a07b18d41e7503b869a081419750398cc2186a81bc6c109f21c3475f856ea06b104428f433f841e0cfa819c2b30d2540c635084f90de220742b7449f9eee127a817c6270d3e1bb2816c20f1e0d40ae0418ed68fa71f4c2b75029876e0f2a813c62f06ce1bba812cf170e111f5627e856e8fa71f543e9871d1d521bb42fa8708a047172c1ea85c2a0433c5c377501f834a06ea26cc10906de136437a87c1104940761d983e6a03715347f350198cae102c20c85c2a02f17242e181f30be5405670a8e0f08d2348a809c75f079140461b786f4a01f13ec26f500d8c661ac437e500b8816103436d5009901e1b243d0c7a11015401e20c8e8ca00b386470784dd1b45400e18a82eea003021c05a4fff8d563da420c86de9ffb1c744064ffb829614827fcc1ff0bd93fde34c85cf0d953fd60a181109fe703dc0884eb78c523ada7f8c1b905dd36ae6d584dd1ce53fbe1e28e849fdb1abc1784feb8e8e1c6a7f4c6b10b513b6e03885110dc63b6c36f4fe78c721bf27f2c0871ea93f8e04380b68a7314e47ecc62d0dd93f0e31c854b0df93efe103835d0dea3d941974fa581b602ea7cac6390dfd3e3607281909edb13a428f456d8a6a15b27b4c6ab0db93d460fe85ec9dc31a6c27f86c89dbb07f476dc6ad0bd93ade1e2859a9d5b036405d4ea187660faa6b3c4fb0d9120ae1618d6684a71954129446d8dce11b22fbc6e50bed207e2c78fbe90333e2c7b64773850e1dca40bc0351db920463738eac901f1b0c7a848098a7a3da2301c6530c05201e0268ea0900716347ec47ff82e23f0a3fec16f1f491fd63748eb68fdf01047c647e58b1a3e52135c04b04d51f860408eda8fbf037c770432f8dd20cba2cdc58b0b3516de2c685b6836300c40d841af806206ba1e4c03307910f1e01983c6812f00b404b411b8082046a08cc0410231042e017810a815b00fc05640af807e02ba0e3c043038d072602181c8838b010c0e241cb8086072a1eec04507b90f7e02283de87b701141ed43e1808a0f82386c6e70e1916e62c685b88ed7207c3b54755903e1d523dec81f0f791f6e40f87de8e5f20ac39747a190561f923b2c7f50ec91cf63fa873c8f331fd43d0476390121d8a3a5c8090e951dfe3cc877e8ee31e643b847c78fb61f1a3e0c7db0f811ebe3ed87ae8eaf1f6c3ab46058ffe18123e8c7ff0ff91efe408880e8ef720443bd47bb90221efa3d3c8110fc11e3e3c787ba8f4b1e3c3d2479b8fa21fba3bbc7d10eed1d9e3e887668ebb1f443ae44219032108238cc8190e311d7e40c879a8ea720643a94717902e1c5a398c8170ebd1a1640386848e5f200c34244218f4e108202cc73100b11ca639780588e4f1ca402c471b8e4e0162008c71b00211c6638c80109e57190c2c68f2a8a371b9c28d432b8dd20caa196c6e906591bb637286ec8deb1b9437a46f38dca1bca2cec58b0b39167e2c5859e844f18c41134fc58b263f127aac0471ea93dbe0268f6e8143037c0504f0b809a3c2a797c20f1e5d3f863288f2488fb013423e4efd83da3bf2774c0371dd1043601b810c9fbf020476f41d5809607521f5c04d07d50fbe02683ee87d301341f443e7809a0f9a1f6c04d07d906f601c81bc9d8f152c76340a5806a0292051c0350145069e2ca81a6877b164c1de4113806e044a087c037021d02e602380b8817b011c05e45c98b221722222c0370889048602481208177011c05d40b5808e02d205bc047016d029e01a80a6822300dc0884115806e04522d5c58f0b5516be2c785ae8b8f16442e345c58b2217122e1c5910b8506ee01c81ba838300e40e041bf807206fa1e6c03b07990f2e01d83ca87a300ec1e843cf80760f3a1e9c03b07a53af63728ebc8b5b163c2d645b18b1e16c279ac04b1e693abe01d8eae8e2f1c5c0084fdd9c9a39243638e38948b291450cc28d05262862522ca87050a2912545ca8b051a2ea21ddc3eb0b260eec34944bb8c2e086c10c8693097612f40154fdb9c02399c2b58e689fb3192c2dc4fd78d0e1b6a7eac047009609ea7e9c62b035a) (ReplayFast.packedGroup 6 0x8e430786171faa02cc31d83790326468c8cc429b8c2e18ec8cd829b03ee0922805c70706ee0e52059c6870c761bf4383837706f2018403480731ffe402c7c082ff234a1b6c28781150ac2183c30a868d0d1e120c2938395020a02cc79351a586f201d47ff82ff0b1e16540df8f81201601bc343863b0dfa1c1c1bb860f0c2a1a3430b86d909ea4694241839504de02cc2a580a30491469638385609f031a1c20b8f80a0171a1c80551a38b1e165417e8321037e468c14e88590645468e3078617049209ec01a80d5064546860fb81bea3371a1c36f919b1ed1467e6138c2105962f828cec3771331466e03681fd1f8e466661b8c710752319a761c9030f3932164f6919913e2163c2c885930d0e279c8bd855b0aba26b476183ef13960f14642519993e216444f4855b0aba27641ec89bca0a33074651817102ea2fcc5e48f4981ea02047934f0d8b1e1644492c07300e217b2481c06d01c6037440f48c581ce12ca45bc6b10e091cb632286b91e35169e35a905085d701041758d1889e31cb428344ed85960c1e0888d1485d7010c69380451a6a0c1c1808d2d09e21abc35a84ed1a72169c20684071a760bac69945a78d6a1abc0218d27008a34d445e8d33124a34ec175c6c7118a240c69284cf05d63452276c13f09da102c28e44f18086349c1808d2d060e011469a84451a2a169c69c813f09da102c28e8eaf0d5a1b4c69982f709e234ea2d3c4451a2a010c69383011a5a0c1c0228d35116e133c69984070b4d22de0218d27116e0b2c69282f70b461ab469d86c71205169e2228d15060e011469a8eaf076622f42d085a71a7524960f98f48918b1b1c2cc8924917b0ecc1e745a7860e010c69383011a5a1b1c48188c5099e0b2c6998d250b4e0f3a278cd250596166445e4307a332348c09d80431a4e011469a8bdb06120c1c1808f0d09e204828ccc0431a4e0c241808d31073e34b2278c4f10d25465e2df86daa32b068c0dd519385720c328c8c63d0499454e34c9152a31f038c7e35147a28e202a8c6c1f70381462e355908ca0e30dd48385189a0421c228c3c39f0d99203e2c6880ea30b04ec0904ea38d22148c2958ea3068d460e38e9100a303409c78f8f2ca2ff1bb47fe86c88bab07942ea517d9e4e3b028bdc6ab1f854026323858d0ba640228bcc1b322b545de2958ea4a2eb175c3644ef18b223bc28b9c5cd0c863cb28a8d1510d9145c615082931c7d45be78d85ff065513163bd87bf100a0b4426286cca2db1b2c8b5c7bf0ff545a614982229f3f0c6c7cf4f2d8c4a3cb28b3c6c709a53b0e1e984131d85459620983d2a2c719141c490dca2c3178437048018fd20eaa3d7c7af1001457e102832aa2bb172c1418668a27f191435c85d7227e3c6a801c831105e3e5c3df859d0d9606a4801514da29a20c28adc2b31d960bbc0a1810ea2b318841b486f2a2af1f6c3fc50cfa19e20ba8aac5d70b3a454436551538bae166a8a8c7db10193e360a48f8ca29f17342cd514d8fa219a28a5c1171e09452618f8f04a28f3aa438451458d460d5c37751439e1e1c228a0c1450a31414631b9050a27f3c3c333513d8a6a44ee35086ec81fb03f409f812109ce0c1489c40fd81fa03fc89cc6d30d2544ae07b912aa26f03fc07e8692816b01fc06a8ed70146438405a91118846198488851358cb609e2899c0d7031d44c6076810aa25f181c308845c88c717242f6445b88c6182c22d512d88ae112430d512b8282043a77bc731038a094405a4eef881a16fc77b8eef07d144a63d28750a24f133c1d883c68bb31ca43bb82988bab010c018819b0baa071c39887590e3617640d851258be201c428f5123a1221462890c06b0a3d447e22884b4a23b0384259511b80ea01c428c509180e2424288cc1190016071288bc2a703f607f43715115881a0fb2889c6070c22117a888c63d20cd443e2b181929eff1e441d645d5806217542e68f7ea21b1d1c3f7510b80ea01b4259510981e6043a883c0dd1f8d4416858810f0a421abc07b4f218c423c82881c0e7096601d415351018c421a8c1b186eea1ff0ac418550fd8cb6074c2e250fb8c761acc38250f9888e114c30d50f783c600c402081291e9543d64b589eb050e2542879c1010d2543c61588692834b06940df50ef81ea043a876c2fb0d2543ae2d283cea1d3020405150e787663a842f083cea1cb0ecc1e550e3857a00aa860d0c10e75438603f80d5016d1c2e75484b10e151e4e3c987910f0e3aa438550df8d1e0c3a86ec6e921b2436e302878b10621c2a86cc6790d02435e78d90d59d720caa869c1f5037d3c8679086ec885710ac85150d183ee06f2867c7bf0d954336512836715d1432e397880aa13b42741d550c98cfa0caa863c0c5018637ca862c14305c20c92861c07d015d347606880c71a3943063a581189ad300bc01980311ad1072e0ed81ca9917100464b4c4f9916313c2da8c9ca17f09bc05a4ac5a17e2b143548b68a17f1a6c34e8aa689b31a8c26c50bd80fe02d2750c4071d4142ee3df882ea173066c0d750b7846e06f285ac03b006a117275fc70f1d7e15c2859c361075942be10790af211942c60a28114a08b05248228518a15f1a2c1a250ad9e2e1bca847c2b9211d42ae1608344a1533c5c37850a7896e1352852c0dd014d428e32c861aa143194c78d509f8d660dd415986ff0c1a))) (q (q (ReplayFast.packedGroup 6 0xc3a952c5f50bf6435a951c4190a413dce0fd8f72a537050c94d52a18802034c38d529f81c2029a945c34b25154a76204847307d94a6e8ff923aa53301d403782a68b571ab42d5529781b611e47f152958cc2120a949c5a5037d4a4606f9272a51f038422890e8876b0ed41e5471f83fa1c7a045c08d0116186a92ec0e124b94a3615a802aa5170ab490f877905a1110620e8440a5130a4c8138f1f9e3e19b2943c28d0cd14a16355901aa50710241f451218282063a860d0c301e2430213fc06f224109de13f861304ed098e3248262a503178487e48b78c6622da93fcf070d661834382527d8a5e12e42b0445388a602047a98082a1e743cc22c514f8c3e453a93dc4ef1fda14ba07cc141021e43bc07c852ea4f3008c01384bf02ae14ba93bc68b061949d606e927381023b5a804c6c309f64022938c697231149be2a2854315fd43ce31e8ed708b506c67a587cf0a11040e08190f2801f003c0d8526d87fe3d2a935c19b038949a687c80a2a4cf00cc1fd8f4aa4cb102c03b526380fa48a2926c02d01a2049c92652618dae03da92fc48121c10f861f087a500b1497622680a2a4b715e40c9524d808249328f0c0e123c1093e2c18190848b0914306824ea49b493438d5259a2520f7a3a8c3df0f4a1d4408d5257803e3b5a92ac413079d494e20683eaa4a31154051524f82961b6420c851ca49b1d1c08c524b81ba028a834c2b120d149261d984070795491e0ff8076a26f44dc0904305860a1a4a922c07f01aa028a921c0f302410be617c8692a483220443e8076a47f03d49034015802a006403b523d8026005c03b42e785ce043a91dc0f7021d48e6035806f0a4148de89b9214a46b0444173cf0301ed0b6608882d905ce1a4a919c6590b8948c61708ff4a45f0b8477440838106021430d522d89d64882915c5a5079943ae20990eaa32b07b48ca522988d202ba913c257015948961d885b507b9488e03c843b012d488609f8fec8f3f035476b447b806a037403b447188e211ec30d43c787e60ec41ed83c70ebe1e7a90fc34b070e1fd290ec6970ddd486e1c482050e1543ee1bc90fa84d309a4139861aa433088404b52178af206422d1c5a305ed485609f84eb0241484e0cd80430e4e1ca43ad8767035e0a140e252118ece0722907c07302214836037806d079e00a40df44ef89de03fc090520b87da0fbc0379209804602e2903c145021d3b4e0378ed2a40b12047f1471f81ce1c7a901c26d03aa008405c520180fa02b28ffc2e723391ff63fe8cb302ba32ea8f8d1f102e605745d851fd848e093406f80a2a3f713746024ef99df209ac18651f9810e3c9a8facc190ad6305a61ec61723e90b1e1638c3d18d20b345f351f781862f528fac24d21a6092a7ccc31f234131165f0813118612d4e2e98b5296af04940768118964716446228b57078a2c8c58fc5cd163d31162eb85cf163a0f145ae4ab98b1e164455a8ab90ba62ada61ccc391f3231128f9c135025a2fba85ec0d5217947c6609815b17794436886871aa3df00e401a824ca3cf185c347858f0b2a1a1c12582471e92479a869c58f0b2a434a8f6c1450a4147ae08782f0a3d3034c0628bd4a213442417851e785e206fa884c30d17d304e48844ac382820662560cac315810b1e8f38be9058e2f8a8f3c2c9059630fa8f2c0dd033102ce31d868701661bfa8f1cc770ad631e28f0c4510145477e2c7859323a930e60f281df18713106019803118813df60cd8f7ca3bb47740b7815d17bd47765f481591825476e0a190eea3b303240688bc2a3af007c08751d588aa0f42629cc53177a05b45f44c5382de314a13ec2fd04f9474e00b805b01450b9617291a0a37b46f408751d180fe02e2629c173175931266248c6503b6314a624c1e903be31228d6c40b2359473e5f7856b17d947366178159182d2f765f584dd17b9472e0b68bb4a39301b40358324a38f01cc03a832498c71994631513f8c3e44fa059c0b30d0e18ec2a486fc9207018c4814b5f828204525abc58f0b222d8c581cb570b9a2d7a580cb051606173c58051c582363e4c2834ac38b9a2b0a8e1c0f50225470620791b0a343163c2ca91a09d8731b43638c9a8167470476180b3194e2e2e2c78591170b2e145c185d717152e162e785d317091de62588778a38302cc36291bf8b1e16442f451bd803e028a615c599185546ee093811a97fb01140208bfc9693028c00f8110968f163c2c88b490b9e2d1a8d1c68d0b22164c27a847307d13b0e05986c506f2163c2c8863b23563b0c8d189031f8e066403980710bde46e66538ca10d8e31c28dbd1b70ad615a464d51b7992a159c64951b5990e133c65051b388f243828d8c58f0b260f3a8d7c58f0b223fe47a891988f371e6c39451ad8b22164c27483eaa357062c61b51a9994232642b58c36a34f112c20783cca34b173465340b381663d6e0c58f5a9e9300dc7a451a380c601940cc519d828604525b0c38913292d6e2c7859116b62d942e68b60990b163c2c8806100be17b2059c9ed016632128cdd19b178e05b45f8519b82e205d45d6511f9e1a1b82828c58f0b26402e20883ce9d873b0c0a3806303310a6e651815f20a102ce8ce80b305353f56070911e85370e2464140b386f2185c2c785910b2a1a1c31d80b31faa402c14d81bf04923d4436e885b23453f563838377072a) (ReplayFast.packedGroup 6 0x4e1e18a8f04a68b1d5c9a2538582f2332a995d32b0d994abe9578962867f0ae41c88377067d4a2614292888b3b0c6c2ce5155a54610648aa53838cae170a833c63b0166419a976c28d25d94df6146937ca7030c6c957537f9c220a929bec6490cd94dee01d80390b6116761af859c9ff7471c7fd531f896e4c7a829c4b720a54de6213845e8fc718bc813828504061f8c41153778d92132c2cd44bd823e12f408251679d6e0f148b353758efe209a765c6870b1e3b2a9b9c203050a4c1a9b8c08301494c5622f931508c14dbe20281b0a6db083c1c1536b8cb2170a993c6a10dca12dc993515d8c021a0419541cf839e45729b4c6af063e1b821a1c34706860acc1c153678b320f229b2c4030e5545f60b08ce09487054c295917c947f28fc2e68a42a6c704bc26a5361890a4a1a9a3c6350b55430e8618133268d4d2e321934aa5770814149903b25764b327dfc5430d420d4431086ef104e1c8c40d84b110421eec41187d11f7e081c146927106560ebc1d586c70d06056426a535f8b9643f29a5c5d326960e74334535d829e40ea9adc04b009a17229acc61904911d960e287650e994be632192f8a6af0c6c544535592ae0a144b850338d6a40ca9a9c1a303a94d4632185d30d7616e29a7c39120594d3631b85aca697174c35d86caa69318d42d65347880641223b9c1c30ee54c9e2c69326a68b0e7c0c0534381ee044a0d3c2bb034d4d062448440a67f0e1c103832ea66b0c6c99a533d812a33d2865d0cb15114cee25c86929acf1a6c6b35339870a4b1a544c69b15111df63e8877ca66f1984216861aa66b0ab484d533383a60c2a998c38712ed4cbe0e9830ea65b10ec6c94d678d7a359a995c67d05a14ca6039915580e217ca3f1c76f0449167631281ad0bae45542ce867d0fc5455e32385d70c3e0f14244915322ae199a400c34d10020d4a993c6c31009413e3ba87d104be19a40e1904ea64b070c18a830aa647172c2d353218cae171298fc4fb09a9131634d84c4a63b182c30c824ca63700e401a8244a63310dc33653178046009c0ab43b7a082169c83483b72621414e35e9052a62b129c1e75313a082169c988c41307954c3e3248f2ca61b268c1a6895aa0cb1ad4832530b878a4bca984d1c91dc94c1e04a863104490a7e038806b053d4c166c08cf502da37fa981c17902f637fa980ca07051a25d297fd2b721d14bf61b0898ca5f7083c1598373068940b61b9902c9e8b191c7a252f98ba619a25d4c36512b52e6e5d48b9b0b9e2e8a5d2c5d717494bde84892d6a2ab187c8aa52f58106028a8b6c20f22d947f68fe808104994bce30f85d722a6455c33452f181be029a977c6070c221162972c3bf08b1291e5238cf9a5ca05c467c52ed8c9219a2975c5e10b893ad61c78eb4a5d301bc973c073031d33e697281651b71336e506831b131d32f667c8cdb02e205d465e52e59a8a057c6a94a898d7a13ec3664a479bea35cc0ac8dca94372a2450d8a46a5c7051408852e1809a0f8c01552df81c249ca96ec61f0b9a45cc8ab9078a5b7070c13c82770cc23f8a96cc5eb25af038c0c7513583a644d2544c293050a2a2296ac5d317310236046808108bd286e1468a1aa5a71a4419c852e9e8f0d1c349810302aa3d1a968c2791eaa0a02967c6bb0c86174c2dc87a10d954b36312822483e301c40f8810f05e5402634d9008a5970ae484784b902aa12fc40c81cd005547ae35c86c11699434604080a49d970acc8f580f51d96434417851eb8566456c0de807103ee47aa964c13d02414b1e0e990fd0616172c18a86caa2bb196c13c915d0b894b162e586689e0f085478352c3851a3e7a960c5d724e1069e10981cd034d4afe313869f0b394af63158285044a4aee0ad83aea4e3192493852b983a2069a95bc4271de54ad67cf86b907464ace2eb914da19e1cb27cfc6450c3e1cb42eb914c8ef30d2c0d683530ef23e7a8b4c34b0c3e45a43928352a5630d7c14282031fa54ab68438613255945a60d6820522d13d8e32d90fd03a6172c7b152a9903617fc9544ebb841e3aea955c19521fa0f9e20683e69e9f0a347a7516d85720d123cbc653051a1e5c387515fa2da19a23b8c36d04060a1c75e8fd30ee2209a810d0211e350d4e156835322bd2d4e2eb8b529ddf07cc777442b8b2210aa16cc14305b1479e30491e6a06314d481843bb809a0eea944c34b25554a1e3109288a4e31884943521b869a486a926c6b924e145de078924ca24b106489250d98a4645da2fec5fd21b13b6e0398eda903f182440f47738c921dca229c45108a5498e0639262a433032c90c5229818e48a2912c3ff244941a62c79068a447031c91152938a7a49ba93cc43124f1480e06c9202a24f0fdc89350e78826439a7fbc6bb1fed3e9623c8fa4a4ff07e4949524386ea49fa09cc139248548ae209922aa173076485c49038c12240a8a9c61f22a530f63048c3ca1ff0c7c87f480f8c9a203a857c377215d42de0fa90b6a18f031c8634d1d81a6347251ec6211479200e35f88028fdf04943f747e58d7e1f92135c1ef04d51f7e0fd87de8f3f01fc3cf48bd828243ba175c03f05d5101e20388bca3a303548e850418d6a410280ec40720393c2e2038f0a9dfb00e477e52af86960a3495552ad87223aea946c2b725193e7e34e8f9ea5570e1c400921ea55312c419552a797d2)) (q (ReplayFast.packedGroup 6 0x3ad49d890b3274227ba3f1c5fd06a628943f193ce944b424c868854f135a150499e4801a4de3ef23f1c3531d6a17f434d855b162a29f43f18b9486a72a34512880106a61c1c40893c6951b0d3c4a88353098a0e2440086c518fe3b545468adb054a39a427d8b6f278a2daa56dc4b921692a3655793c51555294e01c803705e928de328841d21b9200682e88010bfa2b24574853f279920061a9905d0bfa1a6c1c484c514a61ae482e8a370e0e397c4008394946f289c51c8a370c5a4eb2400c9ad0c622002529c6c50d721a6c15293972751200635c84b914a619141498f9f274220048348ab094a72e449d08f3f0ca227f43908b3690032e1c9d08f3f0ca22e0c3908b3486a70d4c9d28a5327a50d4e72e85fd10022bac51d834d06a62acc9e78a79897229e21a9c34d0d360d4c3c4877b266929e658a86b3056241a43498b890b260f141e88c7290032004529c34f06ca2892400c5fd1e6e26b43628e3b1002294c1528ada94a72894529828509720a845738c590c9242d49858a8d15c60c6c35882f91c6d2006362880114f20a949cb8a2e94f3285425c82a1146e4e049c58a1d18b242d2400c6c510020a9453c828505424f0471e4a798d8a0a949cb8a6e900312e41508801050a316485a9289130520061508a792716316485a8a4d0636200285ac6b321e138ee87a82a11c75397672e93d5216a26629ead3d51cba41741ca8e5ea7ab41749e9c55b27a52b6e9cb8adaa7a71b1415293c11cd14f46142896a9cbb397479b93a5a74a2baa9e7c6c5054a4e5c5b94e5da77a417472e853f0bfa4f362a78e6a9cbb1b145ca83930ab60a9472e8b70a1430e2c85053cb8d72289c54b8a5706360d7a9e4c36527911f8e04a87e2a7930da451c53c795ce3b541498f9f15c54f161498f9ea77b17f44d6528986364a229c7c369069e2ba28a5c9ad219b0f144f350cb9b363a6c2678e84a0bb4e3c8664e5781ba1e72342c6e70d09205615686e906361af427d84b70d36205264fc6c5054a1a6c5b98ab315d612dc27d86bd06361ba41568815993e432a406c7bf258d17f6362905d054a17f44ec84fb13060c6c0848e57233a365a2fed38d20ba17f48a589ef1306203438e910113d517f640a85fd070a1b1482e82a50d3620444ec89ef205a13ec4a890270326208470c87bf073e2a222fed3bd0d8a417415285fd0d72064c4ec84fb1ce638641c78fbd278a3c6c329896aa78b1a6c9dcd3b910594ef69de85fca78313ec4ec53b98e3a4eea9d4cb6f16e228bc32293a0a167194c9d4505d8972205434d90b3277241741c288111d76260c4a893c313ce16744f5505d8972109c859854b0a5e4ee48e1814f0c72064c9e0870320ba0cd473a81711b114f0e2c786b11d814f06859854b0bfa1ae49dc869b201a4f045738ae3151a0c6c95953c1898a260a9dcc4b9084e42cc2a5852f029e18e42fe881521f61acc382837510224d2e4cc86b90e1a20b43c3903b12a142ce2fe88150d364ee485988112762260c4f789eb211e3ad408493bb0c42470c1c18bf51046208477387d10f7e196c9a589e8a77f19143109020a77317f425c84270d3641a49de93b9070a40b44f789e712a227ac2a185d70526191479053b983261ae434d93b9029e4efc5c88fbd170e417495a8e00a77f1a6c9df93baa773423c9dc53bd902a1a6c40893bd277f206c754872d13d542ce35c869b0e1a20b441a871d0e464eec5588fbd063642ca9dec9ef2777150c9db53b983264bec29785310e1a20c441688350ede1c7439193b71f7a2e1c51c8a7b1b860d9410192bca76f0da437852b186d23ef2408d3a513310d7e1af8810a13b0c6c1af92b1050a42722fec81513e113161c486b90dce0c6c156834b0bfa13143c6c789276d1a162fe8685100a1e349dbc82f22dd17f630085fca76b0d9440853b38212366a9ccd39915d60e2c52953b1871625aa9d7c6b9275b191481053ab8c8a49329d4c65114b94e9e1a8834b15614e961c489f0a153194c1c5836921523c6a9d1ce691cc6133c6c253a18c5e0d9c810539f80f2030404b539d882214829cdce1b1cb20ea4725539987120e1c53e538f86a20d3451c4b6d8ca2408240ac8150d8a27ac572855b054a3cdc5b689d9133213ec19f938b259f0a847244fdd82aa054c7934b6d93064e044b54ae58d361b1479b855b054a3f744cc90870722421415c865715ca20640c991c303862db427d8e9b1b2e05c470c4b6d95522db418d92ce9fbb4e3c1a88621270e48727dfc1091b092b962ae8f6721322b9240acfbf102a0e444cc48158d8a109c7df89eb0ab60a942ae8f3705623e2c7b387150c0e183c40a8ae5255a40b4751938b054241a476085e905c63f72572cadb159e4024572539789f639a27dfd38d13d61b1479b81930ab60a949cc8385272e13ec7df8e18a733064c79b90b51c0a3efe7de8fbf12d54e5e5b88fbf14dd4e5632f8ee6a72739648ce8d9aa723386c6cd816d1a114e3e5588b91270229ea9c6c6b31f854e1e41087bf22954db69b683468f8712dc35e87c2a6af0cec30d532b945e4d5c50e514b93064d5c4ec50b5870e25aa72ec4fb1cb91f0e3df87c509f61f0a40ac06900c612cc85a47c395120c548a584e08f83045c9c3477f8d360c6c084836109aa1f0c3e0877f102a4caa9c5c293051a285275dc3771d754e261b283611439) (ReplayFast.packedGroup 6 0x3c46247866c9d971254311866c9cbf19143334e5d8b22196c7734e3d8256471271dc6b30e0138de34c917499e71efc3c64af7891e125457b4a93892a2a4a64fc5d3101d31ce193837a954319445504c59841609ea5c8c16719c52e1e334866725421b225c1c6450ca227025b9c3d508d52dc61018287260d2dbe31c854b0e051c961038359012a0a1c195872525992db6952902096d7041c1764b378a5a3d72589c66120cd2c3e2c8933a95eb04241aa82d095c7006457146f586563d9437a4aa98d360f145544aeba5c21722574c69b263d2b963038ae48ddb18843764ae5a226118420784b295c701740884adb85660bd407a915a955f162c825902e955b04246c44aab905e3c6a109c02502ad073e10981ce8cab081c32a4aa98bae45448a942c1a386044c1608340953f1ae43f94a979d721cb2546c5910bd2329a53ec081249529e60ac8d9694df0e34329820721ad293625c8ec08117022c0ab46558caa10743f8477f8a861dfa51ec62f249928de41087bb09a922de75484b122dd07360e692d0902b173c401481386b608143178f109003175c5c1477f86ba1bc22fec6bd09f612dc3e287bf09be408c6b3459f855a412c8a243b783de480a1a9ca3d0dd90aae34d82ab06a6083c40a8377076e276451b831b1512204c7cb84fb096e17f431d82b9068a47f40d489ad0b3e279c45b85310efd0ede40a82ab06a60ddc10782b9068a0edc8e184b9278620041b08fbe9003200440a82ab06a60ddc10785fd0c760ae41a291fd03523ad41db869b152e2acc5268aab0d7242847dd859e943b287454b481590020aac1db85fd0d36153c3e189f103261ae470d8fbd14de20549dd8559270d29be84791c31b3604244c14815a76242cc9dc8f1a90030d4c155833f06a60aac10783b70bfa0ae41c883470a9e1f0c8e18ae51b36042455742ab9332200436282ab054a29bc53c84c5102a2dca53cc353016618ec53c83b715662aa435c8389096e13ec53e8a4d0ca63c6c418882f1f2e1eec3df8a891ace172c2a0869b09a6459c1df8fe9155529f61059337153e3f8441787c509be0f541ec8195155929be4008a7905560edc34d8c9f274e0e242628a8c900328dc4008f370d3629ba51bc3b713050aae1558998946b14fc7ec42ab869e156c408855b14f20edc1a9869b146a02cc56d82ab0636131453e810925150aae25c8a4d1566081c32986b91e3620b43c3832b055615643498a9f0d6228dc3148aaa95b70d4c059863b14f20edc2fe820b266e12ac4c1831b098a2e4c59d81090912365494d8e5495630aec8714a35876e0df451a4a8d95622acc557862d275d28d62ad8e5f072a156c63f8a79076e0d4c2fe820b146a18dc99b84ab1cce28742628b3b09122e4a53cc3b70bfa2c542628a9694df0424945896a90030edc18d8982876f0d4c51383530bfa0edc1b981930a9e200453785412562386a537c369162520062a781931cd6200470043b78d8a17f42a7938f14de17f42ac8a79076e1a6c54685fd0a82153c93c83d1219a3a12546cb15161a2c4c5648af50d72189c1c48b6c94f317f42a7835324f24c4a51ac69b0bfa28d425c88111cbe279c1e28e63249245941e9841109ea0bfc50a4a35962a2c345898ac90d72189c1c490210c8a2c3a1dbc353076e289e359863b06f21bfa1dbc353269e156c2fe83b70bfa153c93c83d10d8a0a949de85411d363a1427d83c516d528567348e6d0d8e393a1a9c353142a4ef42a089d9096e13ec3bf8982943b2abc2448a9e86a70d4c50a837b070617f425c93c314f2289c50e8a350a820c6c08483c527261be4760859307a2321a53cc353142a0e0c1bd84b9278617f453c86f91d82164c1e88c87219a4ef253cc4b90bfa4ef404a85411a12029486880850a5d28be8688ce2942b17f41a98a2f06ea153c3628a1514df0a945374a1592a217f42a7855b13e228549d889ad211e150404a90d11a11285634d85fd0a9e15642ad89f103260d4c1a489ad0c62150470d8e751f7a0e3c50a4a39a4361da2517ca2f06a60dfc2fe8a390df629e44a886c5054a1c1c40885fd13b213ec4d68ca11ce615841ca9337042e029404a8d0694f312e456d90690b260f448a58c86947328e436282a50bfa29be4ec84fb135a150474d4a39945e1c1c408835306fe2b6c7a9814f269528be4f889510d8a156c15293c11e6e4f449674a158d7242cc810435f86361ae41af489585b61a4a3f1c06f07951f0e937854116250d4e1a985fd0d363ad43e187e314720d945138893112a28545178541271212dc27d86bd0d6629bc51d865307163c6c41787bb0f7e135483e8a8894df0ae47a18a43212528e651c93888fc725441a982b90bfa3d0c05287e3277a1b141528095278233ca512cea90ed11f8e2fe83530f861f8c75a84b9278628e453793b1144929be58a8b89044e2aca512c3530f8628e42fe82b91e8612e405293c30fc63ad451293cb012a33da51cc2b915b6165430b8ecb068928962fe8a7d14f22e2484e8ab28fc7424c1c8815321a2064c29389ad2486150408993048f871f0c9e487e28f870d4c75a85fd0d36289c51c8a150a7e3f6440d8ea90f8628ec35c90a08f871a6c2fe8a27147214fc7ec88210f7e0d4c1c8855b145e1f0c99547e386a63ad434d86c50fc61ae451282a51cd213ec5b88a6f0716194c9d04a258ab2)))) (q (q (q (ReplayFast.packedGroup 6 0x42ec3e28707064e45fc1ca90c9032a0f5480787a706a643f42e58eb70f7e0e2434a868b16fe1b2c41683150f0e4cbc2798b0b1cba2bbc9ae8a30a193461c2208e370a720aac85d87bf06a6173c6b386b32191461e3598a00902b1efc78a844106a61a2c40a93251fed45fe22086b91c6e42ec27086b3088214e471b82ab219315444f150bb871220bc5bf507589ee12142c444e1888213ec25b84e09e0b3ee440d8ea920e938de35989d508820d4c31385390d721a544e583692312154c32889b88fa71ae454f90bb1c6d14e686483530a7220b438e853d205d14e629c87bf1e0a110435c86951eae1c3485087d322fe26523e9c6b909fe461c3e9517f939e2b444b3453986a6189c78284410d721a543438821105e14e489e90270e1226a44ca894d0c824ada864cf0508821ae435989a3219220bc86dcf57214228045688974a193110435989d509fe1ae41a987bf1c6e281a782c4410ac61ae438383530d5e1acc34a8327219220bc41687bf0e3a436c4ea84ff1dc20e2436685cb0b9e0c5450090fd072a39cc8bf8f04a1b70d447dc50c98882429e35c907587121c3282ac38b20e92b761c48adc971b3c5c3874b818c4e44f25b9c4f9214d2ce62bc852e960b150c2a28b049623025467e4add8e1e1c342ff90c889a712dc2694a7f8a624b92269c4f909a5276e3738651083a436a236c1c308d91106357844113a525b62e689fe88831acc22086af14151ec627c8b8088830d4c40e844112da191440d8ea90e1e11047ab838b07121ec240ec543205d1ec635789a113fe2b444b9477f8c8a1c3a220c77f0d5e11042ae89c28f533cdc4b9444186a61ea431384410efe1abc34a868713a62814323855513da123c29a902f10461f44336828d250e25cc9ca89588f571734407456d891e44f440e856c8f531abc3598a0a88831abc3598a0b0d5e274c4b6877f06a61ad435787a90a6a40bc41187ad1f2e158c313855d095626cc1e284951d6e110474085cb0b9a101c9c18b408f5325b41a986270efe1abc4ed8b110aba14fc1e28b392682191c244841d0f561ea43d387b11d6e172c2e68b8d16e64e0a4edc5550efd25b63578a048eff1abc50643538d6a0d4c35789f686a71ad44e692f313b61ae43bf82ab06a6188489e881b1d521fca1a9cadd13b64bcc3bf82ab12da1ad434a86b90a6a29fc1a988210f7e4d7c7704353946a0d4c72e8b1895bb4bcc4ed877f0556194c35c8add1e3620b438e913d0c421ad44fa4add8716276a3bfcadd10363aa44ed86b921421dfc9894add95ba4bca3bfd2f30efe2b7634a93ba95a30e3c75a82e31e811dfe3bf89db0d7225b434a868b10421efc1c792c68eff25b44ed86b90d2a1a2c3bf882110361efc75493390e191dfe4ed896d0cb61ad43bf85510aa62b7482a8ad08eff1dfc97950559fc217f441749db93b60aac2aa930a93b74154979896d26161ad44cd86570ab6276c2fe88210efd4c0e310913ca0ab4c2c1c892f30a6a25b498586570d6a40b42ad90550bfa276a82ad2f30d6a1a54410905512a53ff60c590309e831a2c9994aed8af23a924b6c96d15da1ae497986950a8642a2414c653040e0e341ae88290efd2bb6576930a9d673ff451a4aeda5e61ad434a8555055627d427f85350f8227ca4b6c6b512da3cdc35a89fb26262bb41c292f30d6a1a541c78eb326562672759c54326063cf2577c5471d912bb698992f30d6a1a543459307266a2bb4759834915de206c754931e95df150c3784aed8d2a2bb42a18f410c422bba99ad2f30d6a4cae98f882d0e3a1dfa98fcf3d13e54c1e983931f0a864bca98fd31325e61a54345931f1d660d24378881b1d523d5a98fc6b50712266a989c6b512d94c2e35a89faa60f1ad44f9517f89d60a923e0c6bb0c42174c8bf44e18d2a1f143df84e10f821b32979c6b50d6627e2938d0a11d724cfa5b1c61f0bae2d8a867c6b9219e2a7a531c6470c92298a5b1c66925e61fec26587bf1c6d2d4e5aa8b630b9e2d72581cb5316052e7641187d124e11e6e2e985cd1739177e3cd85de8fa714d435084ff0d721f4a981cf17276d4b861468f44a59f0c6c1d552c38c5a151437952b98aae04e2923c417248d4ac618d869d0d953fbe2a08feea5370a4c7a2528b8d821fca944c18b1c3149be0c5856ea4971ae4384462b8b9618aa909c1091b29446614683ae9efb07647be474b8e961d8c88c407980f202b2901c239252147f635586fca38b1b5c2738692a2eb39246ba84cf1c8545be7038e19099e358a8b5c141021939461d08e508e8b1d140855167814a029c86892f1214a007c0358111148d459606f82a8a2b71544519515386c2426a8a8c0a521a2086c1a2514b803e01ac0885039842a40e28a2c7d10f152a362c78a8c8eff1a843bf50e386ca4dca86bc3ff26cd43360b69302a16b0e2c96150338b1e40ca51ac6a114693ade3528eb6a0f30aec95c462b8c5641e2801c699200542ce0189212a13b01b42f9507d94e22a141ec8a60a0d318a422044ad882a12b282ec6b31fcd3efe0398fbea0971acc80d4ab78ba6173c55b4f659eca40ba319c63326f511061e28440a047132c6c64fe980d612b27b2c5cf1ec9110624384409fb3187c2eb8e3722d63eea7dfc06b095d3eee323848f0ccd3d967fe8ee09ebb28042e98a069e8b188c7a242cf86960b3a79fc4fd169d) (ReplayFast.packedGroup 6 0xb4a374c6ab1d8110be47e86a111ca10bc49746d182121ad60c581808d67000476046af8d4242a2340c6a321364dd49dd467f878a2c4215dc2bb0d2519e679380010d2612fc8bc802a8ceb013493246558c761c122ffc53320d1099609e8fec84bb09942ff825c8c9f194c24d45f786c2355a2f7c3711f7117763bd878c89e713cc41845c988120faa2dcc28304ed141625b86c10d09138633f86750cf21a042fb44c3a43e451497644a98b22163c2f744a38d424eea24dc785093619dc86a449b9e3619cc3c243e78c421bba15fc5c90b8a0ee41f34219857e08641a344418d824622210c6a902120b4a20fc113238642aa1e1c5450c5a40421e0c37325f60acc83291db1fe10d4e040802a85c70e249528b6d25521bba148c001007200dc179421f8526250a0f8c1ed03e10726311937c80030724220821f05c600041a986b30aba0a444e286570aaa0aac5c085fd10410a46220821f0002155415586b30aba0a441a941c986a6110410f82e30786072427d83c08787110410f800107860d4c220821f05c613ec35e86b31fb2281a1f0c0431ef907260e482aa85c70004220821f05c60f0e2aa82aa878314d45c088250a2e49ba171c0010d660b8c2ad89e285c70d4c220821f0a6a2e04412851709fe49ba148c9c51eca26fa112c3692439087e35989d5000211041a981c90ab60da47dc88250a2e272c4e4818b0a7a1f520e4c5550003000427089d6835f10341f4419f8c9e16da0cec6e90ca9000e2a384271e0a11842549272800313843598a0f06a620742708a090882000c33e867b0b722bcc1a9862716161a544118f970b360f0c95f803110421efc6b387bb09c21ad435780010c82191c0cf81af043e0aac29c8b6b0da206741a482e30bba089450181c907ca41ec2e481f30be6128c20c8e951d1a126c1f042258c8e17fc1a9862709c21a545318b4315a23d0456b83850de9087e32384e1044a072627089e48003110441187d116160d4c31380011f760aac7cb8af30d2a166c1df88210f7e359c1a986271616199c24284e11e0a072431e915a83932c2c79640018882000c33d85b9161620843df8d670f76208c3e88f97103613841a982c30d2a067c0d78001122623bc0ce85570a71000631386690cce034c95f81e10b360f0c0188a310e561ee424e84ff00021b420d7c50526c61b420cfc4e1088214d415585510aa62cca0cec4e10d6a1abc022893d122623bc1f2907b0cb2401c80b40018c4e19a433380d3257e07842cd83c1078600c451886e50b161ca4393875d1e5a06bc000819d08421fc2001c3530c4e2c2c34a88231f2e166c1e083c3257e00c422088210f7e359c3e8881b14621b94270858b05864ddc36486cb1dc214e428284c30bba2abc0cf8e3703923c8433380d30006087c24e82910f72244c3954003a57e067c2ee803100061ca43ae8f2d035d0a462ab8290843f1b2428286e510fe199c0698031170e1ca438b875d083e06bc10f87f0852312744778f768393208c7cb876f104e1c8c1a9862716161a542cd83c30b72110441087bf0d961b2428286e526ee130c55785ff03920c5426785391ace38dc32484e10d160a445be8a73265e074c09c8d6e8523191c27082258aae271a0e4c35316164afc0cf84410bba0c54018862705861a2c02181c303921d84398875b0e3642e41b38291044a03247c283ae8b7313842dc8643141116e634a8353088220843df8b0b10463e5c31386bb26ee166c36485051eca0f0c3e88a3109c216e43338a088b73110435d8b0b10461fac2dc88210f7e1a541a98f971fee177495f84e105862c840698f2114112c8602180310e5642cc3dc8f2109412bce1a9862716161a544118f970b360f0c95f88210f7e1f443f58a3109c211041618b2715e62c8435d86431e561b24334866703b2141406990b29ecb1aec29a8f6496d714e41558627227a14d441188211f2e1eec3df92bf1dc21b440d4867b062a2dac26a4f05884e151c22c4a3194623ada71bc4e114112d8e72185991c3d2c2e270844106a6175c5044b078d7a403a579c6b3136a2bcc2708b070aaa4a4a583c543160d2bce57984e1136d2bce4d4844106a6195c81788210bfa156c4d54ae186a20e248104a878c4e1ae432285d714e240bc7dc8b6307324ad2538c6450d72208c410881b0fa21efc75486690d960e743964a319f1228d2406c7d1074619a22eec5dd03c64afa29cc4ff055513ce7cb8eb689c3138427984410a7238dc15583530d662a1c4068a7115a228c2538c6b306a6110471b8539055613cc2708a71150d203627084f3088214e471b82ab06a61acc4068a8795e61f4c27d855115c120365388a3109c21acc1c7880d140129c627084410d721acc86d4a318d660d4c2208e370a720aac2708a31216a281a518c82f0f7e2a1c2eb8d670aa229c240ac6270d72173c7ab8831105e20b47cb87bf0e3a4ddc81744e19c6e138422083530c4e1ae434a85cf1eae2034418882f070a3e5c3df937720b51386270844106a6189c1b4924d0c8a27f2406cf57102a20ba270c44106a6189c71b84e10d721a5434585432776416c41083851019138622085391c6e0aac35c869509c2154451844e19c6e11041a986270d721a542a193bb20b620841c284e09463150c854896889e7110435c8353069e3c1422086b91c6e1a2435985390556)) (q (ReplayFast.packedGroup 6 0x31ea55fc0491fe1240e860811718d6321c2528fe7173e2afc0af815d192a328c6368c7b120607ac17480a10472310c03f82a100622f5c128803f18b52afe08b8fe70d0e1b8464384a5183a305c60d8abf02ee28146098665181e028400f9056a183313408a4ee1983605dc6094c4d9dc2321a5dcc0cf01922ee2278c4dd09e1010e022804318992cf659e8c8c98d704d40998c6a9d8703448fb4ac1993a47ec64749038d0e1b84761890314092afe60c8c1d0d8e304255cc59115722b0464585d7157d3f9e7f38c86a17703c471e50b3886a0f427c2c26d0d1e0c4a08bc1171f0a30da855c1ff1e013e166438bdb1dc244ca704cf85194d2b062c88ac115712e2e5c589ec984f016c0cc4c03992e11a46474ba18ece1cfa5a0c58f0b223d4259ecc9b09ba300a24fc0dd1681045e64386150d1a045c59e849f23be14ba24fcc09007e02a430786150b1e164c3438bb3005a1f3c0b480c102ce41446198c2918622e648328b891c1230bc2418c2d07a2495461386e108d210d461a81370d8e127a59ecba1167941a66538f85193141962c78406967b321c59e91b100de01cc90b4ba19742321a770c07323612e8606e92e723612d060a4818e894b163c2c9840f09492cf677091b0966304ec7f647cd809203ec1a94117990e470408b47b997c230cc0bd8bb2822f321c2c88c37022e3c2c75085570325045e08b81930af246c40308ee106a603ec60341178c2a183c05484830d1a163c2c9811723620f44828806f00e60fc43ec843509ea485c2b18ba1192232640638469093a1ee43e68ca10256137465285070a862cc224fc58f0b222d0459e85cd0ba2127a82dc0f520af46c4039810ea0931a34024804d09e9405e0239056a01f077418e500184920e0a56fc4510a9d2b564ce8adf07b22b527f8c0f31e4d3f66304868717121bfa7dac451253d3cd68eb8ed68b9316442c985c886a716542c9803506a509b60f7826d1e693e7613790009f3303747724f9189b61fba599c1ff0db22cca7c6c12921813e2603f80a09bd7030c0678bd2948319143258a409917173c2e68a0498c7163c2c886871bd61b7262dd049240131060c589f0985701c40c74ba782923e725d0c58f0b261a1c80d83d0972b2e546164b9f973e10142018c92973f322c64e4b998b1e164c8d34b95984616d461a4b8f971e329a1f5c5910b260fac2ac83e8971f31542da8c9097130b848ce4b79994e321c2cc8c4696b70eec61a49199232318259fd23d1dad2a9e20c8aa6957b2fa424b47cf8f9e2ace0b6815b17bd2a9e0fe84a8947f423c1bf4a3b863e0df24fdd1b517e9092e0de82df049524b612b8c22925707cc0ea47cf9f6a2f823e5c4190951144e0f78f348a17161c7c644cf8d0e1b7a252c44d0799125e34785910b2a0c3413590de877730ac6104321a3c630a214bca090b1e16447c482970ac60c842f48f0d1ff21b64362831f1f320fc420b840d082631044fd8c47194232646488c87008a04545fa8131099e142c55387cb0f9e06ac3af8f4b092e449a190cf8914760a5c504868706421b6c7f88ca686430c8430786150d1e163c2c88687125624b45cc8ca71fae144c2868f9107762de464885b507b2315459f8f35094a02c42414a3b974e282248ccbe5099e316a481cc6319450a5e7c4858f0b22240c2f48ff90db23fac20b8fd91f1216442c789030bd23e647fc8413188210341f8831f0d8a3fac36c85cb14122e2448c8b8f1566187c3218ca1188e324496e81ab147602cc5ca910110461f443348297147e1e7461b4a3f826a0e840d88c8309ba0bfc60349039412163c2c88903171246945c749039f1228246538b9f06423f5c4818a3f0526319c15480e32355240e50485910b1e3fc45cc8b9f063e2af4496892b1f32311c27b80b31742440435188210f76240c191850f16f22d6c25b93270a6a0b1426a4903920646aa7f8cb9f1f32311c2cc9051190d3f663ce91a89f13163c2c886871f1217a47868fd91fd61b7c20c8ff1200f065c8d74c71988e31c41658bf49fe316442c785e90d0e1b7c2be91989fd7163c2c88b6d80de2db27f3c58f0b2649520d7c5910b2606ba7ecc5910b1e3e242f486871bd53e2650486870dba2e9e5468b9f8b222e7a4fdc58f13f528fe2c78591147d2e7e5cf85d70b9a2e9a5cfc58f0b224b545cf4f858cca319a7bec0dd22413dde347826f04da0c2a7b2c58f0b2a08d40fa81bc874b31c41d28c369e83160c0c94ee18c2a163c3048593081e38de22f83d09bd71b7c20c8f50970f03ec8fc4b818dbe2df620c85ec96db01b42f64b6ba4722d0e20a84b29667105c2544b218ba6280a588cb111b8605a46714b1182be05d466a4ad195a2358c0ba8cc695a305c45684b0b8d2e42a2579cdeb19c608846fb4ad7855627b2568c17b19c52abe1c5828d1c8129ce70d8e9b0ad63a5a538d36d0681074601481d107d1298e5e58bf502da30da49ec1091ad923ce15588f292270ffc7f548ef8ad2159c74a48a9850a0a4c454481d95621a4a3e0c6970f812036030805d0a311fc66828ddf02c236523eac65124951e5e32b935a8f0b1aac7f3473180ba018428e43978d2e188432286b90e621e141cb839922bd1e1639886970c42191435c872d229a203441847318c421a5c538921c857f196c0e982bf20cd1c5e1b0818b0f2d1bd61b7904d26ea) (ReplayFast.packedGroup 6 0x2f440628c25216e12945ad8b9512390f1e1258329185e014407a83df17a203141e38c2487bf092c1949297185d0f1e9478c3317c2480c0be8c288653092c05f83c684db092c05f826d065230bc1e3c0c701a62f446128f9d1f090ca602880bf04da49cc059824b00860efc347858f0d0e4a3c61983c701ea2f84268832916b205f4614823f16b62ccc179919f15490f1e125859106a60154030804b009a24ec5e88b95018a2d04612426d80a2092c02183bf0b1e18242ca868704da0f1c02a8bd1018a309485b84a516b60f7c059929f08a21bf21efc58f13f10f1e136836b80a21854346801f23c214ba194c043186209bc26585c9169e1374616426d84960144346868f0b1e1654049cc2f018e034c5e88c2500fe01543cf90b7020a0874049824b184209b4611819b00a602fc16187592171024e8ce849680ab00d42ca8593202d01465e580cb06520dac23c826f0b92014462e8bf90196318426e824b184a02fc56180cb01822f4c05f8043077e2f9448c81610126303c1e384651fc5014624b83291796030412580bf00a209b43ce8bd080a3125c23c84a506d609bc2e483290496014402a8053017e010c240879d1862308c5ca8c2d076213741ef87510f46002c9084481892e0ca412580bf0f3a2fda137c68d04de13d223cc3291796032c066824b017e30bc62f879d092d0dae19480bf1f8e092c61b432997960ca42bd80cd19310ca65e580cd0d1a0ca427a85570ba23262194cbcb04960ca423c84810a0e0dac2bf8bf68a0f15fc618448180860efc30a860908c2161461b436b8ac6032c060824b00a20154021858f0b2215fc5e88c25185a129413683b109ba2e541ef8b0916ea0dac1e287c90a0d11e61948bcb019a092c02183bf0c2a182422e8c2f17fe322464984dd0af2324c0218c95087e132c57e43299796030406685910b2617241f7848117a909be20491a28497015402180c90186092c23c91d9175612941368bc9176e17545e083b10b6a09bc5d79297176203c4194890307be44a48dd49038baa2f0426d84dd178a15ec20a9140865311e4064826f175e01548ec80c31756092c1368bb7094a2f242ea8bc10b6a0ca402183b1008e02fc5d6890309ba2f1420a8764920749643f7426f819211e412591d9094a2f240618bab04da2edc2ea8bc10b6a0ca40238b8704dd0ca6021858f0b2200e4487891a84df11e4064824b01862eac1368bb723b212945e485d5178216d430b868f0b222ec44818bbd068a26741948bbf04de3e92487c5991769240e23c80c90496030c5d5826d176e47642528bc90baa2f042da80430b1e16447b28bb50b3227ca3c7cbb102b22eb223cc24b01a202fc23c8ec31f1201fc63b90bf073632023accef70eb111e6061847917b51d967b984968bab11d42e8447980fe092c23c8f548ba316442c99282894b105c5a044a18eca0462125c0cf1bd62ee406891b318bd075e0eb81e903d607941258c56893b0fd47a5411787f23d2a021cc8720a2321c2c7859324aa321c252858f0b26475402140598b1e165462490b71871010e08b805900862eec0f2890303ae07a41258c531eca472c5f1424b8c2e163c30485951876092c8d040598086240c64384a5022e163c2c991d5028643bc5bd82e503ca2ed40ad8c0a8087240c64384a517322e7c08b858f0b26010c649805923aa050c5e290ef183245dc5f48c0080b3010c64384a50b1e164c5f783d108aa2d1c5e240438086321c2c7859300b20f4464384a51732045c2b5845502da2f0a02cc117008615ac4818c87094a2e642c78593239e47540a18b7702b62f0a021cc870b1e164c8598c87094a2e6408b8bdd094a321c5cc8b9f12062eec487849d0086045c09a831517ce2fc42e88bcb00b21e3c0ad84a117d6476c60a44a197322f34172814323622ddc877806f00ea12842348c0b179e199460782a904da0a9c10e8c0d04a217525e6c46517da2f7c25084690cca2f347f28be497e3477c6434be7894a321c2c78593168e47545e5449d8086045c09a8315190e2e642c7859323620f44039845523b2174402c878f093a2f0c0ad816d16ed17460178031005a17445d6404380860c045fe4bdd817e3b0c8ec807f24a12eee5dd8b7b96f62f225ddcc8723be1292481cc87094a163c2c98903177647545e44bbb990e129448186870dc2045c5cc858f0b260f4422a8bc517862eec363856b0a8e27b2481c90316f7045c643816d02b62fcc82d8c1c9207045c643890302da056c5f3905b1821240e48181170d0e1b8464384a5168e2dec5f791b100e643bc0ad8c1896f7321c36389ed0b1e164c2a383d096ef2fb48778c16968f05b408b4903822e321c2528b99120605b48e7490fa0ca321a481c117190e12945cc91b100e643bc0ad91f4894b321c8e084a48ba32ed41728bba894b321c2c785930c12129430a8e36894b045c64384a50ba203440678ec3192a317c03f80a102ee31da2e8cc87120646c403780610b1e101c7f384a5022e00ec14d85d1121e306c0ac8bf0921f057c0b88bde8ba32d348f9868d173e46dc2c785910f9a49cc27a8bfd01662f745a38ca50a862ddc5bd890f0ba2173c0d84bdd969a2f740b88b3c969b326c0b88bee968f1a1c5a386db1699240e62690ef1205304e2c785910bae174c48e4903989a0454481811705c22f5e770815f02ba))) (q (q (ReplayFast.packedGroup 6 0x170675e881b1d52208c3e88465123e15b42e585c8885f1bac10e82c50442119401c803b0c7e10bc35685af0a7e172c2b688e4885f183430386eb043a08842328063007200ec03382a90c7e1ab42d785e10b9615b4217892f070a3e84401456d8c8a3cb2240c039007612021e3c5cb0b9a15b21cbc0350072199c3348495050611e4475436b88ca1c24322893e858b0b141108f9b08ca22d4482836b111e3af4411881b1f2e3aa47ab88f9250243f431588f686d70b14482836b04423e6c45a86a308ca082c47e86450c421bbc8c4882310361afc3e88ea911f2089e113870e86d708847cd88b506920d5c75a88ca858b119401a8039058a1d4446c862906d6223c105863b06a6092447e88cb050619141c4870f10621f4433485cb0b9a0f1a1b5c2c504423e6c45a81ad0ea2236401a8039012a339a162c19b11ed0886162821d08ca088443786970d72018c01b803b00ce409c410881b0f7e3aa454f8f5716fe1a6c2e586cb0d920e741b584f7055245d2162c22110de119416285c1072e172c2e983288b830b1444d4329a1fa2262162c6cd044221bc03380690b820b1431e863711ca247c2f98a310b9e1a6a162c5c108ca088410586cd10de1a5c35c86e700ce01a48f78349058a247c2f98fb910363aa487e8f57125d0b160328037007200ec03385ad2082172c19288c1063635f43658c6f1ca6388c16283288b83082c232822110de191431085c123de0d2492645c18d9a1194110886f0d2e019c03486370be62a1c232822110de17041cb46cd90de088423280390076223c47e83970b96175c9a688f6885319143109188844f0e147b14221844e1c643b0822704421c64214835311161d4438c44298e32066c11382210d9a1d94214831b00ce0194192803700d2233446588d10be6175c0848d7a88531194262842911ed1d960cd8465006a00e445d88871162082c31e824906a623041418759115d1b3638c819b044202e41ba837911121b3444b47198442089c2328035007200ec4a088eb113e082c8c8863d049224fc1418719118e41041b9892911aa1d661c48f9e8e3325043ac8904844321d411382210eca019c032871905860c940d680390636388a3b2c719035a00dc01c893d12011c6638c876191ce1d4631c803500761d4238cc719017222c43b08eb5115d1d8623286b907121c3441687872076053c76347198d32119435c876111620dd4464838905621c34148882f062a1efc3658ff70e311d86032806300d21d943ce8761115e423c3d1852111e6066429c92888f4718e410e803b00051d861ba84650ec21f4c468479d916a0dd44654765843a31cc366c2b105220c5423283890d991d8682585388d9b1a6423286b90e1a4acc41787bf0d963fdc2e5869ba1fa24ba110c19b044e119447b892311ba1a6c35c8761117602e41a48375119a0ac41c482910e1a0c54417882d106a1efc3c387230d9a40ec1d683ab0a7205640af854d04411d860cd892311ee1d66032806705860c6c1928037021235f23a8c4270a961182397c0b911611c662e586b1a1fa2382113c22710e919fe105863b049118ce46883531135089e113885088531a6423286b906d60e24386882f0f7e1b2c7fb85cb078d089e11385410851089e032806300d2066c21a8037006a00e401d854915ae1484319867f1246230c1e28109044e32fc44e85270416281431d82491a9612d424a8f0902b6385233fc0370a72365c0cd803b021222ec1e28e828c67019403485490a422b5c031803700760ac4148879d031645ba214c19b006e00d401d842912460f146c58cfd02f2042404a8e6111860de444e44298c6632941588001085118ce0cd843500c601a433f820b016618ec99b84af0c66042445d88c122ae22ca33fc03500761ac4443867f11751ac601b803b0d620f140848d8a8d6300dc01a8897012a04246624633806e00d401d8cc5265a362a2eacebd0dde0d6c45745d1a11e0ae439081d3103117062e985c08b933d5c2e0d0fd123515b687e89388aaf188437945138c4215b2283cd6122fa3702110c037006a00e466282211ad51206356903e88f318f4124447586ea3eca232c06500c6019c0348f37248110a60328037007601a48658e110a3910260998d7887bf23340cd88d4878f43f447c436b862a0c6c45a82b105210d4e1bb80928653202c264872e84df3acc6b3426d80020ac499d419b8d6218ca05cc0010562294a049c20b0c7647ba044cf1720e5015602580470c321844140400f8b32003c86b405383e610342df85ec80a311d402880b90b8210a4044861a80a3036c204847524120fa2027d0b1000248ea008cc070022013c2bf81930021013e008805100a6013c05f8ee480a702fc02183bf0c2a1a34304845921d214ba027c497009e0144346868f00a60154293810480a747a45e980c718bd013e0088f7d00a10046028824b0d1a1a3c2c785950652024c125826d06523024078836b049630240288035017e163c2ca805517a2031403e8c25216e1294610804f002201342e484090eca09ba027c5950b1e42dc02183bf094a2d6c01a860f0b26012c289802b211e266c1ae8c290472114c94f40118086092c61683b1186a013c029803318462e540cd80110e321e943b092250156071a194c0510496010c1df858f0b2216541948c2f078e0d4c02a804b009a) (ReplayFast.packedGroup 6 0x229c0d6882a81270f0c009888300023e6c04988ad114e175c8c0429180a20ae44348397078e0cac05c829106920c541f3882707160a347d1432b872e0f1c434864506560a1c1a985311e42172c421877110ba0d5e01c803b26910d4e01a803b26c2116a195c39700a20f0c41c4051872e0f1c434862106b6089c1a9805106562222028c397084e21a41cb83c70c8a12041a483e710461f442178621044e11941ab88cd119618f40098063006a00e401d846108ba14c424286670cda172c2e68283133a09242c886130b8a170c084805109360964810867b0cfa13642cc86f4893700dc01c803b1a1e166468844818c7a188401a80390076091498e828308c2117429884851e3e1bb2232c22706a622bc41488b4885f089c1a9835b072e0f1c43486210c8a1194457888706520d24217446590d218841138357108d10be01d8635007216b42e58035048a4c7414184610a623c821abc35706510d6e43486210c8a004c21788a306b608147d5849a885f0e5c1e388690c42191401c803b10260a1c1a988af0baa1dc441188cd0fa218d496285ac878f1a54350869f012623da1e1c01300c600d401c80670c7a083c1538248872f089c1c58869072e0f1c1e1842f12021cb4416871d0a8a1bb2217c3c3072e10ba1e1c397078e21a4310864511ce1ae43969021105a0d241e1872e885f21a451a881b1d521cb443743c78d2e1a844804397872e212a1e1d18310d10e5e7cd8397105a1c7451a83c311690e5e3bf886886d70424574435390d2188432280131f3602e41a483291196234c3508fab0d724082194c38d06510cae7c18f588653081c32742c5a142089e009883c84433c5c37640b7913e066c44b401384423e6c0094093807200ec31a85b0802712040498887058a10bc352846500c6004c03382a91136089c444838906960ab43bf8505105a22443c3832b04020ca444c865b03a61c8405b827a8653019c03484810126226c232822711120e243bf88311f2e221c156834b085e187c16286a50b2e00dc2d986bf0b9a17b463986850b3613246c142278126019c03182a90902089c44f85af0b822262049c227085e21a41058465006a00e43228329062a21d431d835301260dac12488af06920a0c1c4839686d7187c232864504160b143528037006a00e401d863b06a6024c124834905060e5c1b58709021220c46b68d8d0fa2166431543979eea1c3a1b5c4650d7e19f432282c5070a0e24467909b0efa3d8a194c46506521fdc754877f071221d41a988468653187c232864504160b1401a803906520f1c31583970506245c124863d11d63adc3ee8ea906d61b042a889108653082c1108465006a00e431d82491ed20a0c2e5862a844f089c298842f205e0ca4105881b1d52208c3e88627058a11947ab84c7125e43f42e58a311cba2392263c4651eae19143bf83851ec6218a194c42f0902089c298902f10363aa4232806300ce0aa444d8f570efe22641c485af1111089e2178481098e18a4113853f11361734194453f885e131c2408035007614fc2e486328a7f131c21782c500760f1429f8e848cff042446046338c52089c47285cd0d6118a61138627058a1a942328a310c520d8c377882310361f44754867f0c6618f487e8f5711c119fe01a803b0cfd089e31382c50d4a165c23280350076172c518862906c61bbc411881b0fa23aa4113867f9116116c2428e5f1135089e2e5846500ce01a410585ed0c6618f44728645044d18ce1058465006a00e401d8249050618ac27988e48c5719143344629806a00ec44388b10b9318f4279c42708c1131e24082210c5221d411085c90c56172c2638481058a10bc352822108ca018c03382a91136187c2d786331112224c1c492850efe13cc4454633858a11942d7888907120d2c156877f0a0a20c444887d10e423eec446462ba1fa131e240842f0b2e088403380690bda131c44c85c91271131e2408221098e18a644388c70b9318ec8fe44c786c2172423286bf058a10bc35280370c5224fc46a861f0b9a0e2415686850f1a1e9c2cd84c9098e3662314c4650c96120421782c5006a00e401d8f57106220b47cb87d10c52187c2e68eb70cce19a4242828308b619fc44546298f0e0b142328037006a00ec3198389065a053c6ed860d8ea223922e4c21508ca192c35f842f058a00d401d838f1eae20c47cb87eb0fa2170449f861f0b9a3cac33486671d6e070c141848511d644bc13c45c188ca019c0318f5710621fac1c7908f042a0c9c35f8481085e0d4c31982a925b63caa240c481085e0b140d68037007224f22d7c215071e44d2240c21d085e08840328063006a00e40338481118e0aa446082930b5e22c494288b90332062c57945af858a00ec1e28e42890310bc46082c50d4a409c41187d108ca19148b9918126be22fa217c2c50442119401c803b085e22ec0cd86ad0b5e120446388c10b96221c3508645230110be217885d058a1aa41108465007200ec0cd86ad0b5e16c42f084810c3a226444f8a410d7e0d8c8c4442f8442119401c803b085e17043fb8ea90b92066c35685af0bc224e435f836a8b9310bc16289290ea2172446e45c1885e170442e45c9806e00d40848095198d17061108465007200ec0cd86ad0b5e24fc2e5856c885f088401c803b1d7a208c3f587d10b821ab42d88635085d)) (q (ReplayFast.packedGroup 6 0x206c41387750fa21814258872304c6097c9be92ed267e0ebc1d580c708ce077c861472f8b4e1c7c22a90588e3f0294053801f20fd1bd635186f48e331884856928a8e2f02040ab470b8a924032377c80f1e523f82366c0f725c51ade5128f1a8027004c55f4679802619e233ac0130ce91ac6009881c8d4f004c57646a580262baa34dc013166d1a160098ab08cff004c521467780264b2a327c0131e8d190e009928c8c67004c38f429b80260a6a315c0131d4518a600990d88857004c21544bb802612ea313c013103d0c8e00983228c1b004c7c345f380263daa2eac0131d4917460098f308b93004c79345c580263bb2015c013005501de009807689e304ac27845c3866a0df22e0cb8d07cd16de32f865703a916ce09481188b5f0e2c38b44d78002135a21bc045086d003e0f2800e87c300c41f045ad8d4a20520f8c00103e1132630f84c8858b122416245a38276485a261c6a9098516761c785d083b307649354079818201e225ec2bd0979166e000904285df000417742f580020bd2178c00105e1166600086b68a7f1a1c34482d88a67050c0a286e289fb0d6495d44d98002400a26bc2b12211134e3088ae48993190c7a742cf855a0b3a263c00115b5130e1568af4893b1a742ce449b8d724532240cb23008511d62a184d888d700042d14465846e4a4221bc0d109390c2e986835106ce251a171c6c105c503fe189830b01fe4b22217d06b213e0dd491f8ad2883b0e1438743cd80263f747a941c9879a220420e804d008e10b494a83df00b6005c42d8855107e21ac360928b106220b43e8871d0392213422f842f10f210dc34a86771f2a0d24537884906ee3b5a21bc04d008e10b4435928b10624a5441f87d1039221341ef8459077e20bc3dd88530a6e134a217d30310a5072624a81c8883b15641e6441b8d561c121efc6070c16120a1e6c3df10b60074030884f10be106c42683cd090e214c29983c51cfd106e21383df00b6005c00e8061079e43ca207c68909e90f7e427885b081e0f7c02e80190222214c29a841b091e21aa20dc8450212364a207c58f04da15821efd00d10f10f6e0268049097213d21e3c05d184d0f0e0a2910485e70004179436d86da14e44f684f913c10db64e589c909fa274a09ec13d09de43b206dc46108be103c06d84b2815f004c92340098e7a1e64057800907b508f694f80a3047a020a1adc06f00da17c21a9c5b70f6611aa188c31120da0c32195c02f005a32d2027c145009d0b4e0098fdd26750b1620e864708d5088e3128203050e088a148cd8502da33da113c2271c0a0e746fd422787523942100c63d04220274124419b8062425a0cbc12b023502e624a8489159d02de72592f11a11024e10a827880d3004c03b8f7303fa1b72033cb9d220101962e5934c80c7123c1ec8e8a806b05b40ac8ccc802700d400940518dfa18ec1bd403b85720c4a009c01300c6019c1538065032e20f442c886903160a346fb40398a9247f201bc00121e100d601a855510f900d6009806300ce0a9c1a9819b044e194c1c58093051a00dc103803505224c6c1a48793075e0eac01c832b117500e61138093051a004c0318067054e00e401d8037040e0e2c329803526360d2438587f70c3e10ba01ac227006e024c14680690026018c03382a700a200e401d8f9b006a02dc443861f16c6130a01ac227006e081c1938093051a0d4c0cd86530c4a0d3490d91630ed21fdc20d92cd26fa10dc242803506da237201ac035007618e422e403780d23e6c1138093051a0e2c009806300ce0a9c1a9865300a200d401c80370c764c6c797824906920b4c1ef82010c260f1c30f899d209e1e541d7832b075500de41c83650126089c146801300c6019c1538e3f044e024c146801300c6019c1538051006e00d416980b9058a0f7a169c22701260a34009806300ce0a9c01b8035115e0b166ba8cef155e058419a8dcc8173024c113828d0026018c03382a7007200ec5b1876c812701a4009806300ce0a9c1a9819b044e00e401d891f0126234423a8f2f1182226c3b688a916c5024e1a9819b123e01a4355822701722304353921f06960ab43c58789072e3e5c3dd877b0cf623f433f915305a60c540498eb70c1902e67cd806986a6066c11380690d720b14418882d106a1dbc3c387230716119448f84810786234414880b9040e226c1a4835a89031194034801300c6019c1538353044e00e4797889b06be1204460446580d2004c0318067054e0d4c0cd822700a200e485a846507be3cbc44b835f090222ea232c22700d242d41c586b9058a20d4391882d0f0e20c43b7835303364e0445d82910172225c1a492ba80d3019c0348353033617cc0098063054e089c01b8a0512460a341e389350b22119485086c1121a41ec476875104da240447384af118604242448d7089030dd405c4465940a089c14683530336248c009806300ce0a9c01c803b0c3e20c43e8842f96c64bb21e3c61f0716194c7a78f0f1e790f0e35c822711a223041aac355072f0ab4537436d844e080c32988b111923f4c1c6870b0ed10d6e95e903a86af1aac37f435380a221d2195c037030e0ea47d682cb1ae90a46009806300ce0de4153931a8127172c2cc86e109ee135a028c01310d219141cb83c700a20f0c14888a501262284009888306da1bac8c085cb06ae) (ReplayFast.packedGroup 6 0x2386094800691b3414417848c985664542463c8c7119233d40ad8dd2919f05ac0bf8cca918f05740bb88c69147228c46c817502e232e201ac8cf006a056c65c48dd82b205b466848a7914e344a46ccced02da35ca178c6090c2a1162176c6090c2a118215ac2f1056a0bb246ac33506fd234e15882f0820b1a3c346810491a3058c6e048a582ca36fa44cc887113212244de485d808221722dbc06f00d6147224cc2330486186c041823f084a013c452837c8347068c2db422b847608aa246c48d093226f2414c7ff1a9e056c6624827827e44da3fec7fd104e20a49c28d42919f00d46a248cd869e0da44d147cf8c0e184c30787a304911e3e3e7878f1765232e349822f0402190a313c37d0c4e3bca3c7cab30f1d23260ba815f199d231e0b98cd2918733840b38dc0918330cc614816b181122fe8d68734917705b40b88d00914737d44518d529173027404f90f2916b182430b824c91672bdc59a8af709122c32458d0f3014522be6bf81591ba1222e458888b115e32d40bf8d60916322c40b9816f02ee3312458d30502e205d465d48af82fa4334670488b99b243346ab487d8bae174c58b440b90fa222a120c40b07d908be1178240915b058466f43dd80862e545e88c2f185a0f745d948a98c7a117a453c16d02e232ba074c0e92479229632182f2914705ec66b4875852621d2450c65f04f5227e3059358913b2adc2eb8ab4905720ac4f6479b8f362e945cb41f5a1a607d411a901f0d2522560178033005a32fa441c88311292176022885c9137079c0f08d649117222c69e81291aa9226644389ac912f28742478a929107033c44148959106034c0658cde912700bc018802d196d17262e489f70ba627ca448c40b1ed91dc63b889508b93175c4b64105820a172210fc28d043d2006067880090cb2194400487d825a21f2447c3310d2522360f081e71bd121960698864881304c420446718ce227b2445c12f025a04946d0488998ce1a4a442c8851d320fe4745488588060fd47484883910603240688cea9107335c0668df29027204c4428882910f125424789a6910b03340638caa9107337c0608d1e9027032406880c319591fa640987e89103367c6d88d1924c636b243ec133024e34fa06ac04701aa01da400d0c71a3a34a2338c5d3100119be0fa81fb05e5147e20c851e8beb19c42fa866e90eb0a3450b486f82523502434ce5507523852432c0c51a3d218e226922a90bb00fc68b44f1808213c242cc293051a2212428ce1d074e39b208bc045022d18de31b85a98d5a16a2425c041005e1c6c3a38f910a31211e26e890890871d1c5ab445d8c12185422e483d9c56076c71c483983d64d923fec82702e61ff2415ca05092a123c57c482982c6059c65a48279f4e3ea2003c257000d207e0ad8159198d20762aa8192887b207421e8d09087233fa21ec43b087a3a1240ece811a0a10fc74b48159a5611a472248139a2a11a46c847f583c6079c70f47e99afa34546a88f8d1a811f763fd8fba8ba317441de802a8fa7386c0bf8ce28f93386c0b28d628f7b0a4c50847b38002164487847a786ee3c8a3d2c14701ca02ba3d1c00111291e7632d90668f3304a407682c902151e4e0788401217614e40cb4131826204d409b8d548e6b18543078482881b013420690aa87bb0fcc1d8846924460f743d287348dcb052428c459f8dca167a33dc53b0cf50b8e156834b0d460b8a270c387069613823c6c53725161ef45b94725871a1c923c5ce031b0e05646eb47898c121bf23bec56b1b291db63228aa08cb319642414765809607cc03b476189ce0c3a3a8c4dd032d02e605c8acb15cd02e605c8ac9091e2b1a35acdcd1bbe19946f24681806600c40168ce48cf7145c7664673a1fe3bf428442b5856a06f22cec001063e1b72197c207071a0cba2cdc00106ea1c02284c2b1063e0bca1a6c645040a0a4c1c4834d24361d4486e87f72631141635482ad0a090a0632d8215071e074c847859d25a2021c14044d59ece2e0436e44bb83f207fc17940b181620a7462c44a1a6b624da217c3891e363ae419643e78c961914541436585be06ea18cc08324d10b4e01680cb1e9506d606b9204832f04ac2848f93032d06ce2c786ad0d25060e35f81b31402060c847896f0ca60f9c3398319171a4eda0d9c6bf0d82277435c89ff0d5629342a88f5b13d1060e35f86b913fe0ae40c1834906c20d9475a898712aa0c7c250859b036606d40ea92a68307053c36086bf13ba219435c89ff10c219f4339867b05a610bc50084bb130e27f431089cf0de220943ab81090d6a060a25dc6c10d7e277443382b90ec110be35f86b913fe0f9c21789870d5642344aa842f09760e3c19a917113f912ee4e791c315590b4e43382b90632280435582d28633150c4e741838de220943ab88210f761a0423a810909aa0c6418b818303020ff406481b087cf1ae436086bf13fe0ae41c28f8b07ce1aac4ee84bb05a60d1a1f3c2b9070a3e2c35f867d0ce628041c5896f211e3ad40a783490eca2554816898713fa273c1f386810212150c9a288248ecb1b0435f89dd043a0e0c3b0c00105a51d2e31b85aa89430ac4177400783b61d2c39d80ad000a001c2504751840a19141498a3925991cf64f682ab139518160f6935289c30ebc3f487f488cf138410386e50c42192414686f31046))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25bc2748db1052a22144254a938db21b5c83482d911152a1e17d91c4893f127c91f8f53009d2a0e0af815b178d29be0598a538972294224fca41093e13cc272855914a621a424f88d914a21b4c33a4a539d9221a644c886894a31a4c08185e49483064c44547cf8326116a279c50f119629443e7800106fa0e0c10786ad0a1e156425984ab0c7a092490684f28f9f143c3e788cb8ab244723e7c55909562904528850f0966016c3e7933b084e4b4a3e7c37f00a212e421392790f9e232a528c7851487156425544998106126235ac8e70d6a056c49147898d0e1e2251bc6f30d4228da520d05105d9284e07284b2873f48e45b588b0844f089c1cf8e40921b32ac0bd8d0c920b37dc69180c508bd1f2674387c91c85126624c8ed69177243448c817b124522364468de703c637ba3a5c8bb0e9521f61c5838914a1190e43e864291cb0a341498a1291a3290446888e51ac205746a748e591ca05ac6a148d1948224140b788d0948329046ab88e51b0129064828dff02b2374a3ffc62127550f7e21183df08b10a6e14d8c348e9733040ba8d8e8a0f141c3ff874b199605ec6a1474b82d2059465a41b7836e1d2a15ad1430cd9070615a81c0926f059449b4a399622386c684815b1bc5190e58f8b1a8703056c35a409b8136027c321838094631a2c18748a586fe0df411f82f2904f209c4528d62904f05c44134a17818e034c695429185223802508c91f11cd27fe7d78911903e24446a8405180a20df24f9ccc902da35024e4c17302de331a4b7c4ab1132391a4b6c12d024e35024a0c6d9127b3f3c7d748dd9bc6366c0b08d08915b226415dc2bb1a9a23746df42bb857623740ad8cc2857722b46ae4015857648fc00a49399e6e075248fc92302da246215dc5550575243e5688e9e85770a942aa82ba914b05dc6c2482782fa380226ac14b0a310aee15d8ed3104d0aee00a88a51da649cc452801505761b4c20c85191e1a040c769911b09aa1c4c97f871689ab149c04086d30db21c5426a852b0a5a181c309865f03661c442f282470b4a22c2452c01505761064372852711172b449c847c382da33ba22fcdf71a46368c0038dec87bb1f0c4e542bb802a149c769911b08be109c00a83dd0102064c46c852b05761ab44458713114a020445893172015229695b927291171c5432f82a70ceb2434473817112310aee40686dd02060aec0a5802b1f8a14622f2c0810672055a22fc01508be0f760c9801507ba149c44543dd8bca005419a81930a5615742938ed31fc60f7435580010b850f76769911b0dba052c28c8675203222942ca860920d209ac8fe837f043a466c1ee45e58326005438a85270cbe446c76982a711ce248c0ba890c88bf3b4c87440158bca00542bd857508be2364027490582fa23940b28dba8f931994740445f802a15f42ba845b927a1f246cd815f1aa1109622d8639201a117c21283ce802b3b4c00a88278aba2d0a082c09d020a1262313c15902de375224cc63d0466186a181c125025e369a01ac0351f61005679b8ed31f8e446c153890f002a493c02788ec802b0a942f2917b0c4e42f4152911b1da60a9c487804f1f8e20342f280150e26209c291912d2056083c24c830301fa23b2181ced31f8e2004152911b121e013c20588ed12720c0c89c48278bca109c88d8ed3054e243c0278fc7101a291c10f863d0be5005631382a522363b4c153890f002a148c38a86131ece421401b891f06fa48544138025003e1ab40df8816802b3b4c88d82a70bca3b243448691002a0c32313c2a50bca45ec88d8ed3054e243c0278fc70bca109c48287131282148c01b86270ff92506764845b26f212fc208903c920b446c7b38715225e104428c813f123d23b647386b511da0564482439f9bee0e7c71c46278c4e0e0a496c92d17a124fe6528c3702be307a3ffc7ff0a0e057c0ba8cb2927b1f240ac81711bc51f263e48dc29273233447b8d2f1b52001c716407f808e02d403f8104926f05ec0be8cce926b05840b18cf6922305b466a48659b6e36943328db09003200443249039c8e38cc72a8db11a6e238606288e085b31b7407b82d8914b0be436e45e58aaa240c2f282a51da622942a786ab0dfe420c30480a7009e1ff2452cf53009e1574769891112062264452492f8d561c02481c57d2089229645289029253239c35a815f1219230e46388c31bfd248e6778d0b0cca341248fcf370621246648c8d748bcb17942aa82a4923336743328d9491fb028c12180828bcb23f448f89191246013c63182e10bc9247e0a28575171214647ff854e923324642bd891e924747f4304804e923f157425549198aaa246447e491b80020b8436e4919a236243c027490d9d2e392c3328e9e91fb155448648a591fa22946ae491784724bc2486c55d1219244620a84b484c70a34131490f8b22163c5be9068802b485409f8827002a1064834490da08a226425588f891fb23f4481406981b201a2479c38306fe40cc35982b30b2223ca482cd750cca3672434c8691c8d20a66b183a91af9141e4148506920737746c981591c2524068e68bec91fb05c40af8d4c91f338546ca81591bbd23de4758df691e741a425d85ec91db1ad447381591b291796842837c80ef179403b48eb9aea05646e648e79dc637da0dcc1b90a1123960b8817702be351a16dc2db203d) (ReplayFast.packedGroup 6 0x193473547c38f4614ba3d8c7b111fa029a3d8c45709311e8e3058611084e4bd23b3c1dd03ce38a23b2c55720e6274222ec043077e117227fc76509fe1ec23b2cf3f16cd1ca6039806b096501a644380688e37338c2b58d0480fb01ec03e8cb08da728c436f46cb8daa1a4a26cc5d709b11abe66c81691b7504de0ba8e00825704ac09b467f81c219fc94f4137826e368233fd02b21f119de74d8db509ba3a3a33ac4dd001119c63e9817302ee3422326c8271c3605bc6cd45e78c724de22e4c53d0a6e29aa2e0c0e121d10ffe037909c8137026c1ff4213842628222d4c6972101168635c91470d9515966528ca10ace30da288c389133d143e04d8b92893f127c539450b8ca213ae350918889d301cc7f4420d841a00aa272d0ed0dc1127e4778e190aca3852246c9c71d9e2572227c8a71a4110fe1c58eab21410ffe593848716890f2668a82571add0ef6021843f08722f0a1c0c6b907120ab46798eb080770ae401d830c866f052c7a6403b829647248e385c500750cae0a2939c85b7010c1ff83f3191d0b66293878e847700144f58f5b04750a567c7939e850f0e4c8a4427387120e2c4b042718a861aba11dc04f000a064c4f5818b1ac609b44e881091311084e1c4838b14a9075e010821281d3429468440699362121c4e04005800a03a48c780690b1e16445468271186d01a60eb80e900860efc0028f6500d2318c3ef845c80d3163c2c88c9900d208ec54640699932010c1df858f0b221a1c287851100d23d4445f8b79116509c60c5867083e72e3c48e40e98ab209cc002804f231e03a411c888a81d300140748273009e07cc8c7878504e109ce074804f000a2e9c0eb854b0a4e245c4564271922e222a133d00b25dd01a6023806881d31564074423b8ce21254321422b911e0df2074c0050972099c11c918f03ae136c27584e9009e09c411c823504760a0c1a4842726f208ac29885270c8209cc074848d0fe109ce1398eac81d3224c409885d1f5e3ef44b680e90c42155c38d88230fa219a40f2881f1b8d09c62a7888a84cf0e0c359837e83e717ac91c8f5f0a41026e04d82d9091e2bea0efc26704e2186a0ebc005082a1564462419b8c423c7c2ab4005852a00140cd9069082a077c7ea80430066136c28584eb0022329c6038bf5186e075c1ff8041024e44320efc5c923d9066e00284191e1a3fac803409b892a0b62043ce2f04aa09646934005832600142938294800b001420c829503be3f5404392a30296026c04381df052a48e40028419254601c42f8845708923f548f6813f00fe20040a5812309d2126447c85bd0335077e0028419010e47b4951814b1279071e4f682ab15fd03a64b687370e8e220408d87ef01e2354206ac1f9047e0b6a043c087000a1b64521809b8ab221a2043c2950a4e021c0028419052a3f540ef4087800a1b4c2888419010e03a427582950a96021c00284190a2207cc06a8801052a112422a86d3093e1b6420581c70bda12e458784e9077a23e404d819b8336117a04dc04b0eca16f404d83372259001e00387e883e700140efc49f1281021e27580050da6021c5298087000a127c36c840b03e601fc400845f120613a40cdc7e911d6001e0ac8d9f1a36001c6e4408791060a54002849f0db2102c0f9808708be149c7e74087800a1b4c24f81df010e066a0efc941000903a60cd808101d1071e00286d3038e179c31a829508aa16c411f84e526761e8c80f41c7800a0a5424f86d90a4e24f2074c19b010e03a20cdc10302ae0ce499d4005833600142e0419b852a066c883804f0a4e23b20cdc2951246001491c8fc70a4e0e02006cf5d141500160c9800480131fbc004874c800b13ac002400b9b2205b46814005852a172428784db000a239c6d18fd51486112c195804119c6358c70e8df71c0e04943f781e90196244a002c19b052a290c2878fd50b92077c00287c31ae90016227844b0b52143c2e484db1faa0014685816d1b390016067812700823f542258895086a07a42d08cc71b1a0ffc39487270e361d9c399875f0e8e046c002800b001a025c90c83c9043a0a1c6b685cd1dfa071c6b745a1824e01043f7816d0e9a49b467f41df8b9227ca0cdc5c9123200bc43281270082136c3f7874d0e8e19342d08e471c9a0344201871b0336077c0f58e1f1c5238e416f823f2329193643284db052a172448c87ef0e9a00bc093864d019e247c43280410cea3a6433b90d10a9e1aac537467788aa115c2d48e8724ce079c0f08e5b1c4e0b7c11f918c8ceb07a433281171e963a2c1ff87c908aa4922326c2950b92143c32688e71faa3eba326c2950b92143c4768fd51221172648d90b08b43248c1c0923f14210e061c088e6852b168414a858f0b22172454645e589723b222d0c295032617942d0814521de4a8c49445a1852a16840c9923908b643a444545a1852a064c2f284b91d92109c2d084190ce916860c9864d11e622a445c8a510b32168433a464da01a455433a45e5852a17062ac8b6a881319142e040ff8d2203fa1b2c12d08110d36311834c83ef04948984101820217920f6c1f706c906de2f381b6834707b40d144f3871e19da24fc14505cd0d4e326835282ab055433f42d99676122458a42958ab2127c36c84f320d21b5c288850f09722a1c16c89190326239c549812d21c229444008ec91132)) (q (ReplayFast.packedGroup 6 0x2f82207c527081d11be237847726ad04de3388136889f127c190440f83260c321f5d19b0f710f761ee853b0a7a26d2190c9ed13d627bc3ff89f0861b470c44541e5889e2844486405180a207941bd830d0557064c529845e83cb01441bd8193061a2ac2028c051061a064c1558445022a044c858919d00e601c409180250982103c2c78043016630f400883eb095206fc0198941111a2ff463a8c7d17f631e4634832109ba0794457440f8556044c260801f022a01ac8588051061a103c3d180a30a5e3b1c228894103263f6c39e440f861a01440c98ab085570144186819308bd02e61ca822680a3014405c837d0df202cc9a140b980a20df42a5837d016618ec028840f0c4e08fc11c86f9061a064c2928523118e02e432b865d0ab60a941ad88ed140a284c15580691d290d6e1ad85e9014616c4011931081730df4059819311f2196405c84e90b420be454b46598326156458982a5072a168425e93988c4f114432c4009a00a0022274c8971055103e1868407832627fa028c37d0c760c340c980510d12103c85884070229103e18687ce880f29ac764842d09d22b0a186c30d06f6149c1f4c19323861932186d1c303260c34189c5270c990c361be80b30a5a149c0c980510d16189c38b88c701f60c342ad855d0e260a9456180e10e520c4a186c6270e2e03ec296837d0166231c040852700a21a2c806863b0a564c5c186879d16261584203839f081e2abc49483e8861b064c39e830d1ff6471c24f847722390c361ca830c8c4f149c520445f88be189c5488d6292370db448d4a6b9d8a1bf248cc9191bc128f64ba894312ee28f44b9465981c229ac23b92f48ba31f544e045a19c0a36240ac8dd8813742f422d8acf11f214942e58a8d0c36026c33185590e7a12f653c836d1c31026e292861b0c82172c291831520f22b1c2dd85610cb212f402490ed0d2a026c22a809d0ba1026e04d85a110552b3e291888c959743a413f8ac294d711442554a13940a2d2c15540bd817a452c05d465989ea19642b0493788ee284a467c0210375219649b8cbb02d2351a3a5c8650e96356c0bd8cdc913723e453588ce880f402c203488d81c22b7c3e1cf530f85078644681e7113607840ac8dc49593346c0ad8cb08b7f158425984f50b7e1ad2563c591085a428a561c49f0e79226644c89ea957f3bfc1874ab780da01c45a44ab581ea1c5a559cd0b1c3a056c6f24ab1925622b2557cef507d12aa65f28c2502b2303a437c4770cfd0d56504897113120d544cf46658cca3a52004ce0b1ac6348c6d190150012383a181c30310dd225e18d8896954b00bc0198d8c954314348374a878d560d5c11d86de925724ac5c88dc2925705740b98cd4914f37ec6e7815b19e107460e8892a82ff39646be817b19e105f64538aa502fe05f4663416b95422a1c0b5817d1aa12a9667b817b1b092a866ea8d8502ca39aa54bcfcb1bf52a5694789c895272a346388ab88c4f189c0b18dc293930a444e48ce302f2358a548c15d1aa119963328e9c950f366c6f181631cd524b64968c2494f315ac53c8de082e335d46fb81711c9529ce0438e411c52096c695471b8e36341a537cfc909e929b66cf815b199129ae1fb83fd1cf929566f0815b1a0d001e400840b11ee001c47c41e583d60794710492b8b7e24aa529c115022601ac92b4a1182ea05c4654431981c20c62467c3fb07ea39ea463c2330486186a43ac8751409230e67a8a111ba502e605c838901351abe46188c7119e1aba528cdbd02ca356250ec63b0c724342457c6c726dd0d9650e88ae82630d940988a50825704d40954a519bf204bc0998d5e8bc70fdc1fe8e7880ef178c03b4a2186d22882457c8af1bf9290e8f88c28880f101c27a4a31a33a0454858911f26851e4e2b587928a1f16ec331409b8136143a50eca1d02ba05bc6a64a1d9b7e058c6ae494186c2250244bc897143928961528e18943f062c82f48978ac6225c8314a1182c236024f9cd7d1b9e0584678496f828248d204bcf8f012d25b61c287ae92830d3c1b48a90927b0c6c35c843e925f1ae418d82ad071222dc7bf47dd870e44622fccf150bf21f72494c06f0145248e0b08de0923f3a2426e8dae8f43470c08984c11d911b3e35e880f0f421b3a48dcde114f2386248cc1591c31244e5af88dc8b8b1714489817502be3332489cdcb02b633b22e2cdb91bea05a466b431386260c348e385c49223428441a8723071610fc1d788ef051a281418d8a1e92070da496148fd8b96019a479d08920e62a52477c38b1e65239e1b092ce918b4e0453648878d56221a45cc4fb155122ce8a2937c915b380467b815b1ba9229e6848e6b02f2366a44accfb1cea05ec6c4479b8f362e6a0cfc6c3033d098e103838704c5224e84881148fab1f5478b909491231ab436d419d89620e1c8ae819c911f074c87f4467870e119a3d7c2b914e102de14980b688874a6c3d7844280ab10cc218805500550d4e1ec8352910f014449742ab85562d42441c6210d2e19148c4432f871a2a5c19748818d2e18843228ae08b3f1a8c2cf48698d5a4582432c74b1c19212e0a28890904f052c81a481fa3ba30a222fcd851c0205646ea4007800e117a409cfcd1bed1fa600f80a314711bde1ae86210ded19561bb86548fa7428451290e2826f33dc09b8e6a8f93042448c464d904e) (ReplayFast.packedGroup 6 0x4142ac8448835f1e3c059879f02c6183c3468617035e152c27a891706020f9a224c78f01661e7c0b180510c1e185c2c885950b26494c39a8561127245ec48b83e7955209ec87a410580a2153c0b1878f020a11ba195c58f0b221a1c36d86df1f023fe216fc2df0491003e3ad875f001d07b65a68c30821b08fc0f6405188920144086857508ae0caa086c6870dbe0f9c0a1844d20d60432226c6870dbe11341f3c0510892298a028c05100860efc1f3844f0aea15ec858923f05e21162227c3e7089e1a1c36f83e7089b014430b868f17120d121f3c05100860efc1f385750af60bc48e983cc87cf1a1c36d84b5089211347a985310c2e014434783450d0e1b7c1a3838506921b6c2c887df15523fac08280a725f6155414b908f07ce060c78d882d0e3a4c0482688f2820b1a1c36f86db0c2e1a3c1a28347190a41ac307861507060bfc082444d8892149c2264459a5f61c7a028c68708b215d436f805120d64672254c8cd18f22fec3a88c7486af185c7f5881680a3014422481630d0e11642ba86db06ae12a425acfeb0969058e40f91dd1812058c5f044b5a50a02cc05344a988b215d4237d06b06f911660288449127d01461ab852700a202cc02183bf156a020422486150d0e11342bd88b11fd61b7451d864c889b163c2c886870db6162436f84171ff10d5e2248459065615d41ab4167a3e2290c5d9816718110d5e3c786870dbe0b943048b8906ae1134521432b86562ecc619816918111166224852708af0fac227c687247e476c36f44498afa3f5c34384490dbd113645a830a8893051c7f5818e8857018402d84b4881f28743824407970a27b21f4c01900ba043a1efc5b51211026e0c9809a86db19bc8b2409b8a5e026a1afcb7913e90cce030805f09510cae5418c1b02ea2ec213fcd071246365a04dc1930135084e43e8a59070e2b320eac025021d026e01d832b271a084c2ad81d501360ccc053827f0e3e246a199c03b03aa00044ff82dd26fe0cca195c21303aa026c842837e8557087c9aa4213842609b401d42138076026c0ea82ab271a084c152832b0e3e0cce1b680b8865727fc7da88f906be1cf2155c03b01360dfc00082ab0623148c76042ab813607541a4845b14720c44109c21308b507560ea82ab00750c86738856b1ce501a6034889883ab149c01d800106560c8404d803b00020dfc159888b240649cc96f8f3702e243d40ea849e864300ec000832106571bf450e888a8643026c1a4803b00020dfc445927325be0c8424f8a4d04fd0c463cf831110de0c8424f832b10960f7a109c71f14710756708827e833310042f140b994aa386204dc19307d20ccc04d80b9007600042ae804f0e7a127c394923a817300ec000845b0202075204dc33300760dcc1bc819900760de41998233048608e41b9809b1ef202e204dc03b04da103c203803b06f20ccc1198243047e08e41b985610c4e4cdc56383950b42084c15888ed114a449404d440f8a4e101e01d837906660dcc203819981ba395c0cc814105622292203c03b066608cc121823906e6101c17080b9807609b42b093370171101e199803b06f2116c119824306e60d24080852d1dd62294190826d0ac211dc24f8acb104e1162199c33307d300ec29180368667064c51c833300750d0629389fe8667222c155c2dd00020756295869280a3010c1df90d125be0bc201dc03b032614ba01dc333007607541558051007645b4199c34100a20ccc1bb81d514a60ccc1f486f91f860754028833306ee0fa47da8193007623e437d834923a6245c05380a511ee01bc03691c90042007c10d8085152e13a481c842b143643d42f888ed140a25c40c586b912210fa60c9803b08b50cce0c9833300760754028845f22da294a1eec76710790cce1998341807642140284333807601443d783dd233a00ec0ea805107ba111419990b106620d0422483831de608e410784570a62423c38983e90ac2198c2918abf09e90fa6858845708a23bc42ac811506da01cc0388e490be219921eec0510076423c0ea819306660d0422888f908aa0d2429883210e26123c1af80050ab229e48b789b886bf0a9425e43418a9e0cce199803b00a2064c4688ae30ba90cce028803b210a00ec1c180510666064c1a4831108b63ce423b92ef0656113a199c1d500760e0c11c819308b62adc86283dd27350c462f285608077149c0ea803b00a20fa40c9833524060ddc93991c9044d00ee29383e9032600ec5618051066a0d7c7b381d507060d0404f8243067643e4237910b0cbe12cc39491c706660c421afc03b03262b0c0ea805107060d0404f8243047e113423784b30ac2105c1af403b80a20cd4916803a86bf4d34028859914990d060ea90e92392480c02883350326089a199c55b1fd9075620781d503262f2c61b815b183d07560ea840f00a20ae4538834106ee423c1508193210a204c50d821f140a255c4c4835f12e107560c9840f1562103c20381931472075437c934283ab01442078407233a423c4498051081e423c842819316221c4c1c18a3906660cc4203934303aa009408941d5a16211143448115061e153c039807100d6075431e8ef10b7d1c4e5028a07141225c435c8b0a8ce333246cf81611a8119665368ac911c237240ad8ce88a5f163c2c885e9194e30dc0c58b8a82f3314c5d98c2902f2))) (q (q (ReplayFast.packedGroup 6 0x9e40f6856711e901fe03f808f00b2014400982a500860efc17882ed0c1e18542298559073d023e02c80eb015e01442c78591080e14ec04740af81d601fc02c8051054a48e482380af186a059c64b85590959059e0288043087215a40e340eb802601fc02c8051208e02bc65185910b1e101c009818b186502be02887ca811f14dc0b9407f8026016402885910b1e01fc2b2840680ff0b64009829a80b301fc057857b0023158c0d7801300a20ccc026804b0092010c1df860f01d6023c17680590022059c60984cb189e1282008c2db0022010c0198c9d180a0e9c64741afa0920144199804d009601240098591194631446468b3d07bd02be03f801300860efc178810d015e06bc8e983bc835f01442c7859111d2238c2e788de815f011c02687350026010c1df82f100a20ccc64b8bd90872300c46b407f80261e24057857b00fd05e60288a8d00a216442c786431632322c58e40af80fe004c02183bf05e201447a985510b6e48fc057417380a2163c2c88b0082c7010c08683e100a205e2086c013194902be87483ea80ff07ec057801300fe476c7a9407f802601442c785910bd232948dc807e815f004c30a858f0c12164c98a8f491ea501fe5828b290a822d9a009c01300ba01fc02d824f015d03ae024804d00a20ccc82481ff1582163c075808e815f004c82480510666013402580490b2232846038b8f108e324203fc07f015d03ae6098481124d01fe028801306660134025858f0b2a15d42bb808f20d203ac0f98c7f216e01fa075c57700a2004c1998575011e41a4026804b1eca07ca047d04900a20ccc02680490b1e164448589211266322c560400f801e1c9a009c08f002602be028852e811f064c009c013015e12942c0808f0b0a03ac30486870dfe0144021858f0b22165461b8ca118fe329c12583fd026a0e940b9879b05ca09ac1b18367035d03ae04780af00a2058a057c013011e16141ab8585015e03ac7ec919881d709ec8cc40af86ae478400f92312331023e009858103f5004e02880430b1e1644009808f08ba03ac0868aa7015e329a086c58306560d5a057cc991796120421d80ae81d7023c009858314c5023e009858301d6043491f808e821b004c075810d0b1e165485b868f05ea014419b8a92821b03ac009858306ad03ae0098583021a2e240759198821b1a3c0868917047215341b68382821b160c2ca8297021a466214bc0510b22163c2f4906900860efc1af41fb80a2010c1df89fb02f3059c54641738736320a0b3c0510b1e1644581829682c7103455e40138a9215e400940bb8d1e0dfc1be80bb01c63d9477282f28177185c30482df07f5004e2938012815f190c58c407f986e05cc5e5401380fe004c0b3407f802601fc7a4808f986e31fc0ae8c1e80ff004c03f87cd02c501fe009808f002201fc05780510c2e1a3c2c786090b22165405d90b725220bd410e82d903f60b1c77c8ab902f230d40b78bf283f707ec347858f0b2a42dc17a82cc85b301448df40bb80a2010c1df858f0b2217a483480bb13f60a5e028858f0b222d4a05dc0510b22163c2f4885118c9023e0b180138a4e014414b82d905c2103424b86150c2e004c04780d91eee4ae405d440d83f64312170c3fb04f70b8413d43fb80a2163c2c885e920d246e450242978a8e01442c78591122e15542f4829720d20144502858f0b2227f450389d10b5a27d21f3c43919310f862658ca0874f132c278427984f2010a0f9c043077e163c2c88b7903e50b363888eb50c121a1c37f8043077e163c63f8bf5188e2de454782cd15750d5e61b86870d1a1a3c63f83a7111108ee286823a86572e248cc427b8c2e18248d0900084f3132c2688bee83ff010c2c788db11e20f1448341af988e0f8462a4179987e0f8462541058a8e46f2057c04307f60ff4649407fa3e63112028c32b015e05e40ff810503fe05e403f80af00a206bc91f8bd7118107fe0578179028a01fc20a805103f308ec28c4179815e07fc0fc817900fe105402888ca83ff07e40bc807f02c64b7c057841500a21a1c406911b09aa479c25286dc83f307e43c480af00a201fc20a823b03f2135434783eb101a0f3445241f985b201440d7807e820b48fc0b340eb828a037c11c8f3480ff01fc075859d020901fe057805100fe08ec189816280ff298c34380eb0dba02bc0288043077e185403f80810a4e3b4c458407f82c624043ef8e0900fe22fc88d81f880ff183c30b90bd00fe0c0417f827883f31f7c30786170b2216542b090e1127209ec4f58971031624b2075c0eb015e051420c86d900a21a3c2c78591020a146411d82ef03f22df2082d0b1015d03ae53180af00a203ac11d8163020a149c46c4105815e014492288bf1fd643a4034890081d702bc028858f0b22446c5be40af86561a1c36f8105015e0c7c77440af815e133a070cf750e1902be08280af1712059a057cf53020a050c34386db015e07fc07540af88a203848e980ae83ff182434380b314a60b8437f40eba3521a1c36d81ff020a0b940a186c50c2e1a3c5f483e91712043c1a2801f01d60d5c06f840d1e020fc42544105820a0cae0288192820b0cac08283eb1ea6010c1df80810c2a22c43438feb0db50416028810505b206be56f80b31f69041629386870db646a436f81ff020a112402881af0d0e1b6c8d486df03fe) (ReplayFast.packedGroup 6 0x1aec441420d842208321a9c977051a28221a1c575000d0d062e1919284431a84110433780020b748a443338212261204cc685034a0264124403f80a200fc131432b851a1ef2003c549000d0c66513898e862304242fb4305952a117a003c577000d0c0e36183528023004477542f980220c6217ac011118d0bce008896e85e300447f942ed80221ec2173c0110d950b96008867e85c30044374408b8022022a0efc01103bd0b7e008849885bb004489b42db80224bd2117c011045d0b6600886cc847b004411e42d7802240e2166c011078509b6008826c809f004402742c780221ac2152c01126750a6e0088f38852f00449a1427b80223b9a13cc0110c9d09be008911084d7004499b426980224ada127c0110d65020e0088082849700442384243802209a2103c011246906c6008923682070044081417380224982083c01105cd02d600880b4820b00448954037802200da07ec01101f903de0088eee81df004487c40a7802203da044c0110c35014e0088692800f151c2aa80070a4e014c29880a70aa2148c2a988cd0486022408288f901de06c42e84105820e081c08287b3036228044ea89e320122712053d06b06fa081c22f40538a4e014c003801125f614c410385530a4a04f447c89ff08be231c32080a701de1d9440d82b91d52107453840ef82e6281a053c0ef1411014e29380070a62029c2a8855300a6090a053c0a720d6081a053c9ff014a029c01187e2840f044c08a802700e60f2a101c2070406251a10ac2811325022650589d3011206620f0c3691751014e0f0834900a60c2a0f0c1e106fe22b438f845e83c3042c12581e1138a256c4da86510fa6423c51e41e18faa1a5c0f090a9070a259410a83428497282c4ac89c313a618bc285424393ae279450789b703fe12dc3168369123228da029c053144108ae4b98397131507fe0b38a0c83c31f542d4894b0c62269a0b3c9d709f62792033c645171a155a029c0671561001e0298167000e07840fdc5551411078608385310aa2154c082ca05140e27444d889df03c228d2003c00700a6059c08241e190363aa441087bb15d23f844dc419993c23f844e141058a4e15542a88553033226dc50689e5138e04144eb41998332282c4ea89e302e613ec74a41998c8a14c40cc810b0e1220b438e85570dda40bc49586970e5e27da0d8c645021640948ac4199822a044c8ce806b003e028c35a80b91256229c55982830d8e282c0fd819a82cf014c00393690a660452082c4fb09123a52029c053020a281429885270aaa154c22f8a09140e27041a487d482c72c845064105800e149c082413180221392029c0070aaa15448358052820b23b422f891713fd014e00885250a4e117c4ff8349122e0e0c4768637118e281c4e889b120ee190450489df0c5a1102003c00700a615442aa85230a4e172c2988131020a00442e5813100022ac416e8692820b1c7c82083ff26520412098c115022601ac00f80a302ce24ac098810b03c21fca05ec71f1561014e003852700a641ac08a811300d6007c051837d1561014e2a985630022148c29386c517d23b048358163211e1ab478191ff0226014c23580bd00d6048c848801f10ba20040518681114e02e440987f5033206c41d49004800f154400341fb936612244e141e1905e20b43dd871d0eca26344f18a0b06d627520b3ca0d136e283c4f2826f13ad04c650289df140e274413789b082171ae436089e081df26dc24489c680cf4bec4644007800e15542a985250a46149c298845f13fe245c033837f06fa090c11f80010f660d6a033c0110d6600444ff845f0706231c4b685cb01de423c0b38a0d00ce283c13789e481df1684320845f13fe0e0c11f88f7248a20041a485cb0e1e20b438e81fb03c2423c0088a9702620bac22f8349154a143c44d822b0e4e1a543a186f1151604c41d48829063645bc6e180ef021507ee0088315211e0be434a87130eca433c5454007800e0d020f9c6a1277d07b60088304838f004452641af80223b020bcc0110a5241820b9c9c5091226d2090c68b0dbd001e0908006827b0da497e41218a4e117c00886070c16231c31f86ad06fe004418840078a4a001a033c96713aa2744033897e800f001c004c52708bd001e2aa85510aa6149c2b18173000e178435685b10cc608fc51f4007922e148c2939245024216ec2de82eb10021b1444d88f7000e002409883dd152e0ea45528e1922de3dea004c0110daa04f2003c01111ee200400380090daa1b2c16b822b07421682090d245100224945b680a30046007c1f78121001205e447b83a9152d05e600886d50d960b5c760837c82e70044463937082cf296454d8b2700ce2caa0b1c0111d821b54369410d869624ba07cc57f126d03ae5508a8681770c5418140b38a861bda057c34b0701023e094900e80271924009407f8a96179a02cc2b30cf101461a88466808713042794013870e3c4a008c01300220f1c028401180a215f400880138026064c028401380b201440098043077e0bc42c3816280b30434028804300b2161c1f3817880b3004c3c4801300a218547a980f9079a29f42bf80bb02f90146009805100860efc2c785910b2a016403f805f00960134199808f18662e5461a8915123a0eec0de80b30a7a24ea047c07f07d201fc02e806100b2004c0288521035e)) (q (ReplayFast.packedGroup 6 0x32a0aed07b002a1b820a0c623092a22cc90f41298af20d0a083d28507120c9c2a6834f0aa249e408581071e3a04a4418882d106a1dbc3c3872309fa256487d8e5d0455041e085870725560e544b8835521f61ecc4ab810701fd04a6942855102161534193927907121c1c78e8831105a20d43b787870e4613f409490fb25561ecc1ca8943043e03fc101846c82530e24942855102163c7441a872310621dbc416878709fa19141a78123029e0cbc217895f057e2512091c54d084e18e4535411f831600ca047c3211c0900fe1a98977131e13844d2403380661cf4355803f1f8626b201fc9eb007e00cc39e86ab13e2216c21a808f12d602cc4cc834d12a218ec1058a2704d6260c03484ab13960a5c90940b380860b82047c03f13e200cc4f5885b04a2023c4a880b31332438c3b48ea9153e047c4f683850c560b8208fc03f13e21dfc4f540b38c8a0e341ac872516e219f435b408f807e00cc31d8a2700761aac8c591fd052e064c40883950a4e168201fc03313d6156c2ae8015137a191c01f89ad00d2188c39e86ab1e6e41ac36d896b1306172c14683610cd61fe43fb876b033a438c4cc833f12a100fe019917b0e7900ce4f5885b13de18840198999057200fc4f883910e7a156c2ae862b13b226f401b81b31396260c4f38543096e404423a8823078a1fac4d687ab13d20a0432b896b04d21dc201fc9ef007e27a40478f56807f27ac4f7803f13b24a2c416871d1396150c8ac403f80662664140896b13d627bc0e3826d0d2a260c1b7838b081100ce4f589ef0c42216c1ae89cb0d4202cc411881b0fa23aa401f89f10c8a0ca4204928b1eae25ac1c289d9006627a201fc9ef13d6272c05988210ef6208c3ba854306ba1cf431088570ab6276400a84b7023e27a40918983055a11d42618421062a21a44f381ad078a25444d68e5d007e25aa091c9ef1396047c4f489eb0ab6005405988230fa21cf4310936900e2172c976896a823f15744de89eb0ab600544ec80b310461fac410873d264e203c15685cb26d2260a08bc0370a5243ea028c54300a1041e0e1860281e70a8406ac293001d032e150800e811f20b438e84a3139501c61c9888e80673d8c0e981950cb6073c10b83e30d4a1a1408f908a805b2914007401b80e200b46978033003634b40b78f991a4500b600d8d2d00b600b4019801b1a5a00649188d1500ba018402f805b167e08e400783a102b234c43f08d1a806732c4019807187d23452019c01b1a5a016c0b6802d9dca348a00dc05d00b60fa468a801b196205b40c78d228037006c1f48d1500923464019804b0fde349c3a7875d00ba016c00b805f00c22cfc10e90b91a4a3b7c11b800f074634ba00dc05d0032006c02f82c3011e34940dd802d047e34bc1648306805b017c161801b011e34940dd80330096012469381dd1a3204a40268d3505d632c401680711a2a1fbc164874d1a5e08d400780cb05a6045c1f98d3b24fe34ca047c2c301e501c61618ae28067012468c804d1a6a137469c84db0e6201c404782c300920c54025801d0d8a0c3c571868b1a2a1b7416580331a4a43ac699408f80e2012468c804d1a6a137469c84db1a6e1cc40268d350092012c18a8d1909ba34e469381dd02521b14047830f0f020ac441b8106806734dc024804b1a32013469a84dd1a72349c0ee8129006603540478781020f10dc691857d078d035669b8049062a012c18782b910920ac41a5804d1a6a0ec401983f50d221a2c0258d2703ba012468c812900be0bac69780f31a4a06940fa80d50b2e285c65887270876404a079c05d003213b2038c04d1a6a012468c84dd1a72018402e84db0af61462018c2a7001d007e91c823b1da5003e00781411bed003e00781711b99003e0838e4901e6061c038814f0246057440988eb016a42c471f920705d60ba45c482cd003e387c71c806f07e2104420c80a31dae00c40f18e431c9a10d410e800e824f47847ea801f241d041e0c38127020e149c4094107824e13dc03881711b9a23ac0ae8be91c7e369404d81751c8e1e4c26d84dd1c8a13dc0838b890dc5041e292817705da01ac08341778b7611fc88a4175a3c23f5400f841724621b8a0b8c527024d05060388192826707ac08b407182823924038857502650506038813309ee001a038c57900e104160a08115000204120a3c023077222c2038c0711aea050472581471b9a05a476c8cee828f051c45e8d74828f15e4038ce4b00e2035c05a8cef224235d40bd85791c9501c60bd8cef00e23b62099c1271bed04b6239901c824f392c0c3817102ee057c0ba8e3f1b9a33bc0c3922f01ea1f84113412381a203240618e4719de46cc69540f3826a04cc093812d1c9238e46d28d7501e604e417d853f09ce014a038c0710afe391a038c07300e204ec6d281491c9205046ba8147024603746958a1708020eec72288150ce90eee7248d75077613348ba8e4b08aa43921ddc401142e38e46d283a71c3e0eec4218740877707dc3cc82c31c7e3b7c11f88ce874f03b487b82cb0e890e963be8d96864720c441787d10f7e199c83a86c8823b0c8c08e8a6e873f017402d818e8737183402e92d68703197c38a436d8cc2196c785436b806e0ac43b043678a1a00521b1c5d30b9a2bc21afcfc105b90d6e11d906a86af0a4c4a441c584ae07145d080788423) (ReplayFast.packedGroup 6 0x8740c9803b24fa1aac20d81d702061c5c0ab808b01b64de423084d30e52039c05f82f104021d2c0f288a324fe0114487801f07f207a4019887b13ae310429b8e1719c2140414a410f86ee3ad43318268807f00fc513810f0f4e2692087c54b00761aac32a89a4807f0c6401f8e5d058600ec9988327072a15343d08aad118a2da201fd2851cba00fa06ac42724f212e455781ed09e900e601c80d504de154c01fcc410a9643ec086803e81ab00e406a810d86ee2dba06ac0d50071041e93c8cbd013a012c02984c102ae1e2c6a48a5081ab154c137839504e602c60c9811f1c0900e6513803906ee3ad410780d5062a18ec2a98ac712f626dc4b1803303060d840c5843e8073035418a863b007202d4058897b255e2642058c66105b60a7413e80b0807303548ce863b0072082c13540b18cc202c201cc63b072a084c78c81931dca00e48e440d59352041c06a89b70c7604344bd81090d521e3407589aa821b10b4589837909ae045c97d8394820f26dc06a8a27085a2c4c4bd896313660d840c5893c81ab00cc06a8a2712f5035616180d506ee083c8c5841f135204241b08d77063626ca06ac361136e03544c88389136626a45508505135503564c884c51351029e47d88ff15462d540538ad881973bec302824c81730cac06540b3935202cc9c6803a8167274c4d4854d201a412c059897f093a2732059c9a901661e9c4a640b39352412c4bf89d313522d8418d869d0e5a126c41a85d30e46239c1468293129a26544b389cf04de041a057c81d1c29029e34c86b907120d2c156831b021a02bc3bc8397116e029c09a8791101606ac1d592b1019e176c2ec40a7855a0e241a585dd059d0286136856081330a340074087814e3fd2008c011023901de00880b280cf0044106406380220262030c0110f49017e008807680b3004402c405d80220b1a02dc0110d4d0136008869a80970044342404980220552021c0110085011e0088278807b004423d4031802218ca015c0110c5500760088628803700442f94019802200aa00bcdb31b4615ac6d84011803a017402d801b0322004400b80190392149c2a583e9014627fa00cc01b003200ca00ec01b006621e400e80198f2e219c00c855d109d006600c885510d600440268062803b007400c801b006614f442a886b00ba016c02f806124821c64293835d06de0dc40d68848803b006400d80330a7a21ac42a8011039200540bb401b806215d400e8879007a004400d8852803b00c42be85750032004402d8017003a01840f1900d07d214b41e788b1111500c6018852700ba016c0c780110b1100c602e805b00be01840188555248100c6018803d8aa6213a018c01910aa21ac026804b006221c454f8831105e1fac3df8c9f10ce214c6b385cb0b8d00c600c885510d6214c018928510f24a2c0dd82208063214c1f4801910aa21ac008805b002e028c42685410912073c2bc82ba80331544019886b07d20f1c008855b07b6072400285590a4e213c24783648023017402d818f0032005c0238157007a0044018857b0aa60772023c0110062016c0308553024612ba01ec0110a9200c2008c0310856152c215805b00c212cc21180310c72011c16b883f10d6017402f803d248200cc00892430b5e2112023c05d00b60184018842b0c7212cc21181910032005c0ab819d1d8e3b2423b82df034900f602d80610aaa15742594031806215540188551009220fc008804b008e021c01e40498022012c0238277050600c42aa8551007b017402f805b00c2490442a86c110d621e43108485032900c6435805b00c212cc018855d0022121402e804b008e017c43c9241109206ec310864506ba0ca40cd85b9107d00c602d80110096011c02f8031205a0aa413b803c8063016c03084b3009210ac1c1886b04de00c2024c01100ba016c0258019008e017c1e38035022240b478382a3007b003c0438859115500d6182864c802321ac01e805d00be016c03084b3006a15749208019002e055c19e842b070a11dc3bf8011011220b431c863510761c7443c85ef10bd00f61cf803500ba006400b8157066a15dc087864c806b017402d818f007a15dc00b803d23c207ac01a805b00960064023804900be0184259842b13fe2ac4903837f1ef202e413788a702560a9c4828659102500f61f480170a0e497402d80d51dbe35a4050803503d60dfc1198349009600f40238067114221ac424887910a6014441f4067870a017402d805f00c221ac43c92410376019a0f5c1eb03e9067600b91e1033907ae02e80190406043c0f5420390d6016c00b805f21f63b5c154883b052617120fac05d0032044422d81eb802e47844ff40d58ffa234422891d2806b121402e805b0032017c06a8111108a07ac01a90af055100d6857803483d721ac43c91010c42208c3e8937d211e20fa01ac86b00b6005c76b883b052600d206ac86b00b6017c97d883b05520352018c031107d0776806805b003a01842c483cf095e18e40ee41e380ba01842ba83e90a3a141c94291d283bb1e9c00141cf809a012448f8e928037013402385431d2e006c74741bb8a86214a0d6c83b25f621120d2c52307d2141a0cec3e913fd065632282b482ef01340248676803711a400d403180b6017c128828d006105d63238f1082e312e40d94089884618f4044416f90ea)))) (q (q (q (ReplayFast.packedGroup 6 0x18ec01280b514fa0374051808514d502d6010863b23fa007c01d801f004218ec8fe86fd016a02940128689086a15442db90e90f8502d6010863b0e06009411984350b820be43088a6a814b162401d4025886a008431d900d0e060ddc012931707a20294445843d0afe064a012c0a5086a40340128506814b10d400f8b5f23860454089806b0fd1008621a801f0042061c0528021030e02d444540c1893e162401940b58042061c51c801f23850296868809594a6116a048c01f21621622010c4350042025404880a5145e116a052c01f14a6338a048c435214a4034012c19325d20f4c2bf843c804300842a0894c804300840488e1b004a007c48940578afe00ea012ce1b0042025400f916b129a4ecc4a24021886a03a470d401f9c760dd400f899f0042007c0fd80248043007c82e89b1003e38ec1ba905d21f64034010895324f20f447f78a288043007c80689f50b16081471d80250712007c00086fd0c3a0d244ed85531381007e010905d21f638ec00f905d1c760dd40129279201a0f4400086fd0aa2015c32280210c3a43ec4a980a51fde28ac51191eb0bae1a641c48f1d227e0c8c24290a50879029671d837500ae1c1c87d80b480af009471d837521f64034052855500ad029687d900d014a254c01080250aaa15445248a330d7a22e451640a5804238ec82e90fb003f0a4c052801f001e43442f592d721de2b42010c0c120ba43ec1ab8e3b06ea403401089b7136626443ac89ae816b403402bc057016903062aa8024814b003c2f5891725ae28e202bc39505620c7c2ce906b009e3ffc07e84bb265e17b2012c0c100430ac4000905d21f638ec806831f0b3a41ac0278057097614240de8efd0042009418780a5230a222a060c09b1c7502de30280cb01be091a05ad06b009e19ca059c1db038902761a88adc80db2194461405784761b7a020c06d185500d61799308805f00bc01a80b71c0100d601780bf006a34bc06380c1018a399c67b8e3f0afe01043ec80f880830b9411e822d01dd00d605a802f19ee033473380b30186064a017c0f3005e00d48878fda806b02cc01a910f005f03cc73480b301a236a402b84dd1cca010401780f50166361492f81b501cd01060798e6901a236a426e8e6509b610041fe80da805f02cc6c280d11b52049402b80fb1a5e136c07980ed013a393c1d38e251cd21374732802f008200cc094857f02d605f406e8a7d24ea119431e8231001e201c77881e711c240747bd8e2d028e4bbc07b8a1481db02cc3268343006502760598f9900c3496c0be405781e639a40688da90166361407680571c7a015c0798e6901a236a40598d8501da13347358197025214e202bc0f31cd203446d480b31b0a03b4092805708020ff4202809d1cce398c736803500c2393c08d874f0e921e0c3a181011f6e07dc281831c820348ac431844b02f9036e06d8e6681f703cc73480d11b52137473284db01664e8c27d80fb019227b207dc0f31cd202cc6c284cd025239aa079c0f301f602cc094864c81f703cc2c1814901663b640be40f5816a0a42079c19301e63754059831281e7380405981591b0902ce08280b281b704b473140b39c0203cc07a91c323b6393c0598343026e02040ab84c708ca036a059c0f3016639a470085271cd6159c01940f3816638046ea8ab102be39ac00380f315be3ed4513812681e738040af8e6b000e3f6c01940b39c0205140598e6b0aea047a064d01d1d423abc8739197246502de06480b719ed039e49a8dd481a3039c06888bd166204ec92d817d0aa24792073c0d117d236146ea816b126a03742d140db8752003a06ac21d01e503465f4831308bd030e2c2817c816f034406780c31cce38fc69792450f3e18f4223822d0496090c8e840b382be43bc6ea409f856e0bba04ec3f707fa39941d98e62811b172c3b9408b83160e2475f4063829215f40fc405d8cba0a6a02cd091222e4b5c00380e70b1100fe7a180588073187c26c402792ce0a044e7401f812a02da00dc2fd08c500160028551000a4a1421a803f0216017421380050a9a18ec00d93150f4e49e200dc427000a017421a8039144e15343d0801f004e006c0a982bd01f63c8c17a809f00c618ec942803f02061a5403384850116206493b81c3062a02344ce8e5d04e6268489f8d8906662732046c64506c6200c8678f15008a2aaa045c645070a0e5413a8f1b1cba0c3c418899d062a1fac1b187e509362b52033cf0520160f3c9738588803f027400d87a702ad006e213854d0c762bbc763801b098212fc00f931480c7017400284270a9a289c9428435007e00e431d832724f24c541c48063029e2bbc763801b0982007a031c645086a3c6c417882d0f7e1e1c196898b00c6175c44e8e5d069e4cfc52740638166359c4c0405d800a1534806401f80ce007a022c3891341007e04e823f0032069c83c8662800b007c75d8435007200fc513863b032600ec2b086ab0a96109c93c84b90bca0a947ca810300ba0404002808b00ce023423084d322161ca40738063022208042d28107026209cc1b684f4803f10d401c810d144e0e5431d854b084e00ec72e827b0e0649f435581030e2e134c00f80d50ac100fe01c803f008a152c87d9285158a15444e38a0d02c6263c501816713ca0c6c36740458a9600e401f810f24f218ec2138aaf21f6) (ReplayFast.packedGroup 6 0x761c58e048033157400c8a09003200742888021140a1aac001811f03260b0c2168e05072a2c4c1bd8a310622274200ec01900422814024801900422814012801d05c100ae01582e0804b0ddc00181930032008450286ab058606bc03b8523054228c41558a468033157421680030326047c00c802516260e54702802384e6008a012c2c300320dec0514019815a1aac01e80b3015a157400182a10d56047c0c982c3038e0a5c00c83850172042405d8d530a624e2c50d903711c9006616186ab052e06bc25f84c10572000c150811f032602d400c8179004a02ee00182a10212354c6b08537271502d61b082c3058237c4188832a8167462c056c02100690116022807f80fe263a022c021008a283200cc21900320d1a048c001011b09b41af9148811714f437940819e76023483d40419e6e0352010c2c30d8a006e01d80038aaa000a005c00b1c1d000e04580030082152400f801b0042045404885531f7d00862a4802113621524010801f06ae459c445401b80821c2c001854925d2007c5af83d3003e009400d8149010101060018549003e0104053c02112f501062a48003004a152431d870306ee029c8fe8040814f131401089908007152401280030a922dbc1a48551003e1e9c0028511014b267c4ef85051311022e2a48021011626dc0028a088117152401089b70007152431c8785084e000c535857f25d249d4212407f871225e202bc9870502257a01ac0351416015c4f681930136287a01ac07f12b20a4c02b89ed006a26cc24a800f0bd63d84784811f1c2901fe03f80a5134200d44d9805713da14ec24a80a7141a191404540a7814a268402b89ed006a26cc0a087a8814b0ddc513898b01470d84017407f944e262a01ac63900ae109c2a5803501462564149800f02de01fc1c040a3a1f600ea01ac54b00ae007c4c580350149015e02b898b0aaa28340518a0b014e456440d8ea904da154c0cc40a78a86274a051c549003d015e05380a306c200bc2a48377004225644d9829300ae4b6400740a7814615542a480a5941a01144d0900d13ee45a44ac8021000a26ca051ca0b0aaa2834880881b1d52154c2a88198808f0c2c0234095806614dc29e89d480fb06f40ea81c080f3007c443406d9e6e2582031c61303460edc124406194d20a14514405b82961b6428f404da1f6234438f86ae8033086c00c404786fe00ba020c021136500f602181ae806b18e4838803a8037006c96b92e9032601040c7803d006a0454023854901ca4ba4212900d00420ffc4d488bb014a2a6418d817e808f045401a818f25d2010401e801b25ae064c023812902fd011e023800f032604a40be85c3073a2252023c00f01ca035c05f87f113e6079c175813d008e00bc1be8383064e0ae4847821d14e2013418480bb0ce2016c6a88cd516ae05ec3a388dd25423d0413f405b81e201f408c87490ea60542026c1e705d6013439d873f0e721cdc3b187770e66016c0308cb1198e33a40b2812f04ae072c950897305321f044ba406182d2058468a8d6f079202cc0ec895f12ea068437a405b83ce0bac6a88d1b19aa3724097939f04ae1cac2498298809b013468d8cd51b92095c03c404d80fa01340b08d15079202b2026ccb1244e33a2023c86d0636210201ac81d0326006c01a86ab0afa1b7a01ac115032604a40c9801b25d2010401e8035008e1434910817d068202d2023c01b024200d47e481b30dbe063c0c986e325ae4ba4020803d008e1544296927b0da649dc5b682f703a6170c2de8245072a18fc02640478326039421385471152025201ad2e9008200f400d92d70082064c974925b00c2154415c805b070615f43718fc9167206cc308847d113e0bdc2314023a662269200dc04725ae064c0208325031e0394974803d025215f42a9803500461aac05391fd201a1b6c0d7860700563dbc00d4023832604a4030805b05720e0c011911304d1008e0c981290afa4ba40118b3905ce0ed40614023a052008c051406186fa2504036404780820c940c98061016a0cd419c833b22d64b5c0c780e525d200f4024838300c6011c36b86ad0daa06fc23c83d30252030a031c06125ae010419292e9007a063c0728193025200a40c9916b016a0ce4024838325d2018c296852b11520b9c1e580c3917610f44d48b250a86432a024c6ab009102d61be80a78a92221a030c04125d200f48b58060814b28143e4898a812b0e0c0be40818102025486540819d36365c0bd81651a0e49d46f0402391ba09fc2668cc702d23542001d01b0d12015c31c900d1d92000c93c808100460f3a051c43d135102562669022810b0a2c1478f4a810712dc26f84f7099a132c6c880c91b1901be375837d06d200ba033c6c5144900b6150802c804718e403784a71dae008c033808281034c5c213931480af015c51c8057003e1e9c04a407f83be0a82033c01f201a099c05240578f4e007c02b927325be01bc03580a50aa2147202bc01f06190096010801f13521e84012888b003e00844d487850076155431c86fd0d123b24381900d00ae4b7c1bb8005140a029c5b24057804226a431c86fd0d123b240408025003e1e1401d85510e0640340528f050b6e402c76b8377262d009600f802113521e1401d86390dfa1a247648703201a015c03f80dd24063f7c93a8f2f24f2019a010c4350042)) (q (ReplayFast.packedGroup 6 0x21c0a18336812340bc34f8a7f229d014e2e585cd112229d2016c55b011600541c08f6700a6029404885cb0b9a2244016851314c90296052851314cd024624783030bf2203a029c381012225842ad808b002a1c5432e8f6714be014c8358a4a815336ac73740538d86163402986210b3e12dc52d40918116156c38a865d07023d9c05480b500a6123c842852701860242054c08b0e2a19741c0853d0152123c4b240a98116156c00a87150cba18447b3855521323a5c394929d24f619da048ce8f253a3a5a045c38112e101f634582d90241019e3fc871d0115007e36f80d70dc6127c35681fd16da17b41518413047244bc00f405d800601f2018c0910089004e1ec8b0700fd00167e881d10021000e79b80550166019c06286ad00060d9c004800f112204a40db909125320e6c01885888007019c06286ad1e6e02cc00187d100aa027c32480331d96011c31a80ef000a028424785f50b9616ac2d3804b00fe02c40c98a3102120c4411a8d52800b03bc79b80b300061f4402a809f0c923b2c02380c500ce1fac3ba865d0846017400280790026098c0e180a925d601dc07985cb0bea1214241855f07aa067c05140f38c6a16ac114822f017638fa077c0c51e6e02cc00187d100aa027c3248ecb008e18d4033876f008a4c3c2e585ab0352032411140c58076015479b809f00061dd405987d10c92187c33485cb099201dc99086570386004c843807880cf3cdc059800f01124bdc2aa855b006602c406280668007039400185630f2a01e479b809f00aa02c405d87dc800701540018495008e123c0508f3700ba0022001c7d7000615c42b180b08007158c00140eb8ada0112050c0a101e6271a050c0a106d203bc01989c113724c0c075881a81e727042ad801501de00cc4dc89bb09f2064c08f8e1881df02841b489c10c4203cc2aa89c7170603bc1c589650502060c27589b881df15544e380a106d2270401380ee81e703cc2aa89c681e7264c050838901e625f41718027137503ce4e080a106d209b4077c9bb0d8207cc4dc40eb9d5212c47ab905515ba26fc10a896480af09b406540278aa203ac1b4800301da206c4128ea90eae09b408f80b9029e06047ab9055004e042402b40b9857209b4847855901720e1428d905512c903b61b4876481d709b403740e992d20a044ee40e7814e093c00d40918122039c4ae4091812225641b4801901d2250c14089550422255a074c9590d7209c44a6409186d200bc00d835b129a02444a786a1070a1b049df895681cf006407280e70586006c2b181931012149c84940e781ca158c08f8369128a000415982a5129e40c44a640e58aaa00ca071cd390ad634da049c7eb0fa24d4497c81c30506024a06ec6b91101036e01a8a0481af1b8c36f84171db90186195806081a30a3400780cd81c6445a065c023005d02560c5853d1c3500fe159803e8007000c04a40c980060782063c0030279031600184fe8187000c2e440bf80062862006c003001902f600188d48177000c46640b9800629c205ac00320f902ce00193008163000c7de40af800621da056c00310e5029e001837e814b000c54240a38006278a050c0031389027e00189748113000c505407f8006275203ec003141d01e600189a280ef000c5004069800629ea02ac003140d014e0018a60809b000c5d1404b80062632023c00313690116001895a8077000c4fc402d80062a02015c003165d009600185988047000c1be402183d2177a00fc0030a9d007617f813911a5006e00183828033000c0234009800600b2002c65d0111000e01280030066002408f80050032271c00d8a0d0042263c0008f950e0226dc298848713ae14e42b987d70f5a289c246401b801200644e380050006047c0c980330d563e5450489b7095601a429d8dfd08860d3c1b0895d134a263c08b92fa80330014001811f0326002400d86ab1f2a12ac0348dfd06c2000c0048069006600642b084b9006e1db44bd853b1d7d006e00180090ac209b401d40058006001408f8003032600640048e050662006c04d86ab0549006e0018560800b00741a48003023e0064004837b0c7600144c489c1141200843288a050e1e20d439183ad13a20c5407580a4800b0024001811f0326001425580691c2900660048003070a006c00f80250046007402286ab003200cc0c9837b023e1e7401583890a22264c4ce80051eae264433d88328057000c0198a09138e123c00284ab1c290096004802522f6000c08f84ab00d202ba012c0030136006a00fc01b0006026c1c2802a8037006c000801f0a4e1c0200fc0030326006c0008f95009a148c01b401d8012000c050401b800600ec004801b1d8e000c2558193003a01a41b2401d8d560a5a00dc0030a4e00ec0c986ab081e470c4e440198c3218442198431039a012c02a84c100a5002600f80090df21bec00181930aba006421685230036009408f801c809304fc16e4025803e157400486f9085a148c00d80030161006e01b81af00360dea00ec01d006e01fa00ec37505ae263c00e895e80372c4c1ca4009803e149c00d8003003e00240c9854b144e02f200dc01b00121aac518831f20de00240019207028a05cc04f8a271daa156488d807c8013000c00f81930011007e01280790006007c01d4025804a006400f8785014d0096001859b0075) (ReplayFast.packedGroup 6 0x2b400e80a11fc220c441787750f6a1f443e287bf002601dc03f84b720a62c1c5448d67001e17f407883d507ae3dc42d985cb0cb6171c3a6809f0386021409980ab0922094c130401380ba028c00e80a11fc220bc3e280030026022200ec0a300ba000c04486b900fe154c0198f25105e1f143df8ed11ace0f542e5936b0019001e0038079005220b43c3805d003a0e24196401d805220bc3df80a300060224025802b014600a441787bf000e007403b8079105a1e1c001808900ba172c2e7803b0b4e01141c4903a803b01e402e800301121ae403f8d670b9643f404f80bb24e1001e0148007003a003c010c2b9105e1efc02e800301121ae400692b100960f041b98020803b00a400388310146011400e800e8057359c03f401d80ee1f443f580030112327c006862501424c3c04f838f0cc2024a003c02900560a0404f805d07161ecc00082b9106a1c8c00180890d7200b402280c90c063a9c47793b5050a070c0198187062a03fc187801d17d2012416e80bd000e0a7c523402d80024bec081801e8057000c044805d0502027c35c802b018e0e2c070828d001d00ae025800306360222014c05d0006022435c800900f23d5c38480770ca60a0404f400980ba000c85380888007002419380bb0196002419380bb005e002400183270022029a004c0790052002475a804301cd00260048029857201741078029006600ac1a48373005a423c1a3809f070a00e42a880a30d82428401f8835062a1c8c05983aa807f154403f804b021200fc222800f0166027c02e80a30d82428441887d1008e1a2416e80492122001c67c8d72808f154c57780a11e8a011a01fc05d013e194c03f804b0d521b9c05780ad061e15440e180a30d8212dc8508831105e20d43ba87d10f8a1c8c01f82070816003c05991190756097412f8189062e17ec300820925da4df4402840310720abc7a5873b0e9a48a42d984e2807f027c02e855101461b0485088310fa21454003814d0aa61e84050804725c2003a01cc2b9041e00b41a38385211e027c0158349005200cc02e81870aa2028c36090a1106a1c8c88c800e805b00ac1b982b923860cd403f804b021200a4019805d1b120e2c04f8281007a003c03b81830aa21ab405188190076070c2e68f2b0dde1f9c05087db04de3adc023402b8572083c1a28153003e031c01740298572083c03f85630316064c014834502a6007c025841f062100a62b18193031601fc1b9804b021200a48e18d6280530ae403f8373009604241a4818b0a6e083c10e80af015a01748478347013e0e143299037014615640b880b9014200ec418882d106620d43d687550a2e1c8c75f85ff030a06042b783af0916034c03d85010512025a010c0390075002e0108391001500862aa809b2559007e1b9803e801f2744007855b0041003e02a800f06d2007a010c055001e14d4076881b09623aa4010809d1411008602a836900420154007855b003d0086010814f133e015400785350d421bc440d8ea9211e25c482a8a08804301540078535133e1d944128757004212e412786d11311008602a800f003f3ff44ef4017a33a470c03e834680230ac4000808d0b3a00dc18f906b072a03f418784c10832013c99781f1037217b2007c0330aa215544ef80551412128c40d8ea91fc2154c050400580d605142998edb0242017c039801107ca0012005c00b0ab61c5432e86410702155400b800f2206007c06689df0aaa00cc05180a10182123c1b485310335007e1c08017001e424494c855b0aaa146200bc00b0ab6277c146855b00160e044b4400b8ab61c5432e83810aaa00b4072802100a600a4005848f07b23a2c88180988017014c026802d0702002c146800f01b2445a005c3810e2a19742ad802d00520134835805301ca3d9c2aa805b001639cc05484f906021b8c01588fd1539002e32e86130c0e002c69c8259001e445c1509103019a07bc06f80b70e36386400f8b8902da0e92005c0d10132070c32e86130c0e445c150910303de037c05b871b003e2e2400b800a80b70134072802d0e2a19741c0855514e6440c0668083011e096c0314053809a0084016855b0e2a19741c0802900a63a341ec80a080a7039427c80210e2a197402983d91659014e1c087150cba156c01680291cde039427c804d005a156c38a865d07023d9c2aa802900a6003c06691031c1e15ac745405380a60182014cf6724160fbc1f6802900ea4a6449c8a72809b15542ad8f670e2a1974120802101420f64822811f1c1d008638a865d1ece156c034801501ca0e042aa86c500b601341b4893104822184769911b16ba2d0c1539031110a003c06783a1031a008473b405b8ab601a41c0855500b6106404386e5044d021e20c9122802f137400b8265060237240ad8dec8107038c691406981ca00b438a865d07023d9c2aa8069001e0334881808f093e0e1c84c899c80d30a340268b5d00d213e4739406987420e6481840639c6a38cc2b58dec80a71974303825504b238c469a90bd00c500b62ad87150cba0e047b3855501160054016806914ee29743108053101e1f9c38e80832276272a041c55b011600542aa802d07021c54303861100d23d9c53b865d14ba014c40787e70fb61c741ec87ed0f6e0b1452b86410c423c543fd8667090a024453a86ad0dbe1f1c36189cb0106))) (q (q (ReplayFast.packedGroup 4 0x4da2009c003000e002400889a1001e188497685cb0b390046001800f0c42089441187d1000e002400689a500823cdc018896125820044976400d800e002400689970d82003c0018369132a1a842144011a646266a006c0270005002612784c1003e00c4007804301a9001e193800306d200bc0118037000e00cc00181930a460252003c00f00121554001800701b6037443f887b12ee01444eb40098aaa003c001800901ba00d4003c00700620c9c0018369005e00440114009801a00240038031064e000c4c789b704da240c2a289e51042275c3df801101b607fc3e08d6726be280a006c00700620c9c0018369001e154472e8621005e008c00880db044a20843df80dd13ae27940b18d6680130c9c00183690586032a003c21d064e0062001c05d0012000c04486b90e12003c009807910621f44001805d000e0a04006802101d5001e02e809f0716027c41887d10012001c0148045017e189400e866d0142123c2a880328053027c0098079106a1c8c02e800301120a3485a803b0782239c025401d800e000c98780810019004e19380070176015a004c00700ba194c328864b013e02843908076800f01fc02e80130c9601dc329809f21fa172c003814f211e01e405180030112359c4058ea90011004e00380a300ba000c04486b9015e) (ReplayFast.packedGroup 3 0x279457484b716e600d451b803309ee001c4bb838f002e04a46cd400d8012000c1b4800d0716004435184290d821afc01380e8802300341c58009000600041b4895f0502060c214869500790036000800306d2102435186a112fd0026001800100dd001e1288059013100060038009001e00344d28011134200dc18f800100660d9c7e440018006003c310836900ce001c004801113420c7c00689a50006003c31080010026266c00c82510c920a3497681751d96172c050899126d24d1c0ae80150c0a0daa00cc0070012003403689a48027001c004800d134a00dc00889a10002165c0098961050e01c40d884ef124a)) (q (ReplayFast.packedGroup 2 0x440441087bf0ef61a8c310801b0212150c00381c7000a283466d802505a20b54341867d035211d495883bf00c90016001836900020024005800d131e440441287570aa2064c08f81811ac6053c8ff8f03211e0012003c00900060da4006800b13ae00bc000801b041e150c4c78109220220843dd86a30c42) (ReplayFast.packedGroup 0 0xf00060da400680090016275c0178001131e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26863 : (runProg 6 (evenMask 217) (s26863,get4 s26863 0) p26863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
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
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h32 h64 h78 h79 h91 h96 h106 h109 h111 h120 h123 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s26863 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3831,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R (R Z5049 u15 15) u79 79),Z1023,Z1023⟩,⟨(R u4 Z1836 4),Z6214,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2732 53),(R (R Z7452 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4120 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1181,Z5301,Z1181,Z1181⟩,⟨(R u111 Z2021 111),Z6578,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2927 57),(R (R Z7807 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4578 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1375 91),(R Z5666 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2255,Z6865,Z2255,Z2255⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u14 Z675 14),(R (R Z4943 u15 15) u79 79),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R Z1551 u78 78),Z5814,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2491,Z7133,Z2491,Z2491⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,Z5086,Z1088,Z1088⟩,⟨(R Z1893 u45 45),Z6294,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u53 Z2755 53),Z7512,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4190,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5369 u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2056,(R (R Z6686 u64 64) u128 128),Z2056,Z2056⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z541 u79 79),(R Z4680 u120 120),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1429 91),Z5701,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2294 u106 106),Z6942,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3337⟩,⟨⟨(R u1 Z825 1),(R (R Z4976 u15 15) u79 79),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u32 Z1614 32),Z5862,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2600,Z7191,Z2600,Z2600⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4057 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1120,(R Z5183 u120 120),Z1120,Z1120⟩,⟨Z1945,Z6370,Z1945,Z1945⟩,⟨Z2806,(R (R Z7659 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z335 4),(R Z4298 u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),Z5409,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6741,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z583 68),Z4722,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1496 u125 125),Z5744,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u14 Z2366 14),(R (R Z7052 u64 64) u128 128),(R u14 Z2366 14),(R u14 Z2366 14)⟩,Z3412⟩,⟨⟨Z916,(R (R (R Z5008 u15 15) u79 79) u120 120),Z916,Z916⟩,⟨Z1720,Z6002,Z1720,Z1720⟩,⟨Z2658,Z7303,Z2658,Z2658⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4101 u15 15) u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1152,Z5266,Z1152,Z1152⟩,⟨Z1975,Z6474,Z1975,Z1975⟩,⟨(R u117 Z2848 117),Z7744,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4494,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1326,Z5557,Z1326,Z1326⟩,⟨(R Z2212 u47 47),Z6789,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R Z3102 u123 123)⟩,⟨⟨(R u14 Z657 14),(R (R Z4923 u15 15) u79 79),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u32 (R u14 Z1512 14) 32),(R Z5782 u106 106),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z7078,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,Z3500⟩,⟨⟨(R u4 Z982 4),(R (R Z5026 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1790,Z6110,Z1790,Z1790⟩,⟨Z2694,(R (R Z7391 u64 64) u128 128),Z2694,Z2694⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1039 53),(R (R (R Z5053 u15 15) u79 79) u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1851 68),Z6234,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2738 117),Z7468,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4134,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1187 32),(R Z5309 u120 120),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2033,Z6630,Z2033,Z2033⟩,⟨(R u121 Z2933 121),Z7819,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u14 Z459 14),Z4604,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u91 Z1384 91),Z5675,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2267,(R (R Z6880 u64 64) u128 128),Z2267,Z2267⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u32 (R u14 Z772 14) 32),(R (R (R Z4948 u15 15) u79 79) u120 120),(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,⟨(R u32 Z1557 32),Z5842,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2506 u128 128),(R (R Z7144 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1103,(R (R Z5153 u106 106) u120 120),Z1103,Z1103⟩,⟨(R u117 Z1907 117),Z6310,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),(R (R Z7577 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z281,(R Z4238 u120 120),Z281,Z281⟩,⟨(R (R Z1234 u96 96) u120 120),Z5383,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2071,Z6713,Z2071,Z2071⟩,(R u57 Z2956 57)⟩,⟨⟨(R u4 Z554 4),Z4686,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1450,Z5705,Z1450,Z1450⟩,⟨(R u109 Z2328 109),Z6976,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3352⟩,⟨⟨Z864,(R (R (R Z4992 u15 15) u79 79) u106 106),Z864,Z864⟩,⟨(R u32 Z1623 32),(R Z5869 u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2607,(R (R Z7256 u64 64) u128 128),Z2607,Z2607⟩,Z3671⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4068 u15 15) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1125,Z5191,Z1125,Z1125⟩,⟨Z1959,Z6402,Z1959,Z1959⟩,⟨(R u53 Z2810 53),(R (R Z7681 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4374,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1300,Z5525,Z1300,Z1300⟩,⟨Z2145,(R (R Z6763 u64 64) u128 128),Z2145,Z2145⟩,(R Z3073 u64 64)⟩,⟨⟨(R u68 Z590 68),(R (R Z4909 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1500,(R Z5756 u106 106),Z1500,Z1500⟩,⟨(R u109 Z2377 109),Z7059,(R u109 Z2377 109),(R u109 Z2377 109)⟩,Z3424⟩,⟨⟨(R Z941 u27 27),(R (R (R Z5012 u15 15) u79 79) u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1735,Z6022,Z1735,Z1735⟩,⟨(R Z2665 u123 123),(R (R Z7331 u64 64) u128 128),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4106 u15 15) u79 79) u120 120),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1158,(R (R Z5273 u106 106) u120 120),Z1158,Z1158⟩,⟨Z1984,Z6494,Z1984,Z1984⟩,⟨(R Z2881 u64 64),(R (R Z7762 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z384,Z4504,Z384,Z384⟩,⟨Z1331,Z5570,Z1331,Z1331⟩,⟨(R u111 Z2220 111),(R (R Z6817 u64 64) u128 128),(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u14 Z661 14),(R (R Z4928 u15 15) u79 79),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R Z5787 u106 106),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨Z2469,Z7087,Z2469,Z2469⟩,Z3527⟩,⟨⟨(R u4 Z989 4),(R (R Z5037 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1814,Z6130,Z1814,Z1814⟩,⟨(R Z2713 u120 120),Z7400,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1059 117),(R Z5063 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1859 68),Z6250,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2744 117),Z7474,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z228,Z4154,Z228,Z228⟩,⟨(R u32 Z1196 32),Z5338,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2040,(R (R Z6650 u64 64) u128 128),Z2040,Z2040⟩,⟨(R u121 Z2944 121),(R (R Z7832 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4614,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5690,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2278,Z6893,Z2278,Z2278⟩,(R Z3237 u47 47)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4967 u15 15) u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u91 Z1592 91),(R Z5848 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7157 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3614⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3884,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1108,Z5163,Z1108,Z1108⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6330,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2763 53),(R (R Z7617 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z317,Z4266,Z317,Z317⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5401,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2080 u120 120),(R (R Z6730 u64 64) u128 128),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z561 4),(R Z4695 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1474,Z5723,Z1474,Z1474⟩,⟨Z2348,(R (R Z7008 u64 64) u128 128),Z2348,Z2348⟩,Z3359⟩,⟨⟨Z887,(R (R (R Z4998 u15 15) u79 79) u120 120),Z887,Z887⟩,⟨(R u1 Z1663 1),Z5966,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,(R (R Z7282 u64 64) u128 128),Z2611,Z2611⟩,Z3680⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1129,Z5223,Z1129,Z1129⟩,⟨Z1965,Z6434,Z1965,Z1965⟩,⟨(R u53 Z2820 53),(R (R Z7704 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4406 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1311,Z5536,Z1311,Z1311⟩,⟨Z2154,Z6773,Z2154,Z2154⟩,(R Z3078 u64 64)⟩,⟨⟨(R (R Z625 u15 15) u45 45),(R (R Z4914 u15 15) u79 79),(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨(R u32 Z1504 32),(R (R Z5770 u106 106) u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u111 (R u109 Z2428 109) 111),(R (R Z7067 u64 64) u128 128),(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,Z3430⟩,⟨⟨(R u91 Z958 91),(R (R (R (R Z5017 u15 15) u79 79) u106 106) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1763 u106 106),Z6042,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2670,Z7356,Z2670,Z2670⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4112 u15 15) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1164,Z5283,Z1164,Z1164⟩,⟨Z2007,(R (R Z6530 u64 64) u128 128),Z2007,Z2007⟩,⟨(R Z2885 u64 64),(R (R Z7786 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4556 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1337,Z5574,Z1337,Z1337⟩,⟨Z2230,(R (R Z6838 u64 64) u128 128),Z2230,Z2230⟩,(R Z3181 u64 64)⟩,⟨⟨(R u14 Z665 14),(R (R (R Z4933 u15 15) u79 79) u120 120),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u14 Z1520 14),Z5800,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R (R Z2478 u47 47) u64 64),Z7112,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3534⟩,⟨⟨(R u68 Z1004 68),(R (R Z5041 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1818,Z6154,Z1818,Z1818⟩,⟨(R Z2717 u120 120),Z7424,(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),Z5071,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1864 68),Z6274,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),(R (R Z7482 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z257,Z4170,Z257,Z257⟩,⟨Z1205,(R Z5359 u120 120),Z1205,Z1205⟩,⟨Z2047,(R (R Z6670 u64 64) u128 128),Z2047,Z2047⟩,⟨(R u57 Z2948 57),(R (R Z7842 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4671,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u32 Z1406 32),(R Z5694 u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2290 u106 106),(R (R Z6916 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3319⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4972 u15 15) u79 79),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 Z1608 32),Z5856,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2576,Z7168,Z2576,Z2576⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4050 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1116,Z5176,Z1116,Z1116⟩,⟨Z1935,Z6350,Z1935,Z1935⟩,⟨(R u117 Z2787 117),(R (R Z7642 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z330,Z4286,Z330,Z330⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5405,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6736,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z574 68),Z4702,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1479,Z5735,Z1479,Z1479⟩,⟨Z2362,(R (R Z7030 u64 64) u128 128),Z2362,Z2362⟩,Z3384⟩,⟨⟨Z908,(R (R (R Z5002 u15 15) u79 79) u106 106),Z908,Z908⟩,⟨(R u65 Z1698 65),Z5982,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,Z7295,Z2635,Z2635⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4094 u15 15) u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1137,Z5257,Z1137,Z1137⟩,⟨Z1971,Z6454,Z1971,Z1971⟩,⟨(R u117 Z2844 117),(R (R Z7729 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4474 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1317,(R (R Z5547 u106 106) u120 120),Z1317,Z1317⟩,⟨Z2161,Z6783,Z2161,Z2161⟩,Z3098⟩,⟨⟨(R u14 Z653 14),(R (R Z4918 u15 15) u79 79),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u14 Z1508 14),(R Z5777 u106 106),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u111 (R u109 Z2438 109) 111),Z7073,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,Z3488⟩,⟨⟨(R u4 Z973 4),(R (R Z5022 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1782,Z6094,Z1782,Z1782⟩,⟨Z2678,(R (R Z7369 u64 64) u128 128),Z2678,Z2678⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4116 u15 15) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1177,(R Z5294 u120 120),Z1177,Z1177⟩,⟨(R u111 Z2012 111),Z6550,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z2920 57),Z7797,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4570 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1368 91),Z5660,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2243,Z6852,Z2243,Z2243⟩,Z3203⟩,⟨⟨(R u14 Z669 14),(R (R Z4938 u15 15) u79 79),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1544,Z5806,Z1544,Z1544⟩,⟨(R u111 Z2484 111),Z7123,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3563⟩,⟨⟨(R u68 Z1012 68),(R (R Z5045 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1828 4),Z6186,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2724 53),Z7439,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3833,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1027 53),(R (R Z5050 u15 15) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1837 4),Z6218,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2735 53),Z7457,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4122,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1182,(R Z5303 u120 120),Z1182,Z1182⟩,⟨Z2026,(R (R Z6598 u64 64) u128 128),Z2026,Z2026⟩,⟨(R u57 Z2928 57),(R (R Z7811 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4579 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1378 91),(R Z5667 u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2256,(R (R Z6868 u64 64) u128 128),Z2256,Z2256⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u14 Z677 14),(R (R Z4945 u15 15) u79 79),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5838,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2493,Z7135,Z2493,Z2493⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1098,(R Z5105 u106 106),Z1098,Z1098⟩,⟨(R u117 Z1900 117),Z6298,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2756 53),(R (R Z7521 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z276 u78 78),Z4198,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1231 u120 120),(R (R Z5378 u106 106) u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2057,Z6694,Z2057,Z2057⟩,(R u57 Z2953 57)⟩,⟨⟨Z546,Z4682,Z546,Z546⟩,⟨(R u91 Z1430 91),(R Z5702 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u111 (R u109 Z2322 109) 111),(R (R Z6945 u64 64) u128 128),(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,Z3339⟩,⟨⟨(R u65 Z840 65),(R (R Z4977 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1617 32),(R Z5864 u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2601,(R (R Z7201 u64 64) u128 128),Z2601,Z2601⟩,Z3649⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4058 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1122,Z5186,Z1122,Z1122⟩,⟨Z1948,Z6386,Z1948,Z1948⟩,⟨(R u53 Z2807 53),(R (R Z7666 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4302,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1288,(R Z5412 u120 120),Z1288,Z1288⟩,⟨Z2138,Z6742,Z2138,Z2138⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z586 68),(R (R Z4904 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1497 u125 125),Z5746,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u14 Z2367 14),Z7053,(R u14 Z2367 14),(R u14 Z2367 14)⟩,Z3413⟩,⟨⟨Z917,(R (R Z5009 u15 15) u79 79),Z917,Z917⟩,⟨Z1726,Z6006,Z1726,Z1726⟩,⟨(R Z2660 u123 123),(R (R Z7306 u64 64) u128 128),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3715⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4102 u15 15) u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1153,Z5267,Z1153,Z1153⟩,⟨Z1976,Z6478,Z1976,Z1976⟩,⟨(R Z2857 u120 120),(R (R Z7747 u64 64) u128 128),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u68 Z377 68),Z4496,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1327,Z5566,Z1327,Z1327⟩,⟨(R Z2215 u47 47),(R (R Z6792 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u14 Z658 14),(R (R Z4925 u15 15) u79 79),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u32 Z1513 32),(R (R Z5783 u106 106) u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2454,(R (R Z7081 u64 64) u128 128),Z2454,Z2454⟩,Z3501⟩,⟨⟨(R u4 Z984 4),(R (R Z5027 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1805,Z6114,Z1805,Z1805⟩,⟨Z2700,(R (R Z7394 u64 64) u128 128),Z2700,Z2700⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1053 117),(R (R Z5054 u15 15) u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1853 68),Z6238,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2740 117),Z7469,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4142,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1189,Z5310,Z1189,Z1189⟩,⟨Z2035,Z6634,Z2035,Z2035⟩,⟨(R u121 Z2934 121),(R (R Z7822 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z464,(R Z4608 u120 120),Z464,Z464⟩,⟨(R (R u91 Z1389 91) u123 123),Z5678,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2268,(R (R Z6883 u64 64) u128 128),Z2268,Z2268⟩,(R Z3233 u64 64)⟩,⟨⟨(R u32 (R u14 Z774 14) 32),(R (R Z4949 u15 15) u79 79),(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨(R u32 Z1562 32),(R Z5843 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7148,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1104,(R Z5154 u106 106),Z1104,Z1104⟩,⟨(R u117 Z1909 117),Z6318,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2760 53),(R (R Z7587 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z291,(R Z4240 u120 120),Z291,Z291⟩,⟨Z1235,Z5397,Z1235,Z1235⟩,⟨(R Z2077 u120 120),Z6716,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u4 Z555 4),Z4690,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1469,Z5707,Z1469,Z1469⟩,⟨(R u111 (R u109 Z2334 109) 111),(R (R Z6981 u64 64) u128 128),(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,Z3353⟩,⟨⟨Z879,(R (R Z4993 u15 15) u79 79),Z879,Z879⟩,⟨(R (R u32 Z1628 32) u64 64),Z5954,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2608,(R (R Z7264 u64 64) u128 128),Z2608,Z2608⟩,Z3674⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4074 u15 15) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1126,Z5197,Z1126,Z1126⟩,⟨Z1961,Z6410,Z1961,Z1961⟩,⟨(R u53 Z2817 53),(R (R Z7684 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4382 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1302,(R Z5528 u120 120),Z1302,Z1302⟩,⟨Z2147,Z6764,Z2147,Z2147⟩,(R Z3074 u64 64)⟩,⟨⟨(R u68 Z592 68),(R (R Z4910 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1501 32),(R (R Z5757 u106 106) u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u109 Z2382 109),Z7060,(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3425⟩,⟨⟨(R Z942 u27 27),(R (R (R Z5014 u15 15) u79 79) u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1760 u106 106),(R (R Z6026 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2666,Z7339,Z2666,Z2666⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4108 u15 15) u79 79) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1160,(R Z5275 u106 106),Z1160,Z1160⟩,⟨(R Z1998 u47 47),Z6514,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2882,(R (R Z7765 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z387,Z4506,Z387,Z387⟩,⟨Z1334,Z5571,Z1334,Z1334⟩,⟨(R u111 Z2222 111),Z6823,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3158⟩,⟨⟨(R u14 Z662 14),(R (R Z4930 u15 15) u79 79),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u14 Z1517 14),Z5796,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2472,Z7091,Z2472,Z2472⟩,Z3528⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5038 u15 15) u79 79) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1815,Z6142,Z1815,Z1815⟩,⟨(R Z2714 u120 120),(R (R Z7410 u64 64) u128 128),(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1062 117),Z5064,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1860 68),Z6254,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2745 117),Z7475,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u14 Z243 14),Z4162,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u32 Z1197 32),Z5352,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2042,Z6654,Z2042,Z2042⟩,⟨(R (R (R u121 Z2945 121) u123 123) u125 125),Z7833,(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4619,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5691,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2285,Z6897,Z2285,Z2285⟩,(R u111 Z3257 111)⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z4968 u15 15) u79 79),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u91 Z1597 91),(R Z5849 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7159,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3615⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3885,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1110,Z5164,Z1110,Z1110⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6334,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2784 117),(R (R Z7622 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z323,Z4270,Z323,Z323⟩,⟨(R u121 Z1268 121),Z5402,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2081 u120 120),Z6732,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z563 4),(R Z4696 u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1475,Z5724,Z1475,Z1475⟩,⟨Z2359,(R (R Z7015 u64 64) u128 128),Z2359,Z2359⟩,Z3373⟩,⟨⟨Z895,(R (R Z4999 u15 15) u79 79),Z895,Z895⟩,⟨(R u65 Z1689 65),Z5970,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R (R Z7286 u64 64) u128 128),Z2613,Z2613⟩,Z3683⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1132,Z5228,Z1132,Z1132⟩,⟨Z1966,Z6442,Z1966,Z1966⟩,⟨(R u53 Z2821 53),(R (R Z7711 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4410,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1313,(R Z5538 u120 120),Z1313,Z1313⟩,⟨Z2157,Z6775,Z2157,Z2157⟩,Z3092⟩,⟨⟨(R u109 Z644 109),(R (R Z4915 u15 15) u79 79),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1505,(R Z5774 u106 106),Z1505,Z1505⟩,⟨(R u111 (R u109 Z2429 109) 111),Z7070,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,Z3443⟩,⟨⟨(R u91 Z961 91),(R (R (R Z5018 u15 15) u79 79) u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1764 u106 106),Z6054,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2671,Z7358,Z2671,Z2671⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4113 u15 15) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1165,Z5284,Z1165,Z1165⟩,⟨(R u111 Z2008 111),Z6538,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z2914 57),(R (R Z7790 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4562 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1338,(R Z5582 u120 120),Z1338,Z1338⟩,⟨(R u111 Z2233 111),Z6843,(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u14 Z666 14),(R (R Z4934 u15 15) u79 79),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1531,Z5801,Z1531,Z1531⟩,⟨(R Z2480 u64 64),Z7114,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3536⟩,⟨⟨(R u68 Z1006 68),(R (R Z5042 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1822 4),Z6162,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2718 u120 120),Z7428,(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1069 117),Z5072,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1871,Z6278,Z1871,Z1871⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7485 u64 64) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z258,(R Z4174 u120 120),Z258,Z258⟩,⟨Z1209,Z5362,Z1209,Z1209⟩,⟨Z2050,Z6674,Z2050,Z2050⟩,⟨(R u57 Z2949 57),(R (R Z7845 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4674,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1407 32),Z5695,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2291 u106 106),(R (R Z6931 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3327⟩,⟨⟨(R u1 Z814 1),(R (R Z4973 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1609 32),(R Z5858 u120 120),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2581,(R (R Z7169 u64 64) u128 128),Z2581,Z2581⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4052 u15 15) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1117,Z5177,Z1117,Z1117⟩,⟨Z1937,Z6354,Z1937,Z1937⟩,⟨(R u117 Z2788 117),Z7643,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z332 u79 79),Z4290,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5406,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2123 121),Z6738,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z577 68),Z4704,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1481,Z5737,Z1481,Z1481⟩,⟨(R u14 Z2363 14),(R (R Z7036 u64 64) u128 128),(R u14 Z2363 14),(R u14 Z2363 14)⟩,Z3385⟩,⟨⟨Z911,(R (R Z5003 u15 15) u79 79),Z911,Z911⟩,⟨(R u65 Z1700 65),Z5986,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,Z7297,Z2645,Z2645⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4096 u15 15) u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1146,(R Z5258 u106 106),Z1146,Z1146⟩,⟨Z1972,Z6462,Z1972,Z1972⟩,⟨(R u117 Z2845 117),(R (R Z7732 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4480,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1319,Z5552,Z1319,Z1319⟩,⟨Z2189,Z6784,Z2189,Z2189⟩,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨(R u14 Z654 14),(R (R Z4919 u15 15) u79 79),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1509,(R Z5778 u106 106),Z1509,Z1509⟩,⟨(R u111 (R u109 Z2439 109) 111),Z7075,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,Z3489⟩,⟨⟨(R u4 Z976 4),(R (R Z5023 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1787,(R (R Z6098 u64 64) u128 128),Z1787,Z1787⟩,⟨Z2680,Z7373,Z2680,Z2680⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4117 u15 15) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1178,Z5296,Z1178,Z1178⟩,⟨Z2013,Z6554,Z2013,Z2013⟩,⟨(R u57 Z2921 57),Z7798,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4573 u106 106) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1370 91),Z5662,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2245,(R (R Z6855 u64 64) u128 128),Z2245,Z2245⟩,Z3204⟩,⟨⟨(R u14 Z670 14),(R (R Z4940 u15 15) u79 79),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5809,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u111 Z2485 111),Z7126,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3566⟩,⟨⟨(R u68 Z1013 68),(R (R Z5046 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1831 4),Z6194,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2725 53),(R (R Z7443 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3837,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1032 53),(R (R (R Z5051 u15 15) u79 79) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1838 4),Z6226,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2736 53),(R (R Z7460 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4124,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1184 32),Z5305,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2030,Z6602,Z2030,Z2030⟩,⟨(R u57 Z2929 57),(R (R Z7814 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z436,(R Z4582 u106 106),Z436,Z436⟩,⟨(R u91 Z1379 91),(R Z5669 u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2258,(R (R Z6873 u64 64) u128 128),Z2258,Z2258⟩,(R Z3209 u125 125)⟩,⟨⟨(R u14 Z678 14),(R (R Z4946 u15 15) u79 79),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1553,(R Z5839 u120 120),Z1553,Z1553⟩,⟨Z2495,(R (R Z7136 u64 64) u128 128),Z2495,Z2495⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1100,Z5108,Z1100,Z1100⟩,⟨(R u117 Z1903 117),Z6302,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2757 53),(R (R Z7530 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4214 u106 106),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5380 u106 106),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2065,(R (R Z6698 u64 64) u128 128),Z2065,Z2065⟩,(R u57 Z2954 57)⟩,⟨⟨(R u4 Z548 4),Z4683,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1446 u96 96),(R Z5703 u120 120),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u111 (R u109 Z2323 109) 111),(R (R Z6958 u64 64) u128 128),(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,Z3341⟩,⟨⟨(R u65 Z845 65),(R (R Z4978 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1618 32),Z5866,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2602,(R (R Z7237 u64 64) u128 128),Z2602,Z2602⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4060 u15 15) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1123,(R Z5188 u120 120),Z1123,Z1123⟩,⟨Z1949,Z6394,Z1949,Z1949⟩,⟨(R u53 Z2808 53),(R (R Z7672 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4303,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1296,Z5416,Z1296,Z1296⟩,⟨Z2140,Z6744,Z2140,Z2140⟩,Z3052⟩,⟨⟨(R u68 Z587 68),(R (R Z4905 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1498 u125 125),(R Z5749 u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u14 Z2368 14),Z7056,(R u14 Z2368 14),(R u14 Z2368 14)⟩,Z3417⟩,⟨⟨(R Z938 u27 27),(R (R Z5010 u15 15) u79 79),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1729,Z6010,Z1729,Z1729⟩,⟨(R Z2661 u123 123),Z7309,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4103 u15 15) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1154,(R Z5271 u106 106),Z1154,Z1154⟩,⟨Z1977,Z6486,Z1977,Z1977⟩,⟨Z2878,(R (R Z7753 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z378 68),(R Z4498 u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1328,Z5567,Z1328,Z1328⟩,⟨(R u111 Z2216 111),Z6798,(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u14 Z659 14),(R (R Z4926 u15 15) u79 79),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u32 (R u14 Z1514 14) 32),(R (R Z5785 u106 106) u120 120),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨Z2465,Z7084,Z2465,Z2465⟩,Z3503⟩,⟨⟨(R u4 Z986 4),(R (R Z5028 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1808,Z6122,Z1808,Z1808⟩,⟨Z2701,(R (R Z7397 u64 64) u128 128),Z2701,Z2701⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1056 117),(R (R Z5055 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1854 68),Z6242,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2741 117),Z7470,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4146,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1191 32),Z5333,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2036,Z6638,Z2036,Z2036⟩,⟨(R u121 Z2942 121),(R (R Z7826 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4610,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5687,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2274,Z6886,Z2274,Z2274⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u32 Z777 32),(R (R Z4950 u15 15) u79 79),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1568,Z5844,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7151 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3882,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1105,(R Z5156 u106 106),Z1105,Z1105⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6322,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2761 53),(R (R Z7596 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z302 u15 15),Z4242,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 Z1242 57),Z5398,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,Z6725,Z2078,Z2078⟩,(R u121 Z2974 121)⟩,⟨⟨(R u4 Z557 4),Z4692,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1470,(R (R Z5713 u106 106) u120 120),Z1470,Z1470⟩,⟨(R u111 (R u109 Z2336 109) 111),(R (R Z6991 u64 64) u128 128),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,Z3355⟩,⟨⟨Z882,(R (R Z4995 u15 15) u79 79),Z882,Z882⟩,⟨(R (R u32 Z1629 32) u64 64),Z5958,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2609,(R (R Z7277 u64 64) u128 128),Z2609,Z2609⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4076 u15 15) u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1127,Z5201,Z1127,Z1127⟩,⟨Z1963,Z6422,Z1963,Z1963⟩,⟨(R u53 Z2818 53),(R (R Z7687 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4398,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1305,Z5531,Z1305,Z1305⟩,⟨Z2149,Z6767,Z2149,Z2149⟩,(R Z3075 u64 64)⟩,⟨⟨Z595,(R (R (R Z4911 u15 15) u79 79) u106 106),Z595,Z595⟩,⟨(R u32 Z1502 32),(R Z5758 u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2388,Z7062,Z2388,Z2388⟩,Z3427⟩,⟨⟨(R u91 Z954 91),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1761,Z6030,Z1761,Z1761⟩,⟨Z2667,(R (R Z7342 u64 64) u128 128),Z2667,Z2667⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4109 u15 15) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1161,(R Z5276 u106 106),Z1161,Z1161⟩,⟨(R Z2001 u47 47),Z6518,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2883 u64 64),(R (R Z7768 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4542,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1335,Z5572,Z1335,Z1335⟩,⟨Z2224,Z6825,Z2224,Z2224⟩,(R Z3179 u64 64)⟩,⟨⟨(R u14 Z663 14),(R (R Z4931 u15 15) u79 79),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1518,Z5797,Z1518,Z1518⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z7094 u64 64) u128 128),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3530⟩,⟨⟨(R u68 Z999 68),(R (R Z5039 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1816,Z6146,Z1816,Z1816⟩,⟨(R Z2715 u120 120),(R (R Z7422 u64 64) u128 128),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1064 117),Z5066,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1862 68),Z6266,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2747 117),(R (R Z7478 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u14 Z248 14),Z4164,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u32 Z1200 32),(R Z5353 u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2044,Z6658,Z2044,Z2044⟩,⟨Z2946,(R (R Z7836 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4656,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1394,Z5692,Z1394,Z1394⟩,⟨Z2287,(R (R Z6900 u64 64) u128 128),Z2287,Z2287⟩,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z4969 u15 15) u79 79) u106 106),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5852,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7162 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3617⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3886,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1113,Z5172,Z1113,Z1113⟩,⟨Z1924,Z6342,Z1924,Z1924⟩,⟨(R u117 Z2785 117),(R (R Z7626 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4274 u106 106),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1270 121),Z5403,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2082 u120 120),Z6733,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z564 4),Z4698,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1476,Z5732,Z1476,Z1476⟩,⟨Z2360,(R (R Z7021 u64 64) u128 128),Z2360,Z2360⟩,Z3380⟩,⟨⟨Z901,(R (R Z5000 u15 15) u79 79),Z901,Z901⟩,⟨(R u65 Z1692 65),Z5974,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,(R (R Z7289 u64 64) u128 128),Z2623,Z2623⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4088 u15 15) u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1134,(R Z5231 u120 120),Z1134,Z1134⟩,⟨Z1968,(R (R Z6446 u64 64) u128 128),Z1968,Z1968⟩,⟨(R u53 Z2822 53),(R (R Z7722 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4414,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1314,Z5539,Z1314,Z1314⟩,⟨Z2159,(R (R Z6778 u64 64) u128 128),Z2159,Z2159⟩,Z3093⟩,⟨⟨(R u109 Z645 109),(R (R Z4916 u15 15) u79 79),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u14 Z1506 14),(R (R Z5775 u106 106) u120 120),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u111 (R u109 Z2430 109) 111),Z7071,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,Z3452⟩,⟨⟨Z966,(R (R (R Z5019 u15 15) u79 79) u106 106),Z966,Z966⟩,⟨Z1765,Z6078,Z1765,Z1765⟩,⟨Z2672,(R (R Z7361 u64 64) u128 128),Z2672,Z2672⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4114 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1173,Z5292,Z1173,Z1173⟩,⟨Z2010,Z6542,Z2010,Z2010⟩,⟨(R u57 Z2916 57),(R (R Z7793 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4564 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1339,Z5656,Z1339,Z1339⟩,⟨(R Z2239 u123 123),Z6844,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3183⟩,⟨⟨(R u14 Z667 14),(R (R Z4935 u15 15) u79 79),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1533,Z5802,Z1533,Z1533⟩,⟨(R u111 Z2481 111),(R (R Z7117 u64 64) u128 128),(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3540⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5043 u15 15) u79 79) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1825 4),(R (R Z6166 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),Z7430,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,Z5081,Z1076,Z1076⟩,⟨(R u53 Z1874 53),Z6286,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2753,(R (R Z7488 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨Z264,Z4178,Z264,Z264⟩,⟨Z1211,(R Z5363 u106 106),Z1211,Z1211⟩,⟨Z2052,Z6682,Z2052,Z2052⟩,⟨(R u57 Z2950 57),(R (R Z7848 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z529 91),Z4676,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1418 u27 27),(R Z5698 u120 120),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2292 u106 106),Z6934,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3331⟩,⟨⟨(R u1 Z817 1),(R (R Z4974 u15 15) u79 79),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 Z1611 32),Z5860,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2582,(R (R Z7172 u64 64) u128 128),Z2582,Z2582⟩,Z3642⟩⟩,⟨⟨⟨Z88,(R (R Z4054 u15 15) u79 79),Z88,Z88⟩,⟨Z1118,(R Z5179 u120 120),Z1118,Z1118⟩,⟨Z1939,Z6358,Z1939,Z1939⟩,⟨(R u117 Z2789 117),Z7647,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z333 u79 79),Z4291,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5407,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2125 121),Z6739,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z580 68),Z4707,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1487,Z5740,Z1487,Z1487⟩,⟨(R u14 Z2364 14),Z7038,(R u14 Z2364 14),(R u14 Z2364 14)⟩,Z3386⟩,⟨⟨Z913,(R (R Z5005 u15 15) u79 79),Z913,Z913⟩,⟨Z1706,Z5990,Z1706,Z1706⟩,⟨Z2646,Z7298,Z2646,Z2646⟩,Z3708⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4098 u15 15) u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1150,Z5261,Z1150,Z1150⟩,⟨Z1973,Z6466,Z1973,Z1973⟩,⟨(R u117 Z2846 117),Z7736,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4490,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1320,Z5553,Z1320,Z1320⟩,⟨Z2198,Z6786,Z2198,Z2198⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R u14 Z655 14),(R (R Z4920 u15 15) u79 79),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u14 Z1510 14),(R (R Z5779 u106 106) u120 120),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z7076,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,Z3495⟩,⟨⟨(R u4 Z978 4),(R (R Z5024 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1788,Z6102,Z1788,Z1788⟩,⟨Z2681,Z7384,Z2681,Z2681⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4118 u15 15) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1179,Z5297,Z1179,Z1179⟩,⟨(R u111 Z2014 111),Z6562,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2922 57),(R (R Z7802 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4574 u106 106) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1372 91),(R Z5663 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2248,Z6859,Z2248,Z2248⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u14 Z671 14),(R (R Z4941 u15 15) u79 79),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5810,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u111 Z2487 111),(R (R Z7127 u64 64) u128 128),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3568⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z5047 u15 15) u79 79) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1833 4),Z6206,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2726 53),Z7447,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3841,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1038 53),(R (R (R Z5052 u15 15) u79 79) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1848 68),(R (R Z6230 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2737 117),(R (R Z7467 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4126,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1186,(R Z5308 u120 120),Z1186,Z1186⟩,⟨Z2032,(R (R Z6626 u64 64) u128 128),Z2032,Z2032⟩,⟨(R u121 Z2932 121),(R (R Z7817 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z440,Z4600,Z440,Z440⟩,⟨(R u91 Z1381 91),(R Z5671 u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2264,(R (R Z6877 u64 64) u128 128),Z2264,Z2264⟩,Z3211⟩,⟨⟨Z758,(R (R Z4947 u15 15) u79 79),Z758,Z758⟩,⟨(R u32 Z1555 32),Z5841,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2498,Z7141,Z2498,Z2498⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1101,Z5131,Z1101,Z1101⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6306,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2758 53),(R (R Z7566 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4230,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5381 u106 106),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2067,(R (R Z6710 u64 64) u128 128),Z2067,Z2067⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z551 4),Z4684,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,(R Z5704 u120 120),Z1447,Z1447⟩,⟨(R u111 (R u109 Z2325 109) 111),(R (R Z6970 u64 64) u128 128),(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,Z3351⟩,⟨⟨Z859,(R (R Z4991 u15 15) u79 79),Z859,Z859⟩,⟨(R u32 Z1620 32),Z5867,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2606,(R (R Z7247 u64 64) u128 128),Z2606,Z2606⟩,Z3663⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4066 u15 15) u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1124,(R Z5189 u120 120),Z1124,Z1124⟩,⟨Z1954,(R (R Z6398 u64 64) u128 128),Z1954,Z1954⟩,⟨(R u53 Z2809 53),(R (R Z7677 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4306,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1299,Z5521,Z1299,Z1299⟩,⟨Z2141,(R (R Z6747 u64 64) u128 128),Z2141,Z2141⟩,Z3072⟩,⟨⟨(R u68 Z589 68),(R (R Z4907 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1499 u125 125),(R Z5755 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 Z2376 109),Z7058,(R u109 Z2376 109),(R u109 Z2376 109)⟩,Z3422⟩,⟨⟨Z940,(R (R Z5011 u15 15) u79 79),Z940,Z940⟩,⟨Z1734,Z6014,Z1734,Z1734⟩,⟨(R Z2663 u123 123),(R (R Z7319 u64 64) u128 128),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4104 u15 15) u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1157,(R Z5272 u106 106),Z1157,Z1157⟩,⟨Z1981,(R (R Z6490 u64 64) u128 128),Z1981,Z1981⟩,⟨(R Z2880 u64 64),(R (R Z7758 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),Z4502,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1330,(R Z5568 u120 120),Z1330,Z1330⟩,⟨Z2219,(R (R Z6805 u64 64) u128 128),Z2219,Z2219⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u14 Z660 14),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u32 Z1515 32),(R Z5786 u106 106),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2467,Z7085,Z2467,Z2467⟩,Z3505⟩,⟨⟨(R u4 Z987 4),(R (R Z5036 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1813,Z6126,Z1813,Z1813⟩,⟨Z2707,Z7399,Z2707,Z2707⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1058 117),(R (R Z5056 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1857 68),Z6246,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2742 117),(R (R Z7473 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z225,(R Z4150 u106 106),Z225,Z225⟩,⟨Z1192,Z5334,Z1192,Z1192⟩,⟨Z2038,Z6646,Z2038,Z2038⟩,⟨(R u121 Z2943 121),(R (R Z7829 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4613,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5689 u120 120),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2276,Z6887,Z2276,Z2276⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4951 u15 15) u79 79),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u91 Z1590 91),Z5846,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7154,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3883,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1107,Z5158,Z1107,Z1107⟩,⟨(R u117 Z1913 117),Z6326,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2762 53),(R (R Z7604 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z303 u15 15),Z4258,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1245 57),(R Z5399 u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2079 u120 120),Z6727,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u4 Z560 4),(R Z4694 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1471,(R Z5715 u106 106),Z1471,Z1471⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z7000 u64 64) u128 128),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3357⟩,⟨⟨Z885,(R (R Z4996 u15 15) u79 79),Z885,Z885⟩,⟨(R (R u32 Z1630 32) u64 64),Z5962,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2610,Z7279,Z2610,Z2610⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4080 u15 15) u79 79),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1128,Z5202,Z1128,Z1128⟩,⟨Z1964,Z6430,Z1964,Z1964⟩,⟨(R u53 Z2819 53),(R (R Z7696 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4402,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1310,Z5535,Z1310,Z1310⟩,⟨Z2151,Z6769,Z2151,Z2151⟩,Z3076⟩,⟨⟨Z599,(R (R Z4912 u15 15) u79 79),Z599,Z599⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z5759 u106 106),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R (R Z2400 u78 78) u106 106),Z7064,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3428⟩,⟨⟨Z956,(R (R (R Z5016 u15 15) u79 79) u106 106),Z956,Z956⟩,⟨(R Z1762 u106 106),Z6038,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2668,(R (R Z7352 u64 64) u128 128),Z2668,Z2668⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4110 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1163,Z5278,Z1163,Z1163⟩,⟨(R u111 Z2005 111),(R (R Z6529 u64 64) u128 128),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R Z2884 u64 64),(R (R Z7781 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4551,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1336,(R Z5573 u120 120),Z1336,Z1336⟩,⟨(R u111 Z2228 111),(R (R Z6828 u64 64) u128 128),(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u14 Z664 14),(R (R Z4932 u15 15) u79 79),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u14 Z1519 14),(R Z5798 u120 120),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z7106 u64 64) u128 128),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3531⟩,⟨⟨(R u68 Z1002 68),(R (R Z5040 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1817,Z6150,Z1817,Z1817⟩,⟨Z2716,Z7423,Z2716,Z2716⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1065 117),Z5070,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1863 68),Z6270,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2748 117),Z7479,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z251,Z4166,Z251,Z251⟩,⟨(R u32 Z1202 32),Z5356,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2046,Z6666,Z2046,Z2046⟩,⟨(R u57 Z2947 57),(R (R Z7839 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z493,Z4666,Z493,Z493⟩,⟨(R u32 Z1405 32),Z5693,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2289 u106 106),Z6910,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3317⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4970 u15 15) u79 79),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u32 Z1607 32),Z5855,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2560,(R (R Z7166 u64 64) u128 128),Z2560,Z2560⟩,Z3619⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3910,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1114,(R Z5174 u120 120),Z1114,Z1114⟩,⟨Z1928,(R (R Z6346 u64 64) u128 128),Z1928,Z1928⟩,⟨(R u117 Z2786 117),Z7633,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4275 u106 106),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 Z1271 121),(R Z5404 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),Z6734,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z2998 u106 106)⟩,⟨⟨(R u4 Z566 4),Z4700,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1478,(R Z5734 u120 120),Z1478,Z1478⟩,⟨(R u14 Z2361 14),(R (R Z7026 u64 64) u128 128),(R u14 Z2361 14),(R u14 Z2361 14)⟩,Z3382⟩,⟨⟨Z903,(R (R Z5001 u15 15) u79 79),Z903,Z903⟩,⟨(R u65 Z1694 65),Z5978,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,(R (R Z7292 u64 64) u128 128),Z2634,Z2634⟩,Z3686⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4093 u15 15) u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1135,Z5251,Z1135,Z1135⟩,⟨Z1970,Z6450,Z1970,Z1970⟩,⟨(R u117 Z2843 117),(R (R Z7726 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4472,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1315,Z5541,Z1315,Z1315⟩,⟨Z2160,Z6781,Z2160,Z2160⟩,Z3094⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z4917 u15 15) u79 79) u120 120),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1507,(R Z5776 u106 106),Z1507,Z1507⟩,⟨(R u111 Z2432 111),Z7072,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3456⟩,⟨⟨Z970,(R (R (R Z5020 u15 15) u79 79) u106 106),Z970,Z970⟩,⟨Z1770,Z6086,Z1770,Z1770⟩,⟨Z2677,Z7366,Z2677,Z2677⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4115 u15 15) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1176,Z5293,Z1176,Z1176⟩,⟨(R u111 Z2011 111),Z6546,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u57 Z2918 57),(R (R Z7796 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4566 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1340,Z5657,Z1340,Z1340⟩,⟨Z2242,(R (R Z6847 u64 64) u128 128),Z2242,Z2242⟩,(R Z3184 u64 64)⟩,⟨⟨(R u14 Z668 14),(R (R Z4936 u15 15) u79 79),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1535,Z5805,Z1535,Z1535⟩,⟨(R u111 Z2482 111),Z7118,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3550⟩,⟨⟨(R u68 Z1010 68),(R (R Z5044 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1827 4),Z6174,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2722 53),(R (R Z7433 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,(R Z5084 u120 120),Z1077,Z1077⟩,⟨(R u53 Z1887 53),(R (R Z6290 u64 64) u128 128),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2754 53),(R (R Z7511 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z270,Z4182,Z270,Z270⟩,⟨(R Z1229 u96 96),Z5366,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2053,(R (R Z6685 u64 64) u128 128),Z2053,Z2053⟩,⟨(R u57 Z2951 57),(R (R Z7851 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4678 u120 120),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1424 91),Z5699,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2293,Z6940,Z2293,Z2293⟩,Z3333⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4975 u15 15) u79 79) u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u32 Z1612 32),Z5861,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2585,(R (R Z7187 u64 64) u128 128),Z2585,Z2585⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4056 u15 15) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1119,Z5182,Z1119,Z1119⟩,⟨Z1942,Z6362,Z1942,Z1942⟩,⟨(R Z2805 u120 120),(R (R Z7651 u64 64) u128 128),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z334,Z4294,Z334,Z334⟩,⟨(R u121 Z1279 121),(R Z5408 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6740,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z581 68),(R Z4714 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1495 u125 125),Z5742,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2365,Z7042,Z2365,Z2365⟩,Z3388⟩,⟨⟨Z914,(R (R Z5007 u15 15) u79 79),Z914,Z914⟩,⟨Z1712,Z5994,Z1712,Z1712⟩,⟨Z2649,Z7301,Z2649,Z2649⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4100 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1151,Z5263,Z1151,Z1151⟩,⟨Z1974,Z6470,Z1974,Z1974⟩,⟨(R u117 Z2847 117),(R (R Z7740 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4492,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1325,Z5556,Z1325,Z1325⟩,⟨(R Z2210 u47 47),Z6787,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R (R Z3101 u123 123) u128 128)⟩,⟨⟨(R u14 Z656 14),(R (R Z4921 u15 15) u79 79),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u32 Z1511 32),(R Z5780 u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u111 Z2444 111),Z7077,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3498⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5025 u15 15) u79 79) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1789,Z6106,Z1789,Z1789⟩,⟨Z2691,(R (R Z7387 u64 64) u128 128),Z2691,Z2691⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4119 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1180,(R Z5299 u120 120),Z1180,Z1180⟩,⟨(R u111 Z2020 111),(R (R Z6566 u64 64) u128 128),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u57 Z2926 57),Z7804,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4575 u106 106) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1373 91),(R Z5665 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2254,(R (R Z6862 u64 64) u128 128),Z2254,Z2254⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u14 Z672 14),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5811 u120 120),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 Z2489 111),Z7131,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3570⟩,⟨⟨(R u68 Z1016 68),(R (R Z5048 u15 15) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1834 4),Z6210,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),Z7449,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26863 ok26863)
