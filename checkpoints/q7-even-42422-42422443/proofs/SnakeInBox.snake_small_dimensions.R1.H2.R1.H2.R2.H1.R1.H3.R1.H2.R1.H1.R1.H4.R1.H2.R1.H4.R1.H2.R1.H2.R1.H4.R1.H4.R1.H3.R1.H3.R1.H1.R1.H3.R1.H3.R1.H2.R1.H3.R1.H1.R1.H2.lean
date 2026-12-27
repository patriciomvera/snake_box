import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s30245 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506547) (lf 155653) (lf 155653)) (node (lf 12550758563) (lf 963865984212058158) (lf 12550758563) (lf 12550758563)) (node (lf 44535523106831) (lf 1130512370738184252) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248886961) (lf 999913479639531588) (lf 17248886961) (lf 17248886961))) (node (node (lf 81000834017446539126980612) (lf 1106010) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 138552290541646) (lf 1466419) (lf 1466419)) (node (lf 12618104419007622332438) (lf 8117243009348296425484) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 66527500640313)) (node (node (lf 14429708439) (lf 1116994970222805020) (lf 14429708439) (lf 14429708439)) (node (lf 1548349) (lf 1022399588180606988) (lf 1548349) (lf 1548349)) (node (lf 53332555800657) (lf 8117459183229922230286) (lf 53332555800657) (lf 53332555800657)) (lf 141304359002361)) (node (node (lf 6509797401) (lf 918821191442595870) (lf 6509797401) (lf 6509797401)) (node (lf 127008023109831) (lf 1022438072027676698) (lf 127008023109831) (lf 127008023109831)) (node (lf 909411) (lf 999895885305741348) (lf 909411) (lf 909411)) (lf 3391803))) (node (node (node (lf 873787397950750854) (lf 3359103) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 95119232770189) (lf 737332) (lf 95119232770189) (lf 95119232770189)) (node (lf 8191291231262545068174) (lf 140752723607612) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 679987) (lf 140752388325468) (lf 679987) (lf 679987))) (node (node (lf 113810124972175) (lf 113258758144078) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819308711) (lf 15435874400) (lf 12819308711) (lf 12819308711)) (node (lf 9076770979996205891734) (lf 7674638245168773726220) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136904835801273)) (node (node (lf 32437673631771) (lf 1117004865827602460) (lf 32437673631771) (lf 32437673631771)) (node (lf 138551150198956) (lf 1044959917515800588) (lf 138551150198956) (lf 138551150198956)) (node (lf 64328208785445) (lf 1153006177068728342) (lf 64328208785445) (lf 64328208785445)) (lf 3326217)) (node (node (lf 1026915284316102818) (lf 9372080983420424912926) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 7047159881) (lf 1022438072698765348) (lf 7047159881) (lf 7047159881)) (node (lf 1859787) (lf 6936804530807277813808) (lf 1859787) (lf 1859787)) (lf 3227975))) (node (node (node (lf 598033) (lf 9060483100) (lf 598033) (lf 598033)) (node (lf 1433647) (lf 112162668904506) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 1022435875957178438) (lf 14027448465) (lf 14027448465)) (lf 1728691)) (node (node (lf 5435957261) (lf 86864908501020) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974287171734) (lf 1026932871938179148) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 136903762043081) (lf 1153035863212032012) (lf 136903762043081) (lf 136903762043081)) (lf 68727329366109)) (node (node (lf 837756402512576650) (lf 138546787336220) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 17114325151) (lf 124809469083662) (lf 17114325151) (lf 17114325151)) (node (lf 135805324288199) (lf 999907978994302998) (lf 135805324288199) (lf 135805324288199)) (lf 3162395)) (node (node (lf 3288670247) (lf 126455380754476) (lf 3288670247) (lf 3288670247)) (node (lf 13893214411) (lf 1044959919260631078) (lf 13893214411) (lf 13893214411)) (node (lf 16980484325) (lf 140752387964976) (lf 16980484325) (lf 16980484325)) (lf 3424599))) (node (node (node (lf 1812045835) (lf 963865986829303854) (lf 1812045835) (lf 1812045835)) (node (lf 131403384938639) (lf 9150611983537613340730) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810643) (lf 140754334449752) (lf 1810643) (lf 1810643)) (lf 8121147495)) (node (node (lf 10403111059) (lf 1116987273641295900) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124557991190806554) (lf 125351037239386) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133398229021) (lf 999883789201260558) (lf 51133398229021) (lf 51133398229021)) (lf 9335178535360133824700)) (node (node (lf 17044242358287) (lf 1144052852273938460) (lf 17044242358287) (lf 17044242358287)) (node (lf 11953940561512800755716) (lf 1022438071759241238) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 13282196222757367775272) (lf 8117414153830718210074) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3440941)) (node (node (lf 12416589993) (lf 7896044228741662457902) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301387) (lf 1022424879901212728) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958063) (lf 1153030368875036732) (lf 1958063) (lf 1958063)) (lf 3490145)))) (node (node (node (node (lf 548875) (lf 3424633) (lf 548875) (lf 548875)) (node (lf 33538393350181) (lf 95663954804782) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609573945547) (lf 972880880249536572) (lf 122609573945547) (lf 122609573945547)) (node (lf 1153052362330144944) (lf 999920076709396548) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 112711552868493) (lf 15301927012) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466531) (lf 125358687682646) (lf 1466531) (lf 1466531)) (node (lf 122610110881943) (lf 6936669403027247153164) (lf 122610110881943) (lf 122610110881943)) (lf 141303956300009)) (node (node (lf 3825410071) (lf 14362001436) (lf 3825410071) (lf 3825410071)) (node (lf 33539064438813) (lf 1022413881831981068) (lf 33539064438813) (lf 33539064438813)) (node (lf 1585320401323098192) (lf 1153040261392826382) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 141304291885304)) (node (node (lf 1297089471254298640) (lf 963857188119035934) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 8486466157489772093574) (lf 1044959918455324698) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811051) (lf 999902482375606308) (lf 811051) (lf 811051)) (lf 3522875))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (node (lf 103915728511117) (lf 16643981364) (lf 103915728511117) (lf 103915728511117)) (node (lf 8781650092016033906830) (lf 124809469476926) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2007267)) (node (node (lf 6420178585566483398790) (lf 1035945571099918422) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16577405095) (lf 126459138850916) (lf 16577405095) (lf 16577405095)) (node (lf 53332287348809) (lf 7674692288364302270476) (lf 53332287348809) (lf 53332287348809)) (lf 9187586568371679461560)) (node (node (lf 32437539397643) (lf 1026933971449659420) (lf 32437539397643) (lf 32437539397643)) (node (lf 69823216705583) (lf 1022401787338113038) (lf 69823216705583) (lf 69823216705583)) (node (lf 134705812644005) (lf 7010609507207108591638) (lf 134705812644005) (lf 134705812644005)) (lf 3162383)) (node (node (lf 1368103) (lf 963864884029063212) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 1022413883576811558) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 7969840213335401267248) (lf 1663147) (lf 1663147)) (lf 3440973))) (node (node (node (lf 1253511) (lf 126452897726492) (lf 1253511) (lf 1253511)) (node (lf 34637770711055) (lf 12483035194) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 140752723689542) (lf 1728595) (lf 1728595)) (lf 8121131109)) (node (node (lf 9731956877) (lf 1026907583170199580) (lf 9731956877) (lf 9731956877)) (node (lf 1405154423310975000) (lf 113256140849230) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1117012018962432152) (lf 999920072951300108) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 14020088513050138345532)) (node (node (lf 51129237069837) (lf 136347495694364) (lf 51129237069837) (lf 51129237069837)) (node (lf 4765294659) (lf 1022401787874983958) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 999920073622388758) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211553)) (node (node (lf 3825541157) (lf 918828888426643500) (lf 3825541157) (lf 3825541157)) (node (lf 13893197963) (lf 1022420481317765168) (lf 13893197963) (lf 13893197963)) (node (lf 16980484269) (lf 8117414170323392626744) (lf 16980484269) (lf 16980484269)) (lf 3227993))) (node (node (node (lf 11476770955) (lf 12483354682) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 13690945612) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1777861) (lf 140752723869788) (lf 1777861) (lf 1777861)) (lf 7986798679)) (node (node (lf 14161240211) (lf 95663954444316) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648939) (lf 1035953265466703962) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057693) (lf 8117360104038119899150) (lf 68725987057693) (lf 68725987057693)) (lf 1720444884832141374)) (node (node (lf 122606218076303) (lf 102265185058846) (lf 122606218076303) (lf 122606218076303)) (node (lf 15369576645) (lf 1022407285701640218) (lf 15369576645) (lf 15369576645)) (node (lf 16712016103) (lf 7674701303260138422298) (lf 16712016103) (lf 16712016103)) (lf 3457327)) (node (node (lf 1400875) (lf 113261375242286) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 1022438074040942648) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718415) (lf 1153035866433257532) (lf 17114718415) (lf 17114718415)) (lf 3457381)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 90671650296583557193433100) (lf 9298276001523035996206) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 122609573945487) (lf 1022438074309378108) (lf 122609573945487) (lf 122609573945487)) (node (lf 1153051262549885104) (lf 8560262142076933308496) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 112161729912970) (lf 16643981319) (lf 112161729912970) (lf 112161729912970)) (node (lf 33538930286643) (lf 139652339056726) (lf 33538930286643) (lf 33538930286643)) (node (lf 122609976631447) (lf 999883789067042828) (lf 122609976631447) (lf 122609976631447)) (lf 141303956283625)) (node (node (lf 5973155865) (lf 15435874332) (lf 5973155865) (lf 5973155865)) (node (lf 68723570810925) (lf 1130506869958737932) (lf 68723570810925) (lf 68723570810925)) (node (lf 811075) (lf 1153049057485979662) (lf 811075) (lf 811075)) (lf 3416479)) (node (node (lf 11476967587) (lf 1134993975838195742) (lf 11476967587) (lf 11476967587)) (node (lf 5436416071) (lf 1022418281489170468) (lf 5436416071) (lf 5436416071)) (node (lf 1941731) (lf 1153018272770555942) (lf 1941731) (lf 1941731)) (lf 3178821))) (node (node (node (lf 581639) (lf 86870478536732) (lf 581639) (lf 581639)) (node (lf 130304812884133) (lf 117654187327540) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750412305) (lf 1022431477776384068) (lf 53331750412305) (lf 53331750412305)) (lf 2023651)) (node (node (lf 7600842271574514024582) (lf 139647037456474) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12013854871) (lf 138553901154406) (lf 12013854871) (lf 12013854871)) (node (lf 66526963769369) (lf 8560136003903971360780) (lf 66526963769369) (lf 66526963769369)) (lf 1024123)) (node (node (lf 50031738707979) (lf 1026938369496236060) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819325103) (lf 1022418280012775438) (lf 12819325103) (lf 12819325103)) (node (lf 9003056068993060733092) (lf 999902481436082198) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3293455)) (node (node (lf 11745435815) (lf 837764095133827116) (lf 11745435815) (lf 11745435815)) (node (lf 14564335817) (lf 1130506871703568422) (lf 14564335817) (lf 14564335817)) (node (lf 7315693613) (lf 1153025970023153712) (lf 7315693613) (lf 7315693613)) (lf 3457359))) (node (node (node (lf 1384593) (lf 10603446277) (lf 1384593) (lf 1384593)) (node (lf 105015240155303) (lf 138550948364346) (lf 105015240155303) (lf 105015240155303)) (node (lf 1761491) (lf 124809469624400) (lf 1761491) (lf 1761491)) (lf 7852564533)) (node (node (lf 14026940557) (lf 837764092583575580) (lf 14026940557) (lf 14026940557)) (node (lf 16711622809) (lf 9298276019115222040654) (lf 16711622809) (lf 16711622809)) (node (lf 12765696388745191309338) (lf 5682272792713718054926) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 141304224653533)) (node (node (lf 10478164998020038606860) (lf 1117018059967332380) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 14161600707) (lf 1022418280549646358) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 7969741122048971030554) (lf 1908841) (lf 1908841)) (lf 3178789)) (node (node (lf 7046897705) (lf 94564443177004) (lf 7046897705) (lf 7046897705)) (node (lf 42336231399437) (lf 1022435874480783408) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927759) (lf 1153035866164822072) (lf 7449927759) (lf 7449927759)) (lf 3391835))) (node (node (node (lf 13624270987) (lf 13825064965) (lf 13624270987) (lf 13624270987)) (node (lf 1369121227708629008) (lf 136353133035596) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 2007237) (lf 17181925598) (lf 2007237) (lf 2007237)) (lf 2040055)) (node (node (lf 10256524826167014998022) (lf 117653515960348) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911276699) (lf 1144052852273938522) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202699579599) (lf 7674692289463813898254) (lf 140202699579599) (lf 140202699579599)) (lf 141304358887647)) (node (node (lf 122608365592727) (lf 117658348077086) (lf 122608365592727) (lf 122608365592727)) (node (lf 56630687899719) (lf 846761398985261082) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638241449) (lf 8117504225823265783834) (lf 15638241449) (lf 15638241449)) (lf 3309873)) (node (node (lf 3959808043) (lf 125356003328046) (lf 3959808043) (lf 3959808043)) (node (lf 121509793800333) (lf 140754334187576) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248936145) (lf 999920076172525628) (lf 17248936145) (lf 17248936145)) (lf 3228009)))) (node (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307602444) (lf 1144016568389681204) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122609439662223) (lf 1044938474623098940) (lf 122609439662223) (lf 122609439662223)) (node (lf 958515) (lf 999920078051573848) (lf 958515) (lf 958515))) (node (node (lf 81605370651179753903570950) (lf 17046757502) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11363716799950764785700) (lf 16643981402) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 135804116066455) (lf 999889286625263628) (lf 135804116066455) (lf 135804116066455)) (lf 136905641238713)) (node (node (lf 1515673) (lf 112156226453532) (lf 1515673) (lf 1515673)) (node (lf 12685099180) (lf 1022431474018287628) (lf 12685099180) (lf 12685099180)) (node (lf 1859779) (lf 7674539171474529533974) (lf 1859779) (lf 1859779)) (lf 3211529)) (node (node (lf 29140078338083) (lf 8486529181489698734110) (lf 29140078338083) (lf 29140078338083)) (node (lf 5973286981) (lf 1022424878559035428) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 7969840207837843128358) (lf 1958115) (lf 1958115)) (lf 3293509))) (node (node (node (lf 1630343) (lf 112155286536199) (lf 1630343) (lf 1630343)) (node (lf 8707655931444491223180) (lf 126450683084852) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396644407632502259728) (lf 1044959921273897028) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2056403)) (node (node (lf 3288473615) (lf 1117018059967332359) (lf 3288473615) (lf 3288473615)) (node (lf 855785096216887446) (lf 139654889193596) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12691900407449987383320) (lf 999906878811570188) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 2072827)) (node (node (lf 86871821664394) (lf 6443188252) (lf 86871821664394) (lf 86871821664394)) (node (lf 140200551866543) (lf 1022425976594284558) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798918) (lf 7969849206241004863510) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227927)) (node (node (lf 15503581351) (lf 117659287601196) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 1022431475763118118) (lf 1663051) (lf 1663051)) (node (lf 1941733) (lf 1153035865627951152) (lf 1941733) (lf 1941733)) (lf 3244369))) (node (node (node (lf 1646761) (lf 1144001175831429150) (lf 1646761) (lf 1646761)) (node (lf 131404458762415) (lf 1026922976333529146) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 1022438076188426328) (lf 14430134419) (lf 14430134419)) (lf 16980549861)) (node (node (lf 1237139) (lf 963864884028997660) (lf 1237139) (lf 1237139)) (node (lf 94905178124558541550665770) (lf 1144031961552781398) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555817037) (lf 999881590177972238) (lf 53332555817037) (lf 53332555817037)) (lf 139104127525053)) (node (node (lf 4228112411) (lf 1135033558256893980) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 1022424877619511318) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500754985) (lf 7231970438291049119770) (lf 66527500754985) (lf 66527500754985)) (lf 3227943)) (node (node (lf 15637749927) (lf 11677368366) (lf 15637749927) (lf 15637749927)) (node (lf 51132458639373) (lf 140752723509296) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 8560172059089269456956) (lf 7449731119) (lf 7449731119)) (lf 3539291))) (node (node (node (lf 1155085) (lf 14362001415) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 13825163342) (lf 11879702673) (lf 11879702673)) (node (lf 12618104419557713788998) (lf 7674485122781442850828) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 16577781975)) (node (node (lf 10256777031044682629126) (lf 927843783054671900) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9224227824150620029082) (lf 1144040757645852768) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139652943757518) (lf 1153024868229808142) (lf 139652943757518) (lf 139652943757518)) (lf 9445881521099734106302)) (node (node (lf 999903581552459926) (lf 126454441230366) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98531217821732469624815622) (lf 1022424877887946778) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150634525732254580904) (lf 999920073890824218) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3227961)) (node (node (lf 11611234443) (lf 139649654702126) (lf 11611234443) (lf 11611234443)) (node (lf 8707800064226900869260) (lf 882808887701962812) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248919761) (lf 1153049060572987452) (lf 17248919761) (lf 17248919761)) (lf 3457387))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 12550758539) (lf 8486466139891008454702) (lf 12550758539) (lf 12550758539)) (node (lf 12322920481182758551622) (lf 936852083230507068) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 15638077617) (lf 8560226106682844512324) (lf 15638077617) (lf 15638077617))) (node (node (lf 81000834017453136398098436) (lf 786437) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3959857203) (lf 139651802185806) (lf 3959857203) (lf 3959857203)) (node (lf 122610110882003) (lf 1153003977374351372) (lf 122610110882003) (lf 122610110882003)) (lf 13872496543863466164312)) (node (node (lf 7895918115861830975622) (lf 1144016568389681180) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33539064504365) (lf 1022401787203895308) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510321753) (lf 1153030365788028942) (lf 6510321753) (lf 6510321753)) (lf 17249067261)) (node (node (lf 6509797393) (lf 9298077834343338311710) (lf 6509797393) (lf 6509797393)) (node (lf 7896134315035445444742) (lf 1130524463084568602) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909387) (lf 8560081973902582349860) (lf 909387) (lf 909387)) (lf 3440955))) (node (node (node (lf 106501) (lf 3383707) (lf 106501) (lf 106501)) (node (lf 103915460059277) (lf 786484) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781587041621250719886) (lf 140754334220348) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 111830139851395718072385586)) (node (node (lf 96217938911371) (lf 1144027564110495822) (lf 96217938911371) (lf 96217938911371)) (node (lf 12819308695) (lf 16643981408) (lf 12819308695) (lf 12819308695)) (node (lf 9076798002144061472918) (lf 8117360102938608271372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445854497302812360920)) (node (node (lf 50029859676187) (lf 1144026463994478620) (lf 50029859676187) (lf 50029859676187)) (node (lf 16912982188) (lf 140752723214348) (lf 16912982188) (lf 16912982188)) (node (lf 107598678076773038304280644) (lf 1153018271696814102) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178765)) (node (node (lf 125355601207458) (lf 95669054717996) (lf 125355601207458) (lf 125355601207458)) (node (lf 13490512069) (lf 124809469263908) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 8560118009296671146032) (lf 1859755) (lf 1859755)) (lf 3260743))) (node (node (node (lf 598057) (lf 125351036682247) (lf 598057) (lf 598057)) (node (lf 26941189316623) (lf 113262180548666) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432137) (lf 1022438074980466758) (lf 14027432137) (lf 14027432137)) (lf 9224480056518695862450)) (node (node (lf 401425) (lf 837756396002066460) (lf 401425) (lf 401425)) (node (lf 1107989973884518550) (lf 1035940071327137868) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 136903762043033) (lf 8117540246923703418892) (lf 136903762043033) (lf 136903762043033)) (lf 14020088513050675347548)) (node (node (lf 1946378253) (lf 139646433181724) (lf 1946378253) (lf 1946378253)) (node (lf 140200551768223) (lf 1044959917650018318) (lf 140200551768223) (lf 140200551768223)) (node (lf 128108608413863) (lf 999913476552523798) (lf 128108608413863) (lf 128108608413863)) (lf 3375389)) (node (node (lf 3825541159) (lf 136350985551916) (lf 3825541159) (lf 3825541159)) (node (lf 13758980291) (lf 140754334040102) (lf 13758980291) (lf 13758980291)) (node (lf 15906676941) (lf 1153049059767681072) (lf 15906676941) (lf 15906676941)) (lf 3473751))) (node (node (node (lf 1812062219) (lf 95666572099630) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715651750) (lf 9372080998813587701818) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832836805) (lf 124809469722716) (lf 14832836805) (lf 14832836805)) (lf 8121147479)) (node (node (lf 12013723795) (lf 1135001672419213340) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559987) (lf 126450683084890) (lf 105016045559987) (lf 105016045559987)) (node (lf 68725718605853) (lf 1153006176531857422) (lf 68725718605853) (lf 68725718605853)) (lf 2089087)) (node (node (lf 34636696870927) (lf 94568603549726) (lf 34636696870927) (lf 34636696870927)) (node (lf 13758931139) (lf 124809469149206) (lf 13758931139) (lf 13758931139)) (node (lf 13282196222757233557544) (lf 999902481704517658) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3457325)) (node (node (lf 15637815465) (lf 837765194645454894) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082829) (lf 1022425979412856888) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718439) (lf 7969930291925018607676) (lf 17114718439) (lf 17114718439)) (lf 3514795)))) (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 1135002771931267118) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858300559) (lf 1022435875286089788) (lf 114912858300559) (lf 114912858300559)) (node (lf 1071986469257216176) (lf 999920076843614278) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 94567664820362) (lf 15435874309) (lf 94567664820362) (lf 94567664820362)) (node (lf 1466515) (lf 126458199326806) (lf 1466515) (lf 1466515)) (node (lf 135804250415303) (lf 7674539165976971395084) (lf 135804250415303) (lf 135804250415303)) (lf 141303956299993)) (node (node (lf 5972893719) (lf 737308) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860077) (lf 1022418279878557708) (lf 68723570860077) (lf 68723570860077)) (node (lf 1859683) (lf 999920073085517838) (lf 1859683) (lf 1859683)) (lf 3162371)) (node (node (lf 1297089471120080912) (lf 86867861782558) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 8486466157489704943750) (lf 140752723329050) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 614443) (lf 1153024869706203172) (lf 614443) (lf 614443)) (lf 3309887))) (node (node (node (lf 122887) (lf 3506559) (lf 122887) (lf 122887)) (node (lf 130304812916909) (lf 16912449588) (lf 130304812916909) (lf 130304812916909)) (node (lf 1712209) (lf 140752723623998) (lf 1712209) (lf 1712209)) (lf 2007251)) (node (node (lf 7600770206283894702214) (lf 1117010364392734806) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16577405079) (lf 136354743648356) (lf 16577405079) (lf 16577405079)) (node (lf 66526963769431) (lf 7969840193544191967244) (lf 66526963769431) (lf 66526963769431)) (lf 9445854497302006923448)) (node (node (lf 50029725442059) (lf 1035941170838618140) (lf 50029725442059) (lf 50029725442059)) (node (lf 69823216705567) (lf 1022407284896333838) (lf 69823216705567) (lf 69823216705567)) (node (lf 128108474179749) (lf 7674692293861860409366) (lf 128108474179749) (lf 128108474179749)) (lf 3211535)) (node (node (lf 10846892702916925472774) (lf 94564442865708) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14027399365) (lf 1022418281623388198) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023323630321834) (lf 8117414165925346115632) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457357))) (node (node (node (lf 1384583) (lf 136347495137287) (lf 1384583) (lf 1384583)) (node (lf 91277957880799342247591950) (lf 125356808634426) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 6107619411) (lf 140754334302278) (lf 6107619411) (lf 6107619411)) (lf 8121131061)) (node (node (lf 11879456911) (lf 1035914782559158300) (lf 11879456911) (lf 11879456911)) (node (lf 1405189058262892568) (lf 1026933971449806926) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 50033349713947) (lf 8560280119092047478796) (lf 50033349713947) (lf 50033349713947)) (lf 114852565098911132447113276)) (node (node (lf 4093878285) (lf 138546787385372) (lf 4093878285) (lf 4093878285)) (node (lf 13356277955) (lf 1022407285433204758) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394278) (lf 1153042460952985622) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244321)) (node (node (lf 7046766629) (lf 927836087681400876) (lf 7046766629) (lf 7046766629)) (node (lf 927853687049044106) (lf 1022424879364341808) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906480301) (lf 999902483717783608) (lf 15906480301) (lf 15906480301)) (lf 3277145))) (node (node (node (lf 13624254603) (lf 102263641866298) (lf 13624254603) (lf 13624254603)) (node (lf 1450033) (lf 13690994764) (lf 1450033) (lf 1450033)) (node (lf 2007257) (lf 140754334482524) (lf 2007257) (lf 2007257)) (lf 17114800375)) (node (node (lf 1253523) (lf 1116988373152940060) (lf 1253523) (lf 1253523)) (node (lf 103916399648923) (lf 1117018059967332442) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718491165) (lf 1153018271159943182) (lf 68725718491165) (lf 68725718491165)) (lf 1720444884832075838)) (node (node (lf 122608365592731) (lf 837756398552432670) (lf 122608365592731) (lf 122608365592731)) (node (lf 15369609413) (lf 1022408385213284378) (lf 15369609413) (lf 15369609413)) (node (lf 15638257833) (lf 7969849208440028119066) (lf 15638257833) (lf 15638257833)) (lf 3211569)) (node (node (lf 3154485291) (lf 117659421818926) (lf 3154485291) (lf 3154485291)) (node (lf 114912724033677) (lf 124809469427768) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718383) (lf 8117540273311982485564) (lf 17114718383) (lf 17114718383)) (lf 3424615)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 12482723892) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609439695047) (lf 1130524465366270012) (lf 122609439695047) (lf 122609439695047)) (node (lf 974965) (lf 1153040265822011472) (lf 974965) (lf 974965))) (node (node (lf 112161729937549) (lf 16912449541) (lf 112161729937549) (lf 112161729937549)) (node (lf 33538930286629) (lf 786522) (lf 33538930286629) (lf 33538930286629)) (node (lf 118211661586583) (lf 1153006176397639692) (lf 118211661586583) (lf 118211661586583)) (lf 141303956283609)) (node (node (lf 1253527) (lf 16643981340) (lf 1253527) (lf 1253527)) (node (lf 68723570810909) (lf 1022421578413490188) (lf 68723570810909) (lf 68723570810909)) (node (lf 811043) (lf 6936669408524805292054) (lf 811043) (lf 811043)) (lf 3514795)) (node (node (lf 12013838499) (lf 1144001175227154462) (lf 12013838499) (lf 12013838499)) (node (lf 5973286983) (lf 846766896543399972) (lf 5973286983) (lf 5973286983)) (node (lf 2056429) (lf 6936804525309719674918) (lf 2056429) (lf 2056429)) (lf 3195205))) (node (node (node (lf 1171591) (lf 229381) (lf 1171591) (lf 1171591)) (node (lf 130304812884109) (lf 1135024762163740724) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750395921) (lf 1022435875822960708) (lf 53331750395921) (lf 53331750395921)) (lf 2023635)) (node (node (lf 1187857) (lf 126452897726560) (lf 1187857) (lf 1187857)) (node (lf 12819161239) (lf 139653412798566) (lf 12819161239) (lf 12819161239)) (node (lf 12691792317210438467608) (lf 1153024868095590412) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1040507)) (node (node (lf 85232590831888008332066826) (lf 1035945568885194780) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325087) (lf 846754801915494414) (lf 12819325087) (lf 12819325087)) (node (lf 9003074083391570215076) (lf 8560136009401529499670) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326223)) (node (node (lf 11745419427) (lf 9297996777246626889772) (lf 11745419427) (lf 11745419427)) (node (lf 15638077641) (lf 1022421580158320678) (lf 15638077641) (lf 15638077641)) (node (lf 8389501005) (lf 7969876242132420296752) (lf 8389501005) (lf 8389501005)) (lf 3490127))) (node (node (node (lf 1646737) (lf 10603446279) (lf 1646737) (lf 1646737)) (node (lf 97318524477583) (lf 139650460008506) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728707) (lf 1044959922079203408) (lf 1728707) (lf 1728707)) (lf 16980582645)) (node (node (lf 14027202705) (lf 11543085084) (lf 14027202705) (lf 14027202705)) (node (lf 136351858360472) (lf 117654187360342) (lf 136351858360472) (lf 136351858360472)) (node (lf 104576584816600607743361050) (lf 6124994650483552600078) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 141304224653501)) (node (node (lf 1302559) (lf 1135032458745249820) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 846759199962005526) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755045) (lf 6936768489915630878746) (lf 66527500755045) (lf 66527500755045)) (lf 3309861)) (node (node (lf 11342766245) (lf 1035922479141093420) (lf 11342766245) (lf 11342766245)) (node (lf 51132727140421) (lf 1022438073504071728) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927727) (lf 1153040264211398712) (lf 7449927727) (lf 7449927727)) (lf 3440987))) (node (node (node (lf 11476885643) (lf 13825064967) (lf 11476885643) (lf 11476885643)) (node (lf 97318524526761) (lf 138552156323916) (lf 97318524526761) (lf 97318524526761)) (node (lf 1098999269854691524) (lf 140753059471464) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 17114783975)) (node (node (lf 84023517438318590189256710) (lf 6040223772) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911211163) (lf 1035953265466703968) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609976598687) (lf 7969840194643703595022) (lf 122609976598687) (lf 122609976598687)) (lf 141304358756543)) (node (node (lf 122608365592719) (lf 10603937822) (lf 122608365592719) (lf 122608365592719)) (node (lf 56630687948871) (lf 1022420479841370138) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835899593) (lf 1153035864151556122) (lf 136904835899593) (lf 136904835899593)) (lf 3424565)) (node (node (lf 11745468587) (lf 126455514972206) (lf 11745468587) (lf 11745468587)) (node (lf 130305886822541) (lf 855787289937690684) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248936113) (lf 8560280145480326545468) (lf 17248936113) (lf 17248936113)) (lf 3309929)))) (node (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 103915728511147) (lf 13690830900) (lf 103915728511147) (lf 103915728511147)) (node (lf 131405532684431) (lf 1044959920737026108) (lf 131405532684431) (lf 131405532684431)) (node (lf 974931) (lf 1153042465382170712) (lf 974931) (lf 974931))) (node (node (lf 81605370723237347941498886) (lf 112156629106695) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11363716799950966136868) (lf 16912449626) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 9076798002144061571270) (lf 1153011673955860492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141303956185305)) (node (node (lf 1777817) (lf 112156629106716) (lf 1777817) (lf 1777817)) (node (lf 138551150198956) (lf 1022435872064864268) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859747) (lf 7969687076654419230742) (lf 1859747) (lf 1859747)) (lf 3227913)) (node (node (lf 55528894341157) (lf 9371972897029367824414) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028805) (lf 1022425978070679588) (lf 7047028805) (lf 7047028805)) (node (lf 2056431) (lf 1153024869840420902) (lf 2056431) (lf 2056431)) (lf 3342661))) (node (node (node (lf 139271) (lf 112159246352412) (lf 139271) (lf 139271)) (node (lf 8707709976289488486540) (lf 138546787385396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396644407632368042000) (lf 140752723673156) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2056371)) (node (node (lf 5435957263) (lf 1135033558995271782) (lf 5435957263) (lf 5435957263)) (node (lf 1107989974287270054) (lf 927853679867445324) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14564384969) (lf 7969930265536739541004) (lf 14564384969) (lf 14564384969)) (lf 2089211)) (node (node (lf 102265185853586) (lf 125351037190172) (lf 102265185853586) (lf 102265185853586)) (node (lf 140200551866527) (lf 1022431474152505358) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798886) (lf 8117423158830949711894) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277079)) (node (node (lf 8486285992611741450374) (lf 11543461932) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302231115) (lf 1022435873809694758) (lf 5302231115) (lf 5302231115)) (node (lf 2072813) (lf 1153040263674527792) (lf 2072813) (lf 2072813)) (lf 3260753))) (node (node (node (lf 900812294652559494) (lf 11543830572) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 131403519221903) (lf 1135009369001033786) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832836819) (lf 124809469689944) (lf 14832836819) (lf 14832836819)) (lf 2072821)) (node (node (lf 1269907) (lf 94564040146972) (lf 1269907) (lf 1269907)) (node (lf 94905178124558541550665754) (lf 9150621006130030886998) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057755) (lf 1153003977508569102) (lf 68725987057755) (lf 68725987057755)) (lf 9445872513900345131228)) (node (node (lf 2080563215) (lf 1144040757645852700) (lf 2080563215) (lf 2080563215)) (node (lf 11953832472922519257092) (lf 1022425977131155478) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500738601) (lf 7305757414586021543962) (lf 66527500738601) (lf 66527500738601)) (lf 3260711)) (node (node (lf 11879653541) (lf 95663954493486) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114947140) (lf 140754334122032) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958119) (lf 1153029269363392572) (lf 1958119) (lf 1958119)) (lf 3318163))) (node (node (node (lf 42334217805837) (lf 14362402902) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686313) (lf 13825212494) (lf 11879686313) (lf 11879686313)) (node (lf 12618104419557713788950) (lf 8117206980551277395980) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2023655)) (node (node (lf 10671562903) (lf 102260621656092) (lf 10671562903) (lf 10671562903)) (node (lf 9224227824150619963546) (lf 9298276032309361573990) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122609909481630) (lf 999903580410855438) (lf 122609909481630) (lf 122609909481630)) (lf 9445881521099733975230)) (node (node (lf 999903581552459918) (lf 136350046027806) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 118211393151171) (lf 1022425977399590938) (lf 118211393151171) (lf 118211393151171)) (node (lf 909421) (lf 1153042461221421082) (lf 909421) (lf 909421)) (lf 3277113)) (node (node (lf 11745452195) (lf 918829987535618094) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132620) (lf 1022424880169648188) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17248919729) (lf 999920076306743358) (lf 17248919729) (lf 17248919729)) (lf 3285391))))) (node (node (node (node (node (lf 155659) (lf 3375481) (lf 155659) (lf 155659)) (node (lf 6862972516324592599178) (lf 9150548926545760272430) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12322920481182758551566) (lf 1022431477239513148) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17248690353) (lf 8560262135479863541828) (lf 17248690353) (lf 17248690353))) (node (node (lf 112709673787531) (lf 1106016) (lf 112709673787531) (lf 112709673787531)) (node (lf 3557187619) (lf 14362034262) (lf 3557187619) (lf 3557187619)) (node (lf 122610110881991) (lf 6493947545257412608012) (lf 122610110881991) (lf 122610110881991)) (lf 13872496543863466164280)) (node (node (lf 1253401) (lf 13690830876) (lf 1253401) (lf 1253401)) (node (lf 33539064504349) (lf 1022407284762116108) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510321745) (lf 1153035863346249742) (lf 6510321745) (lf 6510321745)) (lf 17249067257)) (node (node (lf 1297053187236364304) (lf 9371864810638310735902) (lf 1297053187236364304) (lf 1297053187236364304)) (node (lf 8486430125394151096454) (lf 124809469181978) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909355) (lf 1153018272636338212) (lf 909355) (lf 909355)) (lf 3473723))) (node (node (node (lf 303109) (lf 3408255) (lf 303109) (lf 303109)) (node (lf 103915728511141) (lf 15301640244) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092566125297806) (lf 1022424880303865918) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2023669)) (node (node (lf 113810124955787) (lf 117656804655190) (lf 113810124955787) (lf 113810124955787)) (node (lf 16577454265) (lf 16912449632) (lf 16577454265) (lf 16577454265)) (node (lf 9076798001593970114710) (lf 999895883695128588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445854497302812360888)) (node (node (lf 32437539397651) (lf 963883575726948380) (lf 32437539397651) (lf 32437539397651)) (node (lf 1564735) (lf 140754333827084) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280612) (lf 6936804516513626652694) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195149)) (node (node (lf 125355869642914) (lf 837764092583641132) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027399367) (lf 1044959919126413348) (lf 14027399367) (lf 14027399367)) (node (lf 2056395) (lf 1153022671488221232) (lf 2056395) (lf 2056395)) (lf 3342663))) (node (node (node (lf 79791760605869320014184452) (lf 125353386082332) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994319) (lf 117660227125306) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027432081) (lf 124809469542470) (lf 14027432081) (lf 14027432081)) (lf 2007157)) (node (node (lf 663569) (lf 10603446300) (lf 663569) (lf 663569)) (node (lf 1515577) (lf 1135019264605683788) (lf 1515577) (lf 1515577)) (node (lf 16711885001) (lf 999917873928011788) (lf 16711885001) (lf 16711885001)) (lf 14020088513050675347516)) (node (node (lf 4093878299) (lf 125351037239324) (lf 4093878299) (lf 4093878299)) (node (lf 1144019321196232862) (lf 140752723230734) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 131407143297191) (lf 1153035863883120662) (lf 131407143297191) (lf 131407143297191)) (lf 3522845)) (node (node (lf 7046766631) (lf 138550008840236) (lf 7046766631) (lf 7046766631)) (node (lf 13758980235) (lf 1022418282294476848) (lf 13758980235) (lf 13758980235)) (node (lf 15906676909) (lf 7674692312553558081592) (lf 15906676909) (lf 15906676909)) (lf 3490135))) (node (node (node (lf 9597722763) (lf 425989) (lf 9597722763) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 113263388508236) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1810649) (lf 138003609256028) (lf 1810649) (lf 1810649)) (lf 8523800679)) (node (node (lf 14161207443) (lf 1144008871808172060) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559979) (lf 138546787385434) (lf 105016045559979) (lf 105016045559979)) (node (lf 68725987057741) (lf 1153011674090078222) (lf 68725987057741) (lf 68725987057741)) (lf 1720444884832141422)) (node (node (lf 122606218076311) (lf 95668115193886) (lf 122606218076311) (lf 122606218076311)) (node (lf 15369543875) (lf 1044959918186889238) (lf 15369543875) (lf 15369543875)) (node (lf 15638257893) (lf 8560136011600552755226) (lf 15638257893) (lf 15638257893)) (lf 3506477)) (node (node (lf 15637881001) (lf 9150422825756193669166) (lf 15637881001) (lf 15637881001)) (node (lf 112713566560397) (lf 1022431476971077688) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 8117504244514963456060) (lf 16040911055) (lf 16040911055)) (lf 3375461)))) (node (node (node (node (lf 548883) (lf 3473785) (lf 548883) (lf 548883)) (node (lf 33538393350157) (lf 9150620984139798331438) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609573945543) (lf 1130522266342981692) (lf 122609573945543) (lf 122609573945543)) (node (lf 1153052362329948336) (lf 1153042464174211142) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 112159850864778) (lf 15436144742) (lf 112159850864778) (lf 112159850864778)) (node (lf 12550824099) (lf 136353804124246) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 7969687071156861091852) (lf 119311441649815) (lf 119311441649815)) (lf 141303956299961)) (node (node (lf 466969) (lf 786460) (lf 466969) (lf 466969)) (node (lf 68723570860061) (lf 846753702403866636) (lf 68723570860061) (lf 68723570860061)) (node (lf 827491) (lf 1153042460416114702) (lf 827491) (lf 827491)) (lf 3195139)) (node (node (lf 2617548835) (lf 1026907583170691102) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 1022408385884373028) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 6789194543922755797030) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3350935))) (node (node (node (lf 188423) (lf 3539327) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 17046683700) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412365) (lf 140754334236734) (lf 53331750412365) (lf 53331750412365)) (lf 2007219)) (node (node (lf 7600842263877932630150) (lf 9060483162) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12819259559) (lf 139653278580836) (lf 12819259559) (lf 12819259559)) (node (lf 53332287348761) (lf 8117414146134136815628) (lf 53332287348761) (lf 53332287348761)) (lf 9445854496202495295672)) (node (node (lf 50031738724379) (lf 1117005965339246620) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216607263) (lf 1022408384407977998) (lf 69823216607263) (lf 69823216607263)) (node (lf 9003074085041039229124) (lf 7969840199041750106134) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3244303)) (node (node (lf 88859811084653856798556166) (lf 1135001672419278892) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 846767996055027750) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 999902483180912688) (lf 8389501029) (lf 8389501029)) (lf 3539277))) (node (node (node (lf 1646727) (lf 136348502523932) (lf 1646727) (lf 1646727)) (node (lf 105015240155307) (lf 126456320278586) (lf 105015240155307) (lf 105015240155307)) (node (lf 5839151171) (lf 1022435876628267088) (lf 5839151171) (lf 5839151171)) (lf 8389566565)) (node (node (lf 14026940559) (lf 1116979577059786780) (lf 14026940559) (lf 14026940559)) (node (lf 1405189058262794264) (lf 1135020364117311566) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 12765696388745191374922) (lf 1153042460281896972) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 141304224719069)) (node (node (lf 6241361933) (lf 139646433230876) (lf 6241361933) (lf 6241361933)) (node (lf 13624713411) (lf 1022408384944848918) (lf 13624713411) (lf 13624713411)) (node (lf 8781695141208057757862) (lf 140752387751958) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277089)) (node (node (lf 3825606697) (lf 963864884700430380) (lf 3825606697) (lf 3825606697)) (node (lf 1679437) (lf 1022425978875985968) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 8560136028093227171896) (lf 1957999) (lf 1957999)) (lf 3342681))) (node (node (node (lf 10403045515) (lf 13690830853) (lf 10403045515) (lf 10403045515)) (node (lf 11215841098488869093392) (lf 125358016593996) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1810629) (lf 127558584352872) (lf 1810629) (lf 1810629)) (lf 16712130791)) (node (node (lf 1245330) (lf 426012) (lf 1245330) (lf 1245330)) (node (lf 103916399583387) (lf 1117019159478976602) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353229) (lf 6936804512115580141582) (lf 16980353229) (lf 16980353229)) (lf 14093884496544902529086)) (node (node (lf 105014031999119) (lf 112160789856286) (lf 105014031999119) (lf 105014031999119)) (node (lf 1026932878649893058) (lf 1022413882771505178) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16712016101) (lf 8117423161029972967450) (lf 16712016101) (lf 16712016101)) (lf 3244337)) (node (node (lf 3020251171) (lf 11677679662) (lf 3020251171) (lf 3020251171)) (node (lf 121510062301325) (lf 1044959920468590648) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040714415) (lf 999917877149237308) (lf 16040714415) (lf 16040714415)) (lf 3457383)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651596) (lf 102261024309300) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 113813078204559) (lf 122058407960636) (lf 113813078204559) (lf 113813078204559)) (node (lf 958563) (lf 999920077514702928) (lf 958563) (lf 958563))) (node (node (lf 1171471) (lf 17046683653) (lf 1171471) (lf 1171471)) (node (lf 11363464596172608782372) (lf 15301640282) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 135804653068487) (lf 6936714439023520940044) (lf 135804653068487) (lf 135804653068487)) (lf 141303956283577)) (node (node (lf 12416393367) (lf 16912449564) (lf 12416393367) (lf 12416393367)) (node (lf 68723570745373) (lf 1022424876948422668) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876195) (lf 7010456384819777716246) (lf 1876195) (lf 1876195)) (lf 3383707)) (node (node (lf 8338730055520019054755) (lf 1026907583170740254) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028807) (lf 1022420480512458788) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 8560118003799113007142) (lf 1941707) (lf 1941707)) (lf 3227973))) (node (node (node (lf 1237127) (lf 229383) (lf 1237127) (lf 1237127)) (node (lf 6936768500368374268044) (lf 6443188276) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553310987325458780586000) (lf 1022438074846249028) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2023603)) (node (node (lf 1140973581) (lf 138547525812320) (lf 1140973581) (lf 1140973581)) (node (lf 16577454231) (lf 138555109113976) (lf 16577454231) (lf 16577454231)) (node (lf 12691900403601495359512) (lf 8117423153333391573004) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1007707)) (node (node (lf 102815008776339) (lf 1117010363385823260) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325179) (lf 1022420479036063758) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 1153024868766679062) (lf 1892455) (lf 1892455)) (lf 3162391)) (node (node (lf 127005338427555) (lf 9371783753541599313964) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638143177) (lf 1022424878693253158) (lf 15638143177) (lf 15638143177)) (node (lf 8389500973) (lf 1153029268558086192) (lf 8389500973) (lf 8389500973)) (lf 3178833))) (node (node (node (lf 1384601) (lf 10604306462) (lf 1384601) (lf 1384601)) (node (lf 131403519221927) (lf 963872581281824826) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728659) (lf 140752723771472) (lf 1728659) (lf 1728659)) (lf 16712114405)) (node (node (lf 1204243) (lf 918828887084204060) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 1035945568885276758) (lf 1531963) (lf 1531963)) (node (lf 12765696388194831515674) (lf 6936651389728249266190) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 141304224522429)) (node (node (lf 2080595991) (lf 1144039658134208540) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 1022420479572934678) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273498697) (lf 1153018271965249562) (lf 57731273498697) (lf 57731273498697)) (lf 3162407)) (node (node (lf 11879653543) (lf 1135001672419639340) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 124809469362224) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735119) (lf 1153025970828460092) (lf 8523735119) (lf 8523735119)) (lf 3473755))) (node (node (node (lf 13624369291) (lf 13825531982) (lf 13624369291) (lf 13624369291)) (node (lf 11879702701) (lf 139651667968076) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 140754334580840) (lf 1761367) (lf 1761367)) (lf 17114783959)) (node (node (lf 10256777027746147745798) (lf 6442876956) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 102816351084699) (lf 1135032458745249888) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202699579551) (lf 8117414147233648443406) (lf 140202699579551) (lf 140202699579551)) (lf 140204310257855)) (node (node (lf 855771350710796430) (lf 10603986974) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 98530627489893313900199942) (lf 1130506870898262042) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016073) (lf 8117540254620284813338) (lf 16712016073) (lf 16712016073)) (lf 3473717)) (node (node (lf 11611234467) (lf 136351119769646) (lf 11611234467) (lf 11611234467)) (node (lf 130306960629901) (lf 1022421581634715708) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040730801) (lf 1153042463503122492) (lf 16040730801) (lf 16040730801)) (lf 3359083)))) (node (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 13825065012) (lf 97318390292621) (lf 97318390292621)) (node (lf 131406606491791) (lf 1130531062436134972) (lf 131406606491791) (lf 131406606491791)) (node (lf 974899) (lf 140752388292696) (lf 974899) (lf 974899))) (node (node (lf 96216999387275) (lf 112159246516300) (lf 96216999387275) (lf 96216999387275)) (node (lf 12819308723) (lf 17046683738) (lf 12819308723) (lf 12819308723)) (node (lf 8191327264458147414166) (lf 7969741114352389636108) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141303956185273)) (node (node (lf 14564139161) (lf 1026932871938015260) (lf 14564139161) (lf 14564139161)) (node (lf 16912982202) (lf 1022438071088152588) (lf 16912982202) (lf 16912982202)) (node (lf 1876069) (lf 8117261029244364079126) (lf 1876069) (lf 1876069)) (lf 3260681)) (node (node (lf 88255274378863047984037892) (lf 9298194927933650157598) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973352521) (lf 1022431475628900388) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 1153035864956862502) (lf 1958091) (lf 1958091)) (lf 3162439))) (node (node (node (lf 204817) (lf 117656804573212) (lf 204817) (lf 204817)) (node (lf 8707709974640019669132) (lf 1117018059967332404) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448525) (lf 140754334285892) (lf 14027448525) (lf 14027448525)) (lf 1859795)) (node (node (lf 139277) (lf 774706000279355420) (lf 139277) (lf 139277)) (node (lf 1107989974287270038) (lf 112156629221452) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 16711885015) (lf 8117504218126684389388) (lf 16711885015) (lf 16711885015)) (lf 2056379)) (node (node (lf 102265185853578) (lf 126450683035676) (lf 102265185853578) (lf 102265185853578)) (node (lf 12819226783) (lf 1022435872199081998) (lf 12819226783) (lf 12819226783)) (node (lf 108203214782563297027211302) (lf 999903580947726358) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3293463)) (node (node (lf 1384489) (lf 11543511084) (lf 1384489) (lf 1384489)) (node (lf 6107537483) (lf 1022438072832983078) (lf 6107537483) (lf 6107537483)) (node (lf 1941709) (lf 999920075367219248) (lf 1941709) (lf 1941709)) (lf 3293521))) (node (node (node (lf 1138699) (lf 94567060471852) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 1144016568389992506) (lf 96218744414351) (lf 96218744414351)) (node (lf 1777875) (lf 1044959922616074328) (lf 1777875) (lf 1777875)) (lf 2007269)) (node (node (lf 1466515) (lf 94564442800156) (lf 1466515) (lf 1466515)) (node (lf 94905178124558541550600218) (lf 9298194958719975735382) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555816989) (lf 6936669404126758780942) (lf 53332555816989) (lf 53332555816989)) (lf 9445872513900345131196)) (node (node (lf 4228112407) (lf 1135043453861691420) (lf 4228112407) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 1022431474689376278) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282128667113555558440) (lf 7674692296060883664922) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3309863)) (node (node (lf 12416524453) (lf 102266258800686) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947084) (lf 846777891659677752) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2089199) (lf 8117459208518689669180) (lf 2089199) (lf 2089199)) (lf 3375457))) (node (node (node (lf 80999653353768227677749252) (lf 737285) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879686289) (lf 126457662455886) (lf 11879686289) (lf 11879686289)) (node (lf 103367511405016791359471638) (lf 5682272791614206427148) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2023639)) (node (node (lf 10671546515) (lf 102261024309276) (lf 10671546515) (lf 10671546515)) (node (lf 9224218816401005428890) (lf 138001326563388) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139652943757470) (lf 1153025967741452302) (lf 139652943757470) (lf 139652943757470)) (lf 9445881521099197104318)) (node (node (lf 999903581552427150) (lf 138549069316126) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 127007486173379) (lf 1022431474957811738) (lf 127007486173379) (lf 127007486173379)) (node (lf 893003) (lf 140752387784730) (lf 893003) (lf 893003)) (lf 3309881)) (node (node (lf 12550791339) (lf 918829987938271278) (lf 12550791339) (lf 12550791339)) (node (lf 8707854107422429315212) (lf 891816086956720188) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906513073) (lf 140752388079678) (lf 15906513073) (lf 15906513073)) (lf 3482023))))) (node (node (node (node (node (lf 286731) (lf 3408249) (lf 286731) (lf 286731)) (node (lf 1417261) (lf 9298122879135705120814) (lf 1417261) (lf 1417261)) (node (lf 12322920480632667160590) (lf 1130517868296405052) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1153052362330144976) (lf 1153040265016705092) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 112711552835723) (lf 15301640197) (lf 112711552835723) (lf 112711552835723)) (node (lf 1532083) (lf 14362083414) (lf 1532083) (lf 1532083)) (node (lf 135804653084887) (lf 6789095450437302304780) (lf 135804653084887) (lf 135804653084887)) (lf 13872496543863466033208)) (node (node (lf 204823) (lf 13825064988) (lf 204823) (lf 204823)) (node (lf 68723570860085) (lf 1022408384273760268) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510288977) (lf 8117540248023215046670) (lf 6510288977) (lf 6510288977)) (lf 17249050873)) (node (node (lf 10625756948515482959888) (lf 927828391100006430) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 8486466154191170060422) (lf 138003608715290) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811083) (lf 8560118002699601379364) (lf 811083) (lf 811083)) (lf 3506491))) (node (node (node (lf 565253) (lf 3441023) (lf 565253) (lf 565253)) (node (lf 97318390243469) (lf 15435874356) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125265038) (lf 1022435875420307518) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2056437)) (node (node (lf 113811198828687) (lf 1026938371845161046) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416508055) (lf 17046683744) (lf 12416508055) (lf 12416508055)) (node (lf 1777753) (lf 1153018271025725452) (lf 1777753) (lf 1777753)) (lf 9445854497302812229816)) (node (node (lf 50029725442067) (lf 113255738097692) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576082975) (lf 1022399588314824718) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076771388835266596) (lf 8117396137233185439766) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244301)) (node (node (lf 125355869667493) (lf 11543150636) (lf 125355869667493) (lf 125355869667493)) (node (lf 14564270279) (lf 140752723410980) (lf 14564270279) (lf 14564270279)) (node (lf 2056363) (lf 7674692308155511570480) (lf 2056363) (lf 2056363)) (lf 3375437))) (node (node (node (lf 1187975) (lf 126450682527751) (lf 1187975) (lf 1187975)) (node (lf 34637770743823) (lf 12482986042) (lf 34637770743823) (lf 34637770743823)) (node (lf 941365585509941392) (lf 1044959921408114758) (lf 941365585509941392) (lf 941365585509941392)) (lf 8389599349)) (node (node (lf 5436219409) (lf 86867861291036) (lf 5436219409) (lf 5436219409)) (node (lf 66524279119897) (lf 963883576398102606) (lf 66524279119897) (lf 66524279119897)) (node (lf 16711884953) (lf 1153040261258608652) (lf 16711884953) (lf 16711884953)) (lf 14020088513050675216444)) (node (node (lf 6241361947) (lf 126450683084828) (lf 6241361947) (lf 6241361947)) (node (lf 1597507) (lf 140754333843470) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 1153040261929697302) (lf 135805189808295) (lf 135805189808295)) (lf 3178785)) (node (node (lf 3288670245) (lf 139649520484396) (lf 3288670245) (lf 3288670245)) (node (lf 13893198019) (lf 846773493613166640) (lf 13893198019) (lf 13893198019)) (node (lf 16980484301) (lf 7969840217733447778360) (lf 16980484301) (lf 16980484301)) (lf 3178841))) (node (node (node (lf 10403029131) (lf 1105972) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715651726) (lf 117661435084876) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16443449541) (lf 1044959922884509788) (lf 16443449541) (lf 16443449541)) (lf 8523800663)) (node (node (lf 12013756563) (lf 11677319196) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559963) (lf 139646433230938) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555702301) (lf 1153012773601722382) (lf 53332555702301) (lf 53332555702301)) (lf 14093884496544902529086)) (node (node (lf 105014032031887) (lf 10603626526) (lf 105014032031887) (lf 105014032031887)) (node (lf 13758963909) (lf 140754333909014) (lf 13758963909) (lf 13758963909)) (node (lf 136904835916005) (lf 1153024869035114522) (lf 136904835916005) (lf 136904835916005)) (lf 3522861)) (node (node (lf 8560118009301034123428) (lf 112161863598126) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121509793849485) (lf 1022435875017654328) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 999913479102660668) (lf 16040911023) (lf 16040911023)) (lf 3424613)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124849165) (lf 9298194936729743179822) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858267791) (lf 990895278759051324) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153052362061512880) (lf 999917878491414608) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 918828891648401546) (lf 16643981317) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12550824083) (lf 138552827412566) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631495) (lf 8117261023746805940236) (lf 122609976631495) (lf 122609976631495)) (lf 136905775456473)) (node (node (lf 729113) (lf 15301640220) (lf 729113) (lf 729113)) (node (lf 33538661785629) (lf 1022420478901846028) (lf 33538661785629) (lf 33538661785629)) (node (lf 843875) (lf 140752387686414) (lf 843875) (lf 843875)) (lf 3260675)) (node (node (lf 11208532131) (lf 1035914782559649822) (lf 11208532131) (lf 11208532131)) (node (lf 4899528773) (lf 1022413883442593828) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 8560081975002093977638) (lf 1958125) (lf 1958125)) (lf 3547567))) (node (node (node (lf 319495) (lf 1105925) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 112156629106740) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412361) (lf 1022425980218163268) (lf 53331750412361) (lf 53331750412361)) (lf 2056439)) (node (node (lf 7600842271574581174406) (lf 138547525812314) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12819259543) (lf 136354877866086) (lf 12819259543) (lf 12819259543)) (node (lf 66526963769417) (lf 999902480764993548) (lf 66526963769417) (lf 66526963769417)) (lf 2056315)) (node (node (lf 50031738740763) (lf 1144027563506122780) (lf 50031738740763) (lf 50031738740763)) (node (lf 1432179320012783646) (lf 1022413881966198798) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 9003074085041039229092) (lf 8117414151631694954518) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260687)) (node (node (lf 10847144904496058220550) (lf 102266124582956) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638012101) (lf 1022420480646676518) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 1153024870511509552) (lf 7315693645) (lf 7315693645)) (lf 3359055))) (node (node (node (lf 1253521) (lf 139647037456412) (lf 1253521) (lf 1253521)) (node (lf 97318524510351) (lf 136351925076026) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107586627) (lf 1022438075651555408) (lf 6107586627) (lf 6107586627)) (lf 8389566517)) (node (node (lf 11879456909) (lf 1144001175226662940) (lf 11879456909) (lf 11879456909)) (node (lf 16711622825) (lf 9298194954321929224270) (lf 16711622825) (lf 16711622825)) (node (lf 12765696388745191374874) (lf 140752387670028) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 141304224719037)) (node (node (lf 6241624093) (lf 1035953265466703900) (lf 6241624093) (lf 6241624093)) (node (lf 13624729795) (lf 1022413882503069718) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 6936714446720102334490) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326241)) (node (node (lf 7046832169) (lf 9298122878036193493036) (lf 7046832169) (lf 7046832169)) (node (lf 44535388921925) (lf 1022431476434206768) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735143) (lf 1153024871048380472) (lf 8523735143) (lf 8523735143)) (lf 3359067))) (node (node (node (lf 11476787339) (lf 13691314252) (lf 11476787339) (lf 11476787339)) (node (lf 1369121227842846736) (lf 126457528238156) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 2007261) (lf 17181728990) (lf 2007261) (lf 2007261)) (lf 16712130775)) (node (node (lf 1237015) (lf 112155286732828) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 1144040757645852762) (lf 105015911276715) (lf 105015911276715)) (node (lf 16913244364) (lf 1153022669206519822) (lf 16913244364) (lf 16913244364)) (lf 141304358953183)) (node (node (lf 122606218043535) (lf 113260301500446) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630279) (lf 1022418280818081818) (lf 1630279) (lf 1630279)) (node (lf 15638241481) (lf 999903581216161818) (lf 15638241481) (lf 15638241481)) (lf 3260721)) (node (node (lf 3959791659) (lf 11677728814) (lf 3959791659) (lf 3959791659)) (node (lf 130306155323533) (lf 140752723574840) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248936169) (lf 1153040264479834172) (lf 17248936169) (lf 17248936169)) (lf 3211625)))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 90673421238057828838834188) (lf 1135009369000722484) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122609439694991) (lf 124809469460540) (lf 122609439694991) (lf 122609439694991)) (node (lf 958547) (lf 1153042464845299792) (lf 958547) (lf 958547))) (node (node (lf 81604190059559036492267526) (lf 17046683655) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93091568025198314593337380) (lf 15435874394) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976533143) (lf 7231862344203410636812) (lf 122609976533143) (lf 122609976533143)) (lf 136905641238745)) (node (node (lf 14563877015) (lf 17046683676) (lf 14563877015) (lf 14563877015)) (node (lf 139100906021037) (lf 1022425976460066828) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892579) (lf 7231817313704694988822) (lf 1892579) (lf 1892579)) (lf 3178761)) (node (node (lf 1351717) (lf 1134993975838244894) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 1022421580024102948) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 7674692302657953431590) (lf 1941675) (lf 1941675)) (lf 3260741))) (node (node (node (lf 1368199) (lf 1105948) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486564) (lf 125351037239348) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396576851988690042896) (lf 124809469526084) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2056419)) (node (node (lf 139279) (lf 139647037456480) (lf 139279) (lf 139279)) (node (lf 16577257623) (lf 139654620758136) (lf 16577257623) (lf 16577257623)) (node (lf 103972048137830297584074776) (lf 999903580276637708) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1007675)) (node (node (lf 102815008776331) (lf 1144031961552699420) (lf 102815008776331) (lf 102815008776331)) (node (lf 105015911243935) (lf 1022424877082640398) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731273252903) (lf 7674701301061115166742) (lf 57731273252903) (lf 57731273252903)) (lf 3211543)) (node (node (lf 15503515811) (lf 112161729380396) (lf 15503515811) (lf 15503515811)) (node (lf 8560262142083443769540) (lf 1022425978204897318) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315497005) (lf 1153030368069730352) (lf 7315497005) (lf 7315497005)) (lf 3211601))) (node (node (node (lf 1646745) (lf 86870479077406) (lf 1646745) (lf 1646745)) (node (lf 105015240155279) (lf 102261024571450) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134467) (lf 140754334384208) (lf 14430134467) (lf 14430134467)) (lf 2040053)) (node (node (lf 1812127763) (lf 927836086473162780) (lf 1812127763) (lf 1812127763)) (node (lf 34638710399003) (lf 1135024762163822678) (lf 34638710399003) (lf 34638710399003)) (node (lf 1810525) (lf 7010438366023221690382) (lf 1810525) (lf 1810525)) (lf 139104664395965)) (node (node (lf 2080595983) (lf 1117019159478976540) (lf 2080595983) (lf 2080595983)) (node (lf 1613893) (lf 1130506870629826582) (lf 1613893) (lf 1613893)) (node (lf 57731273498665) (lf 7010609509406131847194) (lf 57731273498665) (lf 57731273498665)) (lf 3211559)) (node (node (lf 12416524455) (lf 9372080991117006307372) (lf 12416524455) (lf 12416524455)) (node (lf 51132727140365) (lf 1044959919931719728) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735087) (lf 7969876248729490063420) (lf 8523735087) (lf 8523735087)) (lf 3490139))) (node (node (node (lf 7453250302387237781643) (lf 14362001413) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879702697) (lf 117661569302606) (lf 11879702697) (lf 11879702697)) (node (lf 48934106488855) (lf 6493893502061884063756) (lf 48934106488855) (lf 48934106488855)) (lf 2089207)) (node (node (lf 10256777031044749778950) (lf 12482723868) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 9224227824150620029098) (lf 1135033558256894048) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140202699514015) (lf 999902480899211278) (lf 140202699514015) (lf 140202699514015)) (lf 9445881521099734106334)) (node (node (lf 999886538786652302) (lf 125354929586206) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 98531217785703672605851654) (lf 1022421579353014298) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016041) (lf 1153040262198132762) (lf 16712016041) (lf 16712016041)) (lf 3522869)) (node (node (lf 12550774955) (lf 138550143057966) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132676) (lf 1130507972691607612) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248919785) (lf 140752388063292) (lf 17248919785) (lf 17248919785)) (lf 3391851)))) (node (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (node (lf 103915460059301) (lf 14362001460) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092566125297862) (lf 140750105632828) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 811091) (lf 1044957174105440348) (lf 811091) (lf 811091))) (node (node (lf 96217938927759) (lf 963883579015348302) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416606359) (lf 15301640288) (lf 12416606359) (lf 12416606359)) (node (lf 9076798002144061571222) (lf 6936768482219049484300) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141303956054201)) (node (node (lf 1269787) (lf 1035940071326973980) (lf 1269787) (lf 1269787)) (node (lf 138551150198956) (lf 124809469067276) (lf 138551150198956) (lf 138551150198956)) (node (lf 57731139018789) (lf 999883789738131478) (lf 57731139018789) (lf 57731139018789)) (lf 3293449)) (node (node (lf 94569275629730) (lf 9371981904228622581790) (lf 94569275629730) (lf 94569275629730)) (node (lf 7047094345) (lf 1022435873675477028) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 1153040263003439142) (lf 1958059) (lf 1958059)) (lf 3211591))) (node (node (node (lf 335889) (lf 6442680327) (lf 335889) (lf 335889)) (node (lf 8707709976289488437388) (lf 1144052852273938484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448521) (lf 1022431477910601798) (lf 14027448521) (lf 14027448521)) (lf 1859763)) (node (node (lf 3288473613) (lf 783713199668314140) (lf 3288473613) (lf 3288473613)) (node (lf 1107986675349635222) (lf 1135019264605634636) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14564384921) (lf 999913475881435148) (lf 14564384921) (lf 14564384921)) (lf 2072701)) (node (node (lf 102264984453258) (lf 136347495645212) (lf 102264984453258) (lf 102264984453258)) (node (lf 17114325167) (lf 1022438071222370318) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777063) (lf 1153025968278323222) (lf 131407277777063) (lf 131407277777063)) (lf 3326231)) (node (node (lf 2751782949) (lf 125355869110316) (lf 2751782949) (lf 2751782949)) (node (lf 6107553867) (lf 124809469280294) (lf 6107553867) (lf 6107553867)) (node (lf 1941677) (lf 1153042462697816112) (lf 1941677) (lf 1941677)) (lf 3342673))) (node (node (node (lf 1006739467) (lf 11678048302) (lf 1006739467) (lf 1006739467)) (node (lf 105015105904783) (lf 8486529196882861523002) (lf 105015105904783) (lf 105015105904783)) (node (lf 14832787653) (lf 140752723837016) (lf 14832787653) (lf 14832787653)) (lf 8523817079)) (node (node (lf 1728659) (lf 1035922479140667420) (lf 1728659) (lf 1728659)) (node (lf 94905178115550791936065562) (lf 9298276023513268551766) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725718605901) (lf 7010456380421731205134) (lf 68725718605901) (lf 68725718605901)) (lf 9445872513900345000124)) (node (node (lf 4228112399) (lf 1144050653250650140) (lf 4228112399) (lf 4228112399)) (node (lf 11953940559313576148996) (lf 1022435872735952918) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751456828358694338600) (lf 7969840201240773361690) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375405)) (node (node (lf 15637749925) (lf 7600896323561772761134) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939107644646129676) (lf 1022420481854636088) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958095) (lf 999907981544439868) (lf 1958095) (lf 1958095)) (lf 3408225))) (node (node (node (lf 81000833945388945089052676) (lf 737287) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 797232803100295312) (lf 136353267253326) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12618104419557713690646) (lf 6936651388628737638412) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 2039929)) (node (node (lf 14429642899) (lf 1026922976333217820) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 1022395190134030348) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139652943691934) (lf 1153029266276384782) (lf 139652943691934) (lf 139652943691934)) (lf 9408965512754617893054)) (node (node (lf 6509813789) (lf 139648580960286) (lf 6509813789) (lf 6509813789)) (node (lf 127008023044291) (lf 1022435873004388378) (lf 127008023044291) (lf 127008023044291)) (node (lf 892971) (lf 6789194542823244169252) (lf 892971) (lf 892971)) (lf 3359035)) (node (node (lf 11745452171) (lf 9298086850338686091310) (lf 11745452171) (lf 11745452171)) (node (lf 1695823) (lf 1022425979681292348) (lf 1695823) (lf 1695823)) (node (lf 17248886993) (lf 7969930296323065118788) (lf 17248886993) (lf 17248886993)) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p30245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d2a600c6650b9e12841b786ed0fd614e23e1c66908f21f0c29c4bb190221c9245dc171057d1abe01a8037057d0c6e7b786370c5e166c31386090c0e1a947b581e101a60c6c02d8e770072152c35788ba8637034c313862f0d4a3dac18d46af98ea2f0c29b8c4a8637166c31b862f1cee152c0f0805b00721af4434888d0d5e09d442d830b06362ec2357c6bb113219942e786bd10d21abc42f832903e2219c183828305b21e243c7882d0dd92ec660e8bb10a6e30027b7c62f0b36189c2ba86071edb0ec43514f6b8c5e189c351811d0d493da6313862f0d4a15d42bb86a70d7616942cd8c71097a13e47b4805b1ce600cc2114f698d7a09f418d4f67898e1a9a7b2c4bd1ec713e46384f6189721c76022871d0f953d7e35e831c9eb33d6438d4f5d873a043c28384b908763d6e3e48f5990061ee27abc27d00b53d5601982689ea7033402d4f51823a016a3ebc4bd093d04f6333844b099e1f5c3f1878710560b742c286ec827704f400a813a9e9f07bc18582dc9e9b09d47a5c5e104cd3d2616e8f4109a93d1e16182bb01c204540814f4586a20d2c2394f43851e0a3476943398d7617ac19c4f418f121e3c3ec4f3f8d7619cc2f186f88f83202c3e047b38fc61eca79ec11d03c23cee069805a9e731e3c3c447ed8ffa1fb279bc3810a911b9e410877f0d661b9c30e82d89e6b398c4094f3388961332798c6b7025e13423d7c8230f5d3ad62878eb49e5f19942e786e49e5b032c0554f2b86e614e2768c7e11da13ca627385b700f6397a793c1e105a53c9621e84229e470f041fb4f21875e016a3a0c80f0e813c7e3a68f1d8e3a01123bcc8030ef11df63ed877c9e37112c23d4f198b7a181a78bc7150dc93c563fc858c9e27177437b48158cea1bda388c71110293abe1438eb88e2b138c35a8821104a1c5438888130fa23abc2be86c89e23047c7744ec38d6a0ef42d98ec29e1f1c5440986c49e1b07f42d54f0b9da616aa3e7c6b50fc21f3c7684f0986ce11ca783c1f71d613c16228849e8f9f1f3c37287150c26204c3614f0390461f3a768c6b509a2133c2c18ed08dd71acc3754f01870238a277fc5d50dd51bf62ee86fc8fc31ac441088250e2a1c4440987d11dfd1c4e38987e09c771af471d4eff89a2133c2be86170d853bf607081389df7080c09b8ecd86663b3277cc5bb0b553ac635e82871d613ba635e828706660be2717c6bd1c5d11562da8ee90dc9114e229845500413bde35e833b0dfd3bd635e83351c49128e33e810105851276251863309393bce2ef85aa9de30f241e380209ddf1acc33285cf0dcd14f6287853c9ddb145c2f283810cf2153a775c3c11d893ba675b86c89dcf1c0c37c433986721be2772c33f0df13b8e0ec81d30a5d3b8628b851b03750f761ee8ead0f4e187c3fac7150fea163276fc6cb0b1a204c41187f49d0316fc740823704ea06ea76ec7130fad3b6e2d984df1db31acc76b86c31cab204c38a87cf1042395276bc3bf0baa1acc30986170dca39842664ed5902e1f42769c3c507860082730ce610fa10d4e03a835301d200823f5c7eb104d3b4630d86e49d9f146428d80209d9b1af414382fe9d97199c3724ec990361eae3fe87aa9d8f11442504ec58b9639ea761c8250e221f4441087151026137c361861709993b0635986e69d7f145432c85c10a5d3af605381fd066e099a75dc5150b8a39ea75cc67d02020af275bcea510411fae40587ea9d6b0dcc29e47c38fda1ff43e14eb38b1a1f543fe87f89d630ccc17b4e5b9cb61bb2757c6b509c6133430b86c68dcb1acc3724ead899a0f74755c7cf10461e9a754c11d05a53a9e3e78ea59046204a3b4c7fd0ed13a8e16680450ef61c763fd871c9d430a2c32180e505793a7e1a583848a7f00dc29f825503753a760e9818f03453a6e114808a9d3320443a44e97817a061206fc0df01ba190a74ac67d02053a4e2f08093011616f403581ff0b553a4614580ec9c5319ec71444838906121c3214e8f8232016a746c5170a8a16aa745c18f033d3a260c781a09d0f00e41a783c107053a1620484469d07145428c836c9d0307540e982369cfb39f473f8389070e10341a583f69cff0e8c1d283f69cfb104c7134e7b8d7a07dc2d54e79823a0ed473bc03703ae016a73ac0db092b0464076448f892a123c3214e7380720ea402d4e7181d204e2737c0db01d939b6045808d0b9608da3cec80f0f3939ae358877f0f0e1c5438988130fae133c26886170afa1b2a734c0cf0119399e35c85c10cb21b72732c3b300b5398e411877e9cc31c444124e5f885a0eec1ee47818d661e043c387110e2620943eb86e50b06134271fc5b71c7d397635983290bae07c43758e5b9c860b7271cc50d0ca216c471c4e598a2a14b272bc67d0c85395635985d5077e1b9430d84cc9ca70eb43514e51825e0b82727c2870c85393671687dc9c9714541b585329c93193c2da83110d89391e35e828705ed391635986e90dd6184c2bd86c49c6b0b6c30c8e349c872094720c8170f0138fe03d82169c7b0a0c16c4e3b850e07f417b4e398336149a71bc42d0a1138d616e857f0d8938ce35987cf0fa21c543888813104a1b0c2bd86e49c631ca440787b49c5f0a1c17c47f78b1a209440b87f69c5b208c4104e2b8cb61b82714c5170bce06e42a74e27869e0e2a712c6770dfd388e1dd83730805) (ReplayFast.packedGroup 6 0x1ba635986e8801f1fec00747978ff61e5a3adc7fb0eb51dbe3fd876e8e5f1fec39747bb8ff61eea3d1c7fb0f451e8640187f08f2b200c3ca475990061d6239cc8030e711e3e40187a08eef1e3c3bb47678f1e1d9a3a2c78f0e891f163f187c48f9b1ff478a479b901620223b9c80b0ee51e363c6879a8f7f1e343e647a58f1a1efa3c9c78d0f491e2e3ed87f28ee31f6c3c5475d8fb61dc23aac7db0eb91d4e3ed87528e1b2044386472190221e4a385c80f0e151c7e40787548c47200431140458e42011238cc71f00891c5e38c80448e1f1c5c022400f8e1e003a386c70d001d205e19485d70d6604b40f88e5a8f131e243c7882d1d811f46195812f05b6188435982dd0b1618742c28ec1104a205c3e884d49dff1acc77f42d98d6e0b62170c6b705c10b6e35b82da85bf1adc16f46c38d621b0a365c6b10d951b2635886c889a31ad426844d58d6a1352266c6b50999133e35a84ce89a71ad426945258a1a1492293c50d0a4d3e8e01c8fa29f4300cc7d04f8d8b7e3e32787c6bb1e1d312e35d8c4a9e5b00cc7964c2d8a2e30b27c7c43d1f1d3e162de8f8486371ae418d4f4d83e63d3237ec6bb0df93c4e35d8f12902b1aec40a4e95806a3a5229fc1d50a7d3a6e0678e9a9c571ae47154ee38a2a3b8a74fc0391d3d3af62f68ebc9f6b17547654e8983a63a220ddc03703750e1e01c8386871700e41c5438580720e121c1c03907050e2601c83889c4f00e471346fb8d761bea37cc6bb0df11bde35d86f68dff1aec37f4e258d76389217fc6bd05fd1b7e35c86de832b146c0ca43558a320d52056c033015902c601980b08a9f145c2a74103806a040a057c033015d02a601980a8815700cc055452f8a2a14ba298c5150a61153628b854c8a97145c2a545498a2e152217bc6bd05ed0be635e82f885f71af417d42fd8d7a0bf2724c6b11c9114ce28a85328dc31ae437046dd8d721b7236dc6b90db5102e019840a95e31ac4578489f8b72227a770c0371dc11c2e385800e9f670e4421c4fb1815201bc7d7c0710b550d461c3851906a2190a7d6c5a3040608043218fab88ae11640104fa99bd2141c6f74fa78b46168403b8ece917722ec15d4fa5803a00541e5453b8b9e14ea205c0cd08163e827d1c34f07093e8603880aa9f3f00cc01b82649043145c0dc88209f3b19542b686a29f370a1c19984a295e31ad43598af09e6f19bc2ef85170ad23cda376c5d30cca1bb27ccc51b0b46068c11c4f678cae3d9a7c6c27d1efd394e1688f8c8a5b1954729852c9f2f35540a18ca69f2b19bc32b8a0f897a1a9a356c5d70b9e283a355c6ab0c4a1ab27c9c117022a1a9a7c8c65708be190a7c7c5df078210927c6c2cf00b53e2e3388577059e1a927c4c011002604e27c3c97d154a05fc48a4f858bbe10f43064f838cae13143514f7f8bbe11043064f7d8ce20b4407d82bc9eef177c2ba843f0c0d0f4635883d09edf38b43f246e78d621b9a7b4c64d0b5a1b1635886c49ec7145c4104f0f8cd6312a752c7750ec71ff43b14e3d86e63112363c6b10d8d208e0f88e3c904315a43368c2c8437086c2d547f98ad21fa62ed86088fcf112c26746e78d8a3a9437347b18ffa1ec23c2c6b10cca173c362877f9026163641188210dc90f46787877e879f16bc328850d0d6e07c414182d90efe1e1441187fd0fca1fe4291858d07a20f3c58c4297852e1d863f487fd0ee9084e10987e710161d827acc19b172906fe0df8bc098e33dfc0224c61849e095c17f4c57808a3dfc0414c4b8bba1be261ec59f047130b62ed854a983b13d4789489f8a2a227a5f8c2870575227e32a856d0a591ca63fe87e88e37173c29c462790061c6c02245a78f7e061c3c6874e887310e425bcf5900890c6e25b8f6f063615dc2cd85a70c1a227c31386a10e522c9608d805a8f931f9c40588188e532fc40868c57018a013c06780cb04f22c945a3805f00561f2404c8729101e1d1c7b48c2302963a5a3e4c6bb0d7a054c0af83451859189e62b80c50cfe31841ce810f0a0e10e43dc88030f9212e225bc6270c5e3dbc18d85770b36169c306889f0ad219fc1ff8c57018a31c43538c61021e141c25b83891896032c60e44b798ae31841ce83ff0c7218bc23a84b70f92200c3dc843b187a312c25080cb022a016a61ec3cd070a3a7c00c8c3d07aa39a45924c719ec6130c02d80cb189612146384f6387fe3d8a128c25103752d9e3e38735901e1cd244fc59b0b4a00cc01c84231eee1a845b3889f1897315c6258401168d227e31c8035007218bc250889f18c211dc6254b67806a2d9a76cc4db1db1169e18d8f6f1efa169a7b2cf65135e0c1c4d34f6586160c4450945a78c5e189c7b286a70c0615dc2d38c1d85a2016a5e1c18710c3307439c45a798c22f6c31c862f0b4e166c01a8033006e00e45b38b471786099462584a1048611dc4304f7d9ede0c6c7b285690cfe011c05980d1088211147be4f81860e26c27becb251efa13bc6354f7f97621c627becc61021e18e431384d70a0605342398e9f18960e4c25c87c910063de63a5818a9ecb3d947bc4f7b821a3a8a7b1c6bb1ec53de63508577098e016c7bbc037006a18bc31d82be9ecb1aec2208f649d33131c02d47259d321c921b8c3711d453dd601a803705851ffe40587ff0c453dce40187c89ee31d1c7b5c80f0e5131d63e48c1d9006)) (q (ReplayFast.packedGroup 6 0x449e2e59076a24b0e5431351238cf6179c0dc854aa2430f8c1f785aa85830724012802d02123c7215cc2c10c6a0ae288fc40f0159039e073806705d604fa88ec0e70c85446e0c981a28557077c00d80df0a52068a14fc2ab053e190a88cc451222f19f424f511580ce0232889c073027144462b283848e57017c04c807f17621caa887caa714ea139455c510d809e111a885c28b0041026e02f809aa1cf439c396510980ca032405551078c7e18c415f51059d82440e72182d8a20301a4068808ca1ff076c0d150c59de2431287ec6710575414e26d9052a1f7137c271891aa1f3056c08390e901ae1cb439c80f2801b3c74022873b0f2603d40068374a1ef0e7428380c5087143d651589c506062942879c5d7141143c633184ab08f143be30e82d8a1db035c07850eb82320b4a874c063013136ce1ce83971b65439e39c80f0a1cb013c04550e38cf6153a870c39d18a5437e02782d2a1bb1c643c58562a1b73eac24f471b8cca3bbc3f5871aa1b313b43844ead87463ab286bc79b104d435611381a0a1a70c2447650d1a1a20c0c18288d2a1a326bc18788f6a19f0c4c469448186de1202866c5b50d91432e35e82871cad0a161428199053142be14390aea1930e447a450c78bca06dc2a750c58bca16aa861c067027143060368138a17f032404950bd8bae3b0285dc287057942e60e58f1ca16f424436a90b2a16b191c3635091850e0cd48489092a1670a1c19a82f8a163104c25050af866207f417f50ad877a0f7a853cf1d214d42ae5b384b4a153197c37450a78f9612d27d6cfad05ed42962e483170db9428e33386e8a14306e4161509f8b661b2284ec0e10205426e30d858309994266415881d212f1bac374857b212b184c36150938cee0cd437c50918b3e0bfa847c65f20d1421e3ec8edd1e7220ac843508d80f60f7a845c5e50cf20e042a4508983361944292508786561bac37485850c3a0b82842c32d2101420e18387fca103175c37548038cee17ac401507f8ca61a9a83ec2890375203e19381f1101d41ee0f9823aa0f307cc133507783e616aa83ac12f05bd41ce2288642a0e30bac321506f877a3cc2836ce6109a141ae77885aaa0d31b0c75b86e8a057179481550678b0e133282ac64f0b6a4152832c5b50d85418e096813ca007193c8015061861a39ac3e8505f86ae0f7a82ec5b31fc1416e32790599c663b4282bc6790a95415618886caa0a71f843744ee58bb23b92828c3130c9e1b1a69cc15502b234e2827c0c51e3f3c7c0c2504d8b5208ea825c3c109f5412675384d0a08f0d8c239504585ce04ea118c2310b55410e14182dea08317b42d5503f83ee0bda81ec39f03a212dc21b503b9dba20ac37450398cbe191c3bf50378b5a1934361503580de02c2819c2012063080c229502f80d2022a816c4e109a140ae1c0841e9f97193c3bf45678ace3f2a3bfce33099a15f42c1877f0d8540a612e85aaa04f1f7c3ee87111c5a1b0c812c57b0dc9408e40388051daa408671684cd0b061b9280fc36f0a91407676e84cea037129c34150199d6e1b1280bc193033d40560668266a0270d2c1c1501189ca3f442168fb79f6e20722b9c5730a91403e2f18673074e0ed42a4500d88a211ca805c1c71fc502760ff809d04cd402640e86c2a00f3b744158f2ea00b3b54266500386261b2a800c35b0f1a011232cc5c10cb21b6a7ffc3a707521a8a2b9c79b0aa21a0a296c5730a593ff60fe82689ff73b743114fd98b823f627fcc06d01513fde3298f5d076a1a9a7fac657098a1a9a7f9c711100d3b7e1dd8ede9fe319242a986849fdf11e47f6c7c10fa53fae00e84949fd30cac3c487d09fcf01b40584fcb8b863f2a7f2c0df01d93f8e38c826f8eba09ba7f0cea70d953f7e1b584729fbb1cd43874fdb8cba39627ecc6591cb13f5e2e386da9fab01b40554fd389b20ef43f84fb189b23ec27e8c4e51f9f16cc3614fcd8b8619747e5c36b1cb13f2675386c6901710b44054fc78c8e3f162d984df1f663f0e75386c29f833cd416e4fbf819a02ba7dec7b10fa93eee2f488149c3b12ac70e4fb98b8e13b436d4fb78e2614227d9c44b09be3ec61de84cc9dbf1ac40f8830d1dbd3e660ae8cda9ebb194c3524f4f877e13327a4c7190eba09c27a3c5ad0d953cce25586829e5707c41704f158f8211e2773c0cb015d3b960f587cc884316742104ead86960e1a742c5530d0530063598c0087bb1ad41ee4e8180623eca62bc02318ad39f635b8f489ce31ad475644558d62115272dc0331f61394628a8f988f87143c3e14e359eea3d1a09ec6b70279388e01b8e8098c31ac471a452d8a2a14b260ec0c51eb9208e3348f2a902300e473e480f8d6e3942405c5d11c4520261f08e848a77143c29d46ed8d661bb2401c6bb1dc9200635e8c608ffb1adc411471b8a1e1c6a3fdc6bb1839094601b82508fcf1acc3f347f38d6e3d3a3f8c6b51e651f8e35d8ee68fb7019c73842dd8d6e0b72291c50d0a4514e62878538833b00940ce435d804e0d721adc02706b50d7e013835e8103008c040407d804601f203fc02300fd020e011808281eb00b407a40f3805a03ca07cc02d01f103de01680f681e300b407840978056025a04dc02b013502660158098835b00bc0d641af805e06ba0d5c02f03550d86013836086ef00c41bb437980620de21bac03106e9) (ReplayFast.packedGroup 6 0x145c55786650b32168c28a86090c1a0ecc2bc805103b2077c11c83ed011a019413291ac8ef3145c31885990c7e14543bc86090c1a0ecc2bc81e503b20aea3bcc22904ea27d41948b7702862c4a37bc6f70ef22ada8d6ca99102e27d237bc6310b321be437b816b02751de65278517155e19940bf897b1532205c63789f502d605a47a640fb84e618a42e482070db61c1c48980fb04f61de426e8a988ef306f428a851717a606040c18271155e22444478aab0eda3d243bc8555059a319c0f28be881f743ac0bf897b235a03ec07e80ec8d5f18c431f86aea35b18c431f85170a360af415f833d0375079e0d881e6a35701143c68360a34f137454e51a387d611ca8d0c517152e04b426e8b8095cf319c0a38d0317120124737427395462b9c3838272a3372e4428f8be0a1fb39bc5b64ff79fee2c740a1918f17013fde0a68147231e2c0a681cc67028e340a7c1c7cb097109ce7c1822904e6172431890fd1eba3fdc44286310b3218fc31485770c1a034402d8f93057943f644282290b321824306857523453ffe313919a9f0717242cc8f831eda46aa71ec517154218c42cc85a10c7a126c20f8a871c7a29ea7c1c2730c6218fc2e48fff1eea3e0a7ffc05104fa39427c1cf8304e6168c31f85170a3617247ff91a1234e06ec87e51a78c623d74139863f03b243f28d0c11d00b642ae0f091b29fff18c43148e530d4d3e0e13985c904ea16642d1851504723a7413142738b46145428d85c9234e3e0c13981a304ea08e27c1d1a7235a3e0c63790ab0dc60c5c18085990b42145c28c85c9068a46840b984f3059e0e1c728842301a63ffc72951a7a35a3e0c63786290b921b6c37183170b32168428b8519234e0d148d0817309e60e1c21180d107da02340088e52a34f08a47c185c90b32168c7cf91a7067a31bc37184fca34f469c7ca51ad98de1b8c27f833d235909ce2d185c9234209cc8d9c1dd047146b628b8f830a320e1463786e3062e18c431e834502e246b425084f8a363034422351af8c6218fc28b851b00aa04740dd82bea35b31bc37184bd09f13ffe459884110c622b433288169f0718c47c186311fee0a8c7b68fff18de1b8c2cc85a10c7a1a8425091ad084605cc27e51ad8dc613e28d5c5750c0d3db6318862907663db27ffc6310c523ffa8d4c6310b32168431e8517006a00cc01c88b3094a10a44528e3d1141469e28a851b05420b3c0d182750b32168c11c82650192394a8d2c1dd0345468e0688e52a34318a431886a70b92467e23286daa1570c5c5244ff5988a316c23b8b629a2309d43044ae7862e2b9c5244ce58246295a573c90d1546339409681211a221c045734d118c62166457386f90682262a672caa30c6216646728aa70e021be437b816b1715340e5c48c67029a2c84677c0db19cf019c7674ce5954e2a8c18b870102762e2a5a3c7d91e720b6a45cc3bf09a11c763818f128a8f17a427b8e2489270b4c33f90ab01e90ac601682b119b50ade38e84b2856300bc6738b45168e00c468182b10a8e0adc071811301d90ade0188d03005e339c15885431a2219741538e9d19de468467242b1805e339c0188d03006a2d1c5a282b705620a9c67788b9091a124c7ca8d090cba3a747fa8ce5233e344245cccef005e339c0188d031172195c32e8e9d19ca3fd468891a1a33e11ac6844ff583b2468245cc0311a063ab4677802f19ce2d1c1a88059074e0ea47fa8d09117233fe74e8e8b0b8b171472c48b99a2233fc6728531117146861d48578a33f197432b88b908e233fa8cec0d901d922e6340851f117112663cb87ca8927124c24c8642a3371d2c0c44fb98cb63ee28ccc0cf011543c622590f0a32f0a1c33d82bca32b068c74e81df0a95464e146820105ed464629981df1cb1463e08d8e6e9b5b32bc6c4820b1b59463606780d307f11a3634686950c8517f62fe85f50b55462e22584d4a313177477a458d8b1a201240ac7031029461e25e86a2a2b73d8c3fc918303aa456a8c2c6532149460e2ed85690c0d460633882bca2ff16ec8bec65b0db91846333844b0c21417676e882b1f693ece7d984df20b945ee80c86e4a2eb112c8ba461189b61dfa307c6110b1e183a411c50f104545e63819092a2ef1774849517589b645ce3618ea71e9d3bde2f484f71ded45c633184db095645be361916d9fe61a0a8b5c5390d060dbc253849a9ef3189c7bc51698ce2393a201c3bb0805459e2e3916589da38aa8b1c06705f5458632b915f88a2432a727c6bd1c9d392e32e8e4aa2bb1c0c36e515983ee45623b5cbb10ed5456e069827ea2b30c9472348158bba20528abc4950d4d45561d7836ca2a720a43d88402a2a3136c7a7914f9dba2074364514d8e061b6a8a5c1ef05b145261b5889ea063190489c903105f9451e2718a088f9f047c3e751458c9e0c1c36251438aee016a8a0c56907111a5e34b868f0c8505260a481610e5544fe12481aaa27b02dc0ab818481c703940718642a2770194064808b011a44240548793878217b489347338f261cca1fac3f507ce16aa2d3c0c50b4e10d289cc28d04020bf289bc7530f3144d61309126835b14dc0d6471f8e6a1c7c07881ab02a6090405451338046030438751318b2e16a41fd44278f261cfa210c421084d44be2f186fea25b0154264512b88b6190a894c04f0991002e078800b0355))) (q (q (ReplayFast.packedGroup 6 0x3ec31486e123ce172407d9208a407172407d85a30a2a146c0268059240e480a904c5a30a2a146c902520799de48160d1823ca3ff168c8ff520380b2172407d85a30a2a146c8fe80fb2406015c02991f91d06172431486e1147a2dcc0a18b0f22cb03b400a9165011928f65ef8515029605145818b89044e11b45b48b7908ca0a4c28f8b7f0d0228f25efcbdf028a2dba901c05923f23a0c8fd91b781f647e48db85150a36306c0d18ba5052623b2900c06100f947fe28a851b23fb068c11b51fba36e2fb28fcc5c90c5203ec36e85a30c02472c11b50ff8a2a146c87f51e989da0db2741c5150a2e3a0c8f451f7980a141c60551f587da02328f4c5c90c5203ec36e859923d247ce30591f183c243aa8f7c1cb038a2e328f6c027004a2e628f5c39f073630c28f4c5a323d146de28a8517236e244a8f4c6051c7a08da8f3c4ed2229479605e80c51631252638d8948a3c7247c2a9891ca3c306048ea51df8022011c04651dd98a6141c62e51db805e00ac59651d980ca02b28ebd1d717ae07045e051d7839e07145d451b3874e46ca8e9cc510a0e316a8d0c0bd00c2468286fc05121bd473602b805905a546ee6318147170946b6083919d16bd2d9e0798b6709654696737804919dd4676089919ca34301f4392c725030d43f63a3873501e142ae28d8e9d034601548ce91069d0707942bc805705a538f628a851b23491c6e28a85170def251c2a98944879f2fa43408c5882931b5430440fb879e052407d85150a2e24344428a9f1542154c8e68d02879f052407d867f062e0c0431885990b42145428b85c90aa21bdc38d857907660ebc3cb86d50c1a08a413a83f9079e1be41928a9f14462a845248a6b235a27ba1e7c5150a2e2a7c5118aa114922a9c53589ef0b9e0ca41e747978c7a18a4239471b8c5217243cb86db0e061c6a3cbc5c903c6016407d867f0b321b548e9860c8e3707640f286f70a2e15440a48317060218c431f86290b921b6c2ff890d14462a845248aa705060aec192871b1dde0dbc4128e3d1c8222ec16d812112e91bde8e580fb0cfe145c28a85a10b4618a42e483b50af2014402a81e30472119436d85ff08d203b41fb80150119052631485c90dee42ac0a485ff233d052631485c923ae1b6c37b90ab076203ec33f81491d060fac3cb84c900aa18147284797a156475c37b814907623a0c1f58ff70c52172436d80fb0a2a145c30287970912243c4888b4f8aa631b23cbce510b4608e40ee85151d3a441a0a4c6290b92475c36d86f721560ec48dc80fb0cfe0c5c18085a1040e046c0768e6f0992004c00a80d501b211d402d81bd0c0a1c0c8d091b302920f341fe843d045e13fc0a9879714961db439c879501f22d2c5ad8b5916ca147c1c783609497030c138479797ae2f2c5c78b4f0736147c08380f306c21e5c39d4149876219fc2648475237216642d18515088e02341ff841109e63fdc11c91bb1d3a09945258bcb169e2c2487e8b2f017a0f640a44a4b8186476c8ec8a4b16c9476e5258b42a3b3056c87c88c3119e397445f51a188ea18c431e85170a3212941c2840f07fe10f40468b1f17aa2d8c5a08b85017e43e2525c5171496154c52691a11221292e28a8517152a2aa44878a4b155a27c43308816a3af119485551d581863d228e4c031005a2d6a8ddcbd317022d8459f80c321f142ae37b80fb215601641d983ab23ad42ae2e486f701f619fc2cc863d0c52474c8ea91c90d02476485584730daa1de444450ab8b46172474184ed07d642ac8dd51d9a3921a0433f91d71d0613b487591baa3af19fc31e862908e61b548ec51d581f619fc37b91d30a2a146c8ea81a323ae18148ecd0eb1111475e2cc863d0b4618a42e4860904721b5423983eb1d05475607d867f0dee474c2cc863d0c52172402a827b0c121b54381847301da3a0c06c8c5b087a432427c51d38b9246e42d185150a2e17fc8e5857903c63ee402a823923a302348e7c01501d947268e491cd8daa31ca8e4c50318cd46ee2818be8a19318c431e85170a32128424f840d070922266398c5f0d022fba37bc0fb0cfe172437b88890b32145428b86070c1a09ec1da857891131bdc07d867f0b32145428b85c9040e1b5444490c90c1608a47fb91b79222154c48750c998ce141462940a181421092444c5150a2e18048e583b50af201540de81e503b213244448be90a0a2f92444c10d111231442449106911303142828c6317422f4c5de91b3004a00bc8648c428def315436a827384e6141c2828c5884e7313c2818c4c81f709cc07d86d50dee22248db80fb0c521b5437b8631237622248e484650d4d472e28a851b03be068a8e4d1c5238f004c02480eca38b079474751c388224422444c5c90dee03ec36a86310b3218a435287791111470622584ce91131bdc8dd80fb0daa18c431485150a36068c35184c50c6218a43528515237a2e9c61d8c730a3e222472951bf84fa18328decfb91d0546ee13980fb0daa17248dc846518a946e602880d101a639428dbcf6d076a31528dac78b0e3146ce28b8519090a0e1a37bc6f7122546b62e983ce98ab317c2838c5496ef0eac1b646f781f61b5413983170b921bda3bcc27b03ca182237bc3010c62166452786f70ef22adc37c834102fe25ea3bcca290a2e2abc18086650b9e1de41928ec1104a39043fe89f504ea) (ReplayFast.packedGroup 6 0x4aea965c1f71c8d4b260f985bf0b554b1e09786eb0dd216142c1861b1cf94b161d48382a5870a1c17e5163802e006c09c4c9580f60c3c64a4069812201a48b15019a0323b02841d1451e6a420a8a5c2830606452a914c1072451450e2ba9142a18b145c8624fad8d7a3eb2600c50f18010f761de83dc80070e4c00152578732495a910c38f24411c660e28718a2230e9488850f7821e43da1a8c03906a139c61de8e7089330e4c24c52a587424a92873c16121cd491e06b924682c702ec0b1423f81ae08fa8d0c143234147ae2c891eaa27b043489e4e518b22394290cc0bb2431020605f8080a42b0e6c90a4219821608628ffc11923fd46b608791aca3fb032c8fe47798b7e1de2395c0b50e5506b60e281aca1a70c0c86950fb89b643ea867c311219d3fc63308ff0a25f19cc897400d83be00327dfc4111f7d4aa61d492a88a57077c2955277878a49da91ac113246946e62c891b8a40b164490251af822e46ba411c5d11045431e33d90c6813702d404d50d583b643522b3c6550acd14ee332853a8ff719d43fd425183aa09423f1c5dd0fc53eee0328fbaa40f032c90342b180560ac28ecc0c923b1151e1a08546a0270e8c809431b8b260c6a74fc3a31d3d4b062f680a704d14afe19a8e46a0f709d483d52bd9e72207c363528f8cd64a3a95dce6305b14ae609684d0a56f0cd478751798bba45e295ac70723094ace7a082dea563398476052af8af615fc882512f89ea44ba7a8c1e11ea149660ed819e8933042c1a4847706be126425a513781a2024a1b0c39b0a3e023404583cd040e0d8489b92ae8fdf1c843f740f5874a10341c4400d875e4962001c03108ee0034001800101e93efe0b78fbea55f071428f818d033914be32a852ea55b032c05692071f5d4aae0ff82611f5d4aa62a18384a54f03342088fd582d23f52952c1d10223044431352a38b7e182a950c0cf24f53fe60658ff89c6338c421a529f81a20fb488a5141881a12148a084c8a3f3055c8fc529d8b1e167c11b476f8ede1d32732c1e31cc94a6e03a80730b554a6603a83ca810b021401052978822033422352958bbe0f04949c5bd0b550f6e2d983bd09be0f6a92bd25706b54a4633a8c4aa51f1c14789528d8bd60d0c37c528b8b7a0f047c79289849e4a1e0658e5a8c6718ac31986a6a50b0e941c250e7a42e035c873512980a644a24c3c98709ea2b1a416c82d0dd54a0e33e84a0a503206c3948526a4ff11dc6f0527d860a0b6a93dc067011549e62de81e30c063c841fb5277810e01de0fc8076a4eb176c2a452738bb6182a938ce2d1f693a5674a80e50c8549be2dc852ea23b081c0d240e981d24472936c05f24d9392e2e18e4aa4db02d403f40f58e7603d2935c18d035549a6890808ca4cf009c1cb8f1ca4cb0d241c7835a8e4b1c9403f5263874e016a90cc063243108fe01180c5020e0554016823e82c7058c90c51c382de470a930c3a5081e0e0a92fc507056d497678e874d030d47d606891f481c71a4c34580e2a4b711141b6423f9e3a1cec0784235846a165c11f452b8a56068a92cc52b0af1495e24c84b2a4ab0ea41c35253876a1322928c19f0b8a068a927c3eb088d493606083d500fd492e030807ea49319d4278841aa48f041c0aa8bc301e549160f2805a932b147c4ca524380be490605a8098a47f15b491ec5b90c113c3e3828f0ea4770e9c1c1418b8e92062a91cc169227548de03280c9011948d606c816d02050a96152829d0c8548ce22e846b053d48c61d884c8a24b00c4892522f8026016a916c01100b542760b2909ca4570f6403f5229805a055478f5227869a0db2912c3b1081a12141c1522381da195c06f522180620d24800521f83ca15e2740c1c9004a04340628e80a43b01a403585aaa13b122484e521b8492025a745c1d31d1548662008098a42f05848745215869214dc1bb416782ce3fe28dfc5bf237d484e32d86dea13b045c84e4fbb8192022a20dc5e90dfd10562788fba84b7105420d85aa849f093c12d85aaa423059484e421988ee03ca040c20b01010846108857f0431483e1d485431f4531d60c38c75096514a62948e9c8e3300bc1ca85370e3248363aa81aea1730094085802d074242e2072c49101ca040a7d0c4171f41000e3d18f1d00060dd27ffc0c31ffd482e22392098b7a0ff2903c06f049e02b2901c3a30832404a8ffc69505a539960698e64a3fb094c0dd8017015947ee01383991e3947e60318096917f233c4618329117d47be8ff814b028a2c0a734c2371cd208f28f5c5a30a2a146c902808d00a2033c8fe51e988ee2d928f3cb190a0e2c6a8dbc06d1d9d43e605b90f8a2cb2dfc2838b7ca1fb477c6734a3d816e2cea07dc5c90c5203ec36e87071479020e1ea80c1010529868f58c39072e314a0dfd1ef037e2e9251ed207147a2982741c0c917bf01940544aeba1fa0612530c5c90b4603ec11b80fb0a2a146c2e481a300a201548b24a3da40e18fc2d180fb23ce0bf428c85150b9218a4370920323d247e47418227236e2f7c51e846518362dcc5ca8bfb1816147c3408a61025a2baa8dbce8323f247ec13d91b6a40f172407d92058b4608f487f823aa3ff2dcc0a18b0ea3cf03ec2d185c923fe479c11e81db0475479e2e480fb23fe014431491e70dc147fe28a85c901f6168c28d91ff240e033c90252078b92)) (q (ReplayFast.packedGroup 6 0xe9c1c34fc38b66136430d86131f863ec279ecec321321ba476e861b1f6114b62dc856d247e3e7429686071e7a1a92987c4bd09f5414e94d930ea0131f8476890530dd63b74309857b201149161d99244a82f343c0ad8d4c9ce31384738541589c24b8aa09c5d525c539c62db807b1ce14d2e284836f269550463818c4aa81f19c4354540d86823892a05c7051895502627193e4a80f197c37254058bba4d3aa01c4db206d5006215826b0c194ffe18091668faf11443eb53fd802e006c09f417d814e13cc19e810102f94fee305860f0b761c22005c7390eb2002a9fcc05f012d4fde11492a0a7eb194c36d53f3862e4f529f8c7090c114fbe1e093ed887a0fda802c3bd20094fae00a804f01d93fee35a8fd308963fea9f4c5f324390a5e1878296a7cf16f4973863f1e864d8a78cc43d0bbe3c62820c1fd20814f962258f4ea7c74b543e49036a7c304b49efc4dd117142b627090aca7bb2d9c00082b6a7b70ef43e653d9860e28b23e8c32b0fa14dfe2d8937ea6c71af49b1416380c6058a89ec145227914f6332853ca6b319d49ac53538b7a4d4a83bc6b920ed4d1e2d19346a11316c484444938216124a14bc5b12112066c14b53d78b7a18229eac5c91c554f4e2b28fcc8ce70ec422345498ce615229e8cfbb1d5a4d4a2c4c7d30fb21ffc79c858905bd4f3e21e841ea79b3b543f8447d806200b423e47df8fbe14229e5cf3905bd4f260f882d8a76b19e49da53c78f921b0a9e2c27525454f0e1a5836ca78319742e253bf8aa234462df85e11a214ef62ef84228ed7185c7d8426d8ed609b2201c42d0805406e32e8fcd06d6154480d8472a0d7177c8354b6782162d9a93ec12d24f914ae0c7852aa7531ae49d45307a17e4c1c1e48424a5e707cc97953bb8c9216bc29252c7922a04b454d47d18fa2390c96353b983e6178413a8262a76f160c26a530189c24c0298dc12d26354ed61c084a493ff175c4ff53b383e609929d8c5950b3a18224ffc5d513fd4ebe0fb827ea75b0c3448653aba55e40629d4c5ed20ed4e9e096898aa74b3adc81b53a38bbe4d6a9d0c6bd05fa18fc94a539f9362392450a50c182d243029cec50f0ba63aca9cdc1e11d1d4e661bd8354a72f00d40198174a72b18943f150679032204c3ff8f0320cd4e4e1d98446a723175c730c7e71cc23b2a9c7d29b027d4cfe33d933ea71b0a0c14c4761833642243b08298a7174ddc66353898506197c882c3290bae07c488253178ffe1f4c266480f812a09a23c1ce630fc9161e09786b7101e4c5c3c1858709a94cce1df93328df719dc37c86fb0bd213ea430c86101ed3c5678a8826a70f167c11d53858b7239629c1c5bf04714e062df823aa647143c991537f8aa6422229ec5cf0a794df62c282dea6f720748284fc19f821b1a9bcc1f105bd4af618392bca3fb07548fe5083864e420a885c28922154dde89b92fb0c194dd633a8642a6e74b7c666514d8b76453237fc5dd0dfd4dc66059343195538962ee8e24a5b3044c96c536f8b761b829b6c12f210e133a9b5c33d25994da60f985bf04ea4bca9b3c5df087a182a9a2c43d268a4c424a5c94b206e25129b2c17d02f201b405652bda57a1ff29b1c5e11e194b262f092c8a6c3127c24e845707094d7e8ec8176a6bb075413f535ba5163e129acc4f50df539f60968e7c989719dc1a08c4aa6834d0417f535785da16aa9aad12104754b9621e92e4a62316f421e9310930f054c27b8986a6a710f41e083f8a6a30d04712534f868213d4712534d82ea1bcc0bb441b89ee106a98fd29b263d15262f18548a0ef172407d9076a69710ac210400f801e03ca2f5c6750bd613d41a186fea693159489147778eee207a31cc6390c7a4a529a3c631050e0ccc76681371eea04d476753459f76108a9a1d21d01214d060fb8322a67f17942a442fb86460bea99ec65525d54cee638926ca673059415e53378cda152299ac62d0c6a1aa276fc5b30bb23b7a999c5d90f994cc601b80390a9d4cbe2d482388eb706ac3ad873aa65b01640dd532b9ee2061a392c061017a050c3925303850e4c0a976c33525d94c662879318a5af0a2496b5329867a4282993c5b10a45003e007873aa53b4a7430553258a1e17443e653238ba21fd2990c4d30b160b7298fc0e9027d4c763b8873ca637134c2c3c5870ffd4c6633487fea62f1adc3e987d90ffe3ce42c482e0a62b07ec0da8194a62717ac19f8e24a6230f041fd530f81d20502986c67918594c2e03d85b704294c2602a804f04fd4c1e067808e8797078413f434d869a0f2a698cd3102b633da982c3bf09a94c0e19a82ff0b3e3bd21f9c3e507e616aa980c3bd09a54bfe90e808ca58707dc96152fd862e3c1a97dc0cf012538ee2c7859d07ed354e1988e3a993f327c0a18d52a5f300e41bf8020a5ef075c0dd52f581a249ea850c67b21414bce11d923720f14bc601a803302f94bbe1318f2d04d13b8e77181baa5db391c2cf8e24a5d714cc8c8819ea5d309d475e52e783fa0cdc17f52e5878216f47c78fbb07f54b8e765844b200a2092970cedd09a14b7e0338090a5bb16fc30652db837219ec89182bb0aa20b1434252d981b2040a96bc1fb0366065296ac5ad0c9a1492969c4e302463b42968d16322714b3e2d7850d033607ac18787f50ebe38fa966c5e103e609d42df82631d3a08da95dc8130b0a) (ReplayFast.packedGroup 6 0xcc40dd81d916ca05545c44b8d8a2a2ab45c68ab8a35f4674a48519b92fe05fc553510f876a440a751c1d51dc13a6602980512205397e5e98ba104162c725f1cbc51722082c5854bab839207345c74aef8a0e12ca1b8c37121fe472c72f43718c6218a41b891cb0d510dc61b886af0b321644577860b2922045c26293f095df1abc31885990a2a164428d86290aea15dca22869b237e183402d8a4b9f2652421b8c3710ac318c431486a90bfe1a9a1b8c1e7076219fc318863f0c6e145c31491cb17da1a943028bd7112a073425e837106a2311a2aac1cd1495128e770910683cf128c88794950ac2079c31885510c521aa41d886a50c0a18fc28a85170a36068c0d28e9d037a081c15f93191566225c44a855515de04348ea8bcd0a6e2ea2577cbab0a6e2f8a0f3c551094618c4314910f0d4a15843028aef03ce1aa41d886af1d4646e474c4ea395725274a4a4b8d8b46164411b949a95df18c42a884a30c52443c354856107621a9430294950cfe1abc55c863f0c6e145c8d7949d2372016c232919d037a12f4234835123da466c5c6947d239204340618ea315dd5276191949b945a30be7ac89c6971b2e3c28f8bca95f30fac1b64561a92a443c31886290aa2128c354867f0d5e16642d085150b2214643059491022e30bc98c93f10ac20db423183fb019e016c13d81d515f2271c0cd8a2c95f3145c5ce8b9b17422e3429b850515f14fc628a851b03b63d5c0d045618b3216442a8860b0d5e145c28d856103aa06ec530c27900b515868cd855114c2158298cc5170a3212341c34c2f8c6215442518629221e1314354456183a247b40869319005e30bc5ce8b9b018a14dc2b04c2f8a3e06346188c2f018a1c6298ccb8d0a3e2ed2887c51526322ab272fc5910b324fc2251c5510b32164425186091cbe1c227acc3111eb1397ea4a85510b221664251860b1572168c71e8a2d087e3da47248301046e271a21fc899154e28b471e85ad058a168c2c8881b0f560a6c4e391b90472394c03c843f08862a0c8878e5f14e90a6e40c87730c9a0c4414d54998c7a18a4a4bc4d708e5496e28a85190756496c72953198a2e420e5598553156d128e28a8aad03c22ae4a4b82751dc216b451689f92106294c9ec84a32289420e553934712fe132e0bf89168947145c55988131cc6206440d85d30c9a16b4358863f0a160a0c84181f10ffa0b7c4bf87cd064a128c548931909962a72a4bc2c5292a193451689c70622392440c87730537066c14d54958a2a2ab2a49c5990b22181c7b680d31ca55246318863f0a2e146c15e8251220d523e5d2820b16412bbe57c84db15dd52360a7846518cd4f1e9e38522a9172c045ae83d516b15226516819b1749521e5d38bd904162c8aa42c1d91dc150be28b8519285d0dc65eb803117da145c08680c315660dc454854838a2a146c112948183b60682a3fc19b174d51f65d0851f186951ee07d831c9d47155475154799736311c28f8c2ea36f03848db4f9b8a2a3e6aa3bc3b3220551d62cb859f0c1151ce0a3814d19254d061de83bf14c93e6e228865d219514f6250836f0a793d4e1d88f529d5f0ccc75781191f3514f679787eb0a793e6e7cd83331d5e075c9a082d2a8e3386c2838e16a6834d1c8b042f9a6820be281cc69f0e11384e28285031c25395e8858e568c57112c81c46258c4a18ac252546f9c2a342c2008e0aa8bf1c1c7dc47df885a136c3ef8ed50e223ec67d8861728bd3c962ef803900660f047924e858cc23a12a36c5d5280d3f5e3298fd6a8d70efc971454b8bce06e42a59076a66f15a499b5469862641443bbc7770531519e3299168894b00d401c84a4a8cb19f41448642a8c7023404985bf2439498e01c9262a8c31724370527d850649f2407c1a9101d40b61de902c8dcf175c373545f89be3f3aa2ec5b5062a1b2aa2dc3bf27ca3ef420354598c9e3f12a2bc15719f551562c28ec0a603204c7819300a60b112c9825453874a0e1aa28c7031005513e33b871ca89b18643624eb58cd23ad2a25c65b26dd50862289420a8930c14821c12d20854b1632d914c87a30f4416f51038a2e14542bc46e78dce4b1430c9102a58b3b0430986e68a9f0c2c2da81ef0f0e2074271812d0d96186416f454b8a9e152c1a792c4a88f0d9432e85b925d551160ef81a084030a3410082fea887487474d54419a6a056c67c543f8cb6457a9dbce2d1e06112c9db8eca9d6b174475a543d8cce45eaa1dc44b0cce1dfa9d5c4eb0b66400a95dc5c922f940ee81d84d0905b3ce44164f2b833638fa3c4c6210c360ca43c48f2aa55f4abc9d592bb0d8950e61b790f0a79f0f049e7543789ea0cec37f543582fe242aa19c553104550c609790750c42133a3f9c30b0fe63cd47b44f338cc63ccaa17c3a907093b962868ee4a0f716fc83d516b8cc245aaa16c5a907ed50ae6da851f1b0950a6065825326b9509e2a892d586de1522164c2c90ab6072496a50219e064082772c5b11dc9277e2ea85d713bd407e2ed901e940f448c50354258bae1b92a11c4e9025a3b42863c3290dd540ae1c093b52056431c07f8ef0a1df1bac374858521dd4c9e0f893329edf3dbc9934edf89d63b7aa10c1012769507e2de9362a83b175437252b1a5621f9aa09c3bf2825506e32a91b4a833466430651b58bba19ac2964561a36a158291fc41f2133)))) (q (q (q (ReplayFast.packedGroup 6 0x3b2576c465187222bc33f8c330f061a0461d8be116b238f45cc91ed039643644578c3709de03ec5bc810f27da11d427c83ff21ee2bb29f6c10f056e02cc05e809316292de6258850715db30c4302913717962c5410591d4915f22bc61d4ae389ba1384562495d8b4216449f649419546136c26e895c915f148c61b85a10c7a164431489410e0e22bc61a8ae309c6138426e8473097a2b149f684f8915f25043838c3708ca13bc61983cd115e30746184ae38e0e148c61b85a10c7a16443148c3508e612f427c8ae307fa292a571c6290c7a30d42398c37236616642d0859115c60fdc91b842295c710f4525d0fb122925062918aa30e1224ec61a84dd122524ee4798912915f145c28c8443087a0fb427f84f9070a14f4864803501b205947d3453d8c6218f427f84f902de1282291c8af186a292c2778465186624ec08785230306141c6188c3b07da2c54011814316f239d45f08ae1128206846198c3b17c22b84a428a63166e00ac61b86310c7a145c2ff8605087a158461c8bcb09fe13e457687831fc6090c0b2853c95c31a042ff8c38928330dc3798f0f1531148e52588af186e145428b8ae115c62b9432685ad187640dc40d88130e5238b42918f2f0aa6068455186f31e1d24ee4578a4b1282145449d85ad0c9a145c49e8c3b206e206c40987291c5a148c797855303421c1449f4a4b921622bc61a88f381f623cc58a8a4b29022de2a49c3ed226d23ce0a588f2a9030514479d48117f522be457893911e603ec0a3814d16f2292c58a48f3915e22b449c84d70b42164457284eb157a524c1fe48af89ae16842c888f3115e01e41fe8abf123325042728918957f139c2748abe915f23cc58a890b09d222bca49ccef028e2de2479c0fb11e62c545258b79028e242a479c0fb029a236c28a893b0a3623cc0d2819b1731523e06883ed012603ec2774a638066298aa29c5170a32514aa46c22f034952260ea82531dc101f603080bf00f952160e881cd1872180c5e554818daa30eaa3fc25702cd4a060f286a128ed46e60628186a34f125c1c54bb5805e071438b4b59805e00b45da82a716b1468e54a819b1375441e05b80c3165d43860ec94769eab05540ab8b2685370a6c01b85990b460cdc7aa829b8c7e0a6a531c51b0a3201b406d802092c31d1c0c2490392060c4c1828a62920725841838902974f2d345b2853716b5292e677804724f5275e1ff8e9e936b26d41d0839f189926d68708c5c91330e541c98c5c912f16b43269281206d1e0e1cd83a118650d662cc85a10b2211148c6860a853704dc973427998e630ec28f8ba6826f04d409b8ece83cf079c4eb88e5061a26d20f3c1e714c60c5448141e786162ae20d0c1e70c6216642c8829b0e0e22640d0860929263d720d0c1e701f6271c44c85150a360a6c31487071f1606842cc85910aea09e430683591ca60344a4343598b3216440f3829b0e0e09e43068575237a03ec4e38895112e226428a8aad0a3618a47c581a10cfe18c43538783022e28b48a1819b016611145cc8b9114ea0d645d58f7a8f07079c318855101f6271c28a8aad0c7e0af48838325290a0cc45298a2d21121e0c8a54279853615d42a88515155a079c07d89c70b62226431487070b221b741808631145a09e48a18e531495420e067922d01153fc61da8524985f0794a3b4b9f8c0a180c639452583c6440a21fc5150a3652021b8cb9d160a0f545cc429b83ce03ec28a851b156e145c556908305360dc4a2289c7087e2a9c2928a2d033620365ce8507173d14960f380fb0a2a2adc28b8aad21062acc3308649138e129c341880d0e524224516443f83ce03ec28a851b156e145c556908305360dc4a2289c70bfe51fc51643718a2e2acc3308515155a19240f380fb138e16c42cc85910c162f5c3048aa706e2129c341880d0e5214941048c1b0daa319c8d3891686e3079c07d8aa70a2a146c62e84ab15220dc45d281a100b2432448b810102fe25fa1b8c0fb138e0dc431e86290412082c60d8b210daa468c04943718a2a146c02880d10342523a14dc29b0a2e1454556908303ce03ec4e385910c5210fc1b881e71132245ca468d030daa306a21fc29b0a2e14545569083087e18148ee8aa6887f0a6c28b8515155a420c0f380fb138e164431483718dba520ca44429b8a2a145c0f1857928ee18041da8c55154d079e1b894a103ca43ac14d83011572145455685ad113252841b881e70b32164416891430d421a7451682790c1a496c8dc843f292e271a13cc26b04fa09e44e389f9033642240f5821285372ae444c8515155a52841b88ff11c7a0b448a18a2d053609f4617429b86e23fc451694a10d3a1a8444c8e3d1572145455682c50b32168c2c8860d046e496c4e3829b292f526482a4ff195721454556864d0b5a145c559837129420794162863d0c522adc2bc9495076a3fc44038711292e1b0aa50d4a106e2079c73a8b89268e25fc8ce815516c9528618e81e70b4618fc60d94a1234a0bf49eccab927b2294aa50c1e706e238f45d28c1b0b461644590823d041e271aa4fc1e521d5525628a851703ca5252a4ec5990b22182c34e860ca9372c3c5fd83d5180952561d785789fe73fcc7f853f184720c8a594cb4902b62ca25c6c1d903750dc61b891af171a079c18e934712fe4674318863f0a2e146c15e910705ce) (ReplayFast.packedGroup 6 0xd9c7344435802a004c2cc85910c164664067827b00b50f3e1ac8aab001a26d413985150a36146402b8055009204141b680eb079a467424a91a50346008403283cf086a2e2461a8b42886b26d421a8c3516762cf45988681183910d65bf8b7d16de30721e7cae7010a0f3c0a38b7f16d21e0c5a443cf98b22e843c18b60810b2dbc0a383ce801b0d6455582730c62168c31f85150a3614642a883af06da003402a804901d604648818cef00423d9c043870706460bf452489bd121a288c5528a9f061a0a0c2da86510ec1003628a851906b20ebc1b683cd155609cc28b875d021e003401c8e9f1d5a33bc1ff8475010a313c5be8147248e2d7424b8c50810b0e7421a8f5b096500363ae810f0a2a14641ac83af06da0f345558273001a30fc621839d010a012c0de81d903be33bc5db8b9b16f600bc01281471ef100363ae85150a320d641d7836d079a2aac13986310c7a00343a7808516fa257467784a116ba11dc452474f872600c4087804b037a077c0f18cef16da2da40128fff056e054c23a847725b22d22006c75d072600c408785150a320d641d7836d079a2aac139800d028e313c8e58ba1004a02140de8f1d056e1d3423a8af90312054c96c4085a20619fc60e400d823e0e4c018810f0a2a14641ac83af06da0f34555851b001a1d3c881867f263200d406c80851e411d3e0de81df0f7a2e72006c3930062043c28a851906b20ebc1b683cd0a2e10ec60e87b90f4a19fc7b9874f0af200342598187037a11d423b81530c4e4b640128b4a8ebb145428c8359075e0db45558273265633bc5bf87b50eba31023dec0251ef11ed662c814706b2145c7568475248e2d7c24b8c5a8ebb0d645558273075e145428c836d265633bc5bf8c4d079a16841c8843b0f6a1ef47b5875d278e2cf40648fbb1e4249e410381bd04e22f429e3c15724314cae626803300723c9459e8c410802228298ccc1d16fa30fc479c8f316b9496e92d9494a46317fc62f4c3798722c8458d8b1d160a043c2818c36813b02dc28b835907564324756889923c647245558c39013a2c8458d8b1d16022c5c582850308ee30de0e582b6813b0d645558c39016e145428c83ab06da0f342cc851b00be49b439387230c4e3dac0de81bf186e00dc120802100b6025c069809d02b62eac1508b50a3e7055461250f78a2e0d641d590c91d5a22648e485150a320db41e68aab0a3638f461c90f70066033453180211d1e01740de81e121f647b606180bd161143ee8f190fb0e2e2ec403f91e99636140c58e4899913231041d08c46a3c7043c0838b5ea1f73c7438b874d1762061c03f8b0102aa2c0a87bcc3923922d0c59e8b3f16562bfc5938b390742043c28181cb017a3e0e23b82b69edf00c40178bb69dc3314c1eb8b2099cf2be46214c3b87ae49b25f3c10f021a2f9a61cc02500462c1261ac02b06b2145c0ab8c35030e09043a3874d1ed643a41ff8e9f186e3c740128b9d24322e6a61bc1bd1dc206fa61ac157265647e251ec0c5147930ce2cc85a123b202a40b9841e986331748f48c4696df2dfc5c4868116dd309606b8b6697f7103c74f45258b321644292860c97c316642c886069797066c5d14b99887a3a7a5acc5990b22182a59bc7550e612c562ff8b2282230e4c0884af998b211dc5b04af586161b2a576c64d0c212b262e7917a95771a045514aab8a2a14641d58af8949731442008c4492bb00d40708ce692a71b54277494195761384564493b874e4c62479c477248d22ee318863d115f00d401c84a08f0742e47c14523823648c21accc3b06b222bc61a870506b230dc61d86f30f06148c31887e3128122be45783590e0a30ea457c8af117613bc1f68b150046119461984d706b230ec3c185150c0a17fc5e58c39039e0e844488ab51556254c44b48bb98761e0c1ac8701127522be1ac8629115e30cc45d8465229922be6188c3b0f060d64382850715451e0e1ac85230a2a30ec3c185510bfe1c0c61888bb1866141c54f890d154a19242d684e3278d1e0e61d8359187222bc61987830d022f845ac8e3d173247b40e588f312a730dc3798c250c0a2f2c061810f23aa3f8c103820b048a2c547dd8b3691e730e44578c330d022f8433f85990b2247ca457c359186e30ec3798631115e0ec43f188bb8a4616842c88465117630d2457c11b0cfe0d6461b84c908ca13d44578c3491770fdc37b48af86b230ec291870314961c6c26d8f8686b322bc33f8359117630d447989531876145428d80fb288a2e6430086d517962fec10488d291e722ec61a88f312b92b8e06c8ece92bb22bc33f89538e1230ea45dc359115e19fc0d08523186e18c42d0863d0c7e164431484d712a613742708ae30dee11cc1fb895d21c24a0445d84fe95c715442d085150b22145c31480fb0db617fc1fb8ac1158627243248f6f1e5d254e26b85910c52254c36d85ff18621414486495389ae16842c886f707ee17fc61d4359915e148c28a851718722bb461a835914961c6c26d89530aa62562525c5150a2e13742718af70aa62bd237bd0fb15c6292a1accaed186a30e445785230b4214542c8851706b22c541fe814d16f2136437b4b798a2a145c8f14ae18a0a053448d435981f622bc33f859906b24bec89b93fa86b303ec2c88aed0c521b6c45785a107ee0d640458015092a2f845708c330236)) (q (ReplayFast.packedGroup 6 0x3c2153c0c323da441c0628bcf1f762f5403280b30a2a104488480ad02e60a6ca3d92cc8377073c0e881cb03762f12006c35908d20032136c5150a36475c86a81be837738f45c7418b819651fa04ec71717620202042c0cb1fa902060a1924a80bb3dbc15391c8801b0d64236800d00ba02148f4814d02862e0473a808100ba02140c0818302fe0d6428b8023029a050c62c8c6717d22e041d0868103a2298c59f802b00be4a94022872d0f7e490425a83ff1d3e4674673408580ba027401180bd029a050c62c8b81021e298c73a8b3f17d200ac0408c6707421a040e88f60810301740a68359010a0eac0a18b8114c62cfc02f8e7517d202f428a851906da0f3430182b323962f4c5de8bab1742090c105826d0101027602e8085001a2c740a38b031cea2c545858b1b0c6218a459086a91575026e2b0910280bb06ec1ac80850756145428c836d001a18c431f85170a36062c04d809d088a0f3c2d380bd00ba0aec12881d51d1e016c08982bc85772f5c29e8bd280bb0d6404283ab03161d7404e81bb021e003428b83cf0b4e008c25c8bfb086a017415d8c70897300340428359075606ec0c5809d079e169c011875d021e22647b784b90c4e1c9c02e409d8316021401a801300921abc87b8e3d013901760c581bb021e145428c8359010a0eac1b683cd001a145c1e785a70e3201fc756805d219203fc767475d8a2a146c3ae4719804601fc936800716862cb438c8b388973062c0dd810f0a2a14641ac808507560db41e6800d0a3600cc06683cf0b4e02f425c875d837a068c0df43cf8c6218a43ae409b831606ec08785150a320d6404283ab06da0f34314800d0c62145c06182bf013600cc0668bfb11320f3c7b784b90b4e1d7672986a88973298c01186270e1e1c9c03f805d000a001c030876116d61c7c5a443cf8316145c1ac808501362fec44c83ab14c60afc06181bb021e145428c836d079a003425c85a7079e00c442188471096154c62343cf8046145462b8627040e082c3938e8924962da204dc359010a0eac0c582bf018606ec08785150a320db41e6800d013610d425c85a705760f3a2d3cb21163a14f62818948897318c431486a905a209ca21ac5150a320eac1b68517006200ac5cc8b38879f008c28a862718ae1c9c103820b24da3a2459542bf839e071c0e68ba51c7a2fb215dc3590a2e22641d08e9f081a31b204dc0c304d6062c0dd810f0a2a14641ac808507560db41e6800d23ae476c15d802301362f0459683a12675026e00680850a2a14641ac83ab06da06ec0c582bb0046476c13591d70186043c1e6809b16862cfc1d085031ef1026e011851724da090c39387230c4e3dac44c89d701350aee2d1859904d6099458e8aff160e140c12188e8831706ec1ac8085001a16642d1860323da0acc15d826503162c1c57f84351611062e8ed83590756180c28a851906da0f3428b802303162f4c5d48b2f0a0649b4420872724b62f140e18111179a2f542068e9e85770acc31e86310c7e145c0198bfb24b60afc15d9235093610447df833f0a790ace01b82b28317043c28a851906b20eac1b683cd079e2ef4596850324da2ec40c543cf8b4616643018265079e10d612188e6879f0d64318863f167e140c420925b233a0afa0ddc1bb24620212159d0e124b615820ddc359010a0eac28a851906da0f340068b1b017a0acc5d883cf004631740dd8899177646b45da42b380fe49b40308b3d14c62dfa0ddc085001a2c6c1e7889918ba310401880bd0046145428c835907560db41e681bb167a298ca448b7f17a201840e7919d21f506ee05e80230a2e146c93687270e463dac21a81bb04824fe40af815b184e0acc5af4435837a075c5f39124879f0d6428b8e9f081a316a139c5990b46145c28d81d7037639dc15080d32029021600685a10b220fec1e7808518b22c6c1eb8ae0810b0f3c1ac85150a32164400685a107f60db41d183af071a0164139810f010a12cc3e587bb086a1eec062843b0972008c1eb8c4300623c740e881cb17d238f45d044b98a2a146c58b8031034630da21ac0c506b2145428c85910b420fec1b683af071a319c770843a810b043c1e783590a2a14642c8800d0b420fec1b683a3075e0e3402c8057009a09cc28b8475010a340c6338c4718623b8496c891f02a60dcc2d340858b2216841fd86310c5202140e881cb086a12e43548be9029a0f5c5bc8920897338f40df8b9b08ee0a9c5a54435960a38f45854085886a145428d8085034630e221ad19d2391021608780c504e63c7438b87cb176212e433f84350eba43ac042475d84e61c6a21aca63086a310c58b875d167110d623a85910b420fec1398477086a48445808b61164e1d760a68c3a886b16842cc84231682292c63189410e350f3e1ac85150a32164400685a107f60db41d183af071a015c0268273189e313458c8c53187e043c011814d017a00c41e7875d056e11d423b843516ba31449088fa68ebb07440e58be51c7a2e7221ac47508ee2d74628816f25b10f3e06d80d911e62df2006c3591556003405980c5018628f45e7803300ca3b3c1e7803300ca3b3c0758434879f078c0758f20801b0f3c1ac800d0eb91d3e3a78147028a30423b0c03515c51d7621a80ec8e9f2e040a78b72886b005455585990b4614542c8851b0c1610d474d90d52332) (ReplayFast.packedGroup 6 0x26e1d9809a95eb16d457a4abf89ba2afa5cfc51b28c91e262eb878886b30e3c1ac479f86621e7a5cec0b723f1115e22b939890eb02d49fc458788a221d2193c3270b0d2e6635a9066972f0f049a24b898bbe4a2a5b7c64f25792db635a93328007042c0014b6b876645025b4c02724412d8e0e68ffe9693089c9504b4787aa0202459cdfd02be343a397c72f062a0c4c4d348a3861a3f02376c7111c820a0c8a2857f05b1050601980390282108437684fc90bb3a441e746ed8dda215242cc6530dc11bb641b86ec90af352c0ad8d0c906f05fc41b484f825e421c79846ed90b205044278033007222b444e85df08461bb427088408ddb2d1c45983bd10ae2174431832d0dda209476a88a309a121765a388b30cca173c28785a9077a1acc3868f9f064a09d4760885d105216dc3e681ef066221aa5a3c6792661228e091884090b33c940a0484f90b222dc0bf884e9143163c2ca842290eb00e401a84bd0cde1282312c10f021a1a1a0a0c4ff114621d442b88ad114246a41df8b471dfe209476a8141007200d40ad8d410802350a0a0c8ad10ae004c0088033006a33640aa8ce109aa0504224844b114a18948654b47806600d4458c15f02ba336243ac88110ea2d1c26e8836914713fc45b88b111462d1c26e884e968f00e4019946e968b3f4c7de880a96873c647c2843d0b7a0f042ef85190a2e003492a835708464d4c8c68bdf167b09d47dd4b3b9e323e140f1843d0bbe0f047c7841f26b6032c1d48e730c5218f4318910309863e4c24f441d9e323e140f1843d0b7a177c1e0931107ee033c1ab800d1dd64d8c13f429f883a105c2d54115821e051c281818681cb0454072829e8fd33b9c20e92868f473a84785456b8ad61fa2055c40b015e02ac223806f0bc24a4a04ec023013903ce0aa80f28e5f433c47643758e5e1e8c04c800906e92cc61a4838f06bd2cbe01180b50e1d1bee37d84fc965b03c498e832e965710648844b278cfa126c250810109fd2c5e1b990f0962b0ae483e82bc8bdb029c2f683371ff9020605e80809627112c2719172961719bc32b91868eef0c0c141819b0ca21dda583c63b1e863c3257cc019003a04fa575c0cd223d2ba61cc835a95cf172c0fc808704712aae0a18aaa89a71e1c79c8edd103e134c2be86c895c7172411a823b0322068a570c05b1ea2078c3524abb81a639947a886a48a5f16e42b6852e9557008c05e922894bf16a41fc4a3d8cee0cd45f849d78db6172418c49b5850e0b0a4ccc33b1e1d250619481f11cf9247e141910491e716ec32987070db91b9e19486e691d307dc76648998bae45ea425c5db266d1b9e0f886e6908f398c716832b21dd200608082b88e3316ec38c47c9a0aa1f2471c47bd84d63af23ddc66d0ad21a8a3dcc64d1fa11ed61de84df25c51e9671b8e4d28d91e7e0fe90af050e3c040dc867b258238d23cbcf0114991e0e0cd8c948ebb08346c045338b7214ca3adc44b22a11d5e798858b28611d465a384ce8e3f191c8b847198e0e4fd2386c037006616a42ce8268881f0334207844687470e8c9e146af815a006400b806f00e23a3499683848b4f04d414792e684b7094c12d91fd0a8a4ab229ec05100aa473c04544b98176499a22ec155020e2baa213c6b91ebd0f3e22e846b0c850db610e902e85af103421a403d8c6218f401e84a0854f00341ab8796807b0e94864403b808202cc00680bd016e0a9c01d91e515fe180ca448b21160e05b458b83490a6e00f458082d71606035c0aa836d06f2109c07c436d82da2c5c00683570b4211dc58f8b1b08220ec4232920a85af4a9c58f403d817a00ec05b8aff006646dc01d80bd054e02dc57f9489160e47943018b2102da2c5c29b85a30c7e145c581836d161e0bf452682d700790db601d80bd054e02dc57f9489160e47943018b2102da2c5c29b800d0a2a145ca418b050a3e2aa201ecb1304ae3efc58f403b807628f40328761018a00ec153800d0a36145486a8b9d007a147c6298a3d291202cc318863f0586078c03286310c7a145c28c8257015230cc0b992551ce6046c24f403d818a146c153851521aa00ec5ce8a3d29122ee40c6803300ca3b3c06a836d0ea200f43b08b5c807b00f401f80b30e3d0db60c6803f033a081c8cc42bb831a00fc906403b854e02dc01d8605168905b62078434807700ec0198cee807700cc0328ecf054e5224301851b0a2a435401d80b30c7e0aec0b68f2d015a090440083cf086a03f406a800d0a2e2d245a58b4d16b62e9c0c68349035a29341b68756886b145c28c9284879f2e7c153416d8a360a9c28a90d50c0601940198ecf01aa0aec1ff8411081e05b21b6c00d004e145428b818d0a3e1c340988ae882db18fc1539489007602cc00680270b46145428b8bbf17462e145b18c4518da06341b683490a3e14dc90a899915d21e7c0b6870d05fe04c452f436d82a60564054825718510aee15d815302aa44242088b8485770a9c03280331d9e522405982bb015a0ffc208840f177e035401e80f1054e1cec3d18c45001a48543018c6c86b30d241ba42bb8a360a9c28a90d500ca00cc7679489007e09041ac873d05761d545b5926b16d10d6606a803d01e10aee15382570482019474d94890a36145486a803f0e7a1dc43aa835905762e5c9358bb286b32ebc9358b9485770b5c19742b38eb6))) (q (q (ReplayFast.packedGroup 6 0x225e382941a8cdb19b444b4c5b9da63b12583c63f160d316606d90c2844300cc7a9419f844206460c8819e98af0e746124c458c5a19042394c3b8b42166421141638802058c3998376986f00e41d491c4875703441d5924e986b043c63a4c339da6489a615c5830a1130a609682df1e821f9a5e0c5910db525ae2838d7291fb032c02d48c78242231c9d3896a8243048467288fc824304840978938973b374c2838dd08faf12f4228866f233a488c3eb84a109e650ba5b1c035006e0ae25a1c03703b2016a59dc10d16c52cde232915685b704b418292e105b52bee2258e708ebb064c0d2420f9b5a1d74104820f19491d763ae8c9895bf083c56ec51f137d2b6e33787d695a3009c0128023192d272e1b989ca959f04b430e4aafa45a48bc09f4aa99a3e056c6704a11825a11723b2ce411daa04b43b284cf0b1630a2360c57d0c2e1b042664a0d96762d0c9d14a07860a247a502c32b025e4022501c3350df927fe321847313cb0d5c006479f8bce07f419881b9215e1e7c977806d04d1277e2d9914f1fa5255e2a881a90a750df60dc837c926b103427c48eb817a050c22e48a38b761774381860691274874934488d8a06043c92b478785fa44e431f828f20d51d9626e92b88ddb0c1c37646d9a11227622c1c0c50d0e1a0c312903c8b03160c2c093168837492420d81028d8719943618eaf12f11b0e333866515151ab68198ecc8c3b407414b45cda15e280a159c6130c36138c5e0400b852e1ba43758edd2135001e0e0800b0e5a025c00280070565103e0ae80f686fb1794871837d014e0cf413481ff03f6442c01080fd26510b8619490bc852f0a5c415881d09b6425a16ec3a5081d0a5e2e682dd052e20ac17045cd852e20ac7778ab085c31ba4375866712690b7614b882b21520b747778afb13ca1bac2eb85d511250b7641590a9103a136c3614297852e512c41582970e3242a47778aaf10561e1c18090ef0dd6175c77f82970e3242a453f89f50f3e293a16dc12d05b50a5e35682e105ba1b5436c82970cda176c44b42978d5a0b7436a830105c2135c4158eef09da29bc488861d256a2704513867110563bbc44686530eca1e1c14b8ec10b0a17342968f2b155118764158eef149a228c16d42978c3a199c54584bd16163e547ce8551058a289c554829724fa27048c28a4c912f194c2b487f923064cc47ae86a30762047455d42dd85c223cc35642db90561e1c16d862105b9222e31082da85c32794356882b1116225c84082e0912f23ac85485170dd6175c44b943f140923ae8548eef21022832445c6ad13ca20ac8548eef04820b844758adb149a222ca1f83310daa30aa475c82b21521ab44f2824105c2145c546943f149d0b8641590a91dde1e1c77f86e90dd618742c282e1025a23ac4ab46c38dd2199c36146ad9056428c41590a90d5a135c40e86c39dde3bfc37486eb0c2615ec2eb86c313bd1ab626b882b103a1ab44f286e90dd6184c2bd86c31269279641590a293c319b4425856906de1a8c25384788d5b20ac851882b0dd6135c415881d0af61ab484a86e88d5b20ac7778add10563bbc35685d5159e05f44ce817f12b124d62eb8569140e3cdc41089fe91d724b449a8f0111d5277e4498afa914729340968910905f0c5c35e85df078210f478c8f8503c609fc02980cb231a20bc7c78423237a4a54174848e912f175c4ef89e11e6e2792449cadf14223c04568488b949a354c50642dd8ea20b7430e9454910f04b427188a29107114407f486d8d72176c77c40a188820282432d21d011d03fe8458eed03b206dc1c0867b0bca4cc4815849b276a03fc08b8ef11ea610a2419cfd3025a4aca0d5cb9d166e06aa417c3c1231a032c756842287871ad49ed40c9806603248e2435587860d523f2c0ed0036067a3bac45306a91dae32794688a4f193c61944df8ada181a14ac88b1106223c3f28877188a20bc26f889309da1c1c47986530d7219bc43684bd052a3e743ba888710ca1ca42d78526852b0c043378027001a00942288f950c860b14140829510c9137e43e8883106621b426f87a70f563c0c40d876b1f9d20ce0128027112d20be3f28877110621f438c8893105e20cc4364897912e45244434833804a009c44b88870caa114425e8fde905f1c6444984df0f4e1eac781881b1f611f96441882f0fca135c38c889309d220ca3f2c887186a21b42d787e50a4e21923f2c86d18ae1f9261acc37186a1c644494c37804a009c2768897112522562be84cc905f20bc4418c37112630ec44a87012835315e7818fd310f930ee61d8c4590fa13744194c3b8e32173c276887d10da30e61de92e2986f21f4441914910da137c7558fd289bf16cc26f48238b9e3b2a3f5c8230fd63ed23e1c5cf06e61f0a61ac025004e225a26fc023004e0ef426f83de98670094183938c8a4f009401386510a4d30a631082de984f1d8c1084bfb85323a9410b4bf194820c1c50d407d817e0704638807c97db1bdc55f8ae497bf1af409d4bd582163e0a5d4c5d717512f463268f46979f1aec9ba4bcd8c760a3c14681f720d52f067e484ce977f0ec479d4bbb82be3e625dbc10901e12ed633a943697671364802425ba912096a22ec0d708b9044601881108a9719ec2a54ba98cce4ac25d3c6b5264d0a5e3288296972f177c5cb4ba58d7a410225cc02b0971) (ReplayFast.packedGroup 6 0x1082146c28d051e0ba4835427784ee2982864c31f1eaf09ec7ab50c386764d6285dc4e920a11b0636486c10d8d428e26d8e54a0f3178404f9078a137176c2b4860aa12f3e1434d90958b7a4d9a050c0a10b2a3dfa5d3cbd10b5a2e9c40d4e559dae39543635087a0421f7280bc5ad137d3dee0e68f7aa00715fc8014d49a8520ae2171c1db202d096621382e30639093612682590b55342e6a4815b1a154206a4388d28b27164c2d283f886f30d241c7837899b31e741bc4aa999b22aa2079c0d701e541f688582bc979b18fc5e6463b8c5a18ea502c4db140902862ef80a08cdb16ec336440f820e103a079c10701e52cbe0158b2ea0e31c148da4f999f32368a7a3c6771e8d21b628b886c88af177c9e743c7878e115a3d1cb630f452aee08593dc85970ec455d42c985920b2a04ec0bd013941be0a38143163941b6704813a9b3b48746ce4d019f7248da5e0c031005634024fec629178127ee4fd89fd09c228224fdc4e709ba27ea131cb4304c533fe35c831719fd368e2d08599084933fe6d1813e994333fc65050678c5a3ae2704c6bd20e1000600080f89c0314148dc4d9d9b3a022a31dc63b0c7e3d72674c0b7018633a21ebc3d71c2a33241ea8e08997f442474192371f760f049d4476f8a32145c2d08599247d06263b78188997346ec81e8b8722750f5e1eb8cb907a632fa1ebc3d707b2380281ed03d028e053464842b582f60ad40bb504d82f60abc0bb4d279a4e05140a78d789a4f358c0a38df098cb04340838d26970f31940a38b86a083328c7ae85930b4a0fda81eccc9028635e25c1d03d028a053c5c1503d9826051c5ba4d7f982205145c04abf9afe2afa727c9b7137226f47e989ba8d5b1ab472750099d220af26becd7d02aa35327b2d473199a050c6bd4ccb9eca43d2647c067199505860b08c8e9ea744540bb4ee793ae196c18e49d793ae0c7263bc0c318ed37467b28f531455368e07d80e892d325944b4897d16de259a6cec5cb044616aa682cd051b852ca67aa8b289ae731a40a38b8a9a8b3cfc8044d059b2214dc6db4c8f9b7236746e88d451a0a02e605c8c8e8dbf194c36f41619a0a35cc0b08d44864f112c19344eb9b4613ac6d184e11321095e12b8ee6a05737d40a28d7a95c3033c570501d81da03747c1501588d63d72804c8031e154016026804909913ffe2c893f5123231a2671c22925f5336e66d8ce302b634827fed42b1b85336e0ab815519b533f667e8d549fdf0bec18f4919957a24627efcd7902aa35227e7c0ed244600540458bec9f833bd409d4939829e24e27dfc3c10b8e0fea647c109000d023e033808e94bf165c52f4c89991e322465681431ac1323e0a2814f191d368e4c184e31301361e77a831e9aff053c0a68ca8997b041c7764ca38b2216841fb4bed8b2216841fe43639da60d8c3ba4abf9bca052c65e49398296328a48cc6f7123224e255ecabf17da13ac2718abc8457231c6b0421b8456086a650cca11b0e35fc0e58da29f7b25a40bf8a489f6301648964c89829a051c6444c8f8296323a7d7c05516293e668d98c3a9f270c141898a509f0739bc17c831c847b16442d1823c845b087411685aa9ee716442d1823a9997036c09f4cb19ee632c40a78cca9ee7052c0a68df29ec31654826458f8b1e4e1a118c3a70711087e10f82309ebf03b433b80de9ebb046c7f2428985121e8a7adcef108453d4e7b2830313893d1e19a90ba9e7716549974f31a6260d0478547758eea0082796c69b24a53cae0678fa69b1b041c5b44d83a4a2446c6c64ca19b0e360a5c7c0c319412c26006823516122f245eb8adf171d3c8674184f723b13c362cb942c9e1719dc58a4ef99d164f0474e4cd3805a334a777c15502ba35ba430c10710c20612171c2e30c85361e0e781c7039a33fc6c34eed804e189c39383d9245600248004d8399fe360a770c75d034a363628d864299ff06f467f8d8c9b0707240e88d829d93009428f839b2355334e017802b19a53aae1e98ac09d4b00dc0ea805a9ad7490c8748c849a7f33ac0ad8d2299fb05546914bbb977633f40ad8d3e9a87350c2504d1b9a3605746b54cdf872e0d7a47ec03311f9335e6aa8ca7168e36d2668ccd719be057c0ae8cd0994302f40628ca098f302f406280b718f131de05e80b718ed0f6e76483da9d1f14146dc4e7d8bce4cc2734c9b71376277c4dc4e4d83fe3ebc1324e3782ae490a56ec20b15b92f560168bd4813302647b5896081c7038c0814e358b7a4fba703c3a7091a374e08b84c89b2b009c800462f8c7618bc15e4d8f8de61c22399c5910b420fe2060c73306b101fe060870f0c4e3dac3939243085a01fa6c6cd8f1b1a073c0e08d949b1b363c6c681c51b45363e0e181d1039a363a6d6c1851ee2025a6c0d2fb0116170c90e4d4382ca126a6a0c6790941345683694069a1f43444764cdf9a2a056c66f4cd782b2055c0aa8cd6800f090c0034cd982ae055466c4ce791ee2314097890a99cb259c511817f11d9329666383d51c0d326667584011b6d325e26c906e992b24247e9890a8f9b241426c890a8c3f0344a31436386c6008230ac5b503d61ac41df85d90c2a1f343ea881b1e9e185c83246158c3e18548b94c759d6e4192638c82122b519562258fef27c90b6618581ef0b6a513416c452d8caa14b2427c4d9077a213a62ec29b1749)) (q (ReplayFast.packedGroup 6 0x21aa395cb6320f9055e0ab872a895f195c8b482871a0d12a625784a915191cce00683570e65341e81982fe99f718a431f863d13fd33d60e681cf1b9933a65398a9b1fa62a3a1aacb63057a41f4320835499c325f44b8897312da51644b34891912212ac43c4ccd951e29141838a1e999300341ab8bec9983141c66045718c5218c4354456f8ae215bc02d4cbb9dc63a722cac5950b3a182a132ce8b04c932d68098e8724112dde21e85df247a2dda658ccb102b2515a658cd6f02be33825f8cbf11dde347a657c58f2545167e2cb859f0c1531ee63d815902aa34da63dcd6902ba34625f8c15902aa34f25e6cd391a35265e6fe815d1a99262e4cb84e313152f062299047004122663278898973333ec0ad8d3c95b337c40a68cae93632b6418a830d13612b664ea830914b52b1661c8ac4957f2804505862b14111f3619687cc9477198c56c477180a2068a188ca3b0ee20c447c04a3b9476285418589aa8ee327541818a5a849303443b891368357063412481aa8ee340bc8904731818a1172197c7310ee20cba51fce8b03224b0250ccabf2486341a481c14b029e3332348c90314320c3451f46898d221a243214b2f81a24452567c1b9057109960c88264957f32ec2828cc2813302dc04c49a5a7d2466245fc8bf065a239a49cc5b5202d24d618a89a48f9b191c847458d8cbe16343424183a2aa2ddc3054003854e000a031c0630305139e3e684e709ba29a23bfd0d121a6269a20ec41d0efd22561828a1c8007512c00148659c2651c241bcaa5121a0c4c51148358542503a3dac72f122a27141878a2a8eff37ac2838de48c47450c351461f888a110c02d45f980ae443220ec5030a0a378a1e4c1f50041060e70a85071c31018e28185051c1d000e031818300060dd4543889515250dd63848df48007060c0018131954a26f418a890c8007060c098800315262a9c5528a6b1db629ea001c00303ee1af477983c90b7e1af40fb87871e0e0a5606d8138830704c403180030d7a060c6f5810f0a0e37946fa8df10c0a17fc2f885f909fa13e4208841d1b5637cc14a815307fe33d40e783a1195a490c7b58b2e852b034443241838262018c00186bd06ea13f427c841d052a060c815814b26e5060e001813109fa13e420e8063052a060c97d860502962afc2838cc2852b1cbc48a41838e1219fc27c84fd1d7a187c0a5814503021dfc0c185070c4617fc49a8411226e32c44258bc11272322463d81cf07420a547f1816b048a32d23bfccc325be35d2311cabf25be35c230fc9051216242448a891711ce175c3da441d8d7a07dc2df8bcd0f0e05ac81f43759c32388408785071c2a18142ff85f11b7a387c0e783a106ea187c6644375804608340a5883523a904c60318003083a1c240988df106ea1c245438a93154e2a94333844b0efe19348a48a9e86eb0dd420ec41d09f238821bac5bd0e1204c470c85071c2a18142f8843d088a0dd4311890b1212245448389170fe73b5c30846238296349c93d8cc886eb1af40fb9354826316f435e84f90bbe4a549888eeb04062e5c8cc88110ad24252031d14f00132e64031400380122944311800906ea1fcc6f58df10a0e13f427c8df51bca0ffc20886050bfe24d467a8dab19d237cc6ee81cf1536043c09880031a5d04c60a981651ac204b409880988fe72a6c54793d908964db448a92c712fa2b3c73083290b9e17544fb8ab106fa2a021bac6230012018e54d84dd12290026311800914a6291c52286110c9e284a004cb99001237ac283810f1bca37c46fa84fd09f224d4208870902a60ffc6ee8bc1109633d433f85ff0c0a0e4c14a80b71be636ac0e78fe31e92189c86e82450e5a43a43f94009861a245c186890b061a2e6450280090e120c1c50f943b0c9a28948a48bf10f6a3b0c2eb883710422762004ce211c3613e4087850707fe385c49a84111c1a34341c980b70132061400480630e8e1d343f0879d06ea208c1bb4b9989d22bc626d890a912b112c5538667154a50ec810864d10262a7c84f914914d5188e8a786228d97199c2258fca8c4723346078af1150e2a4c5248aa7154a288c333844b0506193c3118b991dba2254365514fa23e24328a5ca8715262a9c552862b228b138c48648cd954a4eb452448c9919223342a988ca9c8317c47204ef38b7e3bca764c5950b3a18325cdc00d1d922da45cd51418c123dfc5a1428f8bbe10f41478f84a27313bc8968fbb1f1d44b6277846326a53cc6232903c8bc713d49a781010bc63cc288fca9309c62a9288dc22323620f8c2d5510793de288c5539389149106262aa80c303113c362f88e3a8b53170c97543fd8b7a16a41018f0d07fa111404550fb87f617c42d550f7801a0f641e98b188a4b16642c885250c0d390e1958e42a153040419e82b88533209c3b9819b0531390e8a58e43215126d614389b5057902ae06680aa9e77177496e49b5823a437c8e68e77136939062fc85aa9adb3cec11c81f90ee9098e0f98d110bc2098a16cc6e9104a39043888d6d21ee1bb416c89aaa1ef28ec8a589d49adb4e7c52d4d3b876a0ec43054d1d9a3a05740aa8d6c9a3b34740ac8d3aa1eb0ec494b4a6192c629844b3819b12ed433e006839b071e311a530c97d12f625dc4bc88558aa64f8a41bcf2f144d06c60d882b8884720dc42a428fa512108a019c0330072) (ReplayFast.packedGroup 6 0xcc8948fb1056a045c19d827f0bba151c17d859703fa080c61e80ad1a76374c0ba427f851a045c19d82b503ee0bfc31a863a822f0a341a081168357518c2df82291b3a446c7644117856a0a340199129200a3ec42a3811702361324929900f075a0ec418f811b0bba1aeca068677035609fc8f7885c84ff024c7498465194506ae1d8827f10c634ec2cf83f70b2201aa08bc033051a16fc2ee811704ea26c208bc033051a0ad416c82310cee50342df85a50bba1aec8028fb110c605bc08b83f70992494c1f98d3b0452089c42e8b35172a2fd47518baf04da06aa1fbc16f022e03f47d3885c87e716fc2ee8f2102ea045c264925307620eb469d8fdb0452089c6ae8cdd1ab635946ac8d4f0802147c56542d9a01e23a2035c093011609241fa83f30b7a01ac1fb42b5856a00cc146833b281a19dc84e89b4856b0a341a08af9051a1aec01991291546177462593510a8e19dc15a909d24760b64330866315a90ad614680331546047c2ee8af90d7644a47d884a718964d442a3867702d2427491d89cb05b20ad44c38ad315ae04c452a89cd077e4b842a742b5856a2b945668af708960efc1b984791fda135215ac2b515250b6693a85f705b1272e2df8f4d05b2218e7548b1485b3145c8719275253639e439542b58896191c27184cf0fa63b743e0881d08f251744e589d2851b24341468b41051a463c0198d3c851b463c0199129200a3ec415a88630d7216ec4f282d91a3e0c5c13f829b051a4b9a68fc033056a0c641808aa304ea441a5c3c817146927962dd86b919c63a6c11484ed1f7201ac30289a513ca0fda431cd1f225240147d88ce304520c7c9f3827e856b463c01982b510c616ec18b8b8701bb16ec89480dc856b463c019831d0b760ad45c3cb8705b10ad618e85bb22520ad406ec0dd01250ad618e85bb0cb61ae489480fb056a037627680dc856b48dca3185df09f20ad4826912b0d2d35361f684ee9a7b1c2441b8d269a3f1c242328f6499ef191c8b690b49477197c51d4c3d83fa4eba5a0c5bb08ca38aa525ca4b168130e613a8318970f177c4d8cd3b11d3046c264486380661fe68a58aa2879f0f8472042d989f23cc2137c5811cc1039e137873c81bb148c234811b1a3e0fda019d40b121a2a9c16c80dd0d7a00cc23280e70b7a13e42ef909726222e5c8cc91b32439039e23282d901ba039c01983cf1eca3eec89b809325f6024427c8f7f0c1e00643fc88a0879f195c34593470d7a3d7216cc0dd01ce23a206ec0dd11e600cc27c87070bbe19b456c83190e0e16ec7bb88f306021c6426384ed05b209d44318f5685b33e347bb85df25ba18248a090f522864ecc43140dd81ba00cc27c82d9098e195c1e789b1212e3c9498883c11e32033c93c49b181ce00cc27c82d901ba195c1e7831f191244dc97d8fbb01223b249de860f00321fe62b49098879f26c4345831f08d238d448c8c1318223d7206ec0e701ba16943fc40dd806613e416c84c70d16233418e846901da38d400a80dd123247ac60983ce85b313bc26384c508c6425c2de8f2507823d5c8c6827726ba34647b182d915b3199c3328ad4955f2a4c5438a6b1403138461c49fb93c628244fd906314011fe618e8d268ce73c5c51a40e781ce243209ec31728c1039e5538657098a131c019811f027a1c1c38c85bb1f72135c22d846309f2227c2ef866d01ce19ca3b8cebd0bda00dc13b467395262a1c44289bd14d62a7c550844b0fce16dc28685cf1ce21f541e1842b03d6183413b89ee81cf1c1c95a8f8d01ce09ec557413d906e00cc27c811f094e04f43398a93150e2a948a789bd08961f9c33385b50faa1f4c76e87ab0f82207423c8bd106de2a7c5cb889f14d60d5c1de908c8ce713bc89692a1212d04f601984f9098a131c0b4816b023e3d3409e85bf0bbe22145248f57026e39ec2048d1e827b0b545498a87229e346409e45a5954a0c34524417b89da3efa098cad309c62b5a050ccb3029a37d2019d28f121a169433980a1098e1314098803302f63d94067876f22863d5c78c92fa8edf3c948ef417b89de1fe489c40338bbe1314263868b0c0a1dbc0198f5722724b949838c8921921af480a41318cae1314263867301421dc40988f31210607847c586052332420c7dd801903b605ec199923b063e377c6c48dcb1bce33dc2008e808ff33c947ab4673898a131c050877102624a8419186728ee322147ab467388ca2b62050c0a10b4b119438c40a1921a1dc418d80a10ce63e142de87f90b4a18242cc85e108ca40f48ec82b52029169625385510b4919ce33886728ee3243434580a108ca2e1c34bd1bb202919ce277891918c62e1c80a40a1921a195c26284c7094e34f438388f30e323ee42dd845b08c61fe444f80e70ce615442bb85a50142450c55782e725e116965438aa715262a842d28a7a8ce716ec47987070c121664a33831881cf16ec38c88f30e0e1ae485280fb01ce4ff4339868f0aee4c7c0d18c3c8ce7183c9d894751de608e43b8867281cf0c6c94f80e70c1e4b742cc86969a7b047c88f8d39950e2a9c5498aa51446199c82d4d37950e2a9c54990631491349e6b3814708ca37d268fcec91e5a165268dc9191b7d34665248aa7065227ba3e1c45322d1169622587c2884b16942124d0789c6398245bc3730ca922b6778877490c722b445b8863102e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9fe271827f150628b42678a9084ff1b2c50e827f14ed1f0e32b87c2913b28cc18789ce9133463c7b2488b9442281c4f6488783de4f2a435d3b906312176182885c84ef194c13b48638a962a5a42ec663059d20de65981431acd10962ef9463246e1092184c305061226b241ac329025a2ea23ffc6470d050df633d837c8d6f0a0c35b905086fb39f41be44818cce19a455942d99c521204850426386e6143c2258f4f28b6098c3ea809503d21fb416c82688ff3271c3fc8aac8b173184753858a8ff315b468847bd940e205c510470da8da3adc85a46df9cfe0e22365c4e31ca91b165219409148d159e534856715291ade4098f0310321ac422584e326350b3e225812d07e60b3a356c50d174d169648680338b4a504401945a5954a00cc33b85a48d0b15fc7f045a5906e00cc2d2833b1e1e2a8c3238ef70d09169601985a50d5a191c2a38685a29e2a4c7e486848d5b502c5514685950e4f9453d458b91164c822c4c12d09c60f442be84d0899f112c2c48f4e895f170c25743d18d8a204c781812d09c61344267858b0c420f42226c511089a1ffa0dac5ed036a4312339c6350d4d00ce4868033154d165e14382f88b133b749bd42b58b764d8c32994670ce23e2c1a98f9d034e4b5a109c5b103363c647c2855104d6084c8444263877e3acc9f241318bae3c44730409f8bae3c5a019c09f0d7a04c42dd826300660a6c0fe8337283e4a5438693e7023e2a1c53d905d05691356792843d0b761af432d8fb922ce13b4101817b25ca2e5c94a89a5102240cc17490950a8227fa1e2c5bb0ca61c1c479915b105d00ce04f813104c64bf435986bd006627bc5438a930bae112c7658829104a3b541e284d722ce080c26a8a7b07824c4494a82ed0b1113564de89ef077e3b9426a8a9f023e0dac1fe8ecc878b2a4c76588251daa112c2668e6127ca0ee408f8a7b078a162621e8a931d96209c3e0844b0cce0ccc35b43c5887a05ea131c09f0b12098c5118a87137a2abc5498a6b0cce112c18785850baa13848108a7b0ebe0f122c4c09f25fa04c21a6c3171d61098e4f785d7155d04c604f8033106e098c19185970b1219cc1a684d70262199c36588b5000519ce14d85a7066e507c8c9870d1da50d36131809f0b2e0c8c41b834d15ae3c44342434d906e0d322c4c263013e165c1918837006624642778589066e01a4656807b113a000a2c4c2631232165c41b867315ae282c2eb85888ce7246441b86de84c7447c131809f03ee20dc339834d15ae282c57285d71cc2047c76646738b7e07dc19b85e104ea3e7c58382f9023e34e21a6ca870cce1ab440986c920a215ec3394263813e20dc48c834d0dbe2b5c5058ae50cce175c13146df8dbe1ef4409434d89de24642df81f70d7a0a6c19b827525924ba47a693b900e213e491b834d1c4208e4384889f1d391ef63568a868dbf427c8288a2e895f0dac25746cb8b6a138c51a889914111ade7dd8175277a120607784808d5b199c71686e50bae282422590208d0b1a1440990cd14164e4457246858cce38b49db90f30dc9165e4ea89d1139a09fc4d545898cce1b94131882515ca1c4486644af8cba4baa05dc0bb1c6243a2229d2f705850f163de930a85a30ccc1439347095e19c47ba42b59526112c26a83b9077e317453d427f89c61b2a131cf17158906ce2648718813f2924553809f060a288a04fc09f04c62a8c32d86b9006609fc8b384ed063203ec883833d25920ad43c993b90e1a0f1427c8e2703660d8c8ce80db02f109fe04f865b04fe0c649b784d714460a0c54983f7150d09fe04f8263154628ec32d86b9006603ec13f82d108a634644fd4453867a4b249dc8f4d0e1a06cc05180a708a60d34239427f813e135c13f84c98b76178419e82751e9a4bcc83c80a70daa4b749c98d1087ef04b461485851cc10fce141864b05f71adc2c442d1923e2e1a167c12d26090ad633d8e29224639f41be83a91e8a0e0a131c09f04c60c044794263813e196c04f871909ae00cc38388f30ce21a9c351831905a215d4131827f9a3234da131c33d04ea41e4131427793ae1b7a132c5bd1f1e4f4422b42038c6233ea04fc5a504fe0cf41018a5d14aa199c52d809f15460ad417d8a4c813f0cf42f0886b14ba00cc32b8821149a173c1f9852f0ada227ca07836905a20b3c7298277013e41e413243f3942a193c52e8a550cce29642d6917a84ff080c4f18a5d14aa199c52d8a151a3209fa17dcf2f0e2a295a13fd0bd104a1c4413f90508407080c55242d983523ad2101caa705b2080c56c832509920cf456c8325061a0bec1fb828307e616cc2d68a2f229228da16cc20300660c9419e8597154628ec16c45978cae3d8c2b488348407080c3fc44c99546191c26442b58c8e4d240dc93b90b2e20643cd82b48b2f3da436285b5137d0ad689185510d0a0b148ce8ace84070ad44108aa1150e173c1018a9289930c3495783f3050615fc4438a3487ef193c51143f3a55e406414185cf14710ad615a8ad9061a346417d828314450bee88292af0c9e276a15ac033056a2a8c51d82d906520bea16ccaa30c8e0c34957828305b10bee8a38abe85b3276c51885d7040628d215ac569063a34641868bf70cf6145c32b828d8d520b44911427f89c6295a101c12d1a0d00ce019890c822f4d1c3564033806650441464033851a) (ReplayFast.packedGroup 6 0x1c240d98c21184637d42778f851e324a540f1855103d206446c58e4b026204dc50f89b904262a2209bc1b30cce0654168864b23463ccc22590228263271c51682131559022609b80fb0d7204c42ef80690b4a0f141e087931d8a02241e080fb0bbe3b1435c87930cce0f7426e833701f61ae43c983c10bbe3b1433383dd09ba112c810880507a2192c799855122ce086c84a43dd9116291a1e8ca99149e27d4182812d1cb90f1609b813100d2169497e84e7078a299c5228a85151a287c1de8283060a04b432f878126fa34521e2c4e7069a029c19e8f4c869b0a6c5108337942620d44ec429b853627b44ee8305102d0a6e33385d7140e29045008a46834f175c08f8d14826f04c403485a50e12069c7c28275026e0a6c044ca8d0112287a09bc43d1e4a177c0fb8eeb026e1ccc11493a0834f01a42d287091f1a04c42df85df036613bc0d38c6918d6065497f84ab1132386a098c9cf00d2169455b8a2d1522198c97e8a53060a2a7426e813085a328844c38a2a832b2ad44c38a988263112c09683f32381022632f86ca80d316941a68069011204c40ca8319148a2a1450f88f31ba204b426e8337151d06561e6831911e606544d38a21142628ac2a78edd284506563da81b31066414432788130c2238b44dd8a471e5e1ddc2b38a96826316f41e08c5d078a04c40d98323150a2a3c4f589b90bae16d43e78ee88263199c2de83c118ba0f140d983230f6a04c44d38a2b032a2762098c1b305a227dc0988a9a85a3199c828864f10261844716942513d90226034834d0b4a0b4404481b305362a1450f8a45151e333409683378566416a168c5df07821ae438388f301f6086c7c2429b83660a6c5108a1314560c341fb86190c210a6e0d98f930ba506ce27484dd153502262de843d1e4a177c35e81f71dd604dc39989d10f0e02241148ecf212a03ac8a141958bae1152034c34d0d6616942ef8195036601a42dd870711e6139c5428a1f14ce26e443d8c7106020c641de807b1516173c16889eb05360cdc2d38ebd0bda2e94778826b1d160804297811f151213440cd8c270fa90b4603d85b7077a07ac96783dd151210ac1684069836601a2168c5b909bd01a6328891909de2a3c5428a1f14ce26e4191864f1e7a16cc03d832507a232b40348a448367069c47992b503662a145338301148a27ac1de812d0f1225020d3ca8f150a287c53385d10c9e16cc7e18f1707a2175c52292e913d506562d2834d0bbe133c2dd870711e6139c7bb87bd06321fd40ca81a7066e1dc41438f7c834f112c4d189e71ce23f4c21587d50c0e1ca42a8856d0db227c20cac8f306321c1c33685bb0d721acc2eb8195136e21bc53781eb0a1e19c49a3946705a214b4819811f14da16ac3f385b107723aca0cac44b11e60c6418087070b763f4c3ea87630fda06542db807b1ce207aca008214832b1c1c33687190ca6216c4e08671268e0a1c77d94671f1614b43e1903308b6069c351895703291fd647987bd063216ec38385df26ee0c043368a2114d226ec54b807b10be1fd44f685ed1d16326a3fac5cf0a1e16dc44086b90d6607ac71f875f0fea0ee49a389ab28cd217e0cb852f23451ef647983010e0e16ec7bb86530cce4ad47c681b310d21ef442f888690d321a4443c671105f394c7c58f6700b5205e40b882f13b9205e33385d7102e280452047f9948e1ef44f644cf8b4a0d3426789190f6a1fe444e87b5123226cc6748a51138a1f649638283110d26ce333864f1cd2184422a8a470b9e222c1be8a96913b1ed4191891909de26cc44e8a2113be286a4d9c91909de2a6c5398ce9138a01ec76e8cad052e0c94034489d8cce193c73486110b6a29a4834807b064a01a465644cf8b4a0d34267889d13533e4c509830d145522762d289190ff2174e2e9883395362944417c28307ed174e33390510c9e204c3088e2d148e1ba44458325014e3d32267c1f7099e24642e987f99442286c4ef8a2a8ba74ba40fb86bd0b7e177c9a38ecd0b56047c1dc89190ba627dc2eb89a88ba7199c327905b0ba629a42eb85b328791b2e5228a0713d51946365889c861312041848a1689030c3c1828313136506d62d381b4869b0d340d085a5145a2a444e38a9d0bbe120432985bb0e0e23cc33683190ca229d41e0941f105d19462258e711fa610ac3ea86070e5215442b690891559120626e89c7145a0c8c55c905510263c0c8e0811f025a3ba4529434d8b4a081c1a689cf14a628b454883050506177c383866d156612042878fb9153a29d44198ffb03e219443fc89f8939f0d344e742fb85f647024eacaf916c604fc07e907c93a72dd460681430a0e2c441f68c0693a3029493b49cf8b4a4f6455c8a53145a2a442748283153a04b48e08e6b1dba0b7c40e9002869b07dc1a689cf03ee133a45ac8b51571273e0fb86bd03422ae45168a91153a193c7d9929514e90b6619b82d8939b02449f58092895f005c25749cb828a052c64249b185860af48e68e76935b464c77849aba06616aa4d2c9c7137228044db45d393b227ac4f689e7089626921e1c50f0ba60f0a4d4ca9b282a29ca4d2d3012755261e271943b0c5623a63278a28916b0c4c516480f8cae1aa21c5cf4507150b6614382d88d970c4c18a89a88ba30c4c50f440786e61ec43f68407101e3ad2131c6b50ba2098a267c3011d61)) (q (ReplayFast.packedGroup 6 0x13e432d853506e613240988e0a824f02240928127063223ca093c12528be01a400781250b4a022409384e711e61c1c38c8301025604d41a693bf0fd504d65378a97149a0eec2258941099227ca095c7070bb619b2093ca53153a0a0c18284dd089604dc09687d90ea23ce4192904326f215fc0f789f9138e152c55985e104c50226092865b00d2169435c800f011213e4093866725fa03742e384ed1f6a20a441388250e521fb43cd8ed5026e2a644dd864b09561a1c34182c50aa24d1c1998fcd152a50cc71c8a9706ae19ec2ed8c2d07fa06dc3d140dd81ba51b453889c3153210b457d4127956e2a7433184ab25fa0ccc26e844b026e19544e387d50fa60dcc3d587c115663ca423d867b14ea03bc27689b51c31022603485a5024a0224a2f92b51f6a037641488250f563b5409b8e4f1e5229a2044ca9d0112517c53a4089826e1f543d58f2925fa271a034c5a5001e287406e8a7f0cc6192c53c8089148622540344089824a45e404440dd8112003c50e85a5024a19ac380928d13d229e47dc8a651fa61f6479c8999148622540934089801e21cc4388a1d0b4a2a0c3338a7909ba112c0958a7f0c9612ac06e80690112290c7e98a010fa6175c2e787c113d20b6453e412b801e29e42258a830cce169409286530e0e3ee45328fd30fa63b743e0882b13c204d2092c125143e049451585a5034e13a4092812b10ce06d4513866906e62884a0486551dba12ac40e8a29206e195c8388a24836b16940d384e9024a04ac51094091dba207481b8a25036a28a47e393d3143506d64338896834f003c0928a1c83333ccc38f88070afa4f32092c00f0256049453b85a5151e13a41898199151a42d44098f03150a4f7c9f0811f148a0cec2cb4199824a2a3c189800f0b4a13a443d812b14ee2a14787889706760d0c5448a450d5a27aa093c1f12085049609285a5033204ac093831d1f2629440d38ab50cc60b3c54d41a79e1e4a3c382816b258e359a093ca9b026e1f4c3e0879b13322ad43258b1721e23ccca138ab0824b193c00785a509d21ac40cc812b02a642ec40d8819102620743b487ed0ee61f043cd8f031cc61c4ca0481a7063a049c43e887f0d8a2a64141866309561ffc22690110d0e14242a881d114d20b1c2178431024a3f3480089ed152a4dac3e4912328662702093cf0f064a0d0c09341a78332169485d88131e06502440c879b0c9e04ac19d8f0f1532198c25586870cee50341438597058a4ce20ccc00f15020c4c327800f0b4a04ac85d88131e060664521858914f10666274833b14f2470408f8596825704ac50f812b145604ac00785a509d228b450e87f31441058e1df8d148113408404441298aa249d2092c5270e1e1cd414183130c9e17640f88b6f26f20494094870b176e1dac142847f031a3d241b9816304950656194882d2791064626e876482f71374a35413789ba4f9209acf2f1f6a29f2098c231071504ae2d281b3001e04ac0988a85151e174413f413182622a04a098a9a8263193c828943b102649c453c412b953a22d413f8ab8801f151c0074127948e2a6c5b789ec80d3137403440dd8cce112c81088050d6612ac3258687028a0a4413740898fba20146154079861a24d2034c44b050604b417d400f811201a42d28131001e459c21e817b063213544f280dc801f169403480890262177c273813700f2299c5428a8d10ee21e450f89b900f6197c1878191148a049c00782131f6244a443d85df05a1003e325865f0962003a093ca67077a04d4546400f82a6177c35c85bb0cb6049c187807b0daa4ddc6678b2302561884227800f05da330420485aa801f0c3c03d85b702a6324c8ce8c83001e07b40cc8bfa825701ec2db90211ce22ecc3af842b104a1834372826b0b0a0852093c4a7061e01ec2db83bd04064d0c0ca8449089e11cc1ab919d07be32043d487ad0ee61d141428151001f049c095800e832b141c7384191861e07bc141812d0f020b7a09acd531dd2069c4f540798b4a01a40448131026e01e45108a1b1402175c2e789d906fa289a03cc5a500d2022409881370cce1acc27381950322112c8108805026a01e47d890052252024c333844b20421f740c08509100a1d0c2dd86b90bbe0ffc0a984651c563fdc18c82d5042e16ac1dc87f125c61f4c76e85d70b9e1f0414b847d1e360cbc01181b500f629c43258582836b268c0da89c0865f2cb40938150826b0c3c4e189a50c961a1c148858080f3139c333844b20421f74284842b0b761ae42ef83ff042601e40a191c11cc218743e985d70b9e0c943e0847906de0cdc18c82d5065e1b5462f860d0c0e35dc0f1929b05d604d4737846d00924c2465288ad147e4c54537432f82a638646ba8169065e286219bc5df181637b46af929b02d239bc07593bd009226b409f41918b4a01a40448131026e06542ef84e7137622040c8830f04263ec489485bb0bbe1194715831905a3085c8c78ecc842f16ec61e8d3b1649084e2dd86b926e2084c36a938a8427080c9a18cc2832b12a425684ab1122223c5388a9913863f4c2db8a0108960c3c03d87d50b0a175c73887632616085c219900a832326ec03d8a68826f271c55b8a2d152229d454e807b0cc612ac3258fd30b6e1f543e987290f561f043cd90ad21e21a0c1ab836f0aa23f6499f8aad26fe2aca098c3230f6a) (ReplayFast.packedGroup 6 0x395c74f92770bb6415c2b28182861316ec35c8308859b09c42dd80071c5509c600784f3000e069c38483430cfe003c757831d135219f4080800708ea09c46098d611b5634bc608810701e6488c39e81190efa37240e682cc86db121c7ae434d83ee4e021a1c66f231e39d422886571a8611cc35485691d3d0c262f8828d81a2224a138c007034e003c644919d04de13cc3848abd0cde114432b84bd08e616f425083eb21363a7a137d19d031108c62b78fcc836f44c41fd8f4305fd067e2f88248800f001c09fc28d001d006e28b85db061d001e003801b034e003c279816502d613bc22886b90b763abc57c929900e72be42328e6f01b639d45938057027e0ae41c280731d19062656d8708800f003c33e8451036e003c279801b09de1ae43668451173e1b54383867d020208c42fb85ff0bde067c0d38b8f042211942368b27285e123c06f8fe5092a01540278105000e05cc15c86af241e40a2003c00f1d5e19f4080815302ea0ab466981890aca46545718ad1036a327c10b826f0612001a0c4c3a9001e11d40a983850af20d1c28e9447040e09c464f8217000e141c0c442719396075c0e6814504e21db439c879501ee337c68b43098a0e2cea118c00f04620a3633e828988a206da118c00f1d5e19f4080801b09de16ec35c865b08a2254c279819f08ca11b47ed81ed0b2a167c305886d0b32178406f8fe5092a015458a817318ee19f42dd86b908ea32bc108860b05363b840da859915a2327c10b8291054a33d4087925e83db17e401e8fe483af05140a58c86833f003c14481d70bee17bc00d9237001e13bc38386cd020205dc27986b9139a11b407d92ff00a601440278fe501da19e47d2819f0b55075e007867d0202006c27786cd246e05dc27984510b761ae44e6846d01f64f047f280550bf2360c94e401b83ae17fc2de81a7001e006c8ce846503da13b4384866f08a22b6c23684a109e6483c1fc41ed83ae006c0d3800f09da17fc2de87090cde3d8c34d857508a22b6c25084f31d3e3e8c1fc401b83ae069c00781ed02020fc42768eaf0cfa1c2418e889f0ad21a6c2288adb094213cc954801b003200745c680ed26d643920f6c4ed03d9067e0cf85330af107b61f881d70bfe17bc1e681a7001e054c384867f0cde3d8c44f85770d3615d434e84510b0e46740db84a109e650bc00d83850346006400e80ed009e022c62d831d135239b40f991d9046230740f641d7a33a0a341a18037034e003c27687090cde114425e865709421aa40eb834d0612046430f434da12a16f41f492731d3d0a361f6828c8687003c080828d0886003c9869095068619bc22884bd0cae12843548feb07090d0e0d390d8851b003c0d385bd0c1613b42cc859b0e1219bc32b84bd05190cee33e8b14866f0e841cc8dd8865f1af49ab430f8cfa3abc98f43098b7a16541fc427f84fe288a182c223046616aa17dc49d0072436a16cceaf13510b460168aba856b1b3c67f8318800300b43a3874b0e6a0004313429b856a0a6c708839b1bfd0ad61ce82b4859f35440a18c9c80f30c242408078842f085c6af401b803e006c1c2805701d90b1e080800e856b0e5c1cf8e0485370e641d08e02846308c46d442998986130402d4291805a00ac66a42898daa0a16757831c84d70404135817884ff0c1452441b5a1a206d2137c39d072e375a135c101067a4d7a131cb7502862c4212dc16502d613cc33e8eaf05725244593931f15f215141c2424ba40e0ae412d8b2683db37146958da703da33c2123d3fd02ca05ac279867d1d720ae45b189d51d424c7c320825503aa2c5476980731d1a2c9a118cdc71a5a33cc05c8d98842f050c65542158e66164c06f4213820205d20c9c75d032616a2108c211028a052c64542119952050c6ae41f18a0e315a0f6c0b91b2d001e0038da0836f4674232849e836b1dfc50941a7801e151c1a081010bd613d49b28341225e151c080867509ea014c02893610bc61a7c754419188da0fe20bdd19d08de11b415e8a5f051104de067836d07e904d686f919d02323a444d8400799da34940038d92826317849b4412789f237da092d2b50e0e1c6432990af22d2116c15a40dd809601241698b6281133b9c909400f80660494a08800e80d33d049f0400f80d204940078a771522037454688f302561c1c1808a8b024e461404489b90cca1acc2ea8a1f077610b479485b700f61e9c3d68e2d0f5e4c8c3b38ec1080a07a41238325012a27ac7a585e104d609a41088e8b033614bc544412782562a2c33288f306021c1c38c8a1f0b76291418c891f13d6178413a90770c1a0f8426440dd81ba01a4548800f14ee51b44128ed5104e1e6c32f8a1f0c960494093916709da2a14180831709ba0efc26689b90892188414c901b1511049e09280dd00d22a440078a7728da20a43d58a671e524bf44dc40dd80d22a440078a7728da209450f8a45060a064454240899f72299a034c06928220492034c5a500d202240938a2d0baa05ec51040898b4a01a40448a2d145251b44128ed5026e2882044c08900d2037454e8ab710ba294a06ec0890b4a01a409286b9001e175433380dd22ce0c0418c80fb0dca20a44128ed5026e1fe4431833d03e64b242f083b9080d037633385d50d72139c06e80fb0dca0a6c41292c902623b541dc87f110c504c627380dd0536))) (q (q (ReplayFast.packedGroup 6 0x3abc4ea81012922039c35c929b04aa006c19d4069801e3abc039800702ea06ac41b831901ce001c007867d00e605d435c810129223d940d588370dae3ee406f845109ea13cc10a8b2706de51cc2e4821d001e3abc27984f5064a0cf413881d700d22a0a0ebc1d7143a29e4521934105b5075e77f85d5105220943d88ed5080629a49f08a40835705140a58c9282eb039c003810504524aea039c00f1d5e01ca0b0c03d18a901ce007867d0202039c14283190b9213cc27a86b9000e05840b589d51d7201d4316864100e61b6a0b0c00f0cfa04040738285063203ec2e481ab060213cc27a86b9000e3d9436b8451042a190c7f28b2700ae013c7dc844702c205d440086af04c2097456781d682c3054c0b9833d055a05841384069953a27e45168a5300d21ff20d5c00f1d5e039c142831901f6172400784f309ea1ae40038451042a2c9c14c82b501a20e9414d81aa856b183c30683a90537176c1c2429980320074076804f1f720232142c0e7000e45fa073c2c701cd092e062926681cf003c0038f95001e001c3fd80e71d5e001c12340e7801e11441258007001e3e54073826f801e001c3fd8eaf048f0c744d48375029a051c6598c8f1acd039e00780070ff61194277846f08da16f4757800f09de039c003847502a60c744d48c211a6a37bc6ed8c230732091c41b8d671a9a3ea4612426b83ee40ba073c007001e3e54073424b88ca445a073c00f050a001c00787fb08ea09ac3da8dcf1b5e04340e6824b1bee0734061816b02ca05a46ea8d3519f2103c12280e68497001c3da800f08ea20dc6b3919d1f76051c69a8cf906ea03cca49846d04961cea135c00f05b209ac0038df684d7081c00782d9000e003c23a8dcf1b5e15543b6873904d63754207919d1a6909ae0b8816b1a6a096e0798d66849737a425c8dda846733040a1896a843b040431794910cfa13cc076901500ae092c12d8174842b1ae4235846513fa0db2109c233243a0c141a7802082c32e740b085071a1236ec6a380b91b3d069e03c8836831334840a18c82827f35dc0a18cc6820b3ee44e64007800e04fc0078105034e04048f887070311075e7d185aa827f04fc08280070bf617cc0d3800f03ae040433e8eaf292209bc213831d25360ad20ebc00f020204140078adb027e001c2fd85f3034e003c38486b90d9a0a6a09fc13f020a001c00781010cfa52440eb8c89084e0e2a0ebc105001e04040bb867d000e09ac7dd9237043a38d431c8469093d04de0678136827f041409f41b794d6288c4de8783153d0416003800f020a13cc0eb85fb034e39d41a18e6f231e1c24228865b00ae1ae412d410583ae084c082800f09e6001c2fd86010c0a17cc0d3919d19124e5c0ba81b70532407408c82148533481c213919d0bf618042f986cf05320c6410082ff24b218d4320863b1d7e12841d18472853309d407d92ac836f109c66481b718724ab210ac709063a12f499a82f883af001c00781d70426181424a811908de11b4793867d0e0e085427741d7801e001c2fd86010be6069c0eb86b90d9a0a640b2829ba9220c3a14cd19d001e069c003860103ae1b5435c8213020a13cc2fd85f302ea352483d92052559084e082800f09e6001c1678213020239d40ba42138536001c00781050532084c95093f720ce5182109c007001e13cc167810504250a66003800f09e60b3c06781050c02069c384836102ca4a8413d83bb16c60a621ddd33523010d868ce8174859f2cf48ec429b801e001c2f981a7053613b435c80cf25f603eca31429b8c02075e1e28708820b001c007816b1d5e04140eb82cf063a0a6c64442cf8e0e47c214dc1d7020a0a740078eaf0cfa05ac003860509de363c4d4831d0e661a54131907283af001c08281e1001e033c0eb8495023247fc009801508b248bc79382991e1202320ebc33d000e041406783cb0bf617cc0eb86b901f604da0ebc007067a041406783cb0452089c14e82a1001e3abc0b8816b0c0218140d3847502a640e42778d8f1352021c22881d70d1a00345d78c1b06c22e520ebc9d303072dd45ab8c0d18ae301a082c00f1d5e19f40b8816b000e18042f994910776041464483d1084e0c6480a86cf044a086c06f8fe524de015c024845108e62e7c6194105800e18140b983bb18f205c4a48833d001e3abc33e816b0c0211d40a981830d721b5436682111eba3f9402a81052612114423686430b8a360c14d8ad1055a334c0eb8217059e03dc63f81431a250b3e39f87bf15dd075e007847502a6075c13f82cf1e3a1cec07b814b028a31f2167c1c30a0e0b3a1ddc00702e2524400785fb0c0217cc1dd83d10d72510c71543d1801e001c3008182878b12f432b940e8777033c1e281838776363c3378182878b1ae409b43bb897a363a09bc13725fd060e4078d8e800f060c0078eaf0cfa0404003842706320c7407d838ba02a3c12137d44b04dd0b362a18b8c800f001ca258183001e04040d3818884e3441c5514183801e3abc33e8101000e09c435c85bb030605a40b58e2b0d9e0c6400d8f4d1cea3ebc737418384e21c1c2dd86b9001e13cc33e8101000e069c0c18175026a402475c82b9009e046c3208c45164e0d2c35780a30e55060e13885bb0d72003c2798eaf0cfa001c0d38173059a1b3c18c80fb202a3f9422889ff201a012459382ad0696) (ReplayFast.packedGroup 6 0x6c35e804900ee3e2400683570c6218fc31484ef26a613ec07592051f5a1ed46c78c2081d7001c00d86bd009201dc006835709de4d4c27f8733254e168c2c885170a3618a41738323050a3d3430282391c7a32ec51e404981d6001c00d804901b6444c72340498092001c00d86bd05e211bc23086430dea432c27e40eb800e01248b1801b05d60b9c07586d50dae056427f84fb1e7e19d45e783390922114c15e4159803603ac00381590bd204d20acc04901d6006c36a9093000e006c09ad43f09f903ae024832309de172c00d82eb05da0c0400391631f12135c08f86bd04c24a5419784ff09f60ee41a98bcf0c8a03ac7c3817f0d8e41244b940eb9f0e1b1c4098f0309a22a4a024c0492896012473a919d00363d1c38480a19206028206ec0750271012600d82e701ba01249ca914c809303742dd804881bb006c00386bd064616fc06e85dd25360a5206ec3230b7e012600d82ed000e1af406d8e6f0092458c83584fe80f32da45cd8c4680ef3fdc101406f8812390200dc007064201dc0da83190036145c28a91ef16e63eec8ce89cd028e3d548b38a608037006c35c807700de0c6400385bb04c2459c9a1401b80de01dc18c81b50642001c13080eb1b1e1c2437786bb233a273480a80dd0b7a006c90e8079011611bc15a40eb800e09840378077063206d4190919d139a07542de86bb243a0924a0c406f800e056409a870309fa0c8403b831919121b340da826304aa01dc18c832102b2001c644813502ea0844236870309fe09842dd81b504c6012402780eb02f63e8414f8e5b083201bc0fd877482f70c646448465042e06d42838007233a231c187821a82eb001c03b8319064232240ac81350e0613f422884ff08ca46740ba413580ee0c6409a415980ee0c6400383211912119410b919d036a098c13084ef04de16f4237846d08c213fc27d81d708ea19d45e784a11fca064c01c805715a206ac6c780dd02f6043c30285ff015631dc650833705223c74853873b01ee34943408d3281bb056416c40778642001c03b80dd01f626a45b98137918e3ef40bf821e81bb04dc00381ed01ba1c0c27f876f09fa114435c85c904c2487403b93d50cb611b41e38e5683db03742e4807722f904de1908077000e3224230846d01ba07b436685c90d721c0c83d84fd09fe0f1c09b8017802e004400a81f920d504de0038345068504d619081aa81bb467403b8321000e26a406e81d50d7644ec1098d8f0de21bbc66881350036088c2df8137243a44ec7a6919d202a085423683ed07ea4a8c0fa82b9059a0d52111cd611f7a087e0968972842b13bc97f8d6101a21074463421381ba001c1908077233a26a40ea86bb2276359c1158d27118e13bc1f68fa883ab1c2427e84ff1846359c69a847507fe44ec87c8cf881bb26a48ce80770642001c1318c8908ca13bc237846103da363c38481d520f6075c37784fb05a6128493b80dd042a0dfc83e41ed864201dc0d54189a2020c220c1c5bf0bba4bfc06891be80ef0c740c486cf0daa03ec2138321000e1c0c13084fd09fe11448ce836d08e6060c0f680768307001c27f818309f901de0a0867d173e037c25086431de20d2c1098077221507b6003831d03121c0c14641d782323d7a0c4c31d0b9203ec213800703120a64111418983da3b9c232919d063a172407d84270642001c0eb8f3b04ea1fa463c8cdb043608cc0c48fbd1aee28444b9421b800e25d20ebc1ed1dce11948ce800708c2098427e84ff25ba075c13d827521d60d1419d41ed863a3b9c276834f0bba3b9c232831d0dae03ec213800703da102410d831d0b923b9c236834f0bba109c07d80070dae11940f68409043e3bcc0fa840d0cee0dd20f6d19d050a13ec37a81ec86eb3f9406f80491ad90d3e7738465233a001c230828d89fa05d427f42238446098414692dc8687037472b4321800e04ea187cd1302b633720acc15d02b2344a16ccd2902aa355a169c0b127d602ba167c3ed23610b1e1c7839918810ad60278fe4855b005c0d18ae68537014402a91d0853308a40828320842f085c0a5814519190a1627d929109fd09c69a983c11d5a0a3a137c1d509dd06ae0d5883684c317742ef84fe84bf2dfc0a18b1a84ab19f47f242479cfe0e12115ccdb003640aa10ecf8d1f0a023210acf0b00aa40220ebc3811a8107569a9846d2621069e12f829e830710649414175881a4a0a03cc007027601e4124841d0455007600a84948037262c007c4dd09d22642003c175000e039c44c800f003a006c07380070306040425e90df1f7248dc7a94183801e039c25e826f02eb1194073c01d001e467488c401d82ea003c75780e7001e001c00d8451092a0074009801503060c6432d86b922fa164472b418381ce060c0038321034d060e073800f0036001c23a8153233a125408c81050a7a005404580d105a612f458587d70d7a0c8403c8fa9030505d673a801a81cf003c33e801b0232039c35c80fb0cb63f92073c01b0232003c7578007063a26a40738b0b18461f5a073c00f1d5e26a418e801b023219f427a8007048e308c610846f1fc901ce02b85788037003c00d81010cfa01cc228918f093d01ce00780070cfa040400d80e702ee3404003800f05123d92034c66f0ca6283a00dc00f000e3e5407385bb00e6003c034816b1002075475c862d0cfa)) (q (ReplayFast.packedGroup 6 0x71c5c84105806200ac59c40a9801a0e5c1cc8c4c809b0cb4462401d803a02a4082801d08ca1d3c6778587003a013428b85192132034408284650e9e44541e6803b19de00dc014800d02c22d24301826d03aa00cc0c0807883ab108c4424161820a007402684650e9e33bc025806712ba03442cc85a31cda3e7c71e84a2820b00748c7801d08ca18c431b8697020a1c1c00e8105023612f400384fd0de64072082c01d08ca35ca026c01d0152007400683570b22029402684651946216448c8d7e814b00341ab80db08ca0292026c5910b32013400e860b001a0d5c318862919c6119482040a5994643f2026c01d0d3631bc00e869b0c6216640528105009a11940ea8a6302d63e6437c84f8820b007434d86a11f29013600e811b0d360ed400683570c6216642c8862908ca328c02640a5803a0294054c4651fed029600e800d06ae11949878ca3246e3e62026d1df15c2183200ec0a9003a298c02685710ac218c431e91d31b4650bc24d803325b23fd4082404d9cea007600e80a9043d007605486310b32168431e8637003a298c677895d009a00e42528ff50852080c45282cf23a5007605486310c52007435385710bfe18c431e91d301ce00cc24d849f285e1d840528da281cf18c431e80e70ec24b64032849b1b4650ba073d1d30c6216642d0863d0a2e146424f9255083e3fd48848aa913110076153948f003a02a48e980e70b4618fc17e88c717090076153801d23ea3a6ca4e410594962b1a054c6310c5202a48d281050d4e0a9c38384ef0ac21cca082ce75015302a42b080a9020a075431486310d4e47bc36a81f4820b18dc10180a90c5218c435382230c5218c405486a70ae217fc08280e70b4618fc17e8233135247dc463410581ce135c314863101521a9c2b8863d0b4618fc28b8519233a0c7417f83250de606842ba8105104a1ba40b084a1070a106459486c282c31bac2eb86e90cce3cbc2e641058e2233948288f86815300341ab85a10b4618fc28a85910a2e046471e8105054e05848f7919d0daa0c741918007092a3e0c11c8015064a1bcc0d0860504ea09f41fc80a916521b0c37488250e2225d44b6897d0f7225da0b0c10502c2088e07d86d5032505866a680e7020a1a742d1863f02c20bf471e8233001a14548ce89a916aa2e548fb8c1b02aa26520b0c5990646007411491f52545041608291ef092a0354003919d001a097c1cc86310c521a8c0f2855102320d5c31e85a30c7e145c10b80fb1f720c6417f8335064a068427e8475007a0584600849329162b0a10bc6310c521a8c0f284950026046410b83230c06088c8a141058c6e080c07381190c6218a43518235020a08aa11ac3ed01a2477c922410581f60412115cc550b4618fc11582fd118e08ce2d1863f05fa2dcc7de830d1f0d08ae31886290d46046431f831d1f060c8c857833504463a0c61b8c3b09fd088e2cc91be843f2e140a18b1e843b2eac5e242179ca20c8a10ac02f005a2d32109cb1b0296302a089c5bb22b9012608980350b423d5c024844309dd08463b0808709dd04d62cc8591026907d600683570b4216440f6c3f909dd05ee2cc859102f618220ebc04d0096440a0ead06f1702053458141b3879a2e6a0c8c107021a2d420bdcc2f0c1905664bd8971095625d209ac489026903ae0d9914e809313bc2e58190803703ac00d8159009218fc2d191a505f9056607585a30c7e012400d815901f605ec36a81d505fe1bcc0ac817b0daa03ac02480fb000e00341ab859909fe38d46718093226e3a649fd41d5801a0d5c96f92f5194505ee00d80eb0b32424c02480eb02b203ec2c886290db6524c0038cbf0b32146c30686070a4a3a6c02683a9002a3d6c27f4159864603ac31f8049003608a40ac817b0de6469417c417b809203ac00d822902b2166484941598b321644384860d0c1251dc02a8e6f05360fb46b940eb82b205ec02480eb0327459c4e640eb803603ac96181598326001c0bd801b062e012435e81590d9e1b4c37886ef0de64874045804f21be1af41438f471d423a520acc1590327006c0bd83170092001c08283170d7a1b3c36986d5032613fc5cb929505d2123c27e41938d7a09849a1417b81d6006c0bd90b3000e05ec07580490036467496187b503a905ee024832302f6064c075801b03ae0f9c76286f1212105ee00d80490d7a001c0eb870902f613fa0ebc4ef0327064c075801b00921af4003913b2166001c8ce87090455064e075801b03ae006c075909101d60c8c024801b0d7a001c89d819324ee08a410e84fe8327012400d80eb0326075e6c785968327001c35e913b2122001c180919d0536336c87584eb1af634346a580b718ca3e1c4bd897f0e1a439a0bdc5bd0bbe510c7c240eb809201de0038c588093006c35e804901d618fc2d182ff05fa0cd40bd87090daa01da0bdcb2302862e2a0bac58f046a3d8475d81a281d7012400d80eb02ea1c0c379859682eb03ac0acd177003503ae02481591912006c07587090d9a457c00384fc82b3006c00380eb0e121b3c8af84fc826b34ec6e940eb800e13fc00380491eca006c09a826e8093001c02485990b2218a407581590dba1c0c27e919d1cde39d48c7805700aa00f4881949127f50566075801b0d7a001c02480770c620b9c36a87e309fa4674737918f00ae00f429240eb800e) (ReplayFast.packedGroup 6 0x65e30286dc823b034c08e4161a2ce4bea054c05d0026006c03c91f101521194a4181498c0a004c00683570a2a222413c8950823b0ec47a840a980f216642c880a90daa181a054c07900ba02a40fa80130b32168c2c893f70c0e363c7f740a980ba08a40fa407980ba004c30086031fe23154009801b121901ce0098f2680bb01e4039811d01f6145428d814908ca0b5ca49822b007601745f381a50151017600680270a2a38f402e8b09057e097c10488d323c226f20a4c07316b104762cc8591029101ce00985170a2a047407680731cdd047603c811d0326164431486dd0bfe145407d851b288a168c31f82fd23de343c10e411d81f616642c886d50c1a524c009851501f6146ca22801b210102a62d185910476003401383570a2a2c240b0825f041226fc7a4803128f101e6232807909ae16642c880a903362f9c30582d7045606cc0cb94930076047400680270a2a05840788b09041a097a0cbc59109ae168c11b811d832e04720d9c0130035066e054807909ae004c2d185150b22145c1628e3d046e2d6416b949300ba2c2415f825f041226fc0cd88e311c2237c7f990368337168c2c882370a2a2c2412f803b0426052c277810f03662c820bdccef03e902a6009817b0bfe01e42d1863f0a2a146c6c782f70152066ca228ccb23ee088a0cdc07902f6004c6c786310c7e066c7b940a98c7e168c17b803b0152004c28b8515001a009c28585911c7a487c11b83a9199601745e48bff03aa47dc5ca8c05069224345528a9f1492071c290843920023b7c7f1407988ca16442cc81ed0c160b5c0bd8013003600346c7821117ce085407881610076254c1e68078842b00341ab86310c7a18dc28a86291b06015480e42118026363c73a823483db05ec2ff82110026168c6c781ed1fdd084600683570b4216444a98cef07f107b6009949f239618c42d1863f0b2208e40cdc211057905ee009801b09ae16642c882170c1a05ec8e5846521c20b5c0b08f6f04562f9c10b8551001a009c28a8915121e40dc9f18bd918be2fbc40d803b23aa47ec394819b0ef60b2208ec0130a2a145c4888915121e2154489409b984205145c54083982e003428a8c6d163e2b7c5d1403d8b4614542c882391cbe26fa00ecbd3177a090c59f4013a33a00f4a48803d00261a7c350811d0c6218a4006835721fe007428a8be1059609e4422403d83da00341ab803d01062fb41e68013003a145c28c862901361a6c65091a5233a12f401d819116d242645bd845d16b507b600985990b221a7c3508608807b07b400984a7003a164410a808310b212f4119842b0e0a06844828915121a139401e42338026085434d8b58844714545118aa5153e3d644de42178b221664304420d9e920826104820d160907b6009800d06ae18c42d086370b22020c0f6811b042e2fb48c682291f9d085e04187190026020c0f68215003a520c671869b0c0a24640068515189e2e846338b1d0a3e0f5448e421581063ffa105c00d071e0e5c61f41ed8a2e004c25e8301003a145404d87050e0e06844878911121224542d6864d0cd22b220c0c5150a365232078c00d06ae145401894791085026e00e800d06ae18c428a862901361a941318279121d026e00984bd0d42026c1e685170a3242648e5816118920034013803b244204345f7409b810616449fa89190106145c28c8013097a426433f800d004e310c5e9803b00620e3c04d869f1ef62fa204dcc6901071194009403d8a2a00f428b8f2f129e251c49989590a12199c3269026807b209441587110e2614244a540138c6e004c2b8803d01da026c041820281db01547374083807a004c31486310d4e1c1c00683570b4216448d281ec807b004c2b086290c62004c35385710c0200f203ec0d702aa03c201ec0a90076004c2b891cb02c200f48ce80a9003a0034013916524522d742838b5e807b004c5f3801d107e00340138f788027046473786370406020c71e8515291e004c11e803d0d3a1814584825f0b4618fc17e88f3199500f608c80831eda09cc71e86310c521a8c301801d291e004c03e85910dba08f42d1863f0445004ea4780130daa18141244013a33a00f4a29811901da004ca478e3d0c62168c2c886290d46180c9228239088208cc10b8319216e095203ec00d004e302c5b981d5161e2e545e48baf0732082c017807c810739d431b8203030238f400e800d0a2a09f434e826f23ce020c8fb823d037f477456f880c810702a471e8119001a009c31f85170a36467436a8f830646092401d91e304a2081c0df8215010509f600e818118aa09f42d1863f05fa164431486dd1c7a08f400683570b4216441fc891b0622526a13ecc55001a0d5c2d0859103020fe471e801d0a2a23d448d894506e2066c46e80fb042d06060c0869d04f9064e07d819284fb38f400e800d0a2a09bc8ee880d04f7147c487426f803a24320c0cc550c6218a40c08119003a21043114263801a0d5c318863d0c6e145431481dd1b05097e0068515161e2e5456e8c1a84ab18f421a8b2709f109262d185911c7a4fc211ac5a30c7e0bfc18e40838e2e2ec4006920101062df2119c01d0a2a3fd4478893117962362115c2c70019088e17e8cca843b08f400683570b4216441fc851529362e5448e88ef033623520eac10f181506062cc8591019e18320b0c21d1756)))) (q (q (q (ReplayFast.packedGroup 6 0x460a07dc07911cd03c685788e681cf17849e24091a5be0242072c5b90c15024691b809101262aa400a804f020503664b1831512f9004e2df81f7002502e6a0989908153036c86040a5940225b204dc00d02323f92043c8c5065623da042c00d22d1020e316867280ff25f4189896680f30ca447b4073801a1a64072405d8bae0652024ce270dbd011e9888cb4807b2ddc307403b89b61fca01bc14302ad00d611282e2805300ac03f401d816e36b2009c6bd0f0d00461c98bd4801b007400985150a2e00340088845109a154c4244011803a004c00d8082801b007401a803b0026075c01c8037009200341ab8b65188e041c00883cd17da09b45b44011803a004c31b80490406401423a802903ae011c008800d011a2c8404283d9107500a600981d70072433c01a803b006e00a4024800d004e2d845de8c4318ce041c0e283490a6e3364387401d809200341ab801d19462fb403980130b4618fc2c886290a4633bc03c86e105fa00f42448761182e021c665403d80f2145c00e85910092168428c800d06ae00f45f68cef00e6328c1d8811b01a2016c0de805d1c6a091c1cd803b079a009c04d819116d22d6c9148b7a813747242d18cef0c7e0bf431480490b221b841d880d10236016c0de803b1c7a04745cd8237020e332c5aa40798a2e00742c880490b4214640068357002600f45f68cef00e6328c29183b10236034402d81bd00ba38d4123855100760f340c080f11736043408380790912036424a8bea80f3003428a827b1695017602481b3237500f601d8049001a0d5c00e8ca317da034403983b1079a004c08d852300b606f401e8c6d236612246238d8d16c900f601d8049001a0d5c00e8ca3079a01cc2d085910a2e14642ff92811c6a2fbc123810d16d2312200ec01300e6007402e8079007a00341cd80270076021405483d916462c7c30291b321ea04d40dd810515fe2c04083815b1e3d0216009814d00362c7a03cc05d003a01e487b80b9015214140a68b1880f315442cc8591123203ec97d860a80bb0074039805d00f200ec0248d030026148c006803d16420f6441c8c7318da18148d9848917ae433c5b282bf197900f601e913680f3012402e801d0bfe27f448c405d80e60074024800d00ba340c62983d30a0a246a02ec0e703be06f428a80130a2e0ed490f811b00ba2d0c7f8803b001a01e4042850518a22ee45f28b19236600bc086814d04163bb2042c5a30b2208e487b803b001a009c44d891b139205345f18b19021a0e5c25b809a80f30174049803d81f6246200ec0730092004c006802706ae00ec08d801d18ce0e6c01e8ca317da0ec429180d119de11d402d8b81037a01e45b0802d020e3f74079407980921224631403d80e6046c03c83b1014a021401e40a580921814634403d80920034039811b003a319c1cd803b004e145428d8bd3037600f471e8be9021a02940e98bbd005e44747a440a58a2a146c0d1408581a20a6c02d403d809200341ab947d007901e60398049189e046c00e8c670026003428a851700f2318c8d98c43010a10b41ea8b1d246e06cc61d892b125a154c4944085801a0d240248c4f18ce0e6c01d85990b220d6c30587210f2a1edc393843707fe100459f8085246e2e045a38b1c80f301246278c67001a16642c880790c1602e41ea8b1d014a338c3a740b980262a8c28a85171582154c561401d809200ec009800d004e0d5c28a85171fe201741da80e717a6487c5a181bd03be2fa45de810d005e02e47a48fe30292397c120801d1c6a476205cc049001a0e3c1cb8c43189e46cc0b6893b1a162cfc05c8b60829301245de802f17a600340138f491fc6081c72f90bf0039039e009910e81532de4009892081370f4c21d4073854e01262328049010606cc03940838026075c01c80350c6218f428a8517094a40147fa88ab114e2d3c45440739176004c0eb8039006a145428b883d109a211442485531861012602491af00e60126054809b01f6012428a851b01ce524c0a486d5034a020a0a4c0a9042d039e5ac80a988ca026c05485910c52039c36e85ff0e66012407d91d30a361454a2281b71219039e04d80130b3214542c886d50c1a51dc02a80a901f6146ca229081009239bc10f40a981f616642c8949303261b5430640838b46164411d80828137039c2d18591015208ec04d82170092004c28a851b0e1206942d1859104761454584825f25da332a054c0130136085c073851504921c2485585990092039c2c885a30472361a04dc0e70152146c28a80e70b4616440a4823b288a004c2cc860d28ee4204076809a8293472c07385a30b224fc2073c4651a9a16642c8860b0092474c677863101ce0a242d240a98bfe07d203cc013129101760098e98809302a402e85910c5205840cb81b300ba0584232807902f6052421f84650292145428d90d5009252420bdc05d00e70464039416180ba46bc05485910c5205ec36e805d01f610fc0d98079001a145416281610e06068423281bf033647da0dfc0130a2a145c5518945128e1c6c32485cf0b19066e0df91e682f701748d7807903662f840bd80a900ba004c71e811903c2363c38481d501b2066c9cd88fd1e5507562d1863f05fa004c31885150a2e146c1618e232912332c9a68b291192306a0cdc00d06ae18c428b851908ca036420d91a7076d) (ReplayFast.packedGroup 6 0x23e017829a807b0a4414a802f1b6e014488a803c80ab0e3c6dd84631b6900f66538d23017a00f423b82b6807b348c0a9800710c100be6db802f00aa00f414a8d54807b01dc012810d1b7e0f340de808f013a140c01e409d82a61c940c38ca70e8e3dac04e8db5041636e490c80ad858e33aa04ec031004e0e3c92e408f849a370202ac02f1b6e370401282c5079a36fc691810900ee0a446aa805519d601440b9845d11d603146538db900ca10440d880ac80ab348c0de80b700aa03cc87c92470e6e0ffc7478bb116d202046da83ab194d015669181bd08ee00f66dd8b69053100be0178ca7079a36dc01281bd021a02f401e8db907d22da46da403d9b6e00c40a98391013a44cc6aa8f6b007a490c025c2bd19d500f615e8c98805f0f346db802507da0fc46dc8db5021a03140de8b68804b06f402a805100b2054c6d28e7703ba07946c88d851b860634151803d011e36e40258db7054a0f3401283f11b6a3ff41a4835d0f321e443aa879d035a485412083ff23b23262012cd051b7203146c280251b2200bc6df80771d1e49740878dbb08d211ac7fe8e3b0a62153457942a59b7203140f2803d03ba3614012805100b2015473b8d91005e06f41528dbf00ee3a3c92e810f1b7611a42358db51ffa14c475542a5837a014488a8d55054a043c15bc4651b750a960628025005e1c3c7b593c705490ad66df80771c01012e6d281e5054600f40ee8d85004a014402c80551cee3644017808f1b7203140de804b02a6001c78f404b80a2012c02c8107021e348c6dd8e531c0d023e6d281e5054600f40ee8d85004a014402c80551cee364401781bd041636d47fe808f23620b3c1e683ef27ae36fc2b585e123b233ac05b82b5250a01241a3847506ba22343908dbb0e2e12340838d22856b370c6db8d05069215743f7835c811f3694151820b02a60ffc0ee81e51ffa36d401e8d85004a014402c80551cee36440178dc3037a3e142ef8779011e0ad485f8d5519d643a4396878f0f42189c90a8563020e043c6db867f1a46381c6dd420b8756177c105403d9b860e7c1cd83951b7236d46db83ab069600f2151cda503ba3614012805100b2015473b8d91005e07946e18ca7056e0a8c6e0817102d605cc6918d5519d60b241cf83a107360e546dc8dbb1b6a36dc242829e859302f40de805100b21c3c11f809d1ed636e41e68e3707fe111a15cce751f2d0a8e08382a31a450ade65381dd1b0a014402c80551cee36440c681bd02a636c415b8ceb0572348c163c16f1b810ae60a981bd00a2016402a8e7703ca07746c28d91031a329c6d882b719d602f46e18107057236ec85c873b058743b415fcd55057b05a46e042b9820e329c05e81e51b86014402c80551cee36440ee81bd1b0a009401784691b6a0e6c78e873b21da39d46aa42b7817a364402f921b0e5a1d6489f40ab882202aa15ac0bd016e329c85f8cea855711b46da42a787fe485a152d23719d50a7e2069012853311a46da429582ca3702148c0771b7e463c6dd828f8a06243203bcdbf028e05346aa8077194d0a368ce8cfd1a7e02a46e04289873a0e441cb8dbb1b6e36d420c84852025093606280bd016e36e465391c319d5082e5ed80d107d6082a0f1d1f529260b3c0efc5bf002d07660f28e72822b0f340a3811f03c607946d2810d03be361401281d91b2200bc0de8051016e09340498114849b078c0f28da5021a2f6c02a80510096081c14485031b7637048a1846b049a494a144d1a10536329a08acca707b236d42348dbb0a06045414487471b6e3dac1a583a31ad60ffc88842898726004492e82b71a46054c23a92d8848b195c3388f77105d08b62dd81e0825b2934096812f119506de2de83c10bbe3e140db822d233108ae48a815f860e23b2015c329122d00a602f802b017a008c014925c803b057c122801c840b1c148c185dd0c1a3ddc787928f0d76104c1c38351026a08ac00c801f05de08147c6882e850b037c59b4223844619ac33784fc841b114432d820c84fb0cac18388470dda204c4128e4484f7136c3ab4071a06a01c405842798cde195c228811c84e73b7438987c5238214243988f1a84e3129c593426f8be604d2136c94d09b2250a131c6671d96112c78a41f983f20f2212fc64722dd069e0748138829316fc0a4407180e204d20c1c5dd03064dda006c00d034d06260068188802f003400b406f801a01ba12cc00d04e1060e006818284ab00341e74125801a0492127c00d06090936006836c833f00340cf4249801a1092123c00d1fc908f600687c280d700340354239801a1a2211bc00d051d08b6006822c846b00347794233801a0962115c00d049908a600690fa844b003480a4223801a41b210fc00d1c1108760068f5c81c700340714217801a360210ac00d1c99084e006938e8423003414f40ab801a02aa106c00d179d082e0069462841300349194203801a50fa0fac00d20a507b6006906a83c300349b141d7801a4a6a0eac00d2591074e00692aa837f003494a41bb801a2e220dbc00d243906ce006824e8343003491c40e9801a03a20cdc00d0549065e00685fc832b003489d4193801a44d20c8c00d224d060600682aa82f7003472d416d801a3e4206fc00d01bd0586006848e82af00342414149801a39ea09ac00d0b5504760068642820b00348b041038b7a)) (q (ReplayFast.packedGroup 6 0x471c010405ba38e016a09ac26b22610456787801b0df904460eb8138821306dc12c4033806625d207cd0870a1103b600684fc81c70d5c1ed8fd081bf07ac1e140bb8baa058a056c5b50dce239a04ec66b0e0241fa04cc4ab1fa613643e98f030f821f749a590f081271144231849e80e726a4476406f8b7a195c382928f0cd61aec27d904b087a081411b4039a33a087424f4017922e242c3e888f6801b114432d86b904c2003427f87032522066c7ca801b0e06083494888030d7216ec03882af19b62312006c20304c213c4006865b0d7205841bd84970b76104c09a80390832442c0ff834519a2005a025c7070a59005e140828b221607e40ff8319036a23cc00d806e801b114432d86b90126003427886350096006c4868203002e13b4034c917121623dc4278904802f13c431a804b050216ec228865b0d722e7c145801b1062230c46081ed00d2026400b81ff117a0c0c037406988a24674250404b88a21ae425e8707009612840398068813312f4231801b106222b2006c71900360034462406f919e230c02ec05d11cd0036a2586b90cb602640ab848509120c04962820308a2003438c801b0b7613fc35c8cd11a3a08440378e832622139c486406f99a20974435400d850216ec36d82610e3213fc35c8345001a2e7c1458e29015a102421e806f275207a404e40ad82823d6a04cd19d01310276046809d153a294c53a90751e82325a04ec0ad0fa2027452040ad94422a645238e431375027635987d1077a29344d7850f0b9e3cbc2db87f681331c6400d88c52896196c38c801b258a13fc10184510d72243404c83450cfa2e7c18c88af01be3bc40ea409999a22f3468e84110a0231ea04ac451012719f408e408f898e038a046ca9314921f445534077a33a2aa2032cd63029632448ce81951551016638180590036280a02cc27f118e04ec00d8d63258a19dc00d86d51e2501561de82da80971c1c58584fc8053051c9234001800200a46dd846500ed00de281897480030a3400088c480530004014828d118900be3a481848053370425380010052329c7cb82b9029636bc00d8633003100a603b8dc1094e2f6c0148d55028a36bc00d8037005e36e201bd1f503c600541d984950d5500be5ed8001233a348c0ca8ceb1b820a34283839d03e211d423b84fd09f636dc1ff85e9082602ec12783cd139900a60008c588033195c1114001805233ac15f802919d600bc6dc8019194e02f402a8bb1000236ec01b8d23020e054c06b814301020f3416e8db7007b00c410c402f803201545d880011b7600dc691802919d6054c0258d5519ae07c423a84771b82480c6db4019800236ec00c8db90a0e00ba00cc02919d600f423a80011b7600dc6918dc108ee36dc9018db500aa1c8416e9261079a0062017c02f007b00a46759237007a1cfc3df80011b7600dc691810702a6012c6aa81f11b72082c1f68db51b7e0e6428184b2809700a402540558e6e00f601b8d23020e00a467581530585000601e80011d1e11946df4001805233ac0008054807b00a46758001007a36e402ac11b044100f606280371a4600a46758dc102d23554003802f248d00de0568029805235541488465006e11d40148d551b8205946918007016e054c43040378052355414880371b724a7c653805f1b76043c0038153013200a46aa8dc102d6059400083ff09f239d46a240379b76001c05b81530a0e0e7461a802f88ea1692014c029005e348c08f809502ee00dc08380b70682439c1ff84f8806f00bc6918153000e11d40798107016e00c639a8960805f00a40b88dc08053047c04a8360804b041c8764019868e2ba2000c00101da3552000c019000200bc02c802907da0fbc6df80250a0636ec6e0840d090a15ac1c440258032000401483eb1b6a009c1f68077006233ac05b82b1004a043401781bd02a6169492e84750732491c6dd848d1a4500a60188ceb056200940868019000200bc0de8db9005236e47478507056e36fa014c5a508ea00dc03b83f1005211943e58dbb1b6612ca01bc475016e491c01e4031804a043400c8001005e06f40a98bdb1f7600c46dc8055006e476420c8dc080ab03141f383e51b7e01dc6da8505004e0e5c41f925c806f029c0178025058a01645ed81910326179c8548388806301941f181d515d500a61f683f11b72092c6da401980020f3408f802502a6329c7cb810d01022ec43a48e96800300bc012805100b2054c01882b119d60004223840d1b81000605b810d023e06f402880591b7200dc00c800107fe43a43968f6b0c4e1d1c01382ab056900666538f9700510006049808d00320e0c23a8001007b348c24b8dc0800302dc08680d701f2000439d913d058236bc1178d84806f0e5c1ce8db51b760e8c23186591a3500c601782dd1b7248dc65381bd1b8205bc6918289047d00be01e8db7006200940de8153021a023c6538f97004602f40178db907223c7a017c15300b201440de80251b6e00bc01e8d55011e329c7cb803700aa33ac94b8dc080ab02f4011810d013a01546dc409d872200a202ac031088e0ffc874872d0c4e044402a4037811e329c05e8023007a00940868d55005e36dc0de805100b2054c6df810919d602746dc844707fe00dc874872d224a04546e14109811e329c05e803d1aaa3e5c163845d1a45027615a8f712431) (ReplayFast.packedGroup 6 0x467469a81071846036c0548cf92882017c0218061008e23140b58dd5003a36bc0698603004637841d281611012111c2de85f5032e0bd4109406180be467469a810700c2049c27d816b1baa3cfc00e80f51b5e378430180228087467469a840d24fe010a030c00709f5011e6fb8e751f2a006a021c3ff081a490c0608de0808337dc8ce804101522434a20821a808306ac486402f9bea028402192131bea37dc8ce8c2308d2376c02085051bd20ec4017815301565102017cdf50a0a37a41d88cb307b202848ce8d35005e359c06b806101021c9c39187390f2a1d040799265026611d46f080470ded00be05e919d1a6a041c9538cf924da2ec4017407d872e0d6c39087b70875010e1478dee80830284486403f9846030c05e80b71b5e32cc67c923723b20f8c1f781b28053373c0e480291b15008e08584771bb637e41ca8023005a00fc6d78043166212643c8878d0f3a0de41ac85350a6e15641ff8d9b00820112021c02d1bf2376c23b810b072a008c021879d0f8e12d42ad80bd0e1d010e01f8daf072a008c1bc83590a6a14dc2a9855707fe366c8538041a3fa02d467c403f872a008c05f81cf0e2e1c3c85387210f3a2cc42a983788053373c0e181d11b3614ac6fc40259bf20aa46118180803f170c32e836b2322392c9a987e5009e12bc0454005800a2fe42348c09007e00940028bf9233a2d4c2368c0f00522c3400f8503017a053407b4029800a2fe42368c0f007e00948ce8b5307d62cbc0148b70807f11d401f40298a0600a402091f2807f00940028bf9233a2d4c23b8c15053e2ff2012c025181200142348bf8804b46745a9802502aa056c5b88b3301523052012cc030a0e03c44ba401fa33a00945a94005800a1444286801f18320e6c1af401f800a1444286835f072e007c601402582aa056c5b88b33254e305200fc5ff183d00168ce8b530f321e443aa8f6b000a0e340218399072e0e6c1c78c09180630645fe8025178e00fc06680d116662c340ad88752486090412183ff175a4aa400f82cc807f144c287811b1686066a012c005073630641cb8c030732302408d8162800b1e4439a87990ea61e34013919d16a601f400280b3007e0092002c0270f1a0014604919d16a600b40868afd008a025c5e381cd0382073c0e38bdd175a30645c985290552087204bd19d16a600b4086878d004e01140de80051812046c03e87910e6a1e74288850f02e2300c04b8b330196498c5fe8377182a0ffc7ea8025804a2dc204bc0051812046c3ca87270f221e74013809717fa031c0678b0d00be4934232814d181d025e288850f08020dda03ed19d16a600b4086815502b605745b88b3317e6062c5e380c3008a07340e08bdd05422eb2002c50f233a2d4c3c8879d033a2ff4013878d00fa2dc439a8f6b0f321e2c3a9802d021a061c027811917ba043c60c803f008a07240e181cd17262eb45e3818f0a860b34128824104a62fcc599815d176e001404b419d88ee0de201fc5130a1a00fc06180bd178e2c3493d8b49040e06745c941878f2201f47378b70806712cc0c38475006501f639a919d16a6043403e40c78f1a1e648ce8b53005a043428783a724c606f402280c7178e3a940ed8bad05762e4a087c50f0a1a1a040e883a10abd043657e810f021a041c6048bdd04122d4a0cdc1af175905ce4ba816592e6136c4be41359732065465b4121954e0cb419589ef215e292208bc90d022e006c33a86ff066a04d40788117121a25d435d81210276006c032413581e2243408b8059066a0c7208bc0f101fb4a3c278928f1e1e1c1435d819a81e3001c48640ed866a051c72340a38cea430c0068451043d00660068451003101de2f381b91c520794134837f01460592038c90706e62442035c27503e64e0a031d3f30cb645340358063040642bc03888c5139a40f2038c077121a239c0f5891680c7018c038406b8cb6453407640638cb616ec36d8719229a4fcc35c8287040619ec27e811d25ca01ac0a388c500c62432038c65b0b761b6c38c914d27e61ae410190af09fa099403588c5121a018c17290351961018e857806300e24b6455440638b3a3c342f8822906ce018c7dd8dd3155101ae03b903d12ea067c031912908d204d4786806a80933ba41018007121a03c4371820d022e42bc47383170b7607ac11084f90cf6012477d833302f2080407e817283d7242c48284d903d508862dd92e526222e5c4f288110a824252106c007215e239c07884d709da080c0f5c5d7121624141de92e31211045e32d811681e3001c078800703d63ee4381891683d745e400383170cb623944a1892303d616dc1de826d022e1ad4101867b126e256c9ce87f08417048c26b87e7205a299a072c56d01c9081626d86c083f319d400d871c83db13c4441419b8cae13ec228819b1f2901de65c807683cb040499441498bba05220eecf3321ae3cba07bc107178603da047c4bd011d075e2eb90c68333136c323819880df471c037404ba38e012a0dbd1c70489004e8e38012824b471c09241b1a38e08c20d6d1c70479064e8e3856e8323471c9cd418da38e2f02001d1c7000506168e38f5682ef471c5704117a38e045a0b9d1c706c505c68e38bbe82df471c9224169a38e225a0b2d1c72215058e8e38e64828f471c8194145a38e40c20a1d1c71f5505068e38ed28043))) (q (q (ReplayFast.packedGroup 6 0x354c48481e909e2239c5b68906806f004427683230016195c07680848017002c48b401189da245435a800b09da135c02f88f7002201140f388e512be24bc2da81ef216a0efc40d932512b64f4c01b8954808b004447b805f121a135c46985b506160114484805b216a018633184ab04e6207202dc909121a1d6c496404580b650144624011808a12f400888f700be002c27684d703ce239449783bf03de16d435a914912aa2f44356881b11ce4c94410895a808b23dc02f800b121a13b426b8909008a079c472892f0b6a1d6a022c909089601844098f031e9e235c185804480c3332c8668bd102d226fa02fc8f709ae002c469890d00b623142a3891680b707bc185812f1cd609ec16f8edd0c32207457a4047825e42d473588131e0609ea022c31f0e0a000201bc77711d9002e485800b008e24340248105006e452449c8ed9124a2bb44944037808e195c02d400b80be239c4868049008a1b8c26b88d10c2a23e400f88ff0c9a40dca1d8813121238b40058f2f117e00dc526405f921a012402284d700be23442da8ed911f2007c47f864d206e50ec40989091e0638b40be8f011da23cbc096405f808e01240fe865709ae04140428d530602395402c86391249011e0248045121a135c02f85b500ee239c0238ed900c2240449686bd03fa06fa030c5b51db2197c323862b00c241642e7811f215e23e43cb8908808f01dc47388fb127e0a1c198865f0c8e419440c88130f3638b496d804680ef175c48980618c8e31d4a03405f91b62384468865f0c8e18ac7198ed111b2047c7578f9b215e231449c87cd11cd016e04281470c7101262768914808b13b448a804509ae01244868a05118a011416a84ed09ae332c02c890900b6204c71681d711ce05f4483405b8d92433449c801f11ad0166333844b2042204c364857b0afa4b8a024c8db124e0c2c05690cd102638b442388c506fa011e797893c808b13b426b890b05aa332c72a404389fa3882020c04900c500fe1158000807b16f4084403789e65082007c47507fe13ec947803d001e268426d803e801f003c01e847507fe13ec94785d5008200dc425836f04c501062ea837304c5003e01e847507fe13ec94780411342010c01b8b45001e260a021c5d50cce0efc425836f25c650742809152808300f423a83ff09f64a3c26d803b007f4f9476e881d007e00dc4259013113e500c4cd403f89b64f9476e881d0faa1ec401d880b130a500c8a4899a807b11d41ff84fb251e264c7da8829104a1ec4388803d006e202c4c0800f801e231201ec9911096404c44f898d02ca40da007c47507fe13ec9479149001e00f405c89a0807b00f44c9899b0b5a1934589403d80763cbc9d2898c806f267c4c7803b133900ce0788058806302bc2ef817a805f1aec0c1402d826e339a00ec65d003900a619e8076804f19247424025861a057a011c00700fd00761b48193270900362ee86bb0cb61c742dd81f50019004635d82790e0a3c3c14e80828003467469a8df700020094017801d08ea008c6f480111bb611a423684711bde3ea46fa9213073a07c44ba8c3516ce359c06a8067191e05ac55e9193031900460118de9003a37dc01280111bde11942428df51bc214141e9834900f9008e00e84751bee0094000919d1a6a041c01680d10052376c0138011004637bc08d84850976016c6f081bd16d21c3c1e68735165e096a014c01d005e00046fb846908da0eac6f78df509e600da011c399071e37bc2428de0803b37dc0118def023611a42328ddb1bea00742828de900520e6c1c78df916d63782014c0231bde046c00084651bea00742828de901a20ec402d81bd08d2376c0138df7004a467469a8107005a189c022872d0f1a00a41e6926506b637841a392248053008c6f784651bea00742828de9076237dc0128001233a34d491b8b2f236233e41538d66803b00bc00e4023805e37dc0128001094e00446ed846d1bea000c281802312ea00a427b839d075637a2017c0011bee467469a8c2302aa51040d08d668053467469a897505a213dc23b90131bc1008e0008029004637e2014c1cf039607146d78d8b1b36089c74540238022376c014846d1bea140c000919d075e0324a20801d8b4a25d2008c4a71bee0094000919d1a6a041c1ab8399003a36bc06780110046373c08c802f03b205bc6f08fa908ee0d248f992571ace0f3488a402f9bf2072c0e28d8b1df2366a012c0c5016e37a467c8411007d008e00080cf184607440e481c31bf2362c6cd8227031e14fc10b8e88803b030c00881cd003a373a008c4a7000237dc8ce8d35020e00b461191fb0e7600442818fa91bea4a7c6b381e301ae05541d282191bc100468ce8d35020e00b48fd87cb0e9a0e640138011006637840a98b2b288100760e781c70382362c6cd8025092900066fb919d1a6a041c65980bd005e11942368def1bb60e640208fa9003a359c0d580d702aa008c0188001007a3782000c00101ea010c0e781c11bf2150c6cd4043a33a2aac69a4031804600bc23280411f5237bc2368ddb073232cc05e8df7233a34d4083802d01a600c423b8de1081a0e9430183830322111c6fc83471b9e0f340e88d948063008c00e81ab1211008e659801d1ace467469a8155035602f40838475006203ca00ec02f08ca01047d4846d1bb637bc2378cb31bee) (ReplayFast.packedGroup 6 0x8c84588e7120e175c03c891f052e0c043d99167120a407c2014033801a001c48680290cbe192c4858909095600cc488867b0082241c2ea946d04c6209c1b7879b02521a0a020c67b0956197c1be85e511ce175ca038263104e0dbc2b940338956242c32f882303ba154c4158551121e09cc7e684e6805300340038916802f0404027400d8052005c33f800d00661b54029890d0082006c08f9045121a25d435c8a93154e015419689ef040608b43cf8a8707722a84803918a80ab37ec0a6919d0269014e0148301002e0034046897480670034486800d1f7200a4180897500de048c019831714d626f427083bd00f613443ec874502a100ce006806f1f72005c044813b09ae25d45358aa71492048402a4029a2fe0034549867f001a005c014890d0036196c9b784d722ce25d40918033027629ac55383bd0cbe456481d4033921a25d409186b900c900a6486801b0cb64dbc368802900a600cc03740538bde11b47ec40298cb64dbc368890d0036459c4ba86b900fe00cc2f9802922c64b7c0d2820f137900ce48689750d72014c01440178cfe00cc006c06900c6005c006943522f2514448488e70cc6016c47b400d8e0645fc32d8675001a028c40a4069918a018e00b867f0036513a00bc017099625fc00bc00f02fe003c031806927fe005a031c063286a003a031c00f0106003c0bf9407104e197c031864b0f361a1c25582031211018e007865b0cbe0b140419407104e209441587c11daa009c101890909fa3254255844b21e211ec139890501de135c8b3813d00c64114972919700e1020e2e785d702fe0206473879f122100ce019890c80ff242c003806e80fb0c049ea81b480ef1184001406f801e05fc549405f8cd222da02dc64b05060c9a02bc6c70d92185c30c857f09a60b7a027c67d08c6024c76384f31d3d00fe2f0805a800b0014277403d8d7a102c06681e1006100e618e803e805f19bc32b809a8053048c032402782fe003a011c02903ca38a40fd81ff05164be2007c8c5004e007400789730046195c0178971282625bc01c87bb063625e401e85cf014900e6017897112e6007401180270e0e25f402f8058805f25cc00e8023118a009c01c870712fa017c72a8715005e25ba01cc0230cde195c7ca831b0135008e00e897b118a009c371800f12e6008c4b8862b282625f44b7897509fa056470e8e1909da1b544b68ded0132052c65f8cc4804700744bd865f004e25cc01c897d0c8e416408f802d12fa231400e8973215e008c04f89648073231400d865b0d72114433e8038805f3cdc7978978804f23144b984dd12e900764bf86bb001e00744be865b004e19ac04d809c804f00744be8703118a003c2dd8fb9005e196c0898115208a04fc0fc8158803b1afc00e897119c225d4037802712f5007600e896f12e625d435f817312ce0efc2ee88c500be42ec4098f0309a200b4027801b1de9013e33a84510cae1c1478782330001009e0138972803b1afc00e8971249213c4192817323120cfc4b4401d92ea25cc23a801d12da01bc013897a803b25cc7e3897b1f8a05a43268976801f25d400e817312fa25cc007897f118a017c02c90a30e2a25c44b78f2f097a11444bc801b01fd00764b9800f12fe1ae400e84ed22ce1c644bd88c509ba006c0278d79017604ec17681bf12dd013e08f806300590076007897f12da129c4b984d9003a1c1c4bd87a512de177c2dd86b9118a006c232804f207a014e06d8110809f196c00e8707001e231400d897f12da129c4b984d912f61e944b786b9031232fc1248421009e44a42458246803b16ec32d919e801f003c23292c4801f25cc4be801d12ee05a44bd800f12e2009e02985510331003e00e8977001e25f42538973097e009c4b787df12da11140d8402782d225ec32385b90cba10ac4b98415087a17fc4b680e31cb10076007842b02e625f425389731f6e500a007c97d0bba25cc0078551003a25dc2d6864d280620643cd802712e23ccc8ba897b12de1c143478076804f25cc4be801d12ee500c4098f0310321e6c2d6800f0aa205cc25384bd12f6097c013861b12f23d3c0f6896e803b003c2a8817312fa129c0b4856512f625e4330805f19ed003e00789770cba16e42348e58801f25f40078971097a25ec32384bf02e6177400e84a712e6214c42885ad28062064409881d0f363c0c389802712f2422c2a4905712de12141df87df22e61344284896d0c36047c312842f0b7a097c305855b1d4a033c798904e801f25f42ee805312f61c14007866b02d225bc4bb864d00ed014e4b981991f8e25b47e689772806154c40c89790f8250e42a4401d92e6014c02b84bb07620ed4262801d12e225d44bd897700fa403c451897912fa154c0cc407d918a12ec4b8897312ea13144bd805700a600744bb864912fe13f4331844b075a0ec41d384a710a6214426e941301f240844b7880508ae09242c1846507ad01de25e89710636131c262865700fa01fc0bb807712da16f4081825880ef25f403b897280ff12f44b8897d12e6425c4b6807780ee3eca03ec18525b901de06c88c480bf008c462405b83fe08540e98266809301440ba40459a16053c698403780da342a008c5bd07f1002e00388ec800b242c469800b00921cbc2768323000a23b4008890d09ae16d482a881b006e244c03092bf25da)) (q (ReplayFast.packedGroup 6 0xe01086bd0e0a000c17582e7004a458c00a919d001e004401384fc802b003c047869300f600464588b988007004477e801100421af4001868b0d26069a008c5bf03ee1af403a8067002d000e0108705005613f40018021001e07dc35e92d1003a095400a82f10ce2195c074811d02da05043ed80108057008438281f70d7a00ac0df84ff15b500ae0108705004219bc00792d1007e0074013803705f5009e010866f03ee1af427f81df046a050c858402585ce0bac2df802103ee1af401e81950056167401280311ff2014407280712705009613a806b2772039474e4021804200940138331007200a427f82d3006a003a021d19d008900e601c8025005200840fb86bd0082011c021403983ee1af401c8049081208d2024c0390036243401280290042009c14386bd0096458c0248057001e219403d909d090a215c450803f08ce3c8a024c02705ce0cc401086bd032a062c0248166809700e400d890d004a00a4010800f03ee1af40258865091216fc1088cda809707dc35e8047837e007201cc025005200840078039233a35f201cc02500520084013800f005e00d68ce9416805f0b9c35e819500b900ae0fb86bd046a07540314027804a0a1c0fb82ff0042003c0148055050e07dc17f86bd09fe08d400780dd082e03845dd40258042052401980db01b900860fb80071d623abc18080f10013008c489890b1212002403c80610d8d00365f88179001d002e006802f0016003403780208017009c01a800d001e008409182b3004a045c271800b1f7a2a1c32786b6804f00840068026804b0084006800f004a00ac9698edd103a42ec029803880570084006800f004a017c0918035142a193c27182b320b100960128021001a003c0bf8a5c804b28b4010804b09c6003400781230c9e009473594490d0a09ea012c00d0276003c090800d001e008402584e30099008601588f7001a003c4868023004a242c0238912801b008403e800d000e5034015806480fb001c47b802d09ea13cc48689071216008c48b80252145000602780008073136c0398825007101ee0ab84fc80d31af40df81bb141a051c034909480f3191c4744033866a0a1c0194041808200244864071a2c6068a026c12f00e1011e26d8046801b0134006400b80163392038ce6b0b1501b626d914480bf048c271906080bb062c1a64057803a04ec17981be802b38940a980150052015200ac01d00ae16f432b815322c604ec5ef80150272444c0a0806704aa0fe422f8084802b054c8b1813b002a06b202bc15300ab22cc4cb806d1df9000600c800080731b1c3648613204900b6484890d005a242c48b802311ee002402a8058805b008c01c88f7121600b4486800923823b7440e805500ad00e66258023121a1c1448986630956151c483890b0012066402f86550aa24b54488402b91ee00e4382805d036a01e447388ed00561ff479c881f00e2008a03cc03900ba06d43828821004623b432788d3122e24442da878480bb008c47b8055004223dc01c870511da0a0c03c891704fa23149b5805c80f300e401088ed0ada227c38288f7122e01e4192832911ce039c83d83eb026100e601c88f680f31bb4412830721de3cd472240739daa1c44102404595520b9c02240719c92234a031c0631fce0bfa034c23900510196014800080c707f481a405b95e22432006c05511ed001600680048073003401c4009801a002202ac00d0455014e0068072809f00343da404d801a26a2025c00d0d21010600680ea807f003448c4035801a2332019c00d05f100be0068f86805300343844023801a2452010c00d0639007600684ee80330034191401784de08ea006c017001a002a00bcce5001b003400b8aa30042244a00bc707005200bc733801d000e005c00c801d004600bc0198007001e2a4c0919185137a196426b85c11f720414535809104160ef403d85b719221f548b187ab20be4cf2019c007002e466a017c01d000e003c0bf8029230a04ac00e8017154e2a7c4de8aa10d66173c7dc8a9314d60ef4967812513dd00a6479830102560074003800f002e008c5538aa1149219942e78fe91525008e00e8021800e009a00cc01909f9007600e8f950d72194c337809a803b3ee4482890d004200744838017122e242c64a87d51dba0a5c19288f3004600a40538f4d024a0c62014c12b1222177c2dd88e70ce206dc0258f8d121e234c2d780de8047021c026812511cd008626b8fd709cd007648586b9003a4f94484802f1f29007600b8917121a1f5476e87290fda20ac14b8fb5121200740958910803b19bc1928017122e194c25e86a31f3a1544487853b211206a446993b9230a03ea00bc6b922f2005c329866b0e020a1413b40178dc600345518913000e05fc00e400d802e50440064017801a00cc75780070052197c32588f708a2005c2a880211222008c47385d7123e0b842c68301052620a48b38729120a15949dd890e804319f432f85cf1e5e20a441387ed0f36008200bc0330052003400384510cfa197c32580411222173c7978829104e1fb43cd8017004314e48b5868306de13cc1384017801a001c02089110d7200a40198eaf0cb602541458451173e23dc32f8553121e170475f8fd9002e0d949b7807d004200d448f88e7067a00fa020c029001a00cc7578007121a242c47b867d0cbe) (q (ReplayFast.packedGroup 4 0x400d800c8003002400080070052177400d8fc08013001c3388009044a2f7c0094009801e002c8598008801f001c06d813b22264afc004c657020a01dc0424003800e00545ef8009001e0044338800b25960a1c0018657020a047400e802f08c2010a00ac0092586002a004c00900230084003801b002900260058011000e002400b801d8df60cd427e4009802e001c006801505ce00940038008802f001c0088017001a000c00a40178016000c01984fc802711945c140099166003a002c02300260014371800909fa003408f890d001e00b402d94350fc2005a009c00912120014009805b12161cbc02c4013801200b40fb8005121a1af40098907046a06fc97483b9007e239c2eb92e31215004e002803b12150026485800b1d5e001400586e3121a01b400b88251d861f843888073120a047ca018301001a243c27f8013003d00160058917121a001495b8021009e0022002c917176a03f448b890b11da193c02080210002234c00c8005009e41946f888130de613c47818e2f120e047c45c4017801e4214797808080030004005401582760032008c105001500060108000801b4674005800f00224c0c00a91490b7a195c554800d0d7a0a1c04290af00d2051401882570162006402882ac802300740084015805235f2008c03f1fbd) (ReplayFast.packedGroup 0 0xa000c00c80070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30245 : (runProg 6 (evenMask 217) (s30245,get4 s30245 0) p30245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h32 h47 h64 h74 h78 h90 h91 h96 h106 h109 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s30245 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3840,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1067 117),(R Z5278 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1984,Z6544,Z1984,Z1984⟩,⟨(R u120 Z2903 120),(R Z7805 u47 47),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z251,(R (R (R Z4440 u32 32) u96 96) u109 109),Z251,Z251⟩,⟨Z1235,(R (R Z5606 u32 32) u96 96),Z1235,Z1235⟩,⟨(R Z2215 u47 47),Z6760,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3072⟩,⟨⟨(R u91 Z538 91),(R Z4823 u78 78),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1500,Z5962,Z1500,Z1500⟩,⟨Z2465,Z7018,Z2465,Z2465⟩,Z3291⟩,⟨⟨(R u16 Z771 16),(R Z4994 u109 109),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1808,Z6278,Z1808,Z1808⟩,⟨(R u53 Z2726 53),(R Z7509 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3591⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3880,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1108,(R (R (R (R Z5344 u32 32) u90 90) u96 96) u109 109),Z1108,Z1108⟩,⟨Z2025,(R Z6566 u64 64),Z2025,Z2025⟩,⟨(R u57 Z2928 57),(R (R Z7850 u47 47) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z316,(R Z4528 u112 112),Z316,Z316⟩,⟨(R u91 Z1372 91),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2239,Z6823,Z2239,Z2239⟩,Z3098⟩,⟨⟨Z602,(R Z4846 u78 78),Z602,Z602⟩,⟨(R (R Z1551 u78 78) u90 90),Z6022,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2580,(R Z7187 u64 64),Z2580,Z2580⟩,Z3359⟩,⟨⟨(R Z913 u66 66),Z5056,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u4 Z1838 4),Z6386,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2747 117),Z7633,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4024 u78 78) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1129,(R (R Z5509 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u120 Z2066 120),Z6634,(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z347 4),(R (R Z4735 u78 78) u90 90),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1392 91),(R Z5687 u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2276,(R Z6873 u64 64),Z2276,Z2276⟩,Z3175⟩,⟨⟨(R Z651 u109 109),(R (R Z4881 u78 78) u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u91 Z1598 91),(R Z6090 u47 47),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2647,(R Z7275 u47 47),Z2647,Z2647⟩,Z3441⟩,⟨⟨(R u4 Z976 4),(R (R Z5122 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1900 117),Z6442,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2784 117),(R (R Z7686 u47 47) u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4220,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1174,Z5574,Z1174,Z1174⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z6688 u64 64),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z424 65),(R Z4765 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1473,(R (R Z5817 u109 109) u112 112),Z1473,Z1473⟩,⟨Z2357,(R Z6929 u47 47),Z2357,Z2357⟩,Z3209⟩,⟨⟨Z716,(R Z4903 u78 78),Z716,Z716⟩,⟨(R Z1738 u42 42),Z6218,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2691 u56 56),Z7358,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3530⟩,⟨⟨(R u68 Z1013 68),Z5226,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1952,Z6502,Z1952,Z1952⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7753 u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3860,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1087,(R (R Z5285 u109 109) u112 112),Z1087,Z1087⟩,⟨Z2005,Z6549,Z2005,Z2005⟩,⟨(R u120 Z2907 120),(R Z7812 u47 47),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z270,(R (R Z4448 u32 32) u96 96),Z270,Z270⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5619 u32 32) u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2222,Z6769,Z2222,Z2222⟩,Z3083⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1508,Z5982,Z1508,Z1508⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z7030 u64 64),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R (R u16 Z783 16) u32 32),(R Z5022 u112 112),(R (R u16 Z783 16) u32 32),(R (R u16 Z783 16) u32 32)⟩,⟨Z1816,Z6286,Z1816,Z1816⟩,⟨(R u53 Z2732 53),(R Z7528 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3596⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,⟨Z1116,(R (R (R Z5349 u32 32) u90 90) u96 96),Z1116,Z1116⟩,⟨Z2029,(R Z6590 u47 47),Z2029,Z2029⟩,(R u121 Z2932 121)⟩,⟨⟨Z328,Z4604,Z328,Z328⟩,⟨(R u91 Z1376 91),(R (R Z5638 u32 32) u96 96),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2247,Z6842,Z2247,Z2247⟩,Z3102⟩,⟨⟨Z607,(R Z4853 u78 78),Z607,Z607⟩,⟨Z1568,Z6038,Z1568,Z1568⟩,⟨Z2601,Z7248,Z2601,Z2601⟩,Z3382⟩,⟨⟨Z917,(R Z5079 u90 90),Z917,Z917⟩,⟨(R u68 Z1854 68),Z6402,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),Z7647,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4032 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1146,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1146,Z1146⟩,⟨Z2083,(R Z6650 u64 64),Z2083,Z2083⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z361 68),(R Z4745 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5725 u109 109) u112 112),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2293 u112 112),(R Z6878 u47 47),(R Z2293 u112 112),(R Z2293 u112 112)⟩,(R Z3182 u64 64)⟩,⟨⟨Z661,(R (R Z4886 u78 78) u112 112),Z661,Z661⟩,⟨(R u1 Z1663 1),Z6170,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,(R Z7287 u47 47),Z2660,Z2660⟩,Z3470⟩,⟨⟨(R u4 Z984 4),(R Z5131 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1913 117),Z6454,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2788 117),Z7693,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4372 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1181,(R (R (R Z5590 u32 32) u96 96) u109 109),Z1181,Z1181⟩,⟨(R u106 (R u74 Z2177 74) 106),(R Z6698 u64 64),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4777 u78 78) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1478,(R Z5823 u109 109),Z1478,Z1478⟩,⟨Z2364,Z6978,Z2364,Z2364⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z746,(R (R Z4966 u32 32) u96 96),Z746,Z746⟩,⟨(R u106 Z1752 106),Z6238,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u120 Z2697 120),Z7364,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3540⟩,⟨⟨Z1023,(R (R Z5236 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1961,Z6518,Z1961,Z1961⟩,⟨(R u117 Z2846 117),(R Z7758 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1097,Z5310,Z1097,Z1097⟩,⟨Z2012,Z6554,Z2012,Z2012⟩,⟨(R u120 Z2911 120),Z7835,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),(R (R Z4459 u32 32) u96 96),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1289,(R (R Z5624 u32 32) u96 96),Z1289,Z1289⟩,⟨Z2228,(R Z6776 u47 47),Z2228,Z2228⟩,Z3089⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1518,Z5992,Z1518,Z1518⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7036 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3331⟩,⟨⟨(R u65 Z843 65),(R Z5034 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1825 4),Z6358,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2738 117),(R Z7577 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3976 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1120,(R (R Z5383 u90 90) u112 112),Z1120,Z1120⟩,⟨Z2039,Z6606,Z2039,Z2039⟩,(R u121 Z2936 121)⟩,⟨⟨Z333,(R Z4648 u109 109),Z333,Z333⟩,⟨(R u91 Z1381 91),(R (R Z5645 u32 32) u96 96),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2261,Z6846,Z2261,Z2261⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z619,(R Z4870 u78 78),Z619,Z619⟩,⟨(R u91 Z1590 91),Z6058,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2610,(R Z7254 u47 47),Z2610,Z2610⟩,Z3388⟩,⟨⟨(R u91 Z948 91),(R Z5108 u112 112),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1862 68),Z6412,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2760 53),(R Z7659 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4069 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1160,(R (R Z5519 u32 32) u96 96),Z1160,Z1160⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6662 u47 47),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z373 68),(R Z4754 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1430 91),Z5750,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2319 u47 47),Z6901,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3198⟩,⟨⟨(R Z677 u10 10),(R Z4891 u78 78),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R u65 Z1700 65),Z6190,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,Z7327,Z2666,Z2666⟩,Z3488⟩,⟨⟨(R u4 Z990 4),(R (R Z5165 u109 109) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1931,Z6474,Z1931,Z1931⟩,⟨(R u53 Z2818 53),(R Z7722 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4425 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5595 u32 32) u96 96),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u106 (R u74 Z2182 74) 106),(R (R Z6708 u47 47) u64 64),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z514 u27 27),(R (R Z4790 u78 78) u90 90),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1485,(R Z5837 u109 109),Z1485,Z1485⟩,⟨Z2444,Z6995,Z2444,Z2444⟩,Z3245⟩,⟨⟨Z750,(R (R Z4982 u32 32) u96 96),Z750,Z750⟩,⟨Z1773,Z6253,Z1773,Z1773⟩,⟨(R u120 Z2705 120),Z7384,(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3550⟩,⟨⟨(R u53 Z1038 53),(R (R Z5241 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1968,(R Z6532 u64 64),Z1968,Z1968⟩,⟨(R u120 Z2893 120),(R Z7763 u47 47),(R u120 Z2893 120),(R u120 Z2893 120)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1102,(R Z5339 u90 90),Z1102,Z1102⟩,⟨Z2021,Z6561,Z2021,Z2021⟩,⟨(R u57 Z2918 57),(R Z7843 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z303,(R (R Z4468 u32 32) u96 96),Z303,Z303⟩,⟨(R Z1313 u10 10),(R (R (R Z5629 u32 32) u96 96) u109 109),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2235,(R Z6803 u47 47),Z2235,Z2235⟩,Z3093⟩,⟨⟨(R u74 (R u68 Z586 68) 74),(R (R Z4841 u78 78) u109 109),(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z6006,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7182,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3352⟩,⟨⟨Z869,Z5042,Z869,Z869⟩,⟨(R u4 Z1833 4),Z6370,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),Z7592,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4003 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1125,(R (R Z5398 u90 90) u112 112),Z1125,Z1125⟩,⟨(R Z2055 u56 56),Z6622,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z340 4),Z4683,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1388 91),(R (R Z5652 u32 32) u96 96),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2268 u42 42),(R Z6860 u47 47),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z4876 u78 78) u109 109) u112 112),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1594,Z6074,Z1594,Z1594⟩,⟨Z2634,Z7260,Z2634,Z2634⟩,Z3425⟩,⟨⟨(R u91 Z961 91),(R (R Z5118 u32 32) u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1871,Z6426,Z1871,Z1871⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7677 u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4120,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1164,(R Z5566 u112 112),Z1164,Z1164⟩,⟨(R u121 Z2125 121),Z6674,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4759 u78 78),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1469,(R Z5801 u112 112),Z1469,Z1469⟩,⟨Z2350,(R Z6914 u47 47),Z2350,Z2350⟩,Z3204⟩,⟨⟨(R u16 Z708 16),(R Z4896 u78 78),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1724,Z6202,Z1724,Z1724⟩,⟨Z2675,Z7354,Z2675,Z2675⟩,Z3501⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1942,(R Z6490 u64 64),Z1942,Z1942⟩,⟨(R u53 Z2822 53),Z7746,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3741⟩⟩,⟨⟨⟨Z228,(R (R Z4435 u32 32) u96 96),Z228,Z228⟩,⟨(R u120 Z1218 120),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2210 u47 47),Z6725,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z519 u27 27),(R Z4815 u78 78),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1496,(R Z5846 u112 112),Z1496,Z1496⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z7000 u64 64),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3259⟩,⟨⟨(R Z754 u80 80),(R (R Z4986 u32 32) u96 96),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1789,Z6262,Z1789,Z1789⟩,⟨Z2716,(R Z7392 u47 47),Z2716,Z2716⟩,Z3583⟩,⟨⟨(R u117 Z1059 117),(R (R Z5246 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1973,Z6537,Z1973,Z1973⟩,⟨(R u120 Z2899 120),(R Z7768 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1069 117),Z5280,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1998 u47 47),Z6545,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u120 Z2904 120),Z7806,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z254,(R (R (R Z4441 u32 32) u96 96) u112 112),Z254,Z254⟩,⟨(R u57 Z1242 57),(R (R Z5607 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2216,(R Z6763 u64 64),Z2216,Z2216⟩,(R Z3073 u64 64)⟩,⟨⟨Z541,(R Z4825 u78 78),Z541,Z541⟩,⟨Z1505,Z5966,Z1505,Z1505⟩,⟨(R u16 Z2467 16),(R Z7021 u64 64),(R u16 Z2467 16),(R u16 Z2467 16)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u16 Z773 16),Z5000,(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1813,Z6280,Z1813,Z1813⟩,⟨(R u53 Z2728 53),Z7510,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3881,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1110,(R (R (R (R Z5345 u32 32) u90 90) u96 96) u112 112),Z1110,Z1110⟩,⟨Z2026,(R Z6568 u64 64),Z2026,Z2026⟩,(R u57 Z2929 57)⟩,⟨⟨Z321,Z4552,Z321,Z321⟩,⟨(R u91 Z1373 91),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2240,Z6825,Z2240,Z2240⟩,Z3099⟩,⟨⟨Z603,(R Z4848 u78 78),Z603,Z603⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z6026 u64 64),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2581,(R Z7237 u64 64),Z2581,Z2581⟩,Z3372⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R (R Z5060 u32 32) u96 96),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R u68 Z1848 68),(R Z6390 u47 47),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),Z7641,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4027 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1135,(R (R Z5510 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u120 Z2068 120),Z6638,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R Z4737 u78 78),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u91 Z1393 91),(R Z5688 u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2278,Z6874,Z2278,Z2278⟩,(R Z3179 u64 64)⟩,⟨⟨(R u16 Z654 16),(R (R Z4882 u78 78) u109 109),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1599,Z6094,Z1599,Z1599⟩,⟨Z2649,(R Z7280 u47 47),Z2649,Z2649⟩,Z3451⟩,⟨⟨(R u4 Z978 4),(R (R Z5124 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1903 117),(R Z6448 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2785 117),(R Z7687 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4228 u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1177,Z5586,Z1177,Z1177⟩,⟨(R u106 Z2173 106),(R Z6690 u47 47),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z427 65),(R Z4766 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1474,(R (R Z5818 u109 109) u112 112),Z1474,Z1474⟩,⟨Z2358,(R Z6931 u64 64),Z2358,Z2358⟩,Z3211⟩,⟨⟨Z719,(R (R Z4908 u32 32) u96 96),Z719,Z719⟩,⟨(R u106 Z1743 106),(R Z6222 u47 47),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2692 u56 56),(R Z7359 u47 47),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3531⟩,⟨⟨(R u68 Z1015 68),(R Z5228 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1954,Z6506,Z1954,Z1954⟩,⟨(R u117 Z2843 117),Z7754,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,(R Z5296 u112 112),Z1088,Z1088⟩,⟨Z2007,Z6550,Z2007,Z2007⟩,⟨(R u120 Z2908 120),(R Z7827 u47 47),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),(R (R Z4449 u32 32) u96 96),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5620 u32 32) u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2223,Z6773,Z2223,Z2223⟩,Z3084⟩,⟨⟨(R u4 Z555 4),(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1509,Z5986,Z1509,Z1509⟩,⟨Z2507,(R Z7031 u47 47),Z2507,Z2507⟩,Z3317⟩,⟨⟨(R (R u16 Z784 16) u32 32),(R (R Z5029 u109 109) u112 112),(R (R u16 Z784 16) u32 32),(R (R u16 Z784 16) u32 32)⟩,⟨Z1817,(R Z6290 u64 64),Z1817,Z1817⟩,⟨(R u53 Z2735 53),(R Z7530 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3611⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3885,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1117,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1117,Z1117⟩,⟨Z2030,(R Z6598 u64 64),Z2030,Z2030⟩,(R u121 Z2933 121)⟩,⟨⟨Z329,Z4612,Z329,Z329⟩,⟨(R u91 Z1377 91),(R (R Z5640 u32 32) u96 96),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2248,Z6843,Z2248,Z2248⟩,Z3103⟩,⟨⟨Z608,(R Z4854 u78 78),Z608,Z608⟩,⟨Z1569,Z6046,Z1569,Z1569⟩,⟨Z2602,Z7251,Z2602,Z2602⟩,Z3384⟩,⟨⟨(R Z938 u27 27),(R (R Z5081 u90 90) u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1857 68),Z6406,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2752 117),Z7648,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4039 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1152,(R (R Z5515 u32 32) u96 96),Z1152,Z1152⟩,⟨(R u57 Z2095 57),(R Z6652 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z366 68),(R Z4746 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1417 u27 27) u32 32),(R Z5732 u112 112),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2313,Z6879,Z2313,Z2313⟩,Z3183⟩,⟨⟨(R u16 Z666 16),(R (R Z4887 u78 78) u112 112),(R u16 Z666 16),(R u16 Z666 16)⟩,⟨(R u65 Z1689 65),Z6178,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2661,(R Z7289 u64 64),Z2661,Z2661⟩,Z3471⟩,⟨⟨(R u4 Z986 4),(R Z5141 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1919 u109 109),Z6462,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2789 117),(R Z7694 u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4396 u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1182,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1182,Z1182⟩,⟨(R u106 (R u74 Z2178 74) 106),(R Z6700 u64 64),(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u106 (R u74 Z470 74) 106),(R Z4781 u78 78),(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨Z1479,(R Z5825 u109 109),Z1479,Z1479⟩,⟨Z2368,(R Z6981 u64 64),Z2368,Z2368⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z747,(R Z4972 u112 112),Z747,Z747⟩,⟨(R u106 Z1755 106),Z6242,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u120 Z2699 120),Z7365,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3546⟩,⟨⟨(R u53 Z1027 53),(R (R Z5238 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1963,(R Z6522 u47 47),Z1963,Z1963⟩,⟨(R u117 Z2847 117),Z7759,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1098,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1098,Z1098⟩,⟨Z2014,Z6556,Z2014,Z2014⟩,⟨(R u57 Z2914 57),(R Z7836 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),(R (R Z4461 u32 32) u96 96),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1299,(R (R (R (R Z5625 u32 32) u96 96) u109 109) u112 112),Z1299,Z1299⟩,⟨Z2230,(R Z6778 u64 64),Z2230,Z2230⟩,Z3090⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨Z1519,Z5994,Z1519,Z1519⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7178,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3337⟩,⟨⟨(R u65 Z845 65),(R Z5035 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1827 4),Z6361,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2739 117),Z7578,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1122,(R Z5388 u90 90),Z1122,Z1122⟩,⟨Z2045,Z6610,Z2045,Z2045⟩,(R u121 Z2937 121)⟩,⟨⟨Z334,(R Z4656 u112 112),Z334,Z334⟩,⟨(R u91 Z1384 91),(R (R Z5646 u32 32) u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2264 u42 42),(R Z6847 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z621,(R Z4871 u78 78),Z621,Z621⟩,⟨(R u91 Z1591 91),Z6061,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2611,Z7255,Z2611,Z2611⟩,Z3390⟩,⟨⟨(R u91 Z954 91),Z5113,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1863 68),Z6414,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2761 53),Z7662,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4071 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1161,(R (R Z5520 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6666,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R Z5789 u109 109) u112 112),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2320,Z6904,Z2320,Z2320⟩,Z3199⟩,⟨⟨Z705,(R Z4892 u78 78),Z705,Z705⟩,⟨(R u65 Z1703 65),Z6193,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2668,Z7333,Z2668,Z2668⟩,Z3495⟩,⟨⟨(R u68 Z999 68),(R Z5173 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1935,Z6478,Z1935,Z1935⟩,⟨(R u53 Z2819 53),(R Z7726 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4427 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1209,(R (R Z5596 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u106 Z2183 106),(R Z6710 u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u121 Z3036 121)⟩,⟨⟨Z515,(R (R (R Z4791 u78 78) u90 90) u109 109),Z515,Z515⟩,⟨Z1487,(R Z5838 u112 112),Z1487,Z1487⟩,⟨Z2445,Z6996,Z2445,Z2445⟩,Z3247⟩,⟨⟨Z751,(R (R (R Z4983 u32 32) u96 96) u109 109),Z751,Z751⟩,⟨Z1782,Z6254,Z1782,Z1782⟩,⟨Z2706,(R Z7387 u64 64),Z2706,Z2706⟩,Z3566⟩,⟨⟨(R u117 Z1053 117),(R (R Z5242 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1969,Z6533,Z1969,Z1969⟩,⟨(R u120 Z2894 120),Z7764,(R u120 Z2894 120),(R u120 Z2894 120)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1104,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1104,Z1104⟩,⟨Z2022,Z6562,Z2022,Z2022⟩,⟨(R u57 Z2921 57),(R Z7845 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z304,(R Z4487 u112 112),Z304,Z304⟩,⟨(R Z1314 u10 10),(R (R (R Z5630 u32 32) u96 96) u109 109),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2236,(R Z6805 u64 64),Z2236,Z2236⟩,Z3095⟩,⟨⟨(R u74 (R u68 Z587 68) 74),(R (R Z4842 u78 78) u112 112),(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6010,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7183,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3353⟩,⟨⟨Z882,Z5046,Z882,Z882⟩,⟨(R u4 Z1834 4),Z6374,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2743 117),(R Z7596 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4004 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1126,(R (R Z5401 u90 90) u112 112),Z1126,Z1126⟩,⟨(R Z2056 u56 56),(R Z6626 u64 64),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u4 Z341 4),Z4704,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1389 91),(R Z5656 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u106 Z2270 106),Z6869,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4877 u78 78) u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1595,Z6078,Z1595,Z1595⟩,⟨Z2635,Z7261,Z2635,Z2635⟩,Z3427⟩,⟨⟨Z966,(R (R (R Z5119 u32 32) u96 96) u109 109),Z966,Z966⟩,⟨(R u53 Z1874 53),Z6430,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7681 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),(R (R Z4140 u32 32) u96 96),(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨Z1165,(R Z5570 u112 112),Z1165,Z1165⟩,⟨(R u106 Z2163 106),(R Z6678 u47 47),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4760 u78 78) u109 109),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1470,Z5808,Z1470,Z1470⟩,⟨Z2351,(R Z6916 u64 64),Z2351,Z2351⟩,Z3205⟩,⟨⟨(R u16 Z710 16),(R Z4897 u78 78),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R Z1734 u42 42),Z6206,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2681,Z7355,Z2681,Z2681⟩,Z3503⟩,⟨⟨(R u68 Z1008 68),(R (R Z5201 u90 90) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1945,(R Z6492 u64 64),Z1945,Z1945⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7747 u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z3756⟩⟩,⟨⟨⟨Z248,(R (R Z4436 u32 32) u96 96),Z248,Z248⟩,⟨(R u120 Z1221 120),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2212 u47 47),Z6727,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z525 91),(R (R Z4818 u78 78) u109 109),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1497,Z5866,Z1497,Z1497⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z7006 u47 47),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3260⟩,⟨⟨(R Z755 u80 80),(R (R Z4988 u32 32) u96 96),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1802,Z6266,Z1802,Z1802⟩,⟨(R u53 Z2721 53),(R Z7394 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3585⟩,⟨⟨(R u117 Z1062 117),(R Z5250 u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1974,Z6538,Z1974,Z1974⟩,⟨(R u120 Z2900 120),(R Z7791 u47 47),(R u120 Z2900 120),(R u120 Z2900 120)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1070,Z5282,Z1070,Z1070⟩,⟨(R Z2001 u47 47),Z6546,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u120 Z2905 120),Z7810,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z258,(R (R (R Z4444 u32 32) u96 96) u112 112),Z258,Z258⟩,⟨(R u57 Z1244 57),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2220,Z6767,Z2220,Z2220⟩,(R Z3074 u64 64)⟩,⟨⟨Z546,(R (R (R Z4826 u32 32) u78 78) u96 96),Z546,Z546⟩,⟨Z1506,Z5974,Z1506,Z1506⟩,⟨(R u16 Z2469 16),(R Z7026 u64 64),(R u16 Z2469 16),(R u16 Z2469 16)⟩,(R u120 Z3295 120)⟩,⟨⟨(R (R u16 Z779 16) u32 32),Z5001,(R (R u16 Z779 16) u32 32),(R (R u16 Z779 16) u32 32)⟩,⟨Z1814,(R Z6282 u47 47),Z1814,Z1814⟩,⟨(R u53 Z2729 53),(R Z7511 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3882,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1113,(R (R (R Z5346 u32 32) u90 90) u96 96),Z1113,Z1113⟩,⟨Z2027,Z6570,Z2027,Z2027⟩,(R u121 Z2930 121)⟩,⟨⟨Z322,(R Z4596 u112 112),Z322,Z322⟩,⟨(R u91 Z1374 91),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2241,(R Z6826 u47 47),Z2241,Z2241⟩,Z3100⟩,⟨⟨Z605,(R Z4850 u78 78),Z605,Z605⟩,⟨Z1553,(R Z6028 u64 64),Z1553,Z1553⟩,⟨Z2582,Z7238,Z2582,Z2582⟩,Z3373⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R Z5074 u90 90),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u68 Z1851 68),Z6394,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2749 117),(R Z7642 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4028 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1137,(R (R Z5512 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u120 Z2072 120),(R Z6642 u47 47),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z2946⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1394,(R Z5691 u112 112),Z1394,Z1394⟩,⟨(R u106 Z2282 106),(R Z6875 u47 47),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u16 Z655 16),(R (R Z4883 u78 78) u112 112),(R u16 Z655 16),(R u16 Z655 16)⟩,⟨(R Z1603 u96 96),(R Z6098 u64 64),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2658,(R Z7282 u64 64),Z2658,Z2658⟩,Z3458⟩,⟨⟨(R u4 Z980 4),(R (R Z5125 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),Z6450,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2786 117),Z7691,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z4261 u32 32) u90 90) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1178,(R (R Z5587 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u106 (R u74 Z2175 74) 106),(R Z6692 u47 47),(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z428 65),(R Z4767 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1475,(R (R Z5821 u109 109) u112 112),Z1475,Z1475⟩,⟨Z2362,(R Z6958 u64 64),Z2362,Z2362⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z744,(R (R Z4924 u32 32) u96 96),Z744,Z744⟩,⟨(R u106 Z1746 106),Z6226,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u120 Z2693 120),Z7360,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3533⟩,⟨⟨(R u68 Z1016 68),Z5232,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1957,Z6510,Z1957,Z1957⟩,⟨(R u117 Z2844 117),Z7755,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1090,Z5304,Z1090,Z1090⟩,⟨Z2008,Z6552,Z2008,Z2008⟩,⟨(R u120 Z2909 120),(R Z7829 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),(R (R Z4452 u32 32) u96 96),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨(R u121 Z1279 121),(R (R Z5622 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z6774,Z2224,Z2224⟩,Z3085⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1510,Z5989,Z1510,Z1510⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7033 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3319⟩,⟨⟨(R u1 Z814 1),(R Z5030 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,Z6350,Z1818,Z1818⟩,⟨(R u53 Z2736 53),Z7567,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3886,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1118,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1118,Z1118⟩,⟨Z2032,(R Z6600 u64 64),Z2032,Z2032⟩,(R u121 Z2934 121)⟩,⟨⟨Z330,(R (R Z4624 u109 109) u112 112),Z330,Z330⟩,⟨(R u91 Z1378 91),(R (R Z5642 u32 32) u96 96),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2249,Z6844,Z2249,Z2249⟩,Z3104⟩,⟨⟨Z609,(R Z4856 u78 78),Z609,Z609⟩,⟨Z1573,Z6050,Z1573,Z1573⟩,⟨Z2607,Z7252,Z2607,Z2607⟩,Z3385⟩,⟨⟨Z940,(R Z5086 u90 90),Z940,Z940⟩,⟨(R u68 Z1859 68),Z6409,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),(R Z7649 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3679⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4040 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1157,(R (R Z5516 u32 32) u96 96),Z1157,Z1157⟩,⟨(R u57 Z2097 57),Z6654,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z367 68),(R Z4748 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5736 u112 112),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2316 u47 47),(R Z6880 u64 64),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3196⟩,⟨⟨(R u16 Z667 16),(R (R Z4888 u78 78) u112 112),(R u16 Z667 16),(R u16 Z667 16)⟩,⟨(R u65 Z1692 65),Z6182,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2662,(R (R Z7291 u47 47) u64 64),Z2662,Z2662⟩,Z3472⟩,⟨⟨(R u4 Z987 4),(R Z5158 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1924,Z6466,Z1924,Z1924⟩,⟨Z2806,Z7695,Z2806,Z2806⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4421 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1203 u32 32),(R (R Z5592 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z6702 u47 47),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,(R u121 Z3027 121)⟩,⟨⟨(R (R (R u74 (R Z487 u66 66) 74) u78 78) u90 90),(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),(R (R (R u74 (R Z487 u66 66) 74) u78 78) u90 90),(R (R (R u74 (R Z487 u66 66) 74) u78 78) u90 90)⟩,⟨Z1481,(R Z5829 u109 109),Z1481,Z1481⟩,⟨(R u106 Z2391 106),Z6982,(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R Z3237 u47 47)⟩,⟨⟨Z748,(R (R Z4979 u32 32) u96 96),Z748,Z748⟩,⟨(R Z1761 u66 66),Z6246,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u120 Z2703 120),Z7366,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3547⟩,⟨⟨(R u53 Z1030 53),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1965,Z6526,Z1965,Z1965⟩,⟨(R u117 Z2848 117),(R Z7760 u47 47),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1100,(R (R Z5333 u90 90) u112 112),Z1100,Z1100⟩,⟨Z2016,(R Z6557 u47 47),Z2016,Z2016⟩,⟨(R u57 Z2916 57),(R Z7837 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z281,(R (R Z4465 u32 32) u96 96),Z281,Z281⟩,⟨(R Z1309 u10 10),(R (R (R Z5626 u32 32) u96 96) u109 109),(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨Z2232,Z6796,Z2232,Z2232⟩,Z3091⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1520,Z5998,Z1520,Z1520⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7179,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3341⟩,⟨⟨Z859,(R Z5036 u112 112),Z859,Z859⟩,⟨(R u4 Z1828 4),Z6362,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),Z7586,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1123,(R (R (R Z5390 u90 90) u109 109) u112 112),Z1123,Z1123⟩,⟨Z2052,Z6614,Z2052,Z2052⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z335 4),(R Z4668 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1386 91),(R (R Z5650 u32 32) u96 96),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2266 u42 42),Z6852,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z637,(R Z4873 u78 78),Z637,Z637⟩,⟨(R u91 Z1592 91),Z6062,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2613,(R Z7256 u64 64),Z2613,Z2613⟩,Z3422⟩,⟨⟨Z956,Z5114,Z956,Z956⟩,⟨(R u68 Z1864 68),Z6418,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2762 53),(R Z7666 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4072 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1162,(R Z5552 u112 112),Z1162,Z1162⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6670 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 Z2974 121)⟩,⟨⟨Z387,(R Z4756 u78 78),Z387,Z387⟩,⟨Z1447,(R Z5797 u112 112),Z1447,Z1447⟩,⟨(R Z2321 u47 47),Z6907,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3200⟩,⟨⟨(R u16 Z706 16),(R Z4893 u78 78),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1706,Z6194,Z1706,Z1706⟩,⟨Z2669,(R Z7342 u64 64),Z2669,Z2669⟩,Z3498⟩,⟨⟨(R u68 Z1002 68),(R Z5176 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1937,(R Z6482 u47 47),Z1937,Z1937⟩,⟨(R u53 Z2820 53),(R Z7740 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z4428 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u120 Z1212 120),(R (R Z5597 u32 32) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2189,(R Z6712 u64 64),Z2189,Z2189⟩,(R u121 Z3037 121)⟩,⟨⟨(R Z517 u27 27),(R (R (R Z4792 u78 78) u90 90) u112 112),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1490,(R Z5841 u112 112),Z1490,Z1490⟩,⟨Z2446,Z6997,Z2446,Z2446⟩,Z3256⟩,⟨⟨(R Z752 u80 80),(R (R (R Z4984 u32 32) u96 96) u112 112),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1787,Z6256,Z1787,Z1787⟩,⟨(R u120 Z2709 120),Z7388,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3568⟩,⟨⟨(R u117 Z1056 117),(R (R Z5244 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1970,Z6534,Z1970,Z1970⟩,⟨(R u120 Z2895 120),(R Z7765 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1105,Z1105⟩,⟨Z2023,Z6564,Z2023,Z2023⟩,⟨(R u57 Z2922 57),(R (R Z7847 u47 47) u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z310,(R Z4488 u112 112),Z310,Z310⟩,⟨(R u91 Z1368 91),(R (R (R Z5631 u32 32) u96 96) u109 109),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2237,Z6813,Z2237,Z2237⟩,Z3096⟩,⟨⟨(R u68 Z592 68),(R Z4843 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z6014,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2560,Z7184,Z2560,Z2560⟩,Z3355⟩,⟨⟨Z887,Z5049,Z887,Z887⟩,⟨(R u4 Z1836 4),Z6378,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),(R Z7622 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4016 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1127,(R Z5405 u90 90),Z1127,Z1127⟩,⟨(R u120 Z2059 120),(R Z6628 u64 64),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4733 u78 78),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u91 Z1390 91),(R (R Z5680 u109 109) u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u106 Z2271 106),Z6870,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4878 u78 78) u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u91 Z1596 91),Z6082,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2639,(R Z7262 u47 47),Z2639,Z2639⟩,Z3428⟩,⟨⟨Z970,(R (R (R Z5120 u32 32) u96 96) u112 112),Z970,Z970⟩,⟨(R u53 Z1879 53),Z6434,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7682 u47 47),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3694⟩⟩,⟨⟨⟨Z175,(R Z4164 u112 112),Z175,Z175⟩,⟨Z1167,(R Z5571 u112 112),Z1167,Z1167⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6682,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4761 u78 78) u112 112),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1471,Z5809,Z1471,Z1471⟩,⟨Z2352,Z6922,Z2352,Z2352⟩,Z3206⟩,⟨⟨(R u16 Z711 16),(R Z4901 u78 78),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1735,Z6210,Z1735,Z1735⟩,⟨(R Z2689 u56 56),Z7356,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3505⟩,⟨⟨(R u68 Z1010 68),(R (R Z5222 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1948,Z6493,Z1948,Z1948⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7750,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,Z3758⟩⟩,⟨⟨⟨Z249,(R (R (R Z4437 u32 32) u96 96) u109 109),Z249,Z249⟩,⟨(R u120 Z1224 120),(R (R Z5603 u32 32) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2213,Z6748,Z2213,Z2213⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z531 91),(R (R Z4819 u78 78) u112 112),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1498,Z5914,Z1498,Z1498⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z7008 u64 64),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3261⟩,⟨⟨(R Z756 u80 80),(R (R Z4989 u32 32) u96 96),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1803,Z6270,Z1803,Z1803⟩,⟨(R u53 Z2724 53),(R (R Z7396 u47 47) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3586⟩,⟨⟨(R u117 Z1064 117),(R Z5251 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1975,Z6541,Z1975,Z1975⟩,⟨(R u120 Z2901 120),(R (R Z7795 u47 47) u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3859,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1076,Z5283,Z1076,Z1076⟩,⟨(R Z2003 u47 47),Z6548,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u120 Z2906 120),(R Z7811 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z264,(R (R Z4445 u32 32) u96 96),Z264,Z264⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2221,Z6768,Z2221,Z2221⟩,(R Z3075 u64 64)⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1507,Z5978,Z1507,Z1507⟩,⟨(R u16 Z2472 16),Z7027,(R u16 Z2472 16),(R u16 Z2472 16)⟩,(R u120 Z3301 120)⟩,⟨⟨(R u16 Z780 16),(R Z5005 u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1815,(R Z6284 u47 47),Z1815,Z1815⟩,⟨(R u53 Z2731 53),Z7520,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3883,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1114,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1114,Z1114⟩,⟨Z2028,Z6582,Z2028,Z2028⟩,(R u121 Z2931 121)⟩,⟨⟨Z327,Z4600,Z327,Z327⟩,⟨(R u91 Z1375 91),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2242,(R Z6828 u64 64),Z2242,Z2242⟩,Z3101⟩,⟨⟨Z606,(R (R Z4851 u78 78) u109 109),Z606,Z606⟩,⟨Z1567,Z6034,Z1567,Z1567⟩,⟨Z2585,Z7244,Z2585,Z2585⟩,Z3375⟩,⟨⟨(R (R Z916 u66 66) u90 90),(R (R (R Z5075 u32 32) u90 90) u96 96),(R (R Z916 u66 66) u90 90),(R (R Z916 u66 66) u90 90)⟩,⟨(R u68 Z1853 68),(R Z6398 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2750 117),Z7646,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4031 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1143,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1143,Z1143⟩,⟨(R Z2078 u112 112),Z6646,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z353 4),(R (R Z4744 u78 78) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1410,(R Z5718 u112 112),Z1410,Z1410⟩,⟨(R u106 Z2284 106),(R Z6877 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u16 Z656 16),(R (R Z4884 u78 78) u112 112),(R u16 Z656 16),(R u16 Z656 16)⟩,⟨Z1659,(R Z6100 u64 64),Z1659,Z1659⟩,⟨Z2659,(R Z7286 u64 64),Z2659,Z2659⟩,Z3469⟩,⟨⟨(R u4 Z982 4),(R (R Z5126 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1909 117),Z6453,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2787 117),Z7692,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z4264 u32 32) u90 90) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1179,(R (R Z5589 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u106 Z2176 106),Z6694,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1476,(R (R Z5822 u109 109) u112 112),Z1476,Z1476⟩,⟨Z2363,(R Z6970 u64 64),Z2363,Z2363⟩,(R Z3233 u64 64)⟩,⟨⟨Z745,(R (R (R Z4939 u32 32) u90 90) u96 96),Z745,Z745⟩,⟨(R u106 Z1749 106),(R Z6232 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2694,(R Z7361 u64 64),Z2694,Z2694⟩,Z3534⟩,⟨⟨Z1018,(R (R Z5235 u32 32) u96 96),Z1018,Z1018⟩,⟨Z1959,Z6514,Z1959,Z1959⟩,⟨(R u117 Z2845 117),(R Z7756 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1093,Z5305,Z1093,Z1093⟩,⟨Z2010,Z6553,Z2010,Z2010⟩,⟨(R u120 Z2910 120),(R Z7834 u47 47),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R Z277 u66 66),(R (R Z4457 u32 32) u96 96),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨(R u121 Z1280 121),(R (R Z5623 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2226,Z6775,Z2226,Z2226⟩,Z3086⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1517,Z5990,Z1517,Z1517⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7035 u47 47) u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3323⟩,⟨⟨(R u65 Z840 65),(R Z5031 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1822 4),Z6354,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),Z7576,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z3922 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1119,(R (R Z5356 u90 90) u112 112),Z1119,Z1119⟩,⟨Z2035,Z6602,Z2035,Z2035⟩,(R u121 Z2935 121)⟩,⟨⟨Z332,(R Z4644 u109 109),Z332,Z332⟩,⟨(R u91 Z1379 91),(R (R Z5644 u32 32) u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2259,(R Z6845 u47 47),Z2259,Z2259⟩,Z3105⟩,⟨⟨Z615,(R Z4858 u78 78),Z615,Z615⟩,⟨(R (R Z1574 u27 27) u32 32),Z6054,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2608,Z7253,Z2608,Z2608⟩,Z3386⟩,⟨⟨(R Z941 u27 27),(R (R Z5102 u32 32) u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1860 68),Z6410,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),(R Z7651 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3680⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4048 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1158,(R (R Z5518 u32 32) u96 96),Z1158,Z1158⟩,⟨(R u57 Z2100 57),Z6658,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z372 68),(R Z4750 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1429 91),Z5745,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2318 u47 47),(R (R Z6882 u47 47) u64 64),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3197⟩,⟨⟨(R u16 Z668 16),(R Z4889 u78 78),(R u16 Z668 16),(R u16 Z668 16)⟩,⟨(R u65 Z1698 65),Z6186,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z7310,Z2665,Z2665⟩,Z3475⟩,⟨⟨(R u4 Z989 4),Z5163,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1925,Z6470,Z1925,Z1925⟩,⟨(R u53 Z2817 53),(R Z7696 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4424 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5593 u32 32) u96 96),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u106 (R u74 Z2181 74) 106),(R (R Z6706 u47 47) u64 64),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,(R u121 Z3028 121)⟩,⟨⟨Z493,(R (R Z4787 u78 78) u90 90),Z493,Z493⟩,⟨Z1484,(R Z5831 u109 109),Z1484,Z1484⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z6991 u64 64),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3243⟩,⟨⟨Z749,(R (R Z4980 u32 32) u96 96),Z749,Z749⟩,⟨Z1765,Z6250,Z1765,Z1765⟩,⟨(R u120 Z2704 120),(R Z7367 u47 47),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3548⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1966,(R Z6530 u64 64),Z1966,Z1966⟩,⟨(R u120 Z2890 120),(R Z7762 u64 64),(R u120 Z2890 120),(R u120 Z2890 120)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1101,(R Z5338 u90 90),Z1101,Z1101⟩,⟨Z2018,(R Z6558 u47 47),Z2018,Z2018⟩,⟨(R u57 Z2917 57),(R Z7839 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z302,(R (R Z4467 u32 32) u96 96),Z302,Z302⟩,⟨Z1310,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1310,Z1310⟩,⟨Z2233,Z6798,Z2233,Z2233⟩,Z3092⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1535,Z6002,Z1535,Z1535⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7180,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3351⟩,⟨⟨Z864,(R Z5040 u112 112),Z864,Z864⟩,⟨(R u4 Z1831 4),Z6366,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),Z7591,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1124,(R (R Z5397 u90 90) u112 112),Z1124,Z1124⟩,⟨(R Z2053 u56 56),(R Z6618 u47 47),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z4672 u112 112),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R u91 Z1387 91),(R (R Z5651 u32 32) u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2267,(R Z6853 u47 47),Z2267,Z2267⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z639,(R Z4875 u78 78),Z639,Z639⟩,⟨Z1593,Z6070,Z1593,Z1593⟩,⟨Z2623,Z7259,Z2623,Z2623⟩,Z3424⟩,⟨⟨(R u91 Z958 91),(R (R Z5115 u32 32) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1865,Z6422,Z1865,Z1865⟩,⟨(R u53 Z2763 53),(R Z7672 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4096 u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1163,(R (R Z5559 u109 109) u112 112),Z1163,Z1163⟩,⟨(R u121 Z2123 121),(R Z6672 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u1 Z398 1),(R Z4757 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1450,(R Z5800 u112 112),Z1450,Z1450⟩,⟨Z2348,Z6908,Z2348,Z2348⟩,Z3203⟩,⟨⟨(R u16 Z707 16),(R Z4895 u78 78),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1712,Z6196,Z1712,Z1712⟩,⟨Z2670,Z7353,Z2670,Z2670⟩,Z3500⟩,⟨⟨(R u68 Z1004 68),Z5192,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1939,Z6486,Z1939,Z1939⟩,⟨(R u53 Z2821 53),Z7743,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3739⟩⟩,⟨⟨⟨Z225,(R (R Z4433 u32 32) u96 96),Z225,Z225⟩,⟨(R u120 Z1215 120),(R (R Z5599 u32 32) u96 96),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2198,Z6719,Z2198,Z2198⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z518 u27 27),(R (R (R Z4813 u32 32) u78 78) u96 96),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1495,(R Z5845 u112 112),Z1495,Z1495⟩,⟨Z2447,(R Z6998 u47 47),Z2447,Z2447⟩,Z3258⟩,⟨⟨(R Z753 u80 80),(R (R Z4985 u32 32) u96 96),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1788,Z6258,Z1788,Z1788⟩,⟨(R u120 Z2710 120),(R Z7391 u64 64),(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3570⟩,⟨⟨(R u117 Z1058 117),(R (R Z5245 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1971,Z6536,Z1971,Z1971⟩,⟨(R u120 Z2896 120),(R (R Z7767 u47 47) u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1107,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1107,Z1107⟩,⟨Z2024,(R Z6565 u64 64),Z2024,Z2024⟩,⟨(R u57 Z2926 57),(R Z7849 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z315,Z4520,Z315,Z315⟩,⟨(R u91 Z1370 91),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2238,Z6819,Z2238,Z2238⟩,Z3097⟩,⟨⟨Z599,(R Z4844 u78 78),Z599,Z599⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6018 u47 47),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2576,(R Z7185 u47 47),Z2576,Z2576⟩,Z3357⟩,⟨⟨(R (R Z911 u66 66) u90 90),Z5050,(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨(R u4 Z1837 4),Z6382,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),(R Z7626 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4023 u78 78) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1128,(R Z5417 u90 90),Z1128,Z1128⟩,⟨(R u120 Z2062 120),Z6630,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z346 4),(R Z4734 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1391 91),(R Z5685 u109 109),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u106 Z2272 106),(R Z6871 u47 47),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3158⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4880 u78 78) u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u91 Z1597 91),Z6086,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2646,(R Z7264 u64 64),Z2646,Z2646⟩,Z3430⟩,⟨⟨(R u4 Z973 4),(R (R Z5121 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1885 53),(R Z6438 u47 47),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7684 u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4204 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1169,Z5572,Z1169,Z1169⟩,⟨(R u106 Z2167 106),(R Z6686 u64 64),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4763 u78 78),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1472,Z5814,Z1472,Z1472⟩,⟨Z2356,Z6923,Z2356,Z2356⟩,Z3207⟩,⟨⟨(R u16 Z713 16),(R Z4902 u78 78),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R Z1736 u42 42),Z6214,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2690,Z7357,Z2690,Z2690⟩,Z3527⟩,⟨⟨(R u68 Z1012 68),Z5224,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1949,Z6494,Z1949,Z1949⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7751 u47 47),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,Z3759⟩⟩,⟨⟨⟨Z250,(R (R (R Z4439 u32 32) u96 96) u109 109),Z250,Z250⟩,⟨(R Z1229 u96 96),(R (R Z5605 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2214 u47 47),Z6754,(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3052⟩,⟨⟨(R u91 Z535 91),(R Z4820 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1499,Z5954,Z1499,Z1499⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z7015 u64 64),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3263⟩,⟨⟨(R u16 Z762 16),(R (R Z4990 u32 32) u96 96),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1805,Z6274,Z1805,Z1805⟩,⟨(R u53 Z2725 53),Z7501,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3589⟩,⟨⟨(R u117 Z1065 117),Z5266,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1977,Z6542,Z1977,Z1977⟩,⟨(R u120 Z2902 120),Z7803,(R u120 Z2902 120),(R u120 Z2902 120)⟩,Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30245 ok30245)
