import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s18927 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 8855473078959908634670) (lf 90119) (lf 90119)) (node (lf 16174686381) (lf 1022424878290599968) (lf 16174686381) (lf 16174686381)) (lf 107598678076771388835266596) (lf 3490133)) (node (node (lf 11610988683) (lf 1026922976333430842) (lf 11610988683) (lf 11610988683)) (node (lf 8338874188302428700867) (lf 6493920523659648335884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175177957) (lf 3539327)) (node (node (lf 12550627475) (lf 131956697071716) (lf 12550627475) (lf 12550627475)) (node (lf 132506252353681) (lf 5903651740395191353366) (lf 132506252353681) (lf 132506252353681)) (lf 8121131093) (lf 1106040)) (node (node (lf 1035923583015338118) (lf 1135033558257041510) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 122610379350227) (lf 104464745218086) (lf 122610379350227) (lf 122610379350227)) (lf 3293449) (lf 11543412780))) (node (node (node (lf 1335443) (lf 16107044916) (lf 1335443) (lf 1335443)) (node (lf 93091568025196665124454420) (lf 1022431475763118118) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 8781695141208057757862) (lf 3440993)) (node (node (lf 3288473613) (lf 9371954898024021098554) (lf 3288473613) (lf 3288473613)) (node (lf 127008023060679) (lf 7010438366023221690382) (lf 127008023060679) (lf 127008023060679)) (lf 7449731119) (lf 11678048302)) (node (node (lf 87971266199692) (lf 1008926169741606990) (lf 87971266199692) (lf 87971266199692)) (node (lf 14698569875) (lf 8117423158830949711894) (lf 14698569875) (lf 14698569875)) (lf 7986798679) (lf 138547391594574)) (node (node (lf 11745452195) (lf 15234859020) (lf 11745452195) (lf 11745452195)) (node (lf 16980353243) (lf 1044939574134423612) (lf 16980353243) (lf 16980353243)) (lf 3408159) (lf 8265105209906579554348))) (node (node (node (lf 581639) (lf 1080983764853276724) (lf 581639) (lf 581639)) (node (lf 1126004372998078618) (lf 118753900298300) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 131957033582792) (lf 3539307)) (node (node (lf 1543675923) (lf 17046683726) (lf 1543675923) (lf 1543675923)) (node (lf 14027399367) (lf 87970459942926) (lf 14027399367) (lf 14027399367)) (lf 132506789224625) (lf 9060384820)) (node (node (lf 1288063580033433614) (lf 1144039658134208596) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 122610110881991) (lf 7969849208440028119066) (lf 122610110881991) (lf 122610110881991)) (lf 2056411) (lf 1035953267547095140)) (node (node (lf 8707655931444491223180) (lf 1022399588717477908) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332555735073) (lf 14899724350) (lf 53332555735073) (lf 53332555735073)) (lf 3260721) (lf 8043618181331607306286))) (node (node (node (lf 1138699) (lf 117660227125306) (lf 1138699) (lf 1138699)) (node (lf 17114325179) (lf 1022435876628267088) (lf 17114325179) (lf 17114325179)) (lf 1941675) (lf 3506553)) (node (node (lf 10182981044251920580612) (lf 138552827412566) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14698504387) (lf 999913476015652878) (lf 14698504387) (lf 14698504387)) (lf 679987) (lf 1089620)) (node (node (lf 55528894341157) (lf 9371954915616207143002) (lf 55528894341157) (lf 55528894341157)) (node (lf 66526963769431) (lf 999917875270189088) (lf 66526963769431) (lf 66526963769431)) (lf 14093884496544902529086) (lf 8855220876281263800364)) (node (node (lf 105015105872015) (lf 1022431474689376278) (lf 105015105872015) (lf 105015105872015)) (node (lf 1013431976714764448) (lf 127557308317776) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3260741) (lf 1080959575597367342)))) (node (node (node (node (lf 286739) (lf 102260219002932) (lf 286739) (lf 286739)) (node (lf 3959857203) (lf 1022438072430329888) (lf 3959857203) (lf 3959857203)) (lf 9003074085041039229124) (lf 3490135)) (node (node (lf 5301985295) (lf 8043744288718243676218) (lf 5301985295) (lf 5301985295)) (node (lf 11953868501719538221060) (lf 90169349013516) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 15906676909) (lf 11543814188)) (node (node (lf 14698373275) (lf 131956831289446) (lf 14698373275) (lf 14698373275)) (node (lf 131956429430928) (lf 999883789738131478) (lf 131956429430928) (lf 131956429430928)) (lf 8389566517) (lf 16912539772)) (node (node (lf 3288670245) (lf 1022399588180606988) (lf 3288670245) (lf 3288670245)) (node (lf 9224371956933029675162) (lf 11811651632) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244301) (lf 125355869110316))) (node (node (node (lf 106501) (lf 123151745400884) (lf 106501) (lf 106501)) (node (lf 1564823) (lf 1022424879364341808) (lf 1564823) (lf 1564823)) (lf 62129454243941) (lf 3375461)) (node (node (lf 5436219409) (lf 9298239979323086733370) (lf 5436219409) (lf 5436219409)) (node (lf 8486466154191170060422) (lf 82472901722126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17114718439) (lf 981880385204600878)) (node (node (lf 120957017686156) (lf 1135030259721961550) (lf 120957017686156) (lf 120957017686156)) (node (lf 51133264076821) (lf 7969930271034297679894) (lf 51133264076821) (lf 51133264076821)) (lf 16577781975) (lf 126452763508820)) (node (node (lf 12550758539) (lf 1022405085873045518) (lf 12550758539) (lf 12550758539)) (node (lf 140202833862875) (lf 13959299132) (lf 140202833862875) (lf 140202833862875)) (lf 3277089) (lf 981879284820557868))) (node (node (node (lf 1630343) (lf 1035951066443415604) (lf 1630343) (lf 1630343)) (node (lf 33539064504365) (lf 1859644) (lf 33539064504365) (lf 33539064504365)) (lf 892971) (lf 3441009)) (node (node (lf 10403094675) (lf 15301640276) (lf 10403094675) (lf 10403094675)) (node (lf 14564270277) (lf 96766553096206) (lf 14564270277) (lf 14564270277)) (lf 1085498367919390896) (lf 8926462004)) (node (node (lf 1319057) (lf 1135039055815114836) (lf 1319057) (lf 1319057)) (node (lf 122609976631447) (lf 14899429402) (lf 122609976631447) (lf 122609976631447)) (lf 14020088513050675347516) (lf 1080989263955099748)) (node (node (lf 1433647) (lf 1022421578950361108) (lf 1433647) (lf 1433647)) (node (lf 1585320401323032608) (lf 14899773508) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3473717) (lf 11677630510))) (node (node (node (lf 5033271307) (lf 126456320278586) (lf 5033271307) (lf 5033271307)) (node (lf 12819325103) (lf 124809469689944) (lf 12819325103) (lf 12819325103)) (lf 1958059) (lf 3391869)) (node (node (lf 14429642899) (lf 126458467762266) (lf 14429642899) (lf 14429642899)) (node (lf 12322920481182758551622) (lf 999920073085517838) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 2007251) (lf 14630838362)) (node (node (lf 1026915284114751620) (lf 9298239996915272777818) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 103972048106303450790821912) (lf 14899478560) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 9408965512754617893054) (lf 981879282806980652)) (node (node (lf 8781505959783715651726) (lf 1044959918186889238) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 827491) (lf 14899970140) (lf 827491) (lf 827491)) (lf 3293511) (lf 1008901980485746734)))) (node (node (node (node (lf 1335429) (lf 1144016568389681204) (lf 1335429) (lf 1335429)) (node (lf 1532083) (lf 1022413883442593828) (lf 1532083) (lf 1532083)) (lf 9003074083391570215076) (lf 3440987)) (node (node (lf 95667176464518) (lf 8855419042361449857082) (lf 95667176464518) (lf 95667176464518)) (node (lf 1026930679425286276) (lf 114358605185036) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8523751535) (lf 1080958477495304236)) (node (node (lf 14832378011) (lf 16107110512) (lf 14832378011) (lf 14832378011)) (node (lf 6107619411) (lf 7969714098252183502870) (lf 6107619411) (lf 6107619411)) (lf 16980549861) (lf 17046757502)) (node (node (lf 3154485291) (lf 1022408384273760268) (lf 3154485291) (lf 3154485291)) (node (lf 1810525) (lf 108863462883376) (lf 1810525) (lf 1810525)) (lf 3162383) (lf 139649520484396))) (node (node (node (lf 1155205) (lf 125351037141044) (lf 1155205) (lf 1155205)) (node (lf 1531963) (lf 1022438073504071728) (lf 1531963) (lf 1531963)) (lf 66528037642341) (lf 3539301)) (node (node (lf 14026940559) (lf 688206) (lf 14026940559) (lf 14026940559)) (node (lf 5973286983) (lf 7969687072256372719630) (lf 5973286983) (lf 5973286983)) (lf 62129856913489) (lf 1135002772669693998)) (node (node (lf 2214780943) (lf 981902372551442516) (lf 2214780943) (lf 2214780943)) (node (lf 102762974726248130400632852) (lf 127553416003606) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1693419988264583272) (lf 1035945571099918422)) (node (node (lf 33538393350157) (lf 124804099702798) (lf 33538393350157) (lf 33538393350157)) (node (lf 123160269373654) (lf 15570108476) (lf 123160269373654) (lf 123160269373654)) (lf 3227943) (lf 9298167914032467279916))) (node (node (node (lf 598057) (lf 1035953265466703924) (lf 598057) (lf 598057)) (node (lf 1423171021246464044) (lf 1022435875420307518) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 811083) (lf 3391859)) (node (node (lf 12013723795) (lf 16912449620) (lf 12013723795) (lf 12013723795)) (node (lf 15638143177) (lf 9529950222) (lf 15638143177) (lf 15638143177)) (lf 958563) (lf 1026922978548154426)) (node (node (lf 2617548835) (lf 8486511197877514797142) (lf 2617548835) (lf 2617548835)) (node (lf 8191327264458147414166) (lf 10737909792) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 139105000128748) (lf 1080990363466727526)) (node (node (lf 34637770711055) (lf 1044959918052671508) (lf 34637770711055) (lf 34637770711055)) (node (lf 123710025212065) (lf 120959567364166) (lf 123710025212065) (lf 123710025212065)) (lf 3473723) (lf 125356003328046))) (node (node (node (lf 13624254603) (lf 139650460008506) (lf 13624254603) (lf 13624254603)) (node (lf 12819243169) (lf 14496522328) (lf 12819243169) (lf 12819243169)) (lf 9224444023323630321834) (lf 3506557)) (node (node (lf 5972893719) (lf 139652607492186) (lf 5972893719) (lf 5972893719)) (node (lf 1712209) (lf 5682272796012252938260) (lf 1712209) (lf 1712209)) (lf 2023603) (lf 15301927012)) (node (node (lf 56628003266595) (lf 8855473106447699329120) (lf 56628003266595) (lf 56628003266595)) (node (lf 123159866687688) (lf 855774093315112996) (lf 123159866687688) (lf 123159866687688)) (lf 3416479) (lf 102266124582956)) (node (node (lf 62125695688749) (lf 1022431474957811738) (lf 62125695688749) (lf 62125695688749)) (lf 1892579) (lf 3490127) (lf 8412697177994545545262)))) (node (node (node (node (lf 1597575) (lf 14630469684) (lf 1597575) (lf 1597575)) (node (lf 12550824083) (lf 1022435873675477028) (lf 12550824083) (lf 12550824083)) (lf 108203214782563847118798918) (lf 3244381)) (node (node (lf 2214731791) (lf 8412724206189379584058) (lf 2214731791) (lf 2214731791)) (node (lf 56630151028807) (lf 8559955861018387841038) (lf 56630151028807) (lf 56630151028807)) (lf 7449927759) (lf 1135001673023848492)) (node (node (lf 10805747853) (lf 17046683768) (lf 10805747853) (lf 10805747853)) (node (lf 14698602707) (lf 96767089967126) (lf 14698602707) (lf 14698602707)) (lf 8121147495) (lf 126452897726542)) (node (node (lf 3959775243) (lf 1022425976460066828) (lf 3959775243) (lf 3959775243)) (node (lf 68725987057749) (lf 14899609648) (lf 68725987057749) (lf 68725987057749)) (lf 3293461) (lf 981879282807242796))) (node (node (node (lf 1105927) (lf 1008923970718318644) (lf 1105927) (lf 1105927)) (node (lf 94905178124558541550600218) (lf 11812167728) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 132506789388489) (lf 3457383)) (node (node (lf 14027071633) (lf 15435874382) (lf 14027071633) (lf 14027071633)) (node (lf 5973352521) (lf 7231844330904412749838) (lf 5973352521) (lf 5973352521)) (lf 13577312605488510992432) (lf 1089588)) (node (node (lf 4228079639) (lf 119854821228628) (lf 4228079639) (lf 4228079639)) (node (lf 12618104419557713788998) (lf 999887088541499418) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 1007707) (lf 1008926172358901850)) (node (node (lf 90673421238057828838834188) (lf 1022438071222370318) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 139652943790294) (lf 999917877283455038) (lf 139652943790294) (lf 139652943790294)) (lf 3408175) (lf 837765192095268910))) (node (node (node (lf 1187973) (lf 1144046255204073524) (lf 1187973) (lf 1187973)) (node (lf 8523341883) (lf 1022438074980466758) (lf 8523341883) (lf 8523341883)) (lf 1958125) (lf 3408249)) (node (node (lf 1220629) (lf 125358687682646) (lf 1220629) (lf 1220629)) (node (lf 6107553867) (lf 104463134605326) (lf 6107553867) (lf 6107553867)) (lf 974931) (lf 102263642062906)) (node (node (lf 12013838499) (lf 8412724223781565628506) (lf 12013838499) (lf 12013838499)) (node (lf 9076798001593970114710) (lf 104464342564896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1720444884832141422) (lf 1135039056553410672)) (node (node (lf 97318524510351) (lf 1022407285433204758) (lf 97318524510351) (lf 97318524510351)) (node (lf 123709890961617) (lf 118761215164496) (lf 123709890961617) (lf 123709890961617)) (lf 3350935) (lf 139649654702126))) (node (node (node (lf 1155085) (lf 102262635085882) (lf 1155085) (lf 1155085)) (node (lf 5570617411) (lf 15571116136) (lf 5570617411) (lf 5570617411)) (lf 7584194605) (lf 3408255)) (node (node (lf 1269787) (lf 15033368672) (lf 1269787) (lf 1269787)) (node (lf 12396644407632502259728) (lf 9932603412) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 9224480056518695862450) (lf 16107233392)) (node (node (lf 11745419427) (lf 9298194966416557129828) (lf 11745419427) (lf 11745419427)) (node (lf 12765696388745191374874) (lf 114360215797796) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3178761) (lf 8855274919476792344620)) (node (node (lf 11216124826914660876304) (lf 1022407286104293408) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 59930430971973) (lf 3342673) (lf 9371927869829187059758))))) (node (node (node (node (node (lf 548871) (lf 9298239972726016966702) (lf 548871) (lf 548871)) (node (lf 16174686353) (lf 1022425977802244128) (lf 16174686353) (lf 16174686353)) (lf 134705812644005) (lf 3359063)) (node (node (lf 11611021453) (lf 1080966172667183162) (lf 11611021453) (lf 11611021453)) (node (lf 1613893) (lf 666609714691473420) (lf 1613893) (lf 1613893)) (lf 16980517101) (lf 783720902222528556)) (node (node (lf 14698111123) (lf 15301804132) (lf 14698111123) (lf 14698111123)) (node (lf 131956429430984) (lf 7010456384819777716246) (lf 131956429430984) (lf 131956429430984)) (lf 8121131061) (lf 16912449541)) (node (node (lf 2751782949) (lf 1135039055815180400) (lf 2751782949) (lf 2751782949)) (node (lf 122610379350171) (lf 108862791794726) (lf 122610379350171) (lf 122610379350171)) (lf 3326217) (lf 117659287601196))) (node (node (node (lf 1597587) (lf 983092) (lf 1597587) (lf 1597587)) (node (lf 1466535) (lf 1044959919260631078) (lf 1466535) (lf 1466535)) (lf 9076843046387410583718) (lf 3473761)) (node (node (lf 5435957261) (lf 8855464078357723643962) (lf 5435957261) (lf 5435957261)) (node (lf 127008023044291) (lf 7231799294908138962958) (lf 127008023044291) (lf 127008023044291)) (lf 16175194343) (lf 95666437734446)) (node (node (lf 120957017735316) (lf 1135026961187029070) (lf 120957017735316) (lf 120957017735316)) (node (lf 48933972369477) (lf 999903580947726358) (lf 48933972369477) (lf 48933972369477)) (lf 17114783975) (lf 138547525812302)) (node (node (lf 12550791339) (lf 1022398488803180558) (lf 12550791339) (lf 12550791339)) (node (lf 16980386013) (lf 12751192124) (lf 16980386013) (lf 16980386013)) (lf 3490079) (lf 8265123224305089069100))) (node (node (node (lf 1171591) (lf 119854821228596) (lf 1171591) (lf 1171591)) (node (lf 1126004372998013082) (lf 124809065988156) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 131957033566408) (lf 3285391)) (node (node (lf 1812111379) (lf 14362001492) (lf 1812111379) (lf 1812111379)) (node (lf 14564270279) (lf 8560027918612425900046) (lf 14564270279) (lf 14564270279)) (lf 1085498367919587536) (lf 119855693643828)) (node (node (lf 1318945) (lf 1080990361923141716) (lf 1318945) (lf 1318945)) (node (lf 135804653084887) (lf 999903581216161818) (lf 135804653084887) (lf 135804653084887)) (lf 2056379) (lf 1035953267681312868)) (node (node (lf 1062946280693907596) (lf 1022405086275698708) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53332287299617) (lf 127556100358206) (lf 53332287299617) (lf 53332287299617)) (lf 3309873) (lf 8855274920576303972398))) (node (node (node (lf 1006739467) (lf 119859250413626) (lf 1006739467) (lf 1006739467)) (node (lf 1564847) (lf 1044959922079203408) (lf 1564847) (lf 1564847)) (lf 1958115) (lf 3187075)) (node (node (lf 10000416900) (lf 139652339056726) (lf 10000416900) (lf 10000416900)) (node (lf 14698504331) (lf 114358739402766) (lf 14698504331) (lf 14698504331)) (lf 111830139851395718072385586) (lf 688135)) (node (node (lf 88253503491431971867082756) (lf 8486529214475047567450) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 66526963769429) (lf 118757993938976) (lf 66526963769429) (lf 66526963769429)) (lf 1148555360443678942) (lf 837764092583641132)) (node (node (lf 7010555477762724118670) (lf 1022435872735952918) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1013431976714698912) (lf 999920078051573848) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3342661) (lf 95665565319214)))) (node (node (node (node (lf 548883) (lf 981886979388424244) (lf 548883) (lf 548883)) (node (lf 3557187619) (lf 1044959918857977888) (lf 3557187619) (lf 3557187619)) (lf 9003074085041039229092) (lf 3211609)) (node (node (lf 81605370723237347941498886) (lf 8265105217603160948794) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11953940559313576148996) (lf 96766418878476) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16980484269) (lf 94566926155820)) (node (node (lf 981886983751221386) (lf 15436021862) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1080987069898621072) (lf 84672461881366) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 7852564565) (lf 17046683653)) (node (node (lf 7046766629) (lf 1022401787203895308) (lf 7046766629) (lf 7046766629)) (node (lf 9224371956933029609626) (lf 7969849220534656024624) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260685) (lf 131952938975276))) (node (node (node (lf 172037) (lf 125351037091892) (lf 172037) (lf 172037)) (node (lf 1368215) (lf 1022425978875985968) (lf 1368215) (lf 1368215)) (lf 66527500755045) (lf 3424613)) (node (node (lf 9731956877) (lf 9372026955618059157562) (lf 9731956877) (lf 9731956877)) (node (lf 1646665) (lf 5903651735997144842254) (lf 1646665) (lf 1646665)) (lf 16040911023) (lf 1035923580867362862)) (node (node (lf 2214813719) (lf 1144037459110920270) (lf 2214813719) (lf 2214813719)) (node (lf 48933972254741) (lf 114359276273686) (lf 48933972254741) (lf 48933972254741)) (lf 2023655) (lf 131950321729620)) (node (node (lf 1417261) (lf 1022407284896333838) (lf 1417261) (lf 1417261)) (node (lf 140202833862871) (lf 14496235580) (lf 140202833862871) (lf 140202833862871)) (lf 3359011) (lf 9298140892434703007788))) (node (node (node (lf 204817) (lf 1080987063388209204) (lf 204817) (lf 204817)) (node (lf 68723570860085) (lf 2056252) (lf 68723570860085) (lf 68723570860085)) (lf 909411) (lf 3457393)) (node (node (lf 12013707411) (lf 15435874388) (lf 12013707411) (lf 12013707411)) (node (lf 15638012101) (lf 855761998687207438) (lf 15638012101) (lf 15638012101)) (lf 1085498367650955440) (lf 12483338298)) (node (node (lf 15100813457) (lf 1144046255204073556) (lf 15100813457) (lf 15100813457)) (node (lf 122609976533143) (lf 127553684439066) (lf 122609976533143) (lf 122609976533143)) (lf 14020088513050675216444) (lf 125353252028516)) (node (node (lf 34637904994343) (lf 1022425976996937748) (lf 34637904994343) (lf 34637904994343)) (node (lf 1585320401054597152) (lf 114362497499206) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3359035) (lf 117659421818926))) (node (node (node (lf 9597722763) (lf 131953878499386) (lf 9597722763) (lf 9597722763)) (node (lf 17114325179) (lf 1044959922616074328) (lf 17114325179) (lf 17114325179)) (lf 1859787) (lf 3416479)) (node (node (lf 117657878806662) (lf 131956025983066) (lf 117657878806662) (lf 117657878806662)) (node (lf 12322920481182758551566) (lf 120955809267726) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 2007219) (lf 15033475168)) (node (node (lf 125355869642884) (lf 9372026973210245202010) (lf 125355869642884) (lf 125355869642884)) (node (lf 123709622509769) (lf 7010555471708161441828) (lf 123709622509769) (lf 123709622509769)) (lf 3227907) (lf 1008900880973856812)) (node (node (lf 8781505959783715618958) (lf 15234940950) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 843875) (lf 15571075176) (lf 843875) (lf 843875)) (lf 3342663) (lf 1135002771931168814)))) (node (node (node (node (lf 1138823) (lf 639028) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 124805576097828) (lf 1466531) (lf 1466531)) (lf 1892455) (lf 3473755)) (node (node (lf 95667109314694) (lf 981886981401952314) (lf 95667109314694) (lf 95667109314694)) (node (lf 125357547602052) (lf 5534689832924518449166) (lf 125357547602052) (lf 125357547602052)) (lf 7584211023) (lf 1080958477629521964)) (node (node (lf 10403094669) (lf 138554572243056) (lf 10403094669) (lf 10403094669)) (node (lf 6107586627) (lf 8117288050842128351254) (lf 6107586627) (lf 6107586627)) (lf 16913440996) (lf 117656804573262)) (node (node (lf 3959791659) (lf 1022413881831981068) (lf 3959791659) (lf 3959791659)) (node (lf 53332555817045) (lf 114361021104176) (lf 53332555817045) (lf 53332555817045)) (lf 3178773) (lf 94563637772332))) (node (node (node (lf 1220741) (lf 8053751860) (lf 1220741) (lf 1220741)) (node (lf 34638710399003) (lf 1044959919931719728) (lf 34638710399003) (lf 34638710399003)) (lf 66527500738633) (lf 3359079)) (node (node (lf 10805715085) (lf 14362001486) (lf 10805715085) (lf 10805715085)) (node (lf 5436416069) (lf 999883789201260558) (lf 5436416069) (lf 5436416069)) (lf 62129722695761) (lf 1144009971924451374)) (node (node (lf 4228128791) (lf 1026938369496236116) (lf 4228128791) (lf 4228128791)) (node (lf 102762974726246480931749908) (lf 7010483408616565243930) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1693419988264583256) (lf 1080981567373705302)) (node (node (lf 33538124849165) (lf 1022425976594284558) (lf 33538124849165) (lf 33538124849165)) (node (lf 1144037465621479638) (lf 108864402407486) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3309863) (lf 9371954890327439704108))) (node (node (node (lf 79791760605869320014184452) (lf 1080989262411497524) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1564735) (lf 1022425980218163268) (lf 1564735) (lf 1564735)) (lf 811051) (lf 3424627)) (node (node (lf 14161207443) (lf 17046683732) (lf 14161207443) (lf 14161207443)) (node (lf 8560262142083443769540) (lf 7969849201842958352398) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 958547) (lf 1080966174076698682)) (node (node (lf 87650737709102135901454371) (lf 8855446079352376918102) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 9076798002144061571222) (lf 7969849211738563002400) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139105000128732) (lf 126452763656294)) (node (node (lf 91277957943850287122169894) (lf 15234924564) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123710025179345) (lf 14899789894) (lf 123710025179345) (lf 123710025179345)) (lf 3506491) (lf 131953073193006))) (node (node (node (lf 10403045515) (lf 1008908577555464250) (lf 10403045515) (lf 10403045515)) (node (lf 1450145) (lf 15235514460) (lf 1450145) (lf 1450145)) (lf 1941613) (lf 3539325)) (node (node (lf 2214797333) (lf 125359358771296) (lf 2214797333) (lf 2214797333)) (node (lf 53331750412361) (lf 5903633724897170210836) (lf 53331750412361) (lf 53331750412361)) (lf 1859795) (lf 15436128358)) (node (node (lf 10846892702916925472774) (lf 9298194964217533874272) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15034163400) (lf 11006345252) (lf 15034163400) (lf 15034163400)) (lf 3514795) (lf 837764094328520748)) (node (node (lf 11215841098488869093392) (lf 1022435873004388378) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1859779) (lf 3211601) (lf 8855419035764380090414)))) (node (node (node (node (lf 1204363) (lf 15033172020) (lf 1204363) (lf 1204363)) (node (lf 29140480991253) (lf 1044959919126413348) (lf 29140480991253) (lf 29140480991253)) (lf 108203214782563847118798886) (lf 3318163)) (node (node (lf 3288473615) (lf 8486511182484352008250) (lf 3288473615) (lf 3288473615)) (node (lf 56630687948871) (lf 81373390077966) (lf 56630687948871) (lf 56630687948871)) (lf 7449927727) (lf 837765197128482862)) (node (node (lf 14832378005) (lf 139654889193596) (lf 14832378005) (lf 14832378005)) (node (lf 14430134467) (lf 855766396733718550) (lf 14430134467) (lf 14430134467)) (lf 8121147479) (lf 131950321729614)) (node (node (lf 11745468587) (lf 1022431474018287628) (lf 11745468587) (lf 11745468587)) (node (lf 1567320846489067604) (lf 127555160834096) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 3326229) (lf 1008900880974118956))) (node (node (node (lf 122887) (lf 1008926169741606964) (lf 122887) (lf 122887)) (node (lf 94905178115550791936065562) (lf 16845766704) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 131957033582820) (lf 3506535)) (node (node (lf 14027202705) (lf 16107044942) (lf 14027202705) (lf 14027202705)) (node (lf 7047094345) (lf 7674566188674247294990) (lf 7047094345) (lf 7047094345)) (lf 13577312605488510795824) (lf 425991)) (node (node (lf 4228079631) (lf 1035953265466703956) (lf 4228079631) (lf 4228079631)) (node (lf 12618104419557713788950) (lf 87971265249306) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1007675) (lf 1080983766262743130)) (node (node (lf 97318390243469) (lf 1044959917650018318) (lf 97318390243469) (lf 97318390243469)) (node (lf 1843297) (lf 118760007204926) (lf 1843297) (lf 1843297)) (lf 3457327) (lf 11677368366))) (node (node (node (lf 1646725) (lf 1144052852273938484) (lf 1646725) (lf 1646725)) (node (lf 8523341871) (lf 124809469542470) (lf 8523341871) (lf 8523341871)) (lf 1941731) (lf 3424633)) (node (node (lf 46732801122323) (lf 126458199326806) (lf 46732801122323) (lf 46732801122323)) (node (lf 5302214667) (lf 107761669537806) (lf 5302214667) (lf 5302214667)) (lf 974899) (lf 1135009369605242938)) (node (node (lf 8338730055520019054755) (lf 8486511200076538052698) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1777753) (lf 108862389141536) (lf 1777753) (lf 1777753)) (lf 14093884496544902529086) (lf 138547525812344)) (node (node (lf 97318524477583) (lf 1022413882503069718) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709890961569) (lf 999920077514702928) (lf 123709890961569) (lf 123709890961569)) (lf 3547567) (lf 95663149400110))) (node (node (node (lf 9887652990688889487364) (lf 1135009369000886330) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 13356277955) (lf 5903597691702104670220) (lf 13356277955) (lf 13356277955)) (lf 8389501029) (lf 3441023)) (node (node (lf 3959644171) (lf 138553498501216) (lf 3959644171) (lf 3959644171)) (node (lf 12396716465226540187664) (lf 104463537258516) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2007157) (lf 983045)) (node (node (lf 127005338427555) (lf 9298240002412830916708) (lf 127005338427555) (lf 127005338427555)) (node (lf 12765696388745191309338) (lf 14899511332) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3211529) (lf 9297996777246626889772)) (node (node (lf 11879702701) (lf 1022408385615937568) (lf 11879702701) (lf 11879702701)) (lf 57731139018789) (lf 3342675) (lf 8486511175887282241582))))) (node (node (node (node (node (lf 155659) (lf 9372026949020989390894) (lf 155659) (lf 155659)) (node (lf 1080961229026328720) (lf 1022431475360464928) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 128108474179749) (lf 3408215)) (node (node (lf 774698310208405636) (lf 102262635135034) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 55531042021443) (lf 7674566187574735667212) (lf 55531042021443) (lf 55531042021443)) (lf 16175177901) (lf 94566925893676)) (node (node (lf 12550627467) (lf 138553766936676) (lf 12550627467) (lf 12550627467)) (node (lf 123159329702032) (lf 7231817313704694988822) (lf 123159329702032) (lf 123159329702032)) (lf 8389566565) (lf 16912523388)) (node (node (lf 3288670247) (lf 9372081028500401651824) (lf 3288670247) (lf 3288670247)) (node (lf 122610245066907) (lf 114360350015526) (lf 122610245066907) (lf 122610245066907)) (lf 3178765) (lf 119858310889516))) (node (node (node (lf 1597603) (lf 16912449588) (lf 1597603) (lf 1597603)) (node (lf 1466519) (lf 15235072038) (lf 1466519) (lf 1466519)) (lf 9076870067985174806694) (lf 3490145)) (node (node (lf 3288604689) (lf 1026922977675739194) (lf 3288604689) (lf 3288604689)) (node (lf 963880284776317062) (lf 8117243010447808053262) (lf 963880284776317062) (lf 963880284776317062)) (lf 17114734831) (lf 95666571952174)) (node (node (lf 120957017735308) (lf 1035951066443415630) (lf 120957017735308) (lf 120957017735308)) (node (lf 46734814781461) (lf 104463671476246) (lf 46734814781461) (lf 46734814781461)) (lf 17114783959) (lf 139647037456462)) (node (node (lf 11745452171) (lf 1022399588314824718) (lf 11745452171) (lf 11745452171)) (node (lf 138553499295962) (lf 13153894460) (lf 138553499295962) (lf 138553499295962)) (lf 3211553) (lf 8486484153190006341676))) (node (node (node (lf 1237127) (lf 1135026961187029044) (lf 1237127) (lf 1237127)) (node (lf 1126002723126591642) (lf 127558583386172) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 909421) (lf 3375473)) (node (node (lf 5570256915) (lf 14630469716) (lf 5570256915) (lf 5570256915)) (node (lf 15638012103) (lf 90169483231246) (lf 15638012103) (lf 15638012103)) (lf 1085498367919587504) (lf 125353251864628)) (node (node (lf 6509830169) (lf 126451891093588) (lf 6509830169) (lf 6509830169)) (node (lf 122610110881943) (lf 104463939911706) (lf 122610110881943) (lf 122610110881943)) (lf 2072701) (lf 1080989263820882020)) (node (node (lf 1062944631225090188) (lf 1022407285298987028) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1585320401323098192) (lf 108864805060676) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3375413) (lf 9297996778346138517550))) (node (node (node (lf 1812045835) (lf 123157785346106) (lf 1812045835) (lf 1812045835)) (node (lf 2089151) (lf 15235416144) (lf 2089151) (lf 2089151)) (lf 2056431) (lf 3219847)) (node (node (lf 1237015) (lf 123159932829786) (lf 1237015) (lf 1237015)) (node (lf 44535523139655) (lf 999917874062229518) (lf 44535523139655) (lf 44535523139655)) (lf 2023669) (lf 1106004)) (node (node (lf 94569074278532) (lf 1035947769116541018) (lf 94569074278532) (lf 94569074278532)) (node (lf 66526426865689) (lf 999920074293477408) (lf 66526426865689) (lf 66526426865689)) (lf 1148555360443678910) (lf 11543150636)) (node (node (lf 8781505959783715651750) (lf 1022438071759241238) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1013431976446263456) (lf 120960775323736) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162439) (lf 1135002771931119662)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008908577555300404) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959840803) (lf 15235022880) (lf 3959840803) (lf 3959840803)) (lf 8707908163813707907236) (lf 3359067)) (node (node (lf 783705509597364358) (lf 8265123232001670463546) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97926681115941660810297348) (lf 9395732492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1957999) (lf 981879285692973100)) (node (node (lf 10805797013) (lf 138553901154406) (lf 10805797013) (lf 10805797013)) (node (lf 5839167571) (lf 7010483406417541988374) (lf 5839167571) (lf 5839167571)) (lf 7852564533) (lf 17046741118)) (node (node (lf 7046832169) (lf 1022405085738827788) (lf 7046832169) (lf 7046832169)) (node (lf 9224362949183415074970) (lf 104465416306736) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293453) (lf 11543707692))) (node (node (node (lf 303109) (lf 131948912164916) (lf 303109) (lf 303109)) (node (lf 2023575) (lf 1022431476434206768) (lf 2023575) (lf 2023575)) (lf 66528037642343) (lf 3457381)) (node (node (lf 10805715087) (lf 1144016568390189114) (lf 10805715087) (lf 10805715087)) (node (lf 4899528773) (lf 7010456380421731205134) (lf 4899528773) (lf 4899528773)) (lf 17114718383) (lf 1080959577141149742)) (node (node (lf 2214813711) (lf 1135039055815114830) (lf 2214813711) (lf 2214813711)) (node (lf 51132995510293) (lf 120956346138646) (lf 51132995510293) (lf 51132995510293)) (lf 2023639) (lf 8926462036)) (node (node (lf 33538393350181) (lf 1022408384407977998) (lf 33538393350181) (lf 33538393350181)) (node (lf 140202699612375) (lf 14764703804) (lf 140202699612375) (lf 140202699612375)) (lf 3260709) (lf 8486511174787770613804))) (node (node (node (lf 335889) (lf 1135030259721961524) (lf 335889) (lf 335889)) (node (lf 68723570860077) (lf 1022424880303865918) (lf 68723570860077) (lf 68723570860077)) (lf 909387) (lf 3482023)) (node (node (lf 14161191059) (lf 16107044948) (lf 14161191059) (lf 14161191059)) (node (lf 14564335817) (lf 990869989521588238) (lf 14564335817) (lf 14564335817)) (lf 1085497268139327664) (lf 12483354682)) (node (node (lf 1843361) (lf 139646433427540) (lf 1843361) (lf 1843361)) (node (lf 135804653068439) (lf 96767761055776) (lf 135804653068439) (lf 135804653068439)) (lf 114852565098911132447113276) (lf 125353386246244)) (node (node (lf 26941189316623) (lf 1022435872601735188) (lf 26941189316623) (lf 26941189316623)) (node (lf 123710025212121) (lf 118760544075846) (lf 123710025212121) (lf 123710025212121)) (lf 3391803) (lf 119858445107246))) (node (node (node (lf 10403029131) (lf 12483231802) (lf 10403029131) (lf 10403029131)) (node (lf 1564849) (lf 14496325720) (lf 1564849) (lf 1564849)) (lf 1859755) (lf 3441021)) (node (node (lf 1677910037) (lf 14630715482) (lf 1677910037) (lf 1677910037)) (node (lf 12322920481182758518798) (lf 14899331086) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 2023651) (lf 15033491552)) (node (node (lf 1368103) (lf 1144034160576233562) (lf 1368103) (lf 1368103)) (node (lf 15034163414) (lf 8560081973902582349860) (lf 15034163414) (lf 15034163414)) (lf 3293443) (lf 94566053478444)) (node (node (lf 8781505959233624260750) (lf 1022405086678351898) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 811043) (lf 3440975) (lf 8265105211006091182126)))) (node (node (node (node (lf 1204359) (lf 688180) (lf 1204359) (lf 1204359)) (node (lf 1466515) (lf 1022425978070679588) (lf 1466515) (lf 1466515)) (lf 65427989127207) (lf 3490139)) (node (node (lf 1187857) (lf 9298140900131284402234) (lf 1187857) (lf 1187857)) (node (lf 125357748953220) (lf 5682263785514463297550) (lf 125357748953220) (lf 125357748953220)) (lf 7584210991) (lf 94566926450732)) (node (node (lf 14832328853) (lf 139654083887216) (lf 14832328853) (lf 14832328853)) (node (lf 6107586579) (lf 999887088273063958) (lf 6107586579) (lf 6107586579)) (lf 2023543) (lf 125353251864654)) (node (node (lf 3959808043) (lf 124803965485068) (lf 3959808043) (lf 3959808043)) (node (lf 68725987057755) (lf 118759067680816) (lf 68725987057755) (lf 68725987057755)) (lf 3195157) (lf 1080958476085739564))) (node (node (node (lf 1351813) (lf 138546787287092) (lf 1351813) (lf 1351813)) (node (lf 94905178124558541550665770) (lf 11811971120) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 132506789404901) (lf 3408231)) (node (node (lf 11879456909) (lf 14630469710) (lf 11879456909) (lf 11879456909)) (node (lf 5973286981) (lf 84671925010446) (lf 5973286981) (lf 5973286981)) (lf 62129454063665) (lf 102263507337268)) (node (node (lf 4228128783) (lf 1135024762163740756) (lf 4228128783) (lf 4228128783)) (node (lf 1761367) (lf 7231844337501482516506) (lf 1761367) (lf 1761367)) (lf 1024123) (lf 117656670634070)) (node (node (lf 90673421238059478307651620) (lf 1022431474152505358) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 139653010940122) (lf 7969930293024530235454) (lf 139653010940122) (lf 139653010940122)) (lf 3440941) (lf 9372026947921477763116))) (node (node (node (lf 1187975) (lf 125352379449396) (lf 1187975) (lf 1187975)) (node (lf 4228341807) (lf 15235317828) (lf 4228341807) (lf 4228341807)) (lf 614443) (lf 3252619)) (node (node (lf 12013756563) (lf 119861129461846) (lf 12013756563) (lf 12013756563)) (node (lf 1663051) (lf 8117423154432903200782) (lf 1663051) (lf 1663051)) (lf 958515) (lf 1080966174210916410)) (node (node (lf 11208532131) (lf 9298167937122211463254) (lf 11208532131) (lf 11208532131)) (node (lf 9076770979996205891734) (lf 8117423164328507850784) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 139105000063196) (lf 126452897874022)) (node (node (lf 91277957943850287122169870) (lf 1022401787874983958) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123710025179297) (lf 127556637229126) (lf 123710025179297) (lf 123710025179297)) (lf 3522875) (lf 11677925422))) (node (node (node (lf 11476787339) (lf 1026922976333381690) (lf 11476787339) (lf 11476787339)) (node (lf 12752126112) (lf 127558584352872) (lf 12752126112) (lf 12752126112)) (lf 7584194661) (lf 3359103)) (node (node (lf 5972893717) (lf 126458870415456) (lf 5972893717) (lf 5972893717)) (node (lf 62128917192783) (lf 5903651739295679725588) (lf 62128917192783) (lf 62128917192783)) (lf 1859763) (lf 15436144742)) (node (node (lf 10847144904496058220550) (lf 9298240000213807661152) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1794139) (lf 104464611000356) (lf 1794139) (lf 1794139)) (lf 3547567) (lf 8043618180232095678508)) (node (node (lf 11216124826914795126800) (lf 1022438072027676698) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1859747) (lf 3244369) (lf 981880384332185646)))) (node (node (node (node (lf 1335435) (lf 15301640244) (lf 1335435) (lf 1335435)) (node (lf 33538661720085) (lf 15235055652) (lf 33538661720085) (lf 33538661720085)) (lf 9076870068535266394310) (lf 3375457)) (node (node (lf 5435957263) (lf 8855446063959214129210) (lf 5435957263) (lf 5435957263)) (node (lf 98531217821732469624815622) (lf 5682272792713718054926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8523735119) (lf 837765197262700590)) (node (node (lf 14832377997) (lf 131948912214094) (lf 14832377997) (lf 14832377997)) (node (lf 14430134419) (lf 10066821142) (lf 14430134419) (lf 14430134419)) (lf 8523800679) (lf 131950455947342)) (node (node (lf 11611234467) (lf 1022435872064864268) (lf 11611234467) (lf 11611234467)) (node (lf 139103322218715) (lf 882809985133166652) (lf 139103322218715) (lf 139103322218715)) (lf 3162391) (lf 1135001672419541036))) (node (node (node (lf 188423) (lf 1026940568519524404) (lf 188423) (lf 188423)) (node (lf 94905178124557991190806554) (lf 104460248924220) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1080992019110461640) (lf 3359083)) (node (node (lf 7674638256168252850316) (lf 983118) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7047159881) (lf 8117288046444081840142) (lf 7047159881) (lf 7047159881)) (lf 132507191877809) (lf 1105972)) (node (node (lf 4228046863) (lf 1080989262411497556) (lf 4228046863) (lf 4228046863)) (node (lf 12618104419007622332438) (lf 96767358402586) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2072827) (lf 1135026961925505114)) (node (node (lf 792728653582860428) (lf 9530269710) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332555800657) (lf 999920076306743358) (lf 53332555800657) (lf 53332555800657)) (lf 3522863) (lf 1026916379263402030))) (node (node (node (lf 1646737) (lf 12482887738) (lf 1646737) (lf 1646737)) (node (lf 1564859) (lf 1044959921408114758) (lf 1564859) (lf 1564859)) (lf 2056429) (lf 3449251)) (node (node (lf 46732801155093) (lf 131955757547606) (lf 46732801155093) (lf 46732801155093)) (node (lf 6107521091) (lf 108861181181966) (lf 6107521091) (lf 6107521091)) (lf 811091) (lf 1105998)) (node (node (lf 1351717) (lf 8855446081551400173658) (lf 1351717) (lf 1351717)) (node (lf 53332287348821) (lf 999913477223612448) (lf 53332287348821) (lf 53332287348821)) (lf 1720444884832141374) (lf 783720896652492844)) (node (node (lf 105015240155279) (lf 124804636573718) (lf 105015240155279) (lf 105015240155279)) (node (lf 123709890896033) (lf 120960238452816) (lf 123709890896033) (lf 123709890896033)) (lf 3195205) (lf 1008901980485697582))) (node (node (node (lf 1206973497100812292) (lf 1144016568389845050) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 14161584323) (lf 7674485122781442850828) (lf 14161584323) (lf 14161584323)) (lf 7315693613) (lf 3473791)) (node (node (lf 6107389979) (lf 139653010145376) (lf 6107389979) (lf 6107389979)) (node (lf 12396716473473078722576) (lf 108861583835156) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 8389599349) (lf 1089656)) (node (node (lf 15503515811) (lf 1135032458745413732) (lf 15503515811) (lf 15503515811)) (node (lf 104576584816600607743361050) (lf 96768163708966) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3227913) (lf 9371783753541599313964)) (node (node (lf 132503030849709) (lf 1022413883174158368) (lf 132503030849709) (lf 132503030849709)) (lf 107598678076773038304280644) (lf 3375445) (lf 8855446057362144362542))))) (node (node (node (node (node (lf 548875) (lf 12482723892) (lf 548875) (lf 548875)) (node (lf 1466419) (lf 1022435873407041568) (lf 1466419) (lf 1466419)) (lf 134705543946405) (lf 3424599)) (node (node (lf 1171471) (lf 1144016568389894202) (lf 1171471) (lf 1171471)) (node (lf 55531042054213) (lf 7010501415318493364236) (lf 55531042054213) (lf 55531042054213)) (lf 16980484325) (lf 837764097616855084)) (node (node (lf 14698111115) (lf 139653278580836) (lf 14698111115) (lf 14698111115)) (node (lf 131955422724240) (lf 7969687076654419230742) (lf 131955422724240) (lf 131955422724240)) (lf 8389566549) (lf 16912449543)) (node (node (lf 7046766631) (lf 1022395190134030348) (lf 7046766631) (lf 7046766631)) (node (lf 9224371956933029675210) (lf 127554489745446) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195149) (lf 123156845821996))) (node (node (node (lf 7158066364012550996100) (lf 17046683700) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1564839) (lf 124806381404208) (lf 1564839) (lf 1564839)) (lf 1908841) (lf 3514795)) (node (node (lf 5436088337) (lf 1080966173204283450) (lf 5436088337) (lf 5436088337)) (node (lf 1035937878814244998) (lf 999881590177972238) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16175194287) (lf 963865986829303854)) (node (node (lf 120956615032972) (lf 1080987063388209230) (lf 120956615032972) (lf 120956615032972)) (node (lf 51133264076869) (lf 108861718052886) (lf 51133264076869) (lf 51133264076869)) (lf 2089207) (lf 125353251864660)) (node (node (lf 12550758563) (lf 1022401787338113038) (lf 12550758563) (lf 12550758563)) (node (lf 123710025195735) (lf 13288128572) (lf 123710025195735) (lf 123710025195735)) (lf 3244321) (lf 8855419034664868462636))) (node (node (node (lf 1368199) (lf 1144034160575987764) (lf 1368199) (lf 1368199)) (node (lf 9224227823600260169882) (lf 811068) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 893003) (lf 3408241)) (node (node (lf 10134659219) (lf 15033172052) (lf 10134659219) (lf 10134659219)) (node (lf 14027399365) (lf 91268994875406) (lf 14027399365) (lf 14027399365)) (lf 8892402629997261095088) (lf 131950321729588)) (node (node (lf 1297089471455625232) (lf 131949449314388) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 119311441649815) (lf 114359544709146) (lf 119311441649815) (lf 119311441649815)) (lf 14020088513050675347548) (lf 1080989262411497479)) (node (node (lf 1062946280693858444) (lf 1022413882368851988) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1585320401323098144) (lf 114362363281476) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3424565) (lf 11677581358))) (node (node (node (lf 2885787659) (lf 125356808634426) (lf 2885787659) (lf 2885787659)) (node (lf 17114325167) (lf 1022438076188426328) (lf 17114325167) (lf 17114325167)) (lf 1958091) (lf 3375485)) (node (node (lf 10256777027746147745798) (lf 125358956118106) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 44535523106831) (lf 118756785979406) (lf 44535523106831) (lf 44535523106831)) (lf 2007267) (lf 14362402902)) (node (node (lf 125355399856260) (lf 1080983765390327898) (lf 125355399856260) (lf 125355399856260)) (node (lf 103971162662587912732344344) (lf 120957017227296) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1148555360443547838) (lf 94563637559340)) (node (node (lf 8781442908838841073806) (lf 124809469149206) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1013430876934635680) (lf 14899937368) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3211591) (lf 981880382318870574)))) (node (node (node (node (lf 1138821) (lf 1080966172666970164) (lf 1138821) (lf 1138821)) (node (lf 3959840787) (lf 1022408385884373028) (lf 3959840787) (lf 3959840787)) (lf 9003056068993060733092) (lf 3391835)) (node (node (lf 79174434898054) (lf 8412697184591615311930) (lf 79174434898054) (lf 79174434898054)) (node (lf 109964384813188) (lf 104463000387596) (lf 109964384813188) (lf 109964384813188)) (lf 7584211047) (lf 1026915281966759980)) (node (node (lf 10805797005) (lf 139653412798566) (lf 10805797005) (lf 10805797005)) (node (lf 6107603027) (lf 7231844335302459260950) (lf 6107603027) (lf 6107603027)) (lf 7852433461) (lf 17046683655)) (node (node (lf 1400875) (lf 1022407284762116108) (lf 1400875) (lf 1400875)) (node (lf 9224371956382669815962) (lf 107763951239216) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326221) (lf 138550008840236))) (node (node (node (lf 565253) (lf 119852807913524) (lf 565253) (lf 565253)) (node (lf 1107989973884518550) (lf 1022435874480783408) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 66527500755017) (lf 3506533)) (node (node (lf 11879456911) (lf 9372080998813587701818) (lf 11879456911) (lf 11879456911)) (node (lf 5436416071) (lf 7231817309306648477710) (lf 5436416071) (lf 5436416071)) (lf 1974385) (lf 95666572296238)) (node (node (lf 4228128795) (lf 1144046255204073550) (lf 4228128795) (lf 4228128795)) (node (lf 102762974726248130400632900) (lf 14899396630) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 13872496543863466164312) (lf 138547525812308)) (node (node (lf 26941055082509) (lf 1022413881966198798) (lf 26941055082509) (lf 26941055082509)) (node (lf 1144037465621479638) (lf 1818684) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3162407) (lf 8855446056262632734764))) (node (node (node (lf 598033) (lf 1144037459110920244) (lf 598033) (lf 598033)) (node (lf 68723570810925) (lf 972881979761164350) (lf 68723570810925) (lf 68723570810925)) (lf 909355) (lf 3359091)) (node (node (lf 10403111059) (lf 983124) (lf 10403111059) (lf 10403111059)) (node (lf 15638077641) (lf 1044913185855340558) (lf 15638077641) (lf 15638077641)) (lf 974965) (lf 102263507550266)) (node (node (lf 15100813457) (lf 8265123247394833252438) (lf 15100813457) (lf 15100813457)) (node (lf 9076798002144061571270) (lf 855771894291857440) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1139548161054703836) (lf 1135032459483644004)) (node (node (lf 34637904994319) (lf 1022438071625023508) (lf 34637904994319) (lf 34637904994319)) (node (lf 123710025212113) (lf 999920076843614278) (lf 123710025212113) (lf 123710025212113)) (lf 3440955) (lf 123156980039726))) (node (node (node (lf 11476770955) (lf 138550948364346) (lf 11476770955) (lf 11476770955)) (node (lf 1564833) (lf 15235481688) (lf 1564833) (lf 1564833)) (lf 1663147) (lf 3473789)) (node (node (lf 2214797335) (lf 138553095848026) (lf 2214797335) (lf 2214797335)) (node (lf 12322920480632667160590) (lf 127552879132686) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 2023635) (lf 15301910628)) (node (node (lf 56628003282983) (lf 9372081016405773746266) (lf 56628003282983) (lf 56628003282983)) (node (lf 14564376776) (lf 96768029491236) (lf 14564376776) (lf 14564376776)) (lf 3326211) (lf 1144008871808237612)) (node (node (lf 1450033) (lf 1022421579353014298) (lf 1450033) (lf 1450033)) (lf 1876195) (lf 3457359) (lf 8265123225404600696878)))) (node (node (node (node (lf 1335431) (lf 14362001460) (lf 1335431) (lf 1335431)) (node (lf 12550824099) (lf 1022431475628900388) (lf 12550824099) (lf 12550824099)) (lf 57731273252903) (lf 3539291)) (node (node (lf 1140973581) (lf 9371927876426256826426) (lf 1140973581) (lf 1140973581)) (node (lf 1630279) (lf 5903624714399380570126) (lf 1630279) (lf 1630279)) (lf 8523735143) (lf 94567060668460)) (node (node (lf 14832328845) (lf 16912449656) (lf 14832328845) (lf 14832328845)) (node (lf 102157552558725185994768402) (lf 87970996813846) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8523817079) (lf 126452763508814)) (node (node (lf 3959775267) (lf 1022421578413490188) (lf 3959775267) (lf 3959775267)) (node (lf 68725718605909) (lf 120958090969136) (lf 68725718605909) (lf 68725718605909)) (lf 3277077) (lf 1135001672419491884))) (node (node (node (lf 1613957) (lf 139646433132596) (lf 1613957) (lf 1613957)) (node (lf 94905178124558541550665754) (lf 15235153968) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 132506789404873) (lf 3424615)) (node (node (lf 14026940557) (lf 15301640270) (lf 14026940557) (lf 14026940557)) (node (lf 7047028805) (lf 7010483402019495477262) (lf 7047028805) (lf 7047028805)) (lf 13577312605488510992464) (lf 425989)) (node (node (lf 1812127759) (lf 1144031961552699476) (lf 1812127759) (lf 1812127759)) (node (lf 48934106488855) (lf 7969714100451206758426) (lf 48934106488855) (lf 48934106488855)) (lf 1040507) (lf 1008926172224684122)) (node (node (lf 90673421184014633310388236) (lf 1022435872199081998) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 139653010940118) (lf 114361960628286) (lf 139653010940118) (lf 139653010940118)) (lf 3522861) (lf 9372080991117006307372))) (node (node (node (lf 1646727) (lf 1080990361923141684) (lf 1646727) (lf 1646727)) (node (lf 69823216705583) (lf 1022435875957178438) (lf 69823216705583) (lf 69823216705583)) (lf 109412288176133264657432618) (lf 3375481)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5302214723) (lf 999903580410855438) (lf 5302214723) (lf 5302214723)) (lf 974947) (lf 102263507845178)) (node (node (lf 11476967587) (lf 1144031961552978006) (lf 11476967587) (lf 11476967587)) (node (lf 9076798002144061472918) (lf 999903581618815008) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2089087) (lf 1135033558995271782)) (node (node (lf 91277957943849737030778894) (lf 1022405086409916438) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123710025113761) (lf 999917878491414608) (lf 123710025113761) (lf 123710025113761)) (lf 3309885) (lf 138550143057966))) (node (node (node (lf 13624270987) (lf 1080966172667134010) (lf 13624270987) (lf 13624270987)) (node (lf 4765294659) (lf 1859806) (lf 4765294659) (lf 4765294659)) (lf 8389533805) (lf 3383707)) (node (node (lf 5972959257) (lf 131956428636256) (lf 5972959257) (lf 5972959257)) (node (lf 62128917192777) (lf 96766955749396) (lf 62128917192777) (lf 62128917192777)) (lf 1728691) (lf 16107217008)) (node (node (lf 10847144907794660253702) (lf 1144037459111116896) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12765696388745191374922) (lf 108862657576996) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3383707) (lf 8264979109117012951084)) (node (node (lf 11216124826914795094032) (lf 1044959918455324698) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 1876069) (lf 3260753) (lf 9298140893534214635566)))) (node (node (node (node (lf 1597579) (lf 15435874356) (lf 1597579) (lf 1597579)) (node (lf 11363716799950764785700) (lf 1022425978204897318) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 9076870068535266394278) (lf 3408225)) (node (node (lf 2214731789) (lf 9298167921729048674362) (lf 2214731789) (lf 2214731789)) (node (lf 118210990497987) (lf 5903633721598635327502) (lf 118210990497987) (lf 118210990497987)) (lf 8523735087) (lf 11678031918)) (node (node (lf 14832279693) (lf 1008923970718318670) (lf 14832279693) (lf 14832279693)) (node (lf 14698569923) (lf 7969849206241004863510) (lf 14698569923) (lf 14698569923)) (lf 8523800663) (lf 9060679758)) (node (node (lf 12550774955) (lf 1044959917515800588) (lf 12550774955) (lf 12550774955)) (node (lf 15101305051) (lf 972881979022753852) (lf 15101305051) (lf 15101305051)) (lf 3326231) (lf 1144008871808499756))) (node (node (node (lf 319495) (lf 1035947767908483124) (lf 319495) (lf 319495)) (node (lf 1126004372998078634) (lf 124807857881148) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 128108541542600) (lf 3457387)) (node (node (lf 1204243) (lf 16912449614) (lf 1204243) (lf 1204243)) (node (lf 13490512069) (lf 999887087736193038) (lf 13490512069) (lf 13490512069)) (lf 132507057660081) (lf 8926167092)) (node (node (lf 1288063580436119566) (lf 125352379449428) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 119311441748119) (lf 10335256602) (lf 119311441748119) (lf 119311441748119)) (lf 2089211) (lf 1026943869269082208)) (node (node (lf 1062946280693907620) (lf 15234875406) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53332555800609) (lf 120959030493246) (lf 53332555800609) (lf 53332555800609)) (lf 3211569) (lf 102266258800686))) (node (node (node (lf 109960827551876) (lf 12482936890) (lf 109960827551876) (lf 109960827551876)) (node (lf 12819325103) (lf 15235334214) (lf 12819325103) (lf 12819325103)) (lf 1941707) (lf 3473785)) (node (node (lf 10182836929063844724740) (lf 14362280022) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 6107521035) (lf 8117504219226196017166) (lf 6107521035) (lf 6107521035)) (lf 811059) (lf 688133)) (node (node (lf 55528894308389) (lf 9298167939321234718810) (lf 55528894308389) (lf 55528894308389)) (node (lf 66526426882133) (lf 114359947362336) (lf 66526426882133) (lf 66526426882133)) (lf 1720444884832075838) (lf 6862972516317008347180)) (node (node (lf 131403519221903) (lf 1022425977131155478) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709622460577) (lf 14899871824) (lf 123709622460577) (lf 123709622460577)) (lf 3227973) (lf 1035923578652573742))) (node (node (node (lf 1206988890464952324) (lf 981886979388637242) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 13624729795) (lf 78074720927756) (lf 13624729795) (lf 13624729795)) (lf 8389500973) (lf 3506559)) (node (node (lf 50031738707987) (lf 126459138850916) (lf 50031738707987) (lf 50031738707987)) (node (lf 132506252353737) (lf 14899380244) (lf 132506252353737) (lf 132506252353737)) (lf 8121131109) (lf 983047)) (node (node (lf 15503581351) (lf 9298240003512342544486) (lf 15503581351) (lf 15503581351)) (node (lf 12765696388194831515674) (lf 11140562982) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260681) (lf 11543363628)) (node (node (lf 16174686383) (lf 124805307662368) (lf 16174686383) (lf 16174686383)) (lf 107598678076773038304280612) (lf 3424597) (lf 9298167915131978907694))))))
set_option maxRecDepth 524288 in
private def p18927 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14f460f45638a7e158a61dc045187531060198c4098b7127462d40cd8a820332617c53f185d060602381808553012415442a780920a9a152c0490549159e29f85668acb14fc2b245698a7e15a25f6c53f17d90e2e2a0838a871315041c442478a86091a1c7c541071d0e1e2a08386871b15041c6415b87ea056a140c3f30501024e0218092884b0fc421240eb808a03aa048c04301210236021808c811f010c047408580620212071c03301c5102e1f7840a881f0fbc207442387e2108a210c3f10841107e1f8841e883b0fc420e4165806a05920b5c03502d5059e01a816682d300d40b4428f806e0a3a149c03705250a4601b8290852b00dc14a42418a860902609c535182510361f7840c88230fbc20845558a7a15522a8c53d0aa1153e29e854e999b010c6664cc98a6a3322587c035161d32ee2428cba98c715046314c69808e31a266ac24d01fa30c45fd4a89836206b45444077811a01d403b847099a711b40d481a709f2334618d831d004d333e5a88ba907862eaa5fbc129024601b404245f1892e106a2b0c537093a0bac2b08bf70be133360588ccb80ee023a664c5390a762252663c47d02c206d2662cad9039a2e0259ac2c305920a02587c01702cd2ae655c8b0f026e2cd2640c16116e919a664086688ab714d42ad4cc38a0a11ec1f485350c521714333840104420cb42a64c478a0a11ec2a4c5350a91302e16c8bfc8a9714d42a54ba1832a302a2adc549188e156a5cecb9d174117be32685ee973b0fec5ce4cc18402071a65bc031006a32da65fc1ff04c609d265ec21f0c5b18b432685c8997700c401a81fd0336070265cc4690991309e61384e29447060c5114cab80a632ac03f4cb7833e071265ac4a50ac932ce251841e8c1b183433b861d078918de25381ff098917b631b865d0bd932c6326862c995f125c20c457d8caa15f40294c9d993a014a335c62b0cba19b22cec6630b391946335865109c515fe2bf8052995b182c2cac6650b291df612587768edf1dbc125877c9957161c2bd45a78b4e051a654c395072e231a653c8ef11f60e4c4684ca58602017a651c045008e08ba650c50d0ca7197432984e28b23198c2c845878cca161a64fc24d04961a122bfc57f01c2190c2cb4c9d8afa19542fa4c9b8406017a64cc193049a08e264bc1fd192b129c0f44c9397fa141c2238546992308bc06780ea8bab17542ed8616991f14fc29184a90ac9308e611860c847f08fc2b246078cba181a646c6270be1322e05d805e8ceb176c2ea463983f607a22e5c64d0c71156e33a85cb0a6e156c26d82349913187c1e34c87984a199a642c4b903de0792641c53b01fa0dea640c66b0c3d31fe28e84970ab1318e23584f30719317e14d841889a7134c62f4c118a86068c6084c3f815e023a60fc4830aa10916165805e8433150c2bb824517ea085c10c8c628aa7150c2a9855509d6307a5f9cc3f00a515de2a1846f034e06a45f9433b86220cea278c4910aed08fe278823e98fb12442ac4c7b894e132231fc63f08ad31e61ce855309d20e1a2b1c5250ac531862a184f7042e0864630838e98ef141c41945718ae219a2121c5430346097c1214c75834611c22bbc53909a6317c30685590aee133c333854698e719dc3064c5f8a720dec1bc844d18bd157e29b855e98e312742af4c6f84ba18962a182110481183e0448ad689a714d433a86790aee15c4333860f09a515ce2b9862489a70dec1bc844709a6151a636c54304850d5e1ae833a86a30d5c277835098d714dc28e84970ab531a61f883f5030118f62bb863d08ad18562b9861498cf150c1224c1b8a6e319c2a386670aee183433a8c1a98cf0b6424e8537099e134c2ac830906ed3196335860e98c70b8c630c2e1004d0c26184860e98a7314c33d4c5f89b2156262ec3f307ea009a62dc51f0ab1304612f8c108c8f12e4334866b0c8d31665fc864498af124462ac5370ab516f662386748aeb15d42de4c4d84223132629c65d0c6d31462348459037d11962348465047d313e22b86130c9a18fa626c46908ca097411f4c4b861a0ce22acc5370ab131263068c478cee199a2ddc64d0b75311629b819504ae075c2b085bb0c9a19f2621c093003603aa620c0c701c530fe321857e987b00d40aa8166819b0c641c440cb819a032c27c4c3b8a5a03aa5f7c52b17dd30e6019805e986f0124162805e986b09b45a64c3384de09cc5c645e58cc61792618c5350b96174c2bb85730cce18541bc837b09a6111c2a64c2f895a099c2b24c2d84aa022409f4c2b8a7a121c288855098530b3c02f4c278ca619742e74c258cee172a611c6770c390c262b8867886070c0c02e830897e32fc41c74c218916070a604c3e90a1a11f46044c1f88c208fa60ec35d078910261f78408983714dc24e82d90ab213641bb4c1981fa08f260bcbf90c39305629e85529827142423f824f0a913046108823e981f14dc2ae855f099e11142a44c0d8cf2173633585cc9817082411a4c0982c21002603c211180b150c11f4c038a6e183430785770ae2199c33c8547088a1562600c0fd032a0de4270823c97ff145c29b81930412092412c82350b9a15c433c855c97fb14e4187839706ed2fee29c80fd04712fe633b867497ef15cc33f4bf5871a13dc1224bf3871a2fc618f8321004d2fbe1f884ab02fe10925f6c5270ad1) (ReplayFast.packedGroup 6 0x162c0704d7f818603826bec59501c135ee03580ab011d35e662a8d77981a08d2323c6470a8d091601b8244880b101414a4d7580d602126b9c18502e935c618c83529adf17ac2984d6d8c021982419c50b0a1a13fc4194d6b888a31526b4c5331acf138c32b44db89b608d26b2c47f0a0e1522319c51d18d6314c3194d63832a07526afc5eb0cf5058e0a8816292d306ec0b444d389a60e0c637433d852e0cf24b3c0ad0121134e2698d5f12d6259c1d183b492cf0e444b482111822097468b87f30f4e096c23f884112ce14244a54d61893e315255bc137156d357e6af83831a35357e26988ea9abb13f42a54d1b8422346a2c5c58b0b2d356e28b855c9ab3334c6024d5782fe08ba6aac0cf01d535460c88d2a97f706545fd4d43842213e24a5c5171a85134e6a8894b09a534a630b86150cea19fc694494b8746252a4a4c21104ba3012401c15d07fd15d60b0850d07fd134e6a8880309a615d2496c455047915d61c8857489a70e4426989491259252e1ba83b489a7084412e8391048203e42698379061e252a6a0c25b0ab934a612c855f19cb157422784db0479229e12d88a6930b092c31f48a7893e157a401c6150cfe0dd46a883b507720f4440188a71152261449682591aa9229e1c888a70c2a19c469448a79156220c6a088a69007084412e8d170a5a328c2a186150ce20e446028ce504ea081402c8cd309f635644c28d5704b6200a6accd350a8d355e30a867f130a24b46aac49d18aa145c4c1423f84c2348411f85509aa7149c6174d518a4e30bc68f886b072215d430b86750fa635246a54d4f8a32194a694cd290a96353612588209a9709540ca86409a9308244104d47833607a26a2c09f00fd349e07e823a8aeb15d407e8d271105347e13582110a4e347a48ec30f06f115d61bc837b061e0b6448e44578aea115a6a1c5470b7a15726a0c30f180534fe22883769a67142423f8d329a7b01ac0134d3b88fe151a69cc49f100134de0fd82749293324c4a44d3588fe1e2a699c24f0a992fd62508bf49a6306a46364d2f884e107a641c0fd047a11546414d2d83de34ae04484a103a92c7e095812f163d34a627e8507128d0d5e18683569a4f324c43b4d2588de070a691c2d901121284175423f88b2118411f4d2189ca13ac68fc4650ac934760d38c049a3709841204d198916153a68bc19f180934562f58532993b327417d4c038a2e13f46014d1388f614142a3407580ea024a684c30f1a11343668683c684fb09f41474d1184be3392601cc0306ee111c22685470b7a1562684c507072e196c60183770cf23422687c4730a8d343630f861d0ae22fe42a384450ab1342e5fc83771a1311342ac4d07884e0a5c20e4d058c2a0de2681c5bd0a9134060ac81648433042410c4cff8412092c67d4cfd84f60a9267dc549190e08da0a5c14b07cd2d6e5af8b5b05ce2b0261dc0cf18752bfe1958afe99f305341f24cf7851217740294cf5890e14442a74cf38c9e14bc301865699e305341f34cef8a6e09641048c550ca219e2676c073011932362b88658991313fc21585308c77196c644463585b20c4431a863b18ca3234300837f05de04dc19e457b8b5e15ea675c073012533a62bd85af03ed339e624854c99cb068c602465b98ca15c432d456f81ce16742b74ce380e6023a670c267095a2fb266fc209047933762ff862e99b714946174cd99892152a66bcc490a8d33560588090998317bc3094caf86c22f9a655c36307260f121b8c34106e130761cc8c1c99332b040998aa899270c3c648c2d906ed31e630a8bfc98bf14041b1852e988b15ec2d781f898870e9c18c8386986b0d842974c19832a08f2600c0af01212fd60c885fa97e310ac2974ba186be14ba33bc0291955199612a8c008cc7064c66a4077808601da32ecca31921196e29a8c928cab15045f8464f8a42317a326c54118f108fe29f823e8c97127c62246438a862fd2320c53b183117c61f585f08c7f14ec5d0463387d632ba315c4851981189e29d8c988c370114621460984de30d211cc53b04710ff61f483fc81bf00ac06f441987d610620b1c02d02c50a2e017828a851300bc144428d805e0a3203dc02900f501f6014807c80ff00a403f40e7807a039a045c03b011505d601f817482e700fc0b94177807e05da070c02b01c10a76020829c8abb14dc2ae441b87d6106a271c67709c5054e33b81528c0719dc31945f78cee180a2f0c6430bc116b632185ac8b17190c2c545c18c8617022efc6430bed15ae32a856a8bb719542ef45b18caa16c22dbc5db0b6d180631386088bff189c30045a38c4e168a2fdc64d0c7d17e6326864a8bd7197432d45c78cba171a2f1c65d0bfd176632e862a862f176418b45dd8bb2178a2ebc5d90bf1170e2ec85ea8b67186c2eb45af8c36170a2d5c61b0b65160e33285dc8b03198c2d744e38c9e138a22bc64108ad0c5e2fd831682a716ac0a940538b06014a2bdc58100a515e62bd80528adf15e4029400d8ade00322b6c56d001915ae2b5800c98e314dc63842358a7608d211ec53b047908de29d8236847714ec11d45478a6a151a2a6c5350a990dee29c837a86ff14e41bf43778a720dda1bcc53906f10df629c837c87ff0fa41ff440187d21002665c04319952cd61f98b34996b14fc65a4c3f808630fa659c3f11965325e0cd8c96983f)) (q (ReplayFast.packedGroup 6 0x3184633497b930625ec215897e9cc710c44c04e61892a12e272fc129016a2fda72ec39f0199396e28d835f0a65396602482a3004d313e627837c9b2305fc6c84d578a56355a72bc30f06f939560f28c3f03d9394e00f808e8817110420542cb9c960b2c0b2840a9ca3301c2348bec9c9f14e418786509c9b140470242478caa31841234e4b82ca104231ec63d0c89200e21884ff08ea38c46e281ef0cfa200c0df4e49858a110a723c2011c8b12142644e4396ea06cc5474e41996217e41ff81ad0971008e0bf8e2d045e008c0754e3f9b1238f621385309b3712ac0f28d9b083d38ee21384b882b706840bc815a871711ec28283fe86430e7c18f810307120e2c1908e3985c6009a18fc31f05c20e1a22bc2d908ae34aa71bc485033e06fa71ac4311c6735bc6e24e31892211d46e284311b2d32162558d8902fe109c6424e239a06199c2278e229c5f066c24284709c5b2fbc15f8d889c570e7c10c4e29982616f44534e278aaa3054326c45909ca15921cec39d0752155422f864c9b5b36b425c4e0184923802681cd0318a9329617f8ca49c4b364c64389849b3b08241248d9c9c0308240c982350b9e171c2868161043d24ee218893a9ab3150c6ac436981ea0da231dc3930c7533ce2908cf299a7150c66946658a7619926cfc5171c01363e24e8d9e82c7060c0b14c8985a2363a32dc3970cb50fb628c8c8882a70fb40a94dbb87be32a26ccc4751b310e1624c83849b5312046d44d3588ee34d22f8c51d0be1363601d8dba8ce7148c6c6436781ea0d9a2a5c6750ce6152a711cc25046938861d08cf49c3f144460f4e1d888a11246bc4e1b8a5610922c7c0890942096c62a867d0b7617bc0eb845505dd108e168837285170b341b7407f8a52108a028c051009a01fc2c7828a8bb702c4671440585961012144c485098d000e01785db0afa000c1444e19815e33b270bc0b7010938560588304854f149465a41d9820a040462e407783b202bc03b41eb85820a9a0f1c1eb08d2078a709c3eb091e18f2708c6810abd383e1c5838d06320eda706c21104ba345a5cfc255173d382e63e8c17079538260568ce29c0f0c641d68386992b07fc64a4e058a420d7c6794e0388ee364a700c4fd099937fe251841c9b0b03b46c24dfd869603aa499c3fb126537ee031809700f937e6161805e9afb12bc181460b80ca37ca1edc0b1011d071e1ed8372837b06f423081c68b3f039c2cf829c86d30da46be860a9b7b0f0c6de81469bef05946e081669beb0b441b742bf858a0a9213dc27b057e0a3a6f9c0a300f936fe056808e81a303440754d7f818e03aa2eec5270acd002e007801300bd001600580050bba01f2654c2cd1b7d01c60798d7e80df01bc03884708bcf0d146aa457f805615fa059c0310166017a2c1c2890b06179a653cca9194e23941cc88c4995332a46534df198560e920ecc1d903be11c26f7c34501d505d62d58174995b030c07a832906cf038465683669bdb0d24069c0d301d533f615f8cfc9bd700bc15a8bf29bd30cdc4f44de780e63172306c30f0c1937964e180f5140d378e2738550927710b449d4de187e23784488890b8852242a6f0c43108562422511c85110aa10b4429418b8316288c50d4163843a058a6efc0f701e627326edc0ab1bb5377601a8031038926d6054809b1369283e10e88308317062c0c38a0e9337027c053899a935b00fc01d89ac9bb701ac0464dd985860dca4e5c9cb066e2702526c9c9065629324a2c93f0852251242bc8530856215a6ebc3ef07ea059a6eacc250b8928061fd8a0093bf010401e89de9ba702946224dd189da13cc1f883f3054e0d526e7c32d1061373652a832b14dd372e18883789b9329bc53283c31419371e2bd81f294d330f40f24a5b816e0c124f3ca5b14d20cdc4f34103820e040c0134dc58922145c62a4dbb807a36ec5544dc388b211840f44dc1891210226dfc0b906090d1e1a382c306dd36f62d2859501bd36ee01f822b158d34760aa8164842f085c68e4d9989fe36626dcc0ad19d9318627b8c608cab11bc0d381a90ca9365610084c48c9f365432b45778cae14ca266cd030ab1132e266845909950e161f5864e870313dc1c083850aee091a655c54718923242306c60d1921308e6118caa9b6f151c646cc8d0a5d36d620c852f052e0d6c1a74569875a15a26d9cdab096d33ce24983eb085a33ca301c6030ccd31861c782e318c1169e2be85a6979310c42974aff97922bfc5f34d438a86350a6d8c67b0bd614ba066c3a7019936be05081f300f6161c2df4dad8a6236ae2f586489b5310d425184c29b4f12942b14da59abe31526d1ccb10c25368616582949b3f0a6c62d867d0bde0ba26cec1930469366e21381ef0971365e6cb867c9adf35bc33d4d9988620ff2401ccb11005365e2fc84b89b2b2fe42ac4d938a12092c2a4479b8732141c2a347998f36364c3cc83950f39364e1c983990f551e6e3cd87a3072e1ec2068c0d301a213e26c8c4ab03c91606156827701c2166c1444001800201f20b9c58102e607240464d8f8882170e240843e8b3f170c2cf4d8d895215a26c5c3c317cd1776144858f8bba163a185c0b70615166e2ee859a97d712d45f5464788ee191a6c4c52b095605fc20f4d8788be11bc0df4d75815635d26c2c0c101c1360e20181669b0308b411284f88b17) (ReplayFast.packedGroup 6 0xe5c60183970422345c28087b308fe151c3338c73181624aa301c2111a2e25843d1851708fe30443f7849f04b6340c127883a84d707a445085010c060e5c187826a8c07258441d8517091b096412582091c3a388c6c9445784ae3582135c0fd1806395c66c884e83d323ec0f482e504d5106e608821703010b960848c6e84d707a41358527196a0b9410885011a2e304468d8217189a03e432e816d0836060422b84770a8e19b4333833918e6395c4a7445792ba254c48e83390c21106e1cb87991076106c4a78c13067219b2172c1e904d6084411885270a02345c7558c4d129231bc68882171ca206a403a80f90202329c17284770a8e19bc33385f918e624743ee89250e6e248473c84a103e2396471d841c85cb212c49387af0ffa093c04484d3159907a613284570a4e1404246836d196a0b940f486030ffe227c426897512aa24a412a80890a760824186835f0a36293c56984e31802335432b8b8b176a12d45d046038a4e07a465a86470952219430184770f420ce43368d9310350ce628d835f061a181c2f583391a0e2e82323c527196a3a8c2938cb503d2180c23b87a10c8e19b46c98e891051191e29a836d0c0e212412582090f59180e1b6884b12a61ff4125835f173d07a60cd84ad03f607a40f28d7b02f2070c0de848902cd0b9629384570a02123465a836d05ca1ec444f884d12aa366c494853b04120c341af851b0c061ffc12a8a4f184e3672301c51b06be0c346c48e8d084e35b419c42e58a4e32d417286471d1e11dc3018777101a222c609866d0bd6396a301c6030cda181c2f587a1061a0d7c28d8ba10672109c74b47a1907238943f642e58a6a149c65a86471d1e11dc74a86030cde19b433385cb0bf2181c1b6850105ca2124186835f0a3608243298d4f149e09543fd46478a4e32d4256864702fe008c5f78e2d09d6084c67e801f1caa11847258e488c8f3a8c32384770f42180e6c986030ed51e8623b853506da19bc33686670b9617e43038849049608243d682e5923e1e844a88493032614642168e13096e0b9420c47ad8a020c341af851b1482194a323c7af1096254c4b886030412349a246c527075a33842b48673196a11642348467091a381c7508391022e03e43d681c303de23ec4af889d113610b4323495f97f611dc2a38bfb0cda17ac73a881b12be1fea5fdc84b0ffa257e12a854a8f5b23ec7478d350a8e19b433385eb184a39d444d87ad0ff60954313487384aa02245694603849a359222bc26508ad152e125854a88af115c2808eab10e6180c4af889f109a24a41048e710c2e19d46a587ff12e7066c0fd8d9090e7140475584570c063324280895f113e21344948973061e08247388d4f0c21180e47283970c062fec23b85470cce31cc6058e5701fa21ca5fdc89d10961ff412580fd18622fea301c397033612b40fd86031a8e18546bd86711a1e070a66cc24b19b131266248e569adb35b45d04ea988ea17ea22bc26508ad366e4ba892912aa39344b94d279b3619b24adcc251a4d249623b85010a8e19b433385eb18e639d44ad8c93124928f6091812900da042a205c1650596102a22bcd531d5633242808ea912be1ec444f884d12ea24a43ff8193049211e412a84a103e228f422b4ea99d1e3aa423b8397111a1fbc712883a9d533a3c23b8ead0a8d3a3e3d7889d10961ff423f8e2584aa3892301cea91d1d106e3d1841b1076180c6094ead8cde199c2dd8c731d1e3aa43d1895d12421fbc0c9825503e234aa20dc95d0836256a755c52704ca32d25fdc25517f53aa607e8e5699c30eb46704e6d842639b2753cd7b03853a961d68da69d473a5444e4ea186320eb41c74e9f88de0e322b4c5250ad1368607e8d2906f10a566d08295058e130a69fc65318ca34fa659c52b1965350e1f785111a8518fe1cb85468a97152c31f4c75894e31d274ecbab174a0cac57c48a1911a227c45085171a1138be2538e2e9d370b241b94e9989d20d6274bc2971d093a5644588731c9a226a749c5251d230eb42b34e83872e335c6054563875a158a424c83910522124186835f0a363a0a73cc7a31cf222323eec7ef18161f72747c88d181621ca746c29705362fbc4b94e8b81f2395a5aacad5164204c45aa4e899c9a2122611c2f518463a1e1c98c929d0b12a420e4d678a36359c5d046238bf2188a208c037006a1042741c29b06713a06297832707f90c76074831d01ad39fe21a8d889a9f0fac6a7440988120cba669c52d19a5366e28385350b570c342d5415b8426056c0bc815708ce39520bdc17b1b35395e1cb891c94a30e5c72b4409884e0a0c2044a4d949a29426ccc4a10bf50c8e29783231b3139f602380490849399e1878e6683ab04b41bb845503a939ee0aa81808837123c2168519083539e6108826b1a2d39de06180de9ceb10b428c85309ce709ac7284e7181fa25fa734c493097116ae1f58e688adb16ac2b64cdd99ba1002737c31909f139b610a8026974314045d0423986fa115411c4e5b8a02396a724cd891c922fba5d0c51b174139ae23a8431096d114622886529cd314843294d2f8b7617e40e984b902da34ba064c0c901c5114e29d86110c2e194c33a8453047918d614d86350709399e16c837c9ccb00d401881bc98c314a46594983816a02122dccd2b12fe31942dc497f861e0b641bf46558caa))) (q (q (ReplayFast.packedGroup 6 0x255a2d0c53b0b4130b613385688b4303f416c8e8f0ba2184c179c2f31a95051612a80fd05b216840a285d10c263ada179c4e106fd05160a2808909420b6412a81950a760fa42dd85ef1d1e3a7c69581d71a4611d40c282f31ba5168607e82d9185a168463285cd1d6f0dfc2708c18986b146c61a4eb58402132a74fc3e91d3d3ace07c8c6e9b6b14646da4d95890a3652758cb8f07f62dba757c39f18853ab61328c8e9d4f095c71841b5837202840da4d0b98e6342a751c36303d13a7e23e8bf49d0309b42654d1388f6145c2158c7f0cfa19ec33c8cb10bd615c47408d1298c3128c630841d0b1f05b42c74bb5894639945da4e978a2e247c6af8bc88b1f0a5c2c744db984a2fe412c84da9d2b127c12b855e9d2303e416a838c89b7157c2ae844f09b53a3e0ca87fc9817302c1cb8ce688a7114c1bf4e8d84c232d2744c67d114d3a162428c5109912e765ce8b709cf3147c6844e6b8922157a334c2f50f3619a460e46358a4218d272cc0bb060d39461338cb49c930e5c4734e4188ee1e6a1a3cd57068e2fba624cc490f3538fe24281fd098a1324167843e9b6f129c0ff84c6928f0d141b649458a3211dc2168db6928702b4046493d927a251c2158942927724ec4a2497d885a10a44be4d0d8732141c1b185171a191976100865c9c7709943fd4e3984ca159271bc0730215388e1738b2a9c3b35ec5684e1384ca17726eacaed02622cba2aac3a10aa936ce17a8477078a19a42a34dab8a2e15626d3c3951a25366e2af865b0cf136665ca8af706562e3a335c38b0cd6344a6b2c0c10afd22661f7889892e7098c4b9457588fa15d20acc15902cd190e1d0810918ce13ac6b286429a2b140c68a4cbd88fa15d40b08cbc9af303cc2bf4d6f87520e7c0a6828b0ac6119c621438788ce0e1a6b6c481086a0a8629484a3098a130c20e820305420c126b5c5231d091ede12487b69acf0c0c5ec4853885a10ac4294411890e10426b2c45f0a9d34fe2188bc91b563542247c48f085a34fa67dc47719f5354624982f5096d351e243851106c614042f185eb081134fe6d98c5e8813102462f4d278756369a68bc49305ea39aa687c3a30aa9341e33585469a0707f414443178b9a319418b4cd9892212da5dec3b5177924b623d87888eef196432b857117f21dda18bc92d06fd003618b800c999320e44184ca38a76127c0ca85fa990f0e8c4454c7b8a76064c23c85fa979313fc5e44c7585ea22da4aec4ff12b930c633a86810ba618541888c55089a0dfa613c42d07092fee17a83c49773120c31b4bb5994a391a5cfc5290956107a5c5c14d04e90a2e1f0828b07c51086251842095a710dc29484a305421072566c1f11aa10c8e2f5850107d20c8a527ce1d1a0525c60ca897086470c8c3294a41894614a421a841c92eb00540714971846a321c2a64829894620a24b0c3a112bf122c2aa495d886239024acc4a30671255672c842492a70e8410c4639895a18e24a8c4770a8d150e2a18d1109ea31d24a7c2011c6d24ae0848e9f18d924a61d08e268c8f066c32348399072371244dc89b1b89249e1d0888a924b02246b143db83c606941ed417b834205ea490c24f1a0520a62408828864714042188322923f145c63e48f58a72156433d8d3f0cf12286280830d1acd22661f8843b14f1223629682651d21212612b8dc48c5b05842ba862d04411f3e104819302c208ec6ea82208f4709646ce47a1894614ac19c473983fe31ea39bc257093e06546bc41e98e6e07a442486eb8a2e12442ac86078862145c2808d6e83d3181c18788490a2e1bac0f483910f4107a60f486eb19ea22642a9c25d0aa5181e42486eb0e6e181c3e7886505ca38341088d110f461fbc12d81f11c61181e0f488490dd6155c67a8511090e10441d0888d0e72252412e821119a6181a3e7c95905ca22623d0c86518de084468880f90f9e350418483788e6f07a442486eb0e6e206c1fb88651292097470682111a22069c3c387cf02d2058412d8b748e6f23cc28889208dd72124375873704b2145c2808e348e6f23d447288a111e51bae47b850103d2212428b88f511ca247c47983e9183e120c27284eb1036082472786590cf21cdc118825319461e8437589248e6f145c2808c6b18aa127c39b492584c607fc2538637099209d405c8c289243307c47b491f91ea228447248f583d20e8442488f51036096410481e919ea371444d88f291eb07a41d0888b11ed2286187884903d233d41c88da0913b194c3088376913710c41f485170a6e140433e867b196217ac19186529117120c2aa484f8476212e6128628909323f40f48265047e389c1c883a110ca323c472830f0a76140407e83790c22206c47a82091a9d114607e853b1a96114c2e7845106fd20ee2b484671c0d20e633c85cd1b3920a621a84c48ffb0b646cc47fb8a4e0ec42b347ed840209d23eec1ff03c51ece1878da083d307a447d47ad88d2070a3d0c86504ae1f3a3bbcd6b0a8d0d9668a867a863f14041b2853284d70c7c71c838683d309ac17281e8820f041c171838e83d307a4432448d893a15620f4c1e90a2e1404246881a8e6f23d471f87ce8cbb12140e1464783f6070c6bd8d468c0708042428c9703363a9a0f4c1e911f909ae135825d0c05181e1b68961129e0d7c60887ef0766096c5dc460384d607a42808603061e) (ReplayFast.packedGroup 6 0x3044367824905521c9c0b0846b006a098c12c8b708a93304c2a4824d0d6915be01e856e9263362438b483582c219aa38acc171cf91b6e5fc891e8da339f438a46c187d23282334c1371629190e5998ab7161917a623b86688b3f068c321446b9aa61c32208cb3706562bd21f9c6d105521b6a1efc519085a317a1b3c3a318290aee0fd8e648553144420841f38746257a0e6c2590412092c52741758336122c6ee406b839a07ca027c4b5057633a2025c265075500264c3829309e613d41f783f50012012c4eb811d0232043c4f289c101ae2774196859f134a026c02789db13d225a44ec83fb141d013e025809d0136278421e89da809b145c28387770a61012e004898700960464506404b8012261c149804f021e045c4e18a09065a012c4fe809b1af626a2025c98713fe270c004829305060fbc1fa8969009627e402689a8809f00244c384f309ea035c2cf817509e613d406b804f001211ac08e8c63071a01ac04e836707be329c09b89f480d713d42368c6709e611ac08e838d18c6167c1f783f5134626e40358969135e26d41ef8ca680d70a4c2cf811d13720cb44d88c6300620fd41f986c11355013e0048031052613cc23684f507de0fd41f9804f12d2012c03580d70bd2318c63382a9136e268c4d889ab06561b0610e86c1101220d4013824d01021e02154c009009e012c03585e9023a0fd41f78969052602741b3843d055229ac4e68a191486299c1fd821d1b9d0d9e09b89f085530fd400483ef12d20a4c4c482a9087a0d9c4e789c513962744193893286cf0a4c14183ef06560d9c52e8a3f142a294c507436781820d9a2f4c98702eb1edc4f6406b87ea0fbc4b482930506261c0878a07138627e44d489ff0656013610e809d1062281421e8a0080970fd400483ef12d2261c025804d09e613d42cf80d7021e01aa027c987009e27f450389c30152030450281eb06ce280a027c00908d613cc27a811d021e318c1c680d70b3e013c0ba89b7066e24c20bac335013a026c5168a2f05520cdc515404f809e17a4498809d013628b44c48174926326bc4d9898b136917a6279804f09da0a5c1aa81750136268c0608367136d167e01883f507e634f21b3c04b05260cac2c0417585260a0c51789c7145228c40608367126a0e544984009930e012c1498283134202844cc899713120aa40048a2b13fa276c517833702ea046c4e38a29018216020bac293132228c2004c9a1012e261c00481db04e626a2004c997087a26644c482a9130e012c027804d0526266c1398a0713f63b0c5018277066e0a742cf85e9001205d24cdc98704e6275a4c4c4ed09e626241aa4997932e26824ccc9a1014629946dd89871419265e0518a6493230c9c461498b855226261608dd0930f027c04c89bf1336261c4c589890bb629524c5c09f137e29644cd843d133e02644c381db132207ac4cc8417132e010c6f3898a932f0a4c1f783f1006a1d041fd898e9317027c4df898b137e027c52c8099130e266c754812f132d3aa60ee8cd4937f02646bd89be83d70fc41f981ea887b0b3c21e4a5994b235ec7624de9855e2fca50dc0af1d91277e50f822b13bd06260c681891bae286a6b2c3ef07e210c421687428c5b14343164a59814a027c4c949e381ee03bc4f14a558256262a50fc041007e287a0b9ca5514b10546634818a817f29ac6f48a5c80d727e40ed89fb02a202fc03580ab138605cc4ff85931d8d298e53182e714b913060768d64887b0fbc1f884c108792956533833713c90a4e1498a549a0f29e47548a648a0b141423d8d069da723bc07e886e9da313b42798ecf808a01241aa4ecd88b6139c2a74d3d808634f2154c3f107e60aa20edc1db18d101ee03280a100f53b2e32c852e9d9307746764ec7843a037a073c0c101da039a762c099014a26ba457cc6908b618dc750873890b710ac21489108f6f1edc095812d13491ede4eb813713511dbe3b788af0f6e216a761ca0313f6105c5054ec19d8229e2529ca5307f62852760ca25082e297a75fca7914aa0fec50e4a019402282a514ca29145d076623684f503b1212e2ba884b1b393af616884d49d770fbc1fa8168902327f40d689fe8edf1dbc127824d10210a4e1f783f3052537366e689d293ef27a409589f693ab27544d3813113d93ae61cc88d29d6f0e0c1da41d983b2319a500ca0113f1040e1fa83f30205341e68383fc9453271c1958a2898c7116c273811d0a9d28de50e8a37035e2682081c10318c53aa625a8a369bcf033c6f34ea1859e13521d5c3ab0acd3a7e0f488f897cb2d9c5f283c317b93a3e1e083bf17b115de28b83930a023a8c6858576979f3a8c2994ae997b62ba41738bce928b13f44a24bd397be2f4c1738aec97e314645f84e7d893a36aa6fcc4a90a4639f21acc04500920d626bbc2591a82303460c42dd85ba0dfa698c0491bf1324675084670ad131e607c8c489863127c2674b4f8ba6111c63c4b1b98e61374648492188fe248256bc08d19da34c2227c12d15ad0c5e1888c31062e08f433c844f18a917c66358c530be10aa616082a882fb05f470d455b87d23aa226ac3f107de10fa267c55b099e13546bb44cf98aa133c2ad4425991e060215fc4770a9109fe212841f04fe0afa565cacb169e04c458d4e6f963a04c4568437b85b20dea4bbc5411cdd255e751897706ba)) (q (ReplayFast.packedGroup 6 0xb7618982dc8c73099c31c431d842a0c720eac12f03a9114612a8450891f146424740238a56008a354c50d19791a7e28687ce8a9714242a5469b8a721ff234cc5171c6518e60cd863881bf030406f4691814e37a2347cb69178204d457645ed8ae217341048d93089208d2069c0d3045d0e0600781090702091a2bdcb2d15d604c45b344f98e221bb436e84f905ea1be42f6857b124e167e34d87088af7010c3488aea89f3015c27c801905221b742bd86ed0bda0224350868f008a015c37283990e12167c366825918e219fc2b98bc7064e0f2c0988373165115ee0218ae280d706142bd806a8d1f010c34c44f98dba1a3c37684f90d370e6437244f98dda1a3c2f6804309f20edc34c86bd05ea0c6424e80490a121be452086f50a3a0734366825d12551a6656f869180922f741738bd08d1f1c2471085ec86ab14b41aa468b8a2e36c42464689877a2d722f6c3b50092010c5e986dc89f301240218ae8883337b46c0407b836201ea201c00f18510a3613b82ad051905f627c8d830806110c21f84a302f90ba628d8493053610b420c85ed05d11a1e28b851d12c91a1627e85071271193627e850918ed107e23a851b06c234fa207c51b06c22f2210dc249128205840d5817582d62dca02dc0f5014e36f201bc507072e339c52840359a4633044bf4033886e130a018c00f1cbe09d2008c05915dd003e01881750d0a016c0088033001e1a7a008c035006e103c326840c801f016c008817500621a14647818100b2003a02dc0310d0a323c10d805b088101665e181d1170d00ce0188685191e107c37984290ddd003e0ba800f00b2023435c8033006a2b0c54c821d159d1a1613280308ca714241258970883f086c37b43258a122542154c4771c49086e755803083a7149c71c40318e1a1a2c154821b0d52127c0e98031091639946ee89110e9607bc0cf84750dae095c19287530852365c63543258d1600c40e986c9091637740cf86d70e5a0824354825705521d2c28683e90436244423a8469031e39940f7849f0a6e0c9462b867d0cf634bc3298529061a1cd2192c68b0062074c2458ddd033e1b5c354825705521d2c10d891108ea11a40c78e6503de127c28a8d2f0cfa39aa018c6890d52086c018841f0d160c940b086be883f1b1c0f886848063086c02c8175040a00c401a841f0d0a13065b786991515107e02c821b02ea0814019803516de2bdc10e8b88864b01640ba8205055200d43a2868f0d8a07c45b784c11711074e34581d3064a122c65b432583a61a2c354849f0a2e0aa420f83250d961bba260c033006206cc10e8a80864b016410d8175040a1a2c15486a9006a1d14363869104ba0584192441f8d16074c10d805b0552110c3548031006a00dc0f78e65083e1d14363869104ba058412d8b9d03622a1a20fc1ef1cca1aa434d81f10982096c1f9c4ff0a2e38d20e9c5170d521a6c1f981d303de07c473284c10d0e13fc21882571c650fce28b868b0552086c354803300621d1436986c707d213fc12b82091ac219e42e68c190e5603e4727812707421cea0e9c21b00b61a2c15484430d52127c34d86b5091637740c784690d9e0fcc12b8dc50cfa19ec2dd85eb1a1e074c393873f02da0f7c3a0852b083d1b3e28b86a9093e1b2e27f8475086236b235ac21b0d521a6c0ba8059040a1ad42608ea70d0d1ad610d805b0d160aa422186a90d361ad41f986c504ae20e235ac035086238c45b6825702c21ad2361c6db0c891a660d98b888d171a6c382421b84361a2c01886990d8606bc54646c38d16086c35fc699006a2dca34cc031006a2a2210dc68b04361a6412486cb0d161afc10d469984361a2c34c86b50d7f1aa4018803504ba096c72146998d32222c1c886c90a2e1aa412b8d610cf2249c63285cd0cca1b0a34cc6a90d361a2c12d8191093e157c33e85bb1a561c8234ac2090e6d086e34d821b0e090c9612d8b6a84371a2c0198035006e0aa460f8a4716e62be45d284fb0436058435c421b8a6e1b143a587270436145c19583251ad11a2e01880350c561a5428b869b0d521a643428d410cf61a2c68a8c871d451a6601880350c561a62351c24b0d451aa60ba869e8d47095c0ca8c30899f0934267469b8dc21a8c34d85170df91a8e33c85cd0ae205d434f86b90d1a304c3658e0d0d111a6e0ba869b1ac2315424e86a28d3705d46a082591a121a6c17286a88d1b095c4c245498cfa17e466c44c18d320aa434744b9892212e2235c25f04e90aee01e84c082eb05d42a4846b057619bc3338cb117f231fc35f872882eb152423581750dfa13f415d8d130cce2fe473e868d084e24c2346c46b02ea1bf428b82bb0cda17ac27e85308a9311ac15d866717f231fc37e846b0576199c5fc8e7d0d1a152473f87168a931bf423582bb0cce2fe436842bb82ea0aec23f86fd09fa30442a4468d88d61bf448f8e7d0e350ffe240840c85770ffc15d868a87ff0ffc15d846b02ea1bf428b82430212342434643ff82ea0ffc15d8c9f0d0d0ffe23581750dfa13f428b83ff092211dc26643ff8d1232ec37b41758e0a0ffc0ba868887ff1c141ff82a90ddd0ffe35c86cf02c21bf423e846b04c61bac37b84ff08d6145c2418bb903fe222c39c842704ea0ffc1ee8cb11d46197c299493387460dca35fcd8912e6109c34585750d7d1b3e35f81750d16) (ReplayFast.packedGroup 6 0x21f23e1c2590f852756231845b09aa130a225c393061e112a4e8c9d1026604c456a49d1964204d455249cf85a20b3426542b785260adc1568a5c8a9709542a549cd8cea3842306c3930c19272e685861c8c470f1c2b98622938f095432947c384b61f0a4e2c2570ca522a612c88a8938722ac12a8804938327dc50541df83be300247ccbe917be0f045b444f188ee13c23e7c5250acd073e66281cb039e2b1a39ac7350f9e04e409d8aa88f9f2ad409e8b0a8e6b2b645928137168907a647c81e9118d19a633487350f9d26c676689b114e526fe67189b99baa2da24dbcbbf165a04f457549b58036038a4d8c103194d034e27b80d288170e4c205466981f219a2384c4790e11264623b8d50892b1254697406b807e01aa3ffc52918c117662538e3e86471764191404f8152013a0e6c50903991bde29486f68fdf26445db47e98fde1fa43f583950fcd1fde2728e988fdf1fbc1c983990fed1fbe3f783970ffd242e5ef8beb173123fe47f890a935f315c62c84b883cb116423081e493571e140f887cc934b11d423c878893472da45a4812b165d242e48589029337044c42a4985813a02a456443d59c26261406483d4932f39bc5a843d5933635ec132836d07aa265c4c2499b93360db24cfcb1902662e324cdc3cd07aa04a24ccc099013e29fa4cbc5e70d7920de41b8b5e8f6f1edc4ea499396622c6425a8b2a932312d45e1498586da0f541e68123024a35fc6bd89849317257c2d9c5b301c52616132800688a3048c6bf898502490c4618884509313077460049859af621524bec12d15b125e646288b11186126446546439572190c096812b1545215642a8979156a04c45854979825a04ac5544085962604f455e406d80da021227ac3830749035e27a84f301ad25c602b836e92bb01741b741c588b611b40e248f398ea23ca4aac45b08da070a002c0050b01254e22f8d248f5b11643d646518a06194476548ff886210b447f415782ae05a2339cd6b068219ca428c4af10a610c4428494192fa398c4bc480b90360bd440947fd852606f44c98a2714661d2c508437185860dc2003c80b000d035e06b86c886170b341854643955e04c458240078c861ff4555813d1601000e0958133168500060018001005e15f42c4807d000e33da000c5890001227644e8b3c927f12bc49cc2cb11f122765a6812b16311af635e8ad916b204c459241a18342066c0b24731913a1cc249acb0702662d02498cb0702622ac247ac01d0042042a44ec89d025a04ac549489d95e604dc54b480b8ffa202c09a81331539002e0058084910f221c44e80a3013a29ea44eca85012e2aea443c09f014e026453e485596762b0409b8b16906f2b8c0988b2a8b370b1c2cd483387822e4a3a2cac9169a04c458c459b816e166a370cb470dc22d7a398ca9515ea04c457846e182562caa0d7c1af0e8916ce00d80848b37002c70b4599866e1cc2128c59b051908ce73b82330b3216cc128457784221b82270c30f0aed09f6706825d04f9102e18784e08597244417a88bc84fb121c28882171c960b2c13e82170a22307c2438d430a56102a354c20904921aa2405cb03166604c455647fd8ffa04ec0978139153d1ff6321812d02562a82334c7cf0cd204ac55347cf967219a455f46c595920b9c5c844c195360b9c57e448989822a24362444b889623d2201c0b9080511c60cd83ef091211c2267c193099d157628f855c8f73006c04642a5815a394c152479f861e102628084088e2b1c545fd4669825a19a2302c29b0ca2181462547698c3a0f1a11ec193047902be05782748ebf02242b047539b162f7a3a5c1b30e8b0fec3c4474180ba081239fc86b0e77219417a885c8e6f2cf45a384b51695086e41b879f0436221a39acb0902622aca396c67b18d51cae12d875e8e53096c3dc472784a609d2291c523185d1c862808bce8d3730ac706869b047e0b94478469b847e1a6c18788d28d371c842a98391047e25246378c11031e03e448383e908fa1f641bc86130d362302390c23f0f2109a629c8c4e848711844a441ed8956068c134817f0486395403981ec8e371da4126880a8d830824360471790662154287893e8e1b125c2488d388bdb092c2f644b787423462226c49305ea12da225c44d08962272123c109048d13866828622809f0634027423789c208da311c67f1ab631c42af86230e1a03f443c46238c4619fc6ad8c710abe21e4386c49f18221f8a311c67f0ba6339433f855e88130d8c204406f80de021225bc3c50c4612da384c1f11cc11c1605b830682970c040a545ad870a314c62d40cb8196038a0ecc51106cd058e0b1821d0b5a165c06f400f801e0762081c00f02051bf60078d30848f003c12346f7801e255232ac00f0ca91bce00789528ddf003c736426b801e09aa370c00f19a50c8600783208db7003c72f46d7801e38aa369c00f1949086600782188da3003c6ac46cf801e3342366c00f17ed1b2e0078c9a8d93003c62e46c7801e30da013c00f004d017e007805e8d8b2a340d78b72884b354c21246bf801e0b3464546bd993204f409a8b168aef0eec2bb46b984022ed235ac47d12b91a4602086908ca7082432943178a3e0c5a34fc5071d0518d62838c0a8c5b11f4316404b8a4a012a13fc46704fd126624c86348757092434f40df81da037a189c5250755)))) (q (q (q (ReplayFast.packedGroup 6 0x25a408b807b1b2a22bc6ba818b00e22832007c02f04e6116c2738551001d014e00d8982801f003c017800900a62684231845b0986375c03dca7905260a0c1f783f11d7e263c511405388c60fbc1f88ebd087613546e484af058a00ec72388af1d761dac4ff898700a500be06b811b01ae0024236845b07ea047c0e1802f06e60b440b281c0805f002406b811f022a05a40e281eb13da2634236845b03860a4c01783ef1bae277c0a887fd031206bc0d881db095e07e462285bf01ee161c4f9807b1339076e0048302838b116c23184c708da070c1f78dd70ffa1bb40d8845b08c6131c6e48d070f5d0546236845b037e0a4c14183ef102103c622d8de281af05440788009038a3aec4aa8081022e251c06b41c588b611b40df874b08b6118c26281c50616341a0e2c91107de0fc4484898f10a629e20a8cebd01e101c64eb8293005e0a0c4c3857902a216544e489ef149a01c2078c46308b603c40b4c3f107de28a421d41518ea604bc09a89a681e313144ca4009801205440e2811f087a03c20a8c009038a0f641ee83bb07de0fd40a881eb13da00ec10088af02d2275c36441c5838a28a41f783f10876047c0ed41c5801228a40a8c3d913290026231800907de116c1f88ebd098629e46f085d6801305340a88887022a1d1c00480f19bae0712004c4d5058a00ec1f883ef08c610ec7238ebb115e12bc15a83bb18820024078860b0f6e27ea029c2b51366014a3a3c887022a05443dc83ef1bae1ff40c4845b08c6131c50383bb04ea341c11482b507de03c44e0860b1bc21d1a443c151024224ec443846308b6274a443c9d7056a0eec23183ef07e210ec25789c31c8e22bc44389ad1d76014a4e9c4c3132b0a4c1418dcd127b167c44c493b88da116c0e189950f73118c1f7845b07e2132421d47b7930e014a2cfc3ef07e224ec2cf4151823e045c1dd893d02a20eec6ba83ef07ea25a43db89d7056a08ac4d686c9852600bc50689e313a505461f783f512d202d415a846307e2020472381fb0d9210ec0a88c6913ae1ee44d68a0d052600bc4e9c9870b4d24f613a893d1aea08a43db493d810208a406b46ed87de0fc44e98a450baf23fc480405380a627ec0a385a90bbe0bf450b4053852600bc02985a70bae0bf4502459f87de0fc449e41739da2012402286e70dda167c0b949e793ce1b9a193c32714dd274e1498a1307f629124d0cdd7023e07160e2874b85260fbc5248a7913421d2c50e498f9492274c10e8a1c836306b40d8898e932b3aec0e041db9bae0706236845b03820a4c14183ef145900ee01d81db143d20464fc8a0110221e220d7c29307de265450981af14890c1602b8055060926364c389fd01422632503c987140a02a44fe49ed94320a4a305c293005e15e42d38587140a27b4305898c93f727e40c189fa93c728740c18a24936727fc07b8a4281e3278c078403b808200ec4d942b585260acc15a8a6093af377c6f240f1940e03c44eb4a179442060c50b472b86da1caa517cc01000d28b675f8a370f1128a6231845b14521312515c05709a928a675084c894070b9c5014a27976e0f0c5dd489f913e04d40978ab4877b2eb45d583bd175105662758dc102b1109629384248b87132c2e184c894330ab415a8a56884b109411744a5894a0ed250ac5171b4a14ca1a9c3530dfa1fda0e7c1cf171a2df40e88ac89423118465c458384ee0ab42c1829c86a7139427483528adf03042b7409b82b2319a035c09b00d5283e40588209417058423e81b88ed3342c3b44a0991660bd446e4a03855e32724fbcd150cf527d627e895093e311fc5fa49e588621aa24bdc2d910b925064a0897a867b2fbc19e8d568b7b39f42de8d5c8ca313f415f866d0bd639d211cc2090ca108de11b8238867b039419e4181830208ba21bc4310ae90c5e10483168513128c295843705120b046ff49db89fa32346ae41fd894e07f472243c1981a0f023f7c45f08ce130a315c7ef1719000e315800316ad26a601580291505203649a88c306c6237a3a9c9ed027626a22d7c80d166e2d4c09c8b1088e311c40cd8a688b1b1d4c5b441f5814201ec0d8858d0b5e07d221cc43900bd01de66684bf097a01da4e8c45f08ce131a315c0030c5521360e581851b8d113e426812f089d21365a181351565000e4268002938707fc70c400380062c2249ac36106ba233a44fcb3b158204ec5ac4485897a1212426c12f02562c8a406cb1f12691cae39581e888d707fc23547b18e7e206c12588fa810b27440428b548efb096c4a5476b8ed61ec4127877c8ed72134406824d0ed51ec63d88249113d18ae59c81391629121625f820113b50f0612b8c18833b0804242862b038606740b3413f878204fa2a4c5491cd522a602e8442901f09643bd4779915209643bc824f101d1f0e3e189c28bf701a403385fa93c33ae448d406d816e01b212fc1a304be3252404c24d049e2022496c47f125902f604180bc8e570edc4ec47298f8a0964394824f0e551f1612c87c4929713f44a547c584b61f12327c5170c9e14c24eec4ff0a61255e40e824b10cd0efe1df89dc8d8314ec360494d81c61b3249bc957126e0d841ae894c8d131a245f249d993b22fa24eecb6517b60f0c5f146899d1e2d8c1de8b5e877f0efc3448b60877f0efc1e08bd693b702dc03749d996d20efc5f3487d9956) (ReplayFast.packedGroup 6 0x19ec2f585170dce1bcc46a803b11b220345e4403b8bd6178c28b8511090e00ec46143598526230a185c81711c20c2c471833b10c238343c18c111c521f2a19dc259064f092c26d85ed0cce19e4607430b902e238446b8eab11ba0c2c43082a91c061f2c33785f911be22cc4c88427085a362446d430b85ca0ec473942b5861e1da2149c5171ab60a0e6af8c5e846f07fc39c82631b2205fc1ed41f98da61b2c26441eb885a12620a5c6150ae618046e583c702560cea08fc2f5116901363698003009a06bc1cf820103d615141c883e506e6047c6d4892d02960c9a0d7c36b0d950136369804d073e07ac001854507220f941b9811f0946391c11b814b8506052a026c00307b20dac0268e470f5a020c02f404d87b228444a4839f06b607ac1c887270996109c2a281af056a1dbc026828303f106be32681af06de15140fc8283119d07e6149830a835f06bc2a6866718e6309443881f906b10dbe28b89da83d707fc369873903fa132c644811f07c9079e50881e68007000c7558e13011b0f34081400383d6040c1e680031aaa25744df400383d6040c1e6895d00060234334822901ad02366ed808d061326d4090400384c634dc06b80031aea35fc09041eb8da607aa11bc293064d07ae0f5839f07720f920fec1ff0e72098c0bf81e483d70f6411b895d079a07f46aa81ea83fb0f6411b83cd03fa268c075836f00360c244e741fd9afe07f46008668861308044c18120846f07fc0fecdf5099507ae0f589a283f303f411b411f879e040c1cf83a3023e052c1b983b882970f3c1c8814b04021fb472387ad022e35ec114885482970ad446788d30b7a22c208fc3a302060f3c0fc839106e607f414182010fda391c74287ad0996094c08b811f1af6020c20282290872052c23d8957120622dc2de890682970c241ee80fd0c86052c498841087bb0c3c601850710f90c264118037061222b2141c30f0506300c43683dd0faa1ce4239803710450f761878c0304ae0f743468b4f0ca50f76331876c83fb0f3c1cf839107ba080472381fd0f5a132c193808308f610e447343dd87220a4c65f832686e7252423485771422144c10182b6861321a44bd8c6b06122ff2141c1af0ede0a0a193c30b064e0d6412c894a86b3211c4e387f8864f1f043be88968617224c4b68843138a1fd215bc4810872130a15ac8090ee6092c3b3429d83fa06c60d88ccd192d0a4e23f8784850718d446041038506040c1cf83a311dd040e141810305260e7c47542939aa6347c23b839f0722012c756829311aa23b445a8e4d11d10a4e43f87e7138e20ba141c10305060a4c1cf83a31a3e354c4378ed3117e1f5c12a81950b7207bc132827485270e8c468428382060e441418d1f1aa62084435854b0fa50a0e081839108ee347c6a9804b1d5a19341498283006e205c411881f1c0a204a149c47710be1f244e38814850711dc0c5c69f10b9040e1d1839f020623bc081839f11d60a0c081839f0722062c34289510cce2fe448f8e6b04b2224a0c5c28302060e7c342839112a219bc2fc84770922062c1f282f1097607bc12e82748507040c1cf88f082070e8c1c882830526040c43787b311a1040e081886b0f662332081c477053a0c3c6d08102853b217c07e84f085270e8c48d82830722234c48a887108ee209c01bc0fd0a0e0824125854d006e199c22a895a85070e8c1c88c111c1a0974637827501f2081405d8cf905060a4c48e86150ce219fc14e84d3123e245a14ec5071a6a151a149c8d109e22332141c39111a6247430a86711236209c699879083f30e7c1dc41eb99da26e203bc25b0ebd0026004807683b70024242406f801201ba065c00901950716004841882fb00240be41c1801225da0d8c0091c5d06be23f8790833f065466f418b8722134c4a8866717f203de48f88a718fe03dc3fa4189830a374a0b9c277053905a62308469098505462538d0281a3002461d80d082971cc419586428137253c0cf809a820721c460d885c81ef07b44b240f19b1221a206bc0d7089e2ce409d8abe81af113c5ab40d384a6227a05fc3bb126d01ee27780d280770e4c3cf402f8746262a007c47f099d00260078057005e0dcc004845b09ce153c0078009005e05ca007c0091d9a003c0048103194e00be0a683f1005e011c0248a2b00763b0c37a407187f61d0a01dc02f00f600bc5158045008627a409889ba805f00244d8803b00e200bc1e9807b145629d2038c03b00e201ee1f783f10e021bd421586f080e3010c0248a2b1376298c36e403b81e202fc038803b00f6116c23186bf098901ee03d8898817f3a84038407b87e20fbc47f890110b62422038c0bf08c6116c261800f00e201ec44c40bf9d7a00ea03dc3ef07e225042cf8de11c9101c60048102807700241f3803b02960bfc61c800907ce00ec0a584630d9a3a846ca403b8526003c193893c801f29cc004c009001e00ec02b837280770024017ced114560124023804507e229bc4f58ec10b32297a007c0090092011427684f3001e0d644b889e6801f00245158049008a015c1f783cd079e2754768800f0dce02fc6b28de10e99003e7688a2b009201141f783f10e661d243a8885b017d002653b802f04e600bc007843d134213b4017846304da159400786bf087a07ac15b803b001201c475b812080e3118c21e83ef07ea)) (q (ReplayFast.packedGroup 6 0x2b6c03180691536058c01481ab0b2e166c3488ae280d30114554805b8226016a031c047158e01145548a7f0366058c4ba8a9a8017011c5638183008a2aa4077804915ba3634156800b14fe26640d986768017002c0318a9a8017011c56380451552015402b81630356002a031c0450286266a02dc12b156900a610e80de800b00a45a6800500b62c6459e813904de2e3202dc029169a001458c8e09159204f4619400580b62e4c05c8c4115ee018c0878e0915162b2404b806905560b3416382c1172a2e3c6cc8b9101ea0012031c05b1726310457b806301ea2e54166807280c7310457b8b3d0186016c5c9804508062e6c03982cd00c501ce02d8b93017201a6022805e80c72e5415e8af7058e0b045c78d99172203842c985970bca178414683f71d62018c19a8369085605ca031c0eb0042059a02dc05b0286182202dcc4100c62bdc5c4822b167a2e340a48069063a011402f82ab16fa00fc178802b14762e6409d8def1bfa07145648b9501ea01cc5b7821d030639dc11985970912016c5f9407380e6007404740739b06059c20382d280d32cf45c680eb003604ec0478ac880c73824564810f151637ec2c2859100c6028c067822b18662df40e8808b173237f43624067837a1eb44a9847080b735ec4c240418b1637ea014c143008222743a2802916322e642ed8b93018e01cc04a803d133e03cc51c8a3500b62e5c41985a7025a051c0978a8b0b4a16a42c385df1a8a01f417c82fd08f201a40338e69092618f202dc1430082227402d81171515016e0208b19028622743a28b99022a2bdc060899f17120e0c01485db1726031c0398095026604ac01e80f3147228d402d8b9b099604bc2d3857d17e635e41dd85890b2e037c10e8b6f02fa23d46f8816682fb0e4426984b1096619dc03e85fb0356093c309867d02d624747358c2b04c225ba02dc0411632050c44e87451732045457b80c11712176c5c9817d030e2e546cc805b043a10145b74187879a108a0bec14300821d1444e8b191732176c5c98073012a03cc0608d850b2a16940a383bb07862e541b88e9b172216045c7412f830e089c5be412d8082050c6bd8744805300ac0148af702262a2a063c2b9055e0acc5ca8b91171e02c61a08cfc80832e641d78b95018e2cf402083c31726176c564813507b101061d78b9501620d2c5c88c4115ee00ac09782b1008203cc09685a6825f027c04c8a8b1af62b22096c0c7167a02c41a68349069628ec114822b044a2e345be81350306061c5648b6f173605f402e8ce2818f04bc1ec40b181d6033c59e812d1592050c063801b075e023c04980b1063a354c1db83b907bb0e7c1f34095812a023a1d7c3af07b308a45c643af825e2cf42f38b9881e703bc0798b1918822bda1bcc19103e212521b9c04510a90d9e2568564849b092c126875c85e703f416c82f286bb10b421488a485330a64217863286af0d5c38d824f04961dd21abc8950f56092442243478a6a27c219cc2eb0bde3a22185c2490d2908e67238a5b0339052e01d8239074607a41d088c5119e146c49a8391185623245e4814b0cc108e601d83a303d224d425783a1047223b449c860d117908e601d851b061a0e8c0f4893506da0e841c8823504720c2c6118661081e22dc28d830b0cc20c3428884871a8e102430886210bfa0de41e385f702560d5a11cc8f1047e09946158a6d14e2218c40c8c8f11fe08e211ac3b3007608d41d18e9f06ba0e842ab836d075e2f9a11ac88b067220844458339076600ec1ec835f061a147c2ab8537046a3a7c39581431a2a188433d83c71ab60e4c12c8372846b33d4445890107d2343c1b3895f08c213ac3c5894910d608e436082090326092421585cf046a2eac4848253068e1f0a19cc3b300760f6467a891f0cf617ac5d088ff0a560f74687845906710f761af851f0bd62f242ab8e9f0e56050c63a8e0a87b300ec1d98cf51116244448183d90aa621b21ecc30d0a3e208c360867b04b2315a1d9c8cf07660f641ed8431118e0e8c687895f08c220543c089490d52217a1edc8c7190e23321d9c03b07b6233c1dd8557119a0db449383b287b7233c1b0851f18fa3a5c33f88c91c4233d4462839102950f660f483a319ea23221d9c3b3195d0dce43586f90de623aa185c35d0726052a14ecd5b12b219ea01dc81711be0f64430830b11c200ec14e87cb06e60f6a14ec3d910c20dbc471830b11c2230c61588d9041214f413182591136380446e829d0f050f661ec8c110f950f6618588e100760f641edcc8711b90f6640b836f11c60c2c47088df0a2e0dcc430827d118623643038d4086e70dbc471830b11c200ec12b883903e61e0a1b7c30b11c200ec1b5c3a306b30994713430b91be0dac46e847706b2218440b824b0616238c3288e2511b6148c3e5436b86163aac47143598616347c471430b86160d6446e849108ee367c46f430b86d6218446f851706150dae125881686b322cc24e836b10c20d640e6881686d70dac7068783049e205a1b5c03b029a09742358ba304b61f2a1acc51711bd0c2e01d86e70dae230c68488d48077235c01d836d101a3aac5048d6680770c2c46b803b11ba249c1d9836d101a2f9a01dc8d711c60c2c46f891f0cf60d6446c8e21007623521acc8e306d6218412c88df11ae10c41ac436b91c60c2c46f88d7123e) (ReplayFast.packedGroup 6 0x23243c08157190105ee0bd885e8313022424d829b070a0bb4177842705e2115469684ca82fb23440c488d3033a05f442f419d81be232c468818911a631fc33c857102f6304c40a41899d5623320bec33b1029037e466818911a605f4569881501be231c0ce87c903fa0c04008419d919e145c19a85030946104c0ce88c9034a109c458825b093e02246a0867d196217bc2ba87811c8e0bc42b082ed088e160c1fe41a5919e145c0d2419d919e145c0d640df919e0624469851702fa20540ce87c901be23240d6c435034b1ffc458419d846e120c468833b03da217a06fc18911a6233c1dd8815093e037c12d849f0776145c46881cd08f6252c42f8391006a329a06fc18911a605f446788150a06120c06f82a0831305f429484a30dbe1b8c69388c71d1a39446b6885f0ac61f2445888c9028a23120bec17d03073aac469417d8766234446188151162233c28184a3093a316c33c857118261e046ca80df884e193a019c0330946037a019c4a305fe00ca0bdce0d0f0105d642f8815119e08242888e21118a307c67a88cd0722247c33c8c650b9a09646414173840209d408e819c82cf06ac124816102e9058e1d18552826330d46af8c7e825f010c2e1412d8a06145c49041138c9a0afa014cc2b0875001e0038028809b001c026410b800e0ada077c007035d037e00381f88007001c00140c3800e091a059c007048901c6003838080bf001c35f4059800e1ae202bc0070de5015600386548093001c1354047800e15da022c0070641010e00386d28073001c0594035800e0862016c0070da1009e00386ce802f001c3654013800e009a008c00700bd002e23c8378800f0044024800b00aa001c0168758800f002c0248017029a00e40238043008a00d407781e3000e1b540fd80f904b21a4c31386750d02004a01ac2630091004e01c855d0025002e00584af0069015660880498dba058c35040138026012435381630e250126005805500ae0c1c016c26301dd004600b814d002100564e583c4802701140098043002e05344dc40138026053400b4013802e016407c800b05e200540098043008a0f4c1e783a70022037c0858d11005a01242bd405980860dca01cc7111d5600e2024c6e9072e1b9201cc00b006b015402b8306805b1cbc391873d006a1ac200cc265054d005e182800b8016010c022801709f200644dc8eb710a90066005801709f2010c02281110059005e0a680710db9004602a80150746257c4a6400b8032004438e8043001637e438c804700ae354c13286a508821c7c21680588023006400880490086002c13280f28023094c0088017008a084421240119bf2012402180571aa600e422080110d5a1aac216800b17aa2f8417386a4802337e402b80390882010c089801100160744061411384aa1b5201ccd530d5e095436c40119bf2004421687188023094c02380430021006600c812d00720274392825b01de1a9204ec527196900e600c8bb700922ecc1578043001602740238b81008a2c9409684af0072005c0898afb005603b417d8a030be606140c18587000a2dd46fd816503762a3a089c019176e01245d982af0086002c0228b25025a12bc04e82fb0be6161c09b8dfb168a044c547412d803201240218045001603cc09e8e23164d03ce5db82e71765030e021800b0092011c5c182e71709006600c82650e4a010c0058047011201c43598271094e079a038c04300922d6c0058045106e04c41738b26803303cc36e8c2b161e015c00c8291002a038c021800b0092011c01c804500e2027417384c1164e2e0c5e28b7701da030415981830afe0cac1968bcd12662f42038c0c30032015c1488b0f178e2de40248bcb0086002c0238057087e2f84097807081e71b74079812c825f0b9c20b8b84825b094c63886790ae219ec2f5867d196212740248047025a1d6c3a68c47025e1d5421084a3084e391c136838b0d2e06b4002412f80ae104c21f8e80825b145c09684fd025e193a096c049008e1d3c4ee83ed084e10843ab40f38086002c24080f30e72022435840f3890236a4021800b01e61ce404486aa81e71204021800b01e61ce404486ae81e703cc096816380860224005412f884e3a02096c2530902127439c8683001e097434e40f384a631c433d85eb01e6109c75a40f389fa147429840ef808e010c3ee40e9923e145c14140df8a5a13dc76740c784b231c2061c049008e128c70d40b9824a032409440a58a2e36c46e240958a1e16aa047c49d01120ce2045c089094234ac0c481d680e71ce42a18ccd04bd01a625682670c8d018e5138b5880b72d644be8b4480a3391c6ca82cf047100a62968c8502fe2fbc255817b034a0a8c37b86ef01d2355a005cad100162b04014810f008a00b61378734805325d454d802914fe01145548047158e0144562802d161d01460d98162805b2b6c0228aa901da03040058ac100922b7402b83f7005a0cb41958aeb038e2b9a016c25101c1002e0248add002e002c5628165161e06ac1fb802d14fe26640148adb04ee01440248add15b60ab40d58045155203bc6c68676805b002c562801702ca011c5638045155206ec0028185014a00b402d8a9a805b0114554814300922b740148adb055a0aec42a832d022e2baa014c01900ae0a3a005c045155203bc0248add008e2b1c01681830016))) (q (q (ReplayFast.packedGroup 6 0x5603a80150106209c03e80c507f201f428680a51236335c04d807d872e01f2062c015104e031406d85fc818b1434052891b08f6031420080db0c510316187850d0666087406280a5123611ec2a6866718e60c3c1bb407d814a246a032c2090496330a00ac083104e14341fb83e90a7203dc10d830f0e1e1c2c3c8887108fa05841048249032601940ae8cc7036a06e40c68105002a01f406e858904420eac2d885c90b8a03fc6588c2509c610046ce82850ad6054c0e5814482bb092410481610a1a0572082c193049208240b0847d0a1a15f42c48105037205762da85c7043d051620a8176820b005403e40658866246200ac24900ca0b7c00a40f7904e234c3c8869b12360e5c699866701b731cc04dcc931181020e469808308ea209c286809b0c52199c2ba8791014a18fc48d409b8136031616c88c0813731cc469809b10e239c4460409b86ea002c48d8c7317f900de1cb8036810701d40418915018a209c48d8397106a1e4406d8871072e0fdc4a7809b02ba03e4460838b1b46399a06dc82712360e5c23d8036818b321c48a408381063a8c48c408391fa0e4c385870f061e209c2868083123611ec6558da70cd6141431d865b0cda057c143861f0bc60f1419880a701ba3272041c3930e161c3c187850d014a1e4423e81610aea0314314862f0c620a1c1428c730ae617fc2db8e8706ee0cc422a82df01ba036c1e383c5014e0bec64e85f50be615ac2c3820b02a637cc0c281b6802b0c3c0c98209075608ec2e885d319621854604832d06f9002e03a800b02c63a7a005c0830d3609f400580151822020c0a2869a802b0eec75185010a2e124429b830f072636ac2258015056a03a474b867d0cf619e410384b50b76319468a8d11123a07543de400b8d36020c248800b0ab219e463288ed07263acc48e400b8d36020c28a81050d0e304407b8e0d189a1fd433e87a904b6002a082c27d18220e4c34d84d709b212447068c6f1292269407c818f081609a416c825b0fc5020e12e808302e2307c27584e91856222c24183bb00ea08fc10b8241180a11940808105022a11bc14a801305020ed46ec8afe82e3020c03a869b1222138447540838486020a0abc5010a0613fc418414b8352041463641459c1a31340a5827d134a051421886c30971052e70689aa828b269428b87f10f12096c6a081f10cfa26bc658842d028a14ac1bc41458f4a20fc21b896282631e8c12c89cc825b1a7c4424117885610b445140df87823a52068c30d07d6148430240c58a16337419740a59c1a00a2028c91d00e900a6052802900a2257c1d088f080a301d40288029014a2462028c029014a0144245808318462302014c95f00ea07cc02880c5074207a40a5802910c6308c42e40298a4a12bc0688c2f04ca30ac3e68c8f04aa23fc01440d1984630ac29284af185e1f1c45b826504aa10c46478028818b0e840f981e900a223b40a586fb0dfe21b466d8c2b0faa22f40a28902814b029443680a5018a07cc47681e904b203f42058074818b122c02880a5074212dc2748511010612bc411890308ea124429b886d046a09642af82cb0cfa19e42a485f90b9a109c47f84bb03de03142ad8e9119bd03160c78195037e1f5461e8b9e814b01d4062848b1a1e3a8c06884b70a22219c40e820900a2122c68784b70a2213ec27483a10a2e096447988b7014a23fc4b987d11aee3a4404740d180ea0144218848b01d2020a062c075018a01442458d0f01063a8c375805111ce33d41c887151169031624580c5100e0c3c04183931b41031628b80510922122c6878ea313ee36aa028c48b00a2020e68781e880d313a4272829f069d014603483bb124e222c615808308d20142041c17304c60eec32e80831bb6047408b8229002203142528668818b36541678e4680d301a44b088ea80d3244403a8e0d018a21ac2808393061e122c07e891d0c22185c33a806904ca323c6a485391a9e352c40040c580ea38341c9830f122a36844354075801a12bc06f87c91162022409688d1018a231c18182f515c6376c600807518422e4c0f88780818b031446980d100960dba096c0c511a603441b788b1001a09942a284af06263a4c4638303194e0e9417a8bdc81a3003406888c7066a037c3e488b1095e022417a83030259034606288d3066a0f54068814d01f7000c1f340d19162037c3e48089018a234c00680fb11a211dc19a853f19aa2bb44de83a907ae23142d0885f1a36098469080d10d7904b657189670c3633ac37040fb818a0cd44698265018a234c64788cf001a232c21683d5095e22c44bc839d118e0c0c17a880d17b1037e0628d5311a5031606287c901be304442f40df902a233c28b80c50f9200342488231039a096446888390f02066c245880302ea2322007c259001d0316467800d018a234423b8491102a096c09686a302f50316062800d119e10c4464827d02e90316467800d102a096c281869880e7095c27e842d0d3100a60148bc2801b23340c188cd02fa120c006825b04b21f24039885e801b233c466881501be232c0ab885f018a2324215800d10961f242ec8780818b05f470f88cc801b20540ab885f0412037c4658497119e146428183eb0dbe1b8c215819d026217c43198cef1aee05c4062827901f603f4006419d87b605f20abc17d102a09f412e8e0d1292) (ReplayFast.packedGroup 6 0x5424b80ad0162388442081310f4d02c621584970826215c098878880d702b400a81e901423a8c035802b052602c4434842b0182224471081168183249c615888e816300540f480ad1d460284035802b1ab619ec14984270a5602c4241892712b20a8444440b1814221aa035c015015a140403588691b1202c421383910d16222c43b406b815a005428b8c7f0cf617ac62f806b084e2ee44488e21114502c600a80ad0a02145c6c4842718be1a2c3308573078a21dc17881fc814300540568ea303d203a474b802901423884431878517fe2062050c029015a00543c4851718fa19f42dd8427014209645ff882b10a22b346c487bc8143030443a802b159a1efa041c4e100e901f64408083199101e60c984310412092421b80c50c5a18c407c80d90b6e049c03c8a0a802b1a6c00a80a5185620740588866802b1a6c00a8871015a01f41ce88631d563ab4025886b10ba21a401d8431093101f605680a500ea1dc423e886504ca3aac647886b10d21cec2474015819e01f41fb801511e101f6755836b014a38ec66d80a10f1623ac45d87d308fa01f2050c075015a3a8c0f480a507ee10c423a8359072202840b3844d0efd033e06782651251033e49380a5015a1e4448a89e5104d031610484370326092442740c1884e0d7407840ad9046030405680a50f190306005886c81631e24056c2490001016e069805a815706340c28b86814f35ec0f140678336070c22e80668043017c01080a706da005c16882730fde00640f488f9076a03247074021814e005c168805f04061bf41b68021090631042618555094a1fdc60f4021802e029c1b682d10592017c10083a50632150408a87ef071e0d0c07180cb0042144c0b283fe814f09cc0778d7f014e04541e68668814f032410182010b6609cc09240a382060f9a050c0a5185601d4005880710422074218876501421eec38481f10c92191400285eb17f21d045d08849088600ec4138e5917c2012c50740a1800210c46a988270a2e12444ee86b50cbd005600a8906813f3864092409b81e62b6204cce7d18b2345a04bcd7f1aaa0482041c259110101c6125800080cb0fa428482090a760c34271806480d713fc5f8405780e224aa020c1570e2d00fe10a8021019e060201ec12109ea04a2005c057001500e61da8be88057096412d87be80371e44413824910e1000600d809f0036000458e802b15a2025c09b80f5151900ae7048baf1af6006c0568a4b151a049c05180a107a22ea40418b88803702645d5803d174e0ac40568af90036000458e80ed005600e45a8812b167e265c0998ba314360014053856e807302645d580ad15f2006c01c832901fe2eb201ec099015a006c01c827b1d3900e60008b1d015a2be406080ed01c2164c2ce80e6803702645d58001163a02b457c80c101da00f419a8337174e006c0708597007237ac06e403980022c7400d809917560cdc5d3833500d62d4401c8bb1031a00fa01cc001163a02b457c80c101da0b1415280390081006e04c8bab00022c7419b8ba7066a02b400d406b8286000458e8997025604cc59f8ba300d633aa04cc04f01362d4404c83bb00022c740568af901da00ac01e8997025604cc59f8ba31436001405385a701362d440008b1d02562cfc06d8ba9175e0abc1598ba701622e92053c185044e2dfa04dc14d009f013c0008b1d015a2be406080ed0136029c0558db9021e01065688041151902ae053809b0002046a053c001163a2cfc053812b16a1029e59f809b00022c7409b896715a1026e0008b1d014e03dc053810f151a000458e80ad15f20304076804f0082026a053c04f018a2ea4000899700022c740568af916a2029c0e480c101da00f407085970b2a04cc2e085a51746051c0ee81e1000a2dfc0c28d7905ee07da027c0c500022c74056810516a2265c0958133167e2ebc5d1810d015604a40278001163a2d440958b3f023733ac4cb404f943600145d48001163a02b457c80ed005600f40e4804f030e2ec2086c001163a2d444cb812b19c62cfa082c0ad15f203fc5d6832d1d362e9207fc001163a044407bc0f7167d031616680ff167e00040628b1c81ff36ec06dc5db01b503de09c826f174501ae4c481e100d60012062c137018902b6056810d167e000458e8139174609bc05640f5821e2cfa06eccfd1749036e0008996815b000458e8b51019204ac59f409f81322d42000c001175d01ae0c28b7e803733f474e4001813e09bc5d1801b15a2000409d8b3e807f09cc5c4400180362b4404f8a4b038a35542f3810d0222043c1a5822b17562be45d68ba716fe03d419482b1151a025c4d48273007e00140358185035600040b584071749006e04f80ad01d6006c6df40ad813e0d141a58bab174e09cc13782b1015a046c08e8af9135203d407b40ad813e036c1a28bab06962e9c158826f066a382459f80ad1996292c0e284e51bda2eb406e8cad18822be207bc005151a028404f80ad149602446df8067003a0594115803f16fd03761c683bd19aa0d9c1da40db829a027e5a8809f04522e8c09a8e1c813f2d446208129024208a4067809f174604d4568409f870638dc6088c0104e9026604f80991c3a2a32062ce1515a1026e7048ad0807f00fc139826f000a12244268ba281070024181407d84aa0b6407e85a109ba134426b84df08a5)) (q (ReplayFast.packedGroup 6 0xb9408880f500710076015801a802b132c315809b0f29001603d8273099609bc1ad81430392336c2968c11000200140a48011059207a4013801b010200741158d1d0446122403081c1014210346e1801519c62a445db8b4700ee07d2030c0f502520f1c311861f04b2049c08d8571064a1d8a00ec273000a072426581e3015600742448273000a36fc0308daf002a2a42040c273021e029c033c22b1af61cd2013c27300ce04640878081014e0c740bc802700262cd422f84670c8d00760f281a1014e070c0b2801d1b7d011e0238c0680f7052401e4033929231bc12e846f0352069c080801301661b1c019828108360c6c03d40e58a6e025439640cd994619f422b4059802e0162062cc91022220ea05ec0751c82208200cc3b100320ed204fc273145d02760e488730c3633ac4b385ae8127376c04f408384ca00fa03bc7370272264a01fcd53013a00fa024c10f0f5900fe18983d5191e012403b80830a4e053402d86bd007e35fc68f8a3c81070ea42b38bed09de0e1a03bc07d0bb901260248967020500a60848040800f02f40418871018a001c435886d09fa145c014886910ba127406684cd086a11ec4334029812600a401d83190a5a020c43880c510da13f428b849710ba123403b867d0cf6109c2e585eb0d1636d41d3808f9d4601d203bc029007602f40418871018a001c435886d09fa145c0498541091a16f4266867f088e11fc2d187710402023c17880770f7e098c0d8408f8722020c43880930632001c435815113a21efc015838d1886022404780f9027e2192014c0bd010621c4062800710d621b427e85170052109c0728869092e31fc266867d08e6111c2f7885d0536363c17782f11b6e02243df40e58052109c0418871000e21ac4368517025d00a60418871017a0314003886b10da13f428b813b10d204dc21a886708f600a205ec08310e20314003886b10da14d405e803b01ca04ec4348137086a219c1f480750a56145c1868ba111420a7432b820704a6096c2fb833d0f7d04ee04188710b5a217209bc08310e2145c003886b025f033442e40e590ba109c0418871017a00ec003886b10da145c06688690856219c24080e50c6e1efa072cc5b0cfa172c2f785bb04b60622066c52b1b1232cc6ff858f0f7d02f6041887110da145c04980bd074e2174246867b0bd61c8403a40bd818a21b40418871017a050c0a688651a1a01d205ec0c5100e093c05e808310e221b406282630f7e127c12980930a5a13f450a835b045235c205ec00710d61fb43b8409390c601d418780c5072e020c4388c0310d900a6266849d10b9001e03a808310e2001c01d885d18b619ec2f58e5b10d9001e0418871018a1244003839107320e5c432886318862174049867d0cfe17bc2d18028800f217406285070106001c43840839d5602f4432886d010600ec4358ead1c26217443483a903d6218a05ec0830076031442e80750bd23aac43540838106006443540838106218c05e80c481070314752886b0106381c1c88eaf10ca01d4283886d1d4636cc42e40bd88ee062c03a402985aa0e9c066802901f201143df802b01120bbc0a0829701ca1fda022c2630089024e4538e6b18b61efc12980450075001e249847712a219bc33385f917f2229c7358c5b18fe1efc129803b000e21a2041cd6f095e119c04987bf10ba30b4041409390ba0b8c0e48093095e0c0c39f808301120eb4570408380761cfc17082d501061efc43682e91c5a21a2041c3030e7e0b8c0e4809301122b8a02cc14d00b204bc0218011010602f2099c0f7177904ae07b8be8807b0b44008400b801600f2094c00b06ad049e00587788243002c3e2411b8016203a08bc00b0e51043600589e0820f002c3f44105801613d207fc00b1da503de0058ca681eb002c3cc40f380161c1a078c00b10f503b6005891681d3002c3f540e780162602071c00b11f5038600587e481bb002c48d40db8016248a06cc00b117d035e005891281ab002c3eb40d3801623ba067c00b10490316005886e8183002c48640b780161c0a05ac00b0f1d02c60058796815b002c3bd40a980162412052c00b0f39028600585128133002c3d8408d84ea035c6bd8309187d020e6bd81df0f5901b616c8d330cde199c58d8346809333544b383e68083002c1d2402f81520f2a00ac7870efe0bd43c5400b80160e8c0248cf107460764020801500920d6c0a683e3046a0d0c1a080ad1a1e321c05c8459005e02d44548275083a094c50a82630e1900be1d180a5005e1b32024c3a3014a053405c806d016e00bc0914029819a0e9c024802880fb0f440464045874e0c647578045020e056a03cc25901fa0c5a035c51b0a060824188404989ee084c06a8048805314b40e0400b801607a400a8029010602b2014c06b0052249c462402980d62314014806b014202c406083a11c4200a40f48015015a01f404c80790f2501f603e8788816338840148883015a005428b8c7d0cfa32c443380ad086e1dc2050ce21100e02b400a825910420fcc40e406b814200a403580b11042030600a80ad17fe1e2a058c0ad002a07a4050802900d6096414980b11ab619fc2b984271d46155c241888b124e30ac1c883c505e2130c0b583b509462dec3d2883f02c2258a058c427015a005428b842b0162249c5dc8c2b0fe21e24185883c8163) (q (ReplayFast.packedGroup 6 0x460f48027006a01d417a80d91c8215c400d893e8017202c10488c701c600fc2878cfa800b31bc005814d05ca044412e80051a3e04ca005c2111a2209747068022800b0044129800500161a3a008cc6f182233aa005c2e5001600aa002c00b1a3e001417283b4800b30441298005042e052c0a48943002a0844637822d002204046aa802d00d2004a005c00b1822094c00e8ad7029e02ba00ec14d0d1d002e129800b1c1a0534608825318de2e2c70c801d0176010a015cd1f0769007600e8038801b0e9c0064019829a000c00c803d07b9006600683a712ba00c4008400d829a0e7c1f1803d073e0f841f182cd005602e2000c00d0106008400081e9008e01240f48001184603dc17a849305b203f41bd86130c2e31cc2f786750c3a348c00c83c901d2021c09a8639014a31ec26f823c809307a406c804781fa0e544fa866718e60142010c0d3009600044628ea303d223141cc8e410ce215cc08f83c4800303b468f8001112621e423b812c80030004076824b1045002e010800a8007000c005404580b2002a021c4af04090106301800a807f12bc04c403d8086002a01cc4af014500de3d0800a806b12bc50440338512002a018c9cf001500ae257870480531ffc00540279d56002a012c8290015008e06480310052008403e82751c321a3a010c0031715006617a82ea801b099401f87fa8017003400580211229002e00c80d706760964005866717f2009a005c00b017a035a00cc00b0042035c1cc80071c1a006442c87b51a66199c639802b18de3a2c4b540199c1a035c00583990a0e006412d8023121231fc33c85711a7630443b040238032096c00580d71c1a07b43b0847f005631bc63c87f28033008c3338bf9114e31fc63880191211008e00580d71c1a0e64283879b1a7611146cd8c6f02121e9a010c9110042008c41080d7003e23aa011c0230042099406b800b07320eb46708c9119d61f4c06b854b04aa183c4164023804200ec06b800b0732006c2b88d4d1ab9008668f80068037196472d400b80422454005802301ae39e406b884100360cec448401b81ae38344a487a70346006a011c02b10d6008448a825901ae0c9c410400b801600ea010c08311ed00264b98e2d17de05fc01184ab001100660f687e08017006406b800b072e0c3c010802510b1008618780d7072e006400f8021004b300c488402181ae22ac7068c110f6a2014036892e803f03f401b824b04121124223823b0baa2942005c019122a035c005802b1c1a304442087a7003738a43f9400b904221ac47b820911d6011472e87d301f2002a00cc04b11ed005e0b08064801735dc28b8910801333f400f802509d6392c2308e54800709b400b800b001207a40018557040207fc101827315ae006436d805700420ed41df4019802e00241728040802f07fc00b800b001207a4001820104da014c00d81051781005e1368273011a002c00481e9000608040ff826d04e6006c031807706d9002e00480030aae08041018273097e12f402f8017058200cc1db801906321504037800b18820d52019c05f001207a4001820103fe09b413989d917820104061801b822e0002004c00304da010c00d8009093e155c10081ff040609cc0f7805d0722013401a805b009e00cc0908c550cfa19e42dd8c650b9a001c6b18665010e04a45654033929211840198168806b09b4021805d003600241018011000608040ff827303de2b4c01a8047189a042c05040358aae01341c8849f0242001c01a845718d600e200dc39f00b9002602180030aae07fc139800901de0f9c02680d48013010c10081ff04e6035400487bf009203ea004c24d0001000e001806103d209b4153820100ce002402a803d00be1fbc03d8029020a006c5d7407b863209b40ff838f00ef0d1404f405580aa07a4033800904da0a9c10082730b1a333c1c18625003501560f4806700120c642a0820304e6076c03b800b00220b0402a4077822a09b40ff8c41013d00262a0826d054e043410082730db6014c0048c410109019e13682a703d209cc020805300be0ed44ec405384e6080436d8689004235d4029406184da000c153827301de010c1f3804d01b9017610081ff04e61b6c1f380930041000e755800304e607a405f836d03fe080c13683b701222f04572813516c1000e000826d04e600fc02e83b900060a2a02ec26d007e08041cf80570035016e28f803a80ab0d44116834e80a7270c092403d840600f2027c0eb00a6025a024c203007a017c0b489488073145c07340358cfa19e42dd8c650b9a00d40c88d2b01e2199406d4035815a2494058402b806a04242698054804f39ac6ad8910803b1af42f3805a802b2f04576813d165d00160a68ca906da00140a48010800b07a416182c90a5a001403d827304de259c00a801d004e0314015822f1a3a39ec20e846700921eb408e8e0e8057132c1ad834504562f4c0e7807f0fb603843f187e10fbe0e644a240278592007416184cb004e0d141158bd3039e242c3f0402785920174296822f1cf605543398df7076a0d4a00ec1591a0100561398015037a31446c3810f023a074c70783b502550056002896704e609bc00a810f023a019c39a81cf067e0d145f48389020d0056027800512ce0b0c03d827304de122400a801d0f9e3a4c1a280f5008226da00ec01d0c4a) (ReplayFast.packedGroup 5 0x1800f01ba009c001800f01ba099400080d3000a3a4c01d4005800a003c00180dd04ca03640768d1f000e038c19a8361083e0f54054809d019e0354281800919e60302000c3750006003c06e8d1f0002001a002c00f0006020c06e4003800a002c0418003001e209a001c0070a6a003c28482090022000c48c8075003e23c4006803b1182146c1af80d1121e009448380170f2200cc0224011800e003c00888f1003e01d2008c00d00ea003c460803b0412092c29a89190226146c72682a90cda0c8c48787d9120e0026131800880170014003800f001601c4413400b800a001c005802703d203f400880748017002c0098021004d004e00588e50762009c6be811f17bd002e03a81e90016009c72086710ae63074446803a802311dc624400f800a001c008833b0026053400780070022208c3dd86bb0d6e145c0ca82571d2a19f42dd801b002a20642a08019073e11dc0398813103e0224695852b0c9605b413f801d01be03e4091838d09d2032a00ec4df041a083c0668d7305ae0b6c2b64015800e003c3dd8e950cf2173463280148037001c00787bb1d2a19e42e68c650026003440c801585e6204a007c007001e03f40088d291cae01d2007c00704b2004c008833b002a1244735800f0cf617ac008864d0eca208c4b98e75103d005600c88188027001c12c8011000e0c9c40d807500220e642838007064e208c28b83630eee14ca008c0cf000a001c00980ed0022098c5ff80410169004600d80150cf617ac067801301da140c28b80d50022036471e80288023005400280d5019e004c076867f0ae619ec2f5867d0b760304003801101c6145c185819504ae03cc05b80d905320224325816f00ea34ac18f8363011600bc622401b802a19ec067801301da001400382090076006c06a825700ea039401b80c0803703b428b80cf0a0600440718361002a19ec2f5852f084e001400382090a6e3624060809500e900560768e7d01b1004e00880ed011e03b406785030a2e0d9463e4011819e004c0028007002200ec03c801901a5004e076801301aa033c008803b123e19e42e68005000e0964035819f01a603e41cf814d08a1004e07680110076247c33e85cb0922001400380cf026202d406c8c2712e60302008c00d01b2033c1dd800501a60b6407980b7000e03fc1048259018e34a433c82dd12fe0dfc1bd85cd062a0e6c3208619032e06642b5400b804e07a40058391127e099403a802705ea03644fa866d0bd615c41ef88b9095215a400d8034801701d40138d1f0e76004c0088319075a202c1c4850f01f2002c17a80d908ee33fa009c2531076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18927 : (runProg 6 (evenMask 217) (s18927,get4 s18927 0) p18927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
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
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h38 h47 h64 h78 h91 h92 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u96 (R u92 (R u91 Z1421 91) 92) 96)
  have u84 := (R u96 (R u92 (R u91 Z1425 91) 92) 96)
  have u76 := (R u96 (R u92 (R u91 Z1426 91) 92) 96)
  have u124 := (R u96 (R u92 (R u91 Z1427 91) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s18927 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z5303,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u96 Z1223 96),Z6318,(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2585,Z3713⟩,⟨⟨(R u78 Z262 78),(R Z5545 u106 106),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1706,Z6736,Z1706,Z1706⟩,(R u117 Z2780 117),Z3886⟩,⟨⟨(R u78 Z631 78),(R (R Z5694 u38 38) u102 102),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z2076,Z7173,Z2076,Z2076⟩,(R u57 Z2949 57),(R (R (R Z4504 u38 38) u102 102) u124 124)⟩,⟨⟨(R Z966 u84 84),(R Z5866 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2322,(R (R Z7604 u64 64) u128 128),Z2322,Z2322⟩,Z3357,(R (R (R Z5128 u38 38) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5359 u38 38) u90 90) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1313,Z6426,Z1313,Z1313⟩,Z2662,Z3760⟩,⟨⟨(R u4 Z346 4),Z5571,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1799,Z6908,Z1799,Z1799⟩,(R u53 Z2822 53),(R (R Z4208 u38 38) u102 102)⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5725 u103 103),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u121 Z2128 121),Z7261,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3013 57),(R Z4546 u103 103)⟩,⟨⟨(R u117 Z1062 117),(R (R Z6026 u64 64) u128 128),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u78 Z2384 78),(R Z7739 u94 94),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3462,Z5158⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5393 u90 90),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1496 u94 94),(R Z6549 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R (R Z2717 u84 84) u124 124),Z3809⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5662 u38 38) u102 102) u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u68 Z1851 68),(R (R Z6945 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2904,(R (R Z4276 u90 90) u106 106)⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z5778 u106 106),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z2220,Z7365,Z2220,Z2220⟩,(R u121 (R u117 Z3148 117) 121),Z4674⟩,⟨⟨Z1125,Z6102,Z1125,Z1125⟩,⟨Z2469,(R (R (R Z7795 u47 47) u64 64) u128 128),Z2469,Z2469⟩,Z3548,Z5227⟩⟩,⟨⟨⟨Z175,(R (R Z5523 u38 38) u102 102),Z175,Z175⟩,⟨(R u96 Z1583 96),Z6654,(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R u117 Z2741 117),Z3863⟩,⟨⟨(R Z462 u14 14),(R (R Z5678 u38 38) u102 102),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u117 Z1914 117),(R Z7024 u47 47),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2928 57),(R (R (R Z4474 u38 38) u102 102) u106 106)⟩,⟨⟨Z882,Z5822,Z882,Z882⟩,⟨Z2248,(R Z7480 u47 47),Z2248,Z2248⟩,(R Z3237 u47 47),Z5069⟩,⟨⟨Z1172,Z6210,Z1172,Z1172⟩,⟨(R Z2503 u128 128),(R (R Z7842 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3637,(R Z5264 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5330 u90 90) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 Z1242 57),Z6334,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2607,Z3722⟩,⟨⟨(R u15 Z301 15),Z5551,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1734 u38 38),(R (R Z6805 u64 64) u128 128),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u117 Z2786 117),(R (R Z4142 u38 38) u102 102)⟩,⟨⟨(R u78 Z635 78),(R (R Z5698 u38 38) u102 102),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z7185 u47 47),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,(R u57 Z2953 57),(R (R Z4508 u38 38) u102 102)⟩,⟨⟨(R u4 Z982 4),Z5962,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2344,(R (R (R Z7651 u64 64) u94 94) u128 128),Z2344,Z2344⟩,Z3375,(R (R Z5132 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5366 u90 90) u103 103),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u92 (R u91 Z1373 91) 92),Z6462,(R u92 (R u91 Z1373 91) 92),(R u92 (R u91 Z1373 91) 92)⟩,Z2667,Z3775⟩,⟨⟨(R u4 Z353 4),Z5582,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1815,(R (R Z6916 u64 64) u128 128),Z1815,Z1815⟩,(R u117 Z2843 117),Z4222⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5736 u103 103),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z2149,Z7278,Z2149,Z2149⟩,(R u121 Z3039 121),(R Z4570 u106 106)⟩,⟨⟨(R u117 Z1069 117),Z6042,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2430,(R (R (R Z7758 u64 64) u94 94) u128 128),Z2430,Z2430⟩,Z3472,(R Z5169 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5398 u90 90),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1505,(R (R (R Z6566 u64 64) u94 94) u128 128),Z1505,Z1505⟩,(R u53 Z2725 53),Z3828⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5666 u38 38) u102 102) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u68 Z1859 68),(R (R Z6981 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R Z2909 u128 128),(R (R Z4302 u90 90) u124 124)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5784 u106 106),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z2228,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2228,Z2228⟩,(R Z3180 u64 64),Z4680⟩,⟨⟨Z1129,Z6134,Z1129,Z1129⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R (R Z7816 u47 47) u64 64) u128 128),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3568,(R (R (R Z5248 u38 38) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z5527 u38 38) u102 102),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u91 Z1590 91),(R Z6678 u47 47),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u117 Z2745 117),Z3874⟩,⟨⟨(R u91 Z535 91),(R (R Z5682 u38 38) u102 102),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1998 u47 47),(R Z7031 u47 47),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 Z2933 121),(R (R Z4484 u38 38) u102 102)⟩,⟨⟨(R Z915 u90 90),Z5833,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2266,(R (R (R Z7487 u47 47) u64 64) u128 128),Z2266,Z2266⟩,Z3263,(R Z5080 u90 90)⟩,⟨⟨Z1179,Z6226,Z1179,Z1179⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z7850 u47 47) u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3649,(R Z5270 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5339 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6354,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2611,Z3737⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z5562,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1762 u106 106),(R (R Z6873 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2808 53),Z4174⟩,⟨⟨(R u78 Z682 78),(R (R (R Z5702 u38 38) u102 102) u124 124),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u57 Z2095 57),Z7197,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2977 121),(R (R Z4512 u38 38) u102 102)⟩,⟨⟨(R u53 Z1027 53),Z5978,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2348,(R (R Z7672 u64 64) u128 128),Z2348,Z2348⟩,Z3382,(R (R Z5137 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5376 u90 90) u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1447,Z6478,Z1447,Z1447⟩,Z2677,Z3783⟩,⟨⟨(R u68 Z367 68),(R (R (R (R Z5653 u38 38) u102 102) u103 103) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u4 Z1827 4),Z6927,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2865,Z4248⟩,⟨⟨(R u15 Z710 15),(R Z5753 u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z2159,(R (R Z7292 u64 64) u128 128),Z2159,Z2159⟩,(R (R Z3074 u28 28) u64 64),Z4604⟩,⟨⟨Z1090,(R Z6062 u94 94),Z1090,Z1090⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R (R Z7768 u64 64) u94 94) u128 128),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3501,Z5176⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5403 u90 90),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6582,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,(R u53 Z2731 53),Z3835⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5670 u38 38) u102 102) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u68 Z1864 68),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2916 57),Z4398⟩,⟨⟨(R u1 Z814 1),Z5797,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2237,(R (R (R Z7452 u64 64) u94 94) u128 128),Z2237,Z2237⟩,(R (R Z3206 u94 94) u128 128),Z4696⟩,⟨⟨Z1146,Z6162,Z1146,Z1146⟩,⟨Z2484,(R (R Z7829 u64 64) u128 128),Z2484,Z2484⟩,Z3594,(R (R Z5252 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5531 u38 38) u102 102),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1640 96),(R (R Z6687 u64 64) u128 128),(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u117 Z2752 117),Z3878⟩,⟨⟨(R u4 Z555 4),(R (R Z5686 u38 38) u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z2030,Z7037,Z2030,Z2030⟩,(R u121 Z2938 121),(R (R Z4492 u38 38) u102 102)⟩,⟨⟨Z930,Z5843,Z930,Z930⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z7522 u94 94),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3331,(R (R Z5103 u38 38) u102 102)⟩,⟨⟨Z1186,Z6270,Z1186,Z1186⟩,(R u121 (R u117 Z2544 117) 121),Z3686,Z5286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5355 u38 38) u90 90) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1280 121),Z6382,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2634,Z3745⟩,⟨⟨(R u4 Z339 4),Z5566,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1771,Z6899,Z1771,Z1771⟩,(R u53 Z2818 53),Z4182⟩,⟨⟨(R u78 Z689 78),(R (R (R Z5706 u38 38) u102 102) u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u121 Z2121 121),(R (R Z7237 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3001 57),(R Z4536 u103 103)⟩,⟨⟨(R u53 Z1043 53),Z6002,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2360,(R (R (R Z7686 u47 47) u64 64) u128 128),Z2360,Z2360⟩,Z3418,(R Z5149 u106 106)⟩⟩,⟨⟨⟨Z88,(R Z5383 u90 90),Z88,Z88⟩,⟨Z1471,(R (R Z6491 u64 64) u128 128),Z1471,Z1471⟩,Z2704,Z3789⟩,⟨⟨(R u68 Z378 68),(R (R (R Z5658 u38 38) u102 102) u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u4 Z1836 4),Z6938,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R Z2881 u64 64),(R (R (R Z4266 u38 38) u90 90) u102 102)⟩,⟨⟨(R u15 Z717 15),(R (R Z5765 u106 106) u124 124),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z2210 u47 47),(R Z7304 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u57 (R u53 Z3122 53) 57),Z4624⟩,⟨⟨Z1101,Z6086,Z1101,Z1101⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z7788 u47 47),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3538,(R Z5194 u90 90)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5414 u90 90),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u15 Z1569 15),Z6638,(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u117 Z2737 117),Z3859⟩,⟨⟨Z440,(R (R Z5674 u38 38) u102 102),Z440,Z440⟩,⟨(R u53 Z1885 53),(R (R Z7008 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2921 57),(R Z4412 u124 124)⟩,⟨⟨(R u65 Z845 65),Z5817,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2241,(R (R Z7460 u64 64) u128 128),Z2241,Z2241⟩,(R (R Z3232 u47 47) u64 64),Z4716⟩,⟨⟨Z1158,Z6178,Z1158,Z1158⟩,⟨Z2491,(R (R Z7836 u64 64) u128 128),Z2491,Z2491⟩,Z3613,(R (R Z5257 u38 38) u102 102)⟩⟩,⟨⟨⟨Z228,(R (R Z5539 u103 103) u124 124),Z228,Z228⟩,⟨(R u1 Z1674 1),(R (R Z6710 u64 64) u128 128),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u53 Z2757 53),Z3882⟩,⟨⟨Z599,(R (R (R Z5690 u38 38) u102 102) u124 124),Z599,Z599⟩,⟨(R Z2052 u38 38),(R (R (R Z7136 u64 64) u94 94) u128 128),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u121 Z2945 121),(R (R Z4500 u38 38) u102 102)⟩,⟨⟨(R u91 Z954 91),Z5855,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z2318 u47 47),(R (R Z7556 u64 64) u128 128),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3351,Z5111⟩,⟨⟨(R Z1208 u32 32),Z6294,(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2572,Z3696,Z5291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5308,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u96 Z1228 96),Z6322,(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2601,Z3716⟩,⟨⟨(R u78 Z268 78),(R Z5547 u106 106),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1712,(R Z6738 u94 94),Z1712,Z1712⟩,(R u117 Z2781 117),Z4124⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5695 u38 38) u102 102) u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z2077 u102 102) u103 103),Z7179,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,(R u57 Z2950 57),(R (R Z4505 u38 38) u102 102)⟩,⟨⟨(R u4 Z973 4),(R Z5869 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2325,(R (R Z7617 u64 64) u128 128),Z2325,Z2325⟩,Z3359,(R (R Z5129 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z5360 u38 38) u90 90) u102 102) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 (R u91 Z1369 91) 92),Z6442,(R u92 (R u91 Z1369 91) 92),(R u92 (R u91 Z1369 91) 92)⟩,Z2663,Z3761⟩,⟨⟨(R u4 Z347 4),Z5573,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1805,Z6909,Z1805,Z1805⟩,(R u117 Z2833 117),(R Z4210 u103 103)⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5730 u103 103),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z2138,(R Z7262 u47 47),Z2138,Z2138⟩,(R u121 Z3036 121),(R Z4548 u103 103)⟩,⟨⟨(R u117 Z1064 117),Z6030,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u78 Z2390 78),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3465,Z5165⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5394 u90 90) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1497 u94 94),(R Z6550 u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R (R Z2718 u84 84) u124 124),Z3823⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5663 u38 38) u102 102) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u68 Z1853 68),Z6957,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R Z2906 u128 128),(R Z4282 u90 90)⟩,⟨⟨Z758,(R Z5779 u106 106),Z758,Z758⟩,⟨Z2221,(R Z7367 u47 47),Z2221,Z2221⟩,(R u121 (R u117 Z3149 117) 121),Z4676⟩,⟨⟨(R Z1126 u94 94),Z6110,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2472,(R (R Z7796 u64 64) u128 128),Z2472,Z2472⟩,Z3550,Z5231⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5524 u38 38) u102 102),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6666,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,(R u117 Z2742 117),Z3866⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z5679 u38 38) u102 102),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u117 Z1917 117),(R (R Z7026 u64 64) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2929 57),(R (R (R Z4475 u38 38) u102 102) u106 106)⟩,⟨⟨Z885,Z5823,Z885,Z885⟩,⟨Z2254,(R (R Z7482 u64 64) u128 128),Z2254,Z2254⟩,(R Z3258 u128 128),(R Z5074 u90 90)⟩,⟨⟨Z1176,Z6214,Z1176,Z1176⟩,⟨(R Z2504 u128 128),(R Z7843 u47 47),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3641,(R (R Z5265 u103 103) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5332 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1244 57),Z6342,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2608,Z3726⟩,⟨⟨Z304,Z5552,Z304,Z304⟩,⟨(R Z1735 u38 38),(R (R Z6828 u64 64) u128 128),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u117 Z2788 117),(R Z4150 u106 106)⟩,⟨⟨(R Z651 u79 79),(R (R (R Z5699 u38 38) u102 102) u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z2081 u103 103),(R (R Z7187 u64 64) u128 128),(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R u57 Z2954 57),(R (R Z4509 u38 38) u102 102)⟩,⟨⟨(R u4 Z986 4),Z5966,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2345,Z7655,Z2345,Z2345⟩,Z3376,(R (R Z5134 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5367 u90 90) u103 103),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u92 (R u91 Z1375 91) 92),Z6466,(R u92 (R u91 Z1375 91) 92),(R u92 (R u91 Z1375 91) 92)⟩,Z2668,Z3778⟩,⟨⟨(R u68 Z361 68),Z5583,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1818,Z6917,Z1818,Z1818⟩,(R u117 Z2845 117),Z4236⟩,⟨⟨(R u15 Z706 15),(R Z5737 u103 103),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z2151,(R (R Z7282 u64 64) u128 128),Z2151,Z2151⟩,(R u121 (R u91 Z3040 91) 121),(R Z4574 u106 106)⟩,⟨⟨Z1076,Z6046,Z1076,Z1076⟩,⟨Z2433,(R (R (R Z7762 u64 64) u94 94) u128 128),Z2433,Z2433⟩,Z3477,Z5170⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5399 u90 90),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1507,(R (R (R Z6568 u64 64) u94 94) u128 128),Z1507,Z1507⟩,(R u53 Z2726 53),Z3829⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5667 u38 38) u102 102) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u68 Z1860 68),(R Z6992 u94 94),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z2910 u128 128),(R (R Z4374 u38 38) u102 102)⟩,⟨⟨(R u78 Z799 78),(R Z5785 u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z2233,(R (R Z7397 u64 64) u128 128),Z2233,Z2233⟩,(R Z3181 u64 64),(R Z4682 u124 124)⟩,⟨⟨Z1134,Z6142,Z1134,Z1134⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z7822 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3589,(R (R Z5249 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5528 u38 38) u102 102),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u91 Z1592 91),Z6682,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u117 Z2747 117),Z3875⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z5683 u38 38) u102 102),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R Z2001 u47 47),(R (R Z7033 u64 64) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u121 Z2934 121),(R (R Z4486 u38 38) u102 102)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5834,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2273,Z7503,Z2273,Z2273⟩,Z3321,(R Z5081 u90 90)⟩,⟨⟨Z1180,(R (R Z6230 u64 64) u128 128),Z1180,Z1180⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3651,(R Z5275 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5352 u38 38) u90 90) u102 102) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6362 u94 94),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2613,Z3738⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z5563 u124 124),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6884,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u53 Z2809 53),Z4176⟩,⟨⟨(R u78 Z683 78),(R (R Z5703 u38 38) u102 102),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u57 Z2100 57),Z7198,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R (R Z2998 u90 90) u106 106) u124 124),(R Z4520 u103 103)⟩,⟨⟨(R u53 Z1032 53),Z5982,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2349,(R (R Z7677 u64 64) u128 128),Z2349,Z2349⟩,Z3412,(R (R Z5138 u103 103) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z5379 u90 90) u106 106) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1450,Z6486,Z1450,Z1450⟩,Z2680,Z3784⟩,⟨⟨(R u68 Z371 68),(R (R (R Z5654 u38 38) u102 102) u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u4 Z1831 4),(R Z6929 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2871,Z4252⟩,⟨⟨(R u15 Z711 15),(R Z5755 u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z2161,Z7298,Z2161,Z2161⟩,(R (R Z3075 u28 28) u64 64),Z4608⟩,⟨⟨Z1093,Z6074,Z1093,Z1093⟩,⟨(R Z2450 u79 79),(R (R Z7781 u64 64) u128 128),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3505,Z5177⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5404 u90 90),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1553,Z6602,Z1553,Z1553⟩,(R u53 Z2732 53),Z3837⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5671 u38 38) u102 102) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1865,Z7004,Z1865,Z1865⟩,(R u57 Z2917 57),Z4406⟩,⟨⟨Z833,Z5798,Z833,Z833⟩,⟨Z2238,Z7456,Z2238,Z2238⟩,(R (R Z3207 u94 94) u128 128),(R Z4698 u124 124)⟩,⟨⟨Z1151,(R (R Z6166 u64 64) u128 128),Z1151,Z1151⟩,⟨Z2485,(R (R (R Z7831 u47 47) u64 64) u128 128),Z2485,Z2485⟩,Z3595,(R (R Z5254 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5535 u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 (R u92 Z1649 92) 96),(R (R Z6698 u64 64) u128 128),(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,Z2753,Z3879⟩,⟨⟨(R u4 Z557 4),(R (R Z5687 u38 38) u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z2035,Z7038,Z2035,Z2035⟩,(R u121 Z2942 121),(R (R Z4494 u38 38) u102 102)⟩,⟨⟨(R Z938 u27 27),Z5845,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z7530 u64 64) u94 94) u128 128),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,Z3337,(R Z5105 u106 106)⟩,⟨⟨(R Z1203 u32 32),Z6274,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3690,Z5288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5356 u38 38) u90 90) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1296,Z6394,Z1296,Z1296⟩,Z2635,Z3756⟩,⟨⟨(R u4 Z340 4),Z5567,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1782,(R (R Z6900 u64 64) u128 128),Z1782,Z1782⟩,(R u53 Z2819 53),Z4198⟩,⟨⟨(R u78 Z691 78),(R (R Z5707 u38 38) u102 102),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u121 Z2123 121),(R Z7248 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3002 57),(R Z4538 u103 103)⟩,⟨⟨(R u117 Z1053 117),Z6006,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z2374 u14 14) u38 38),(R (R Z7687 u64 64) u128 128),(R (R Z2374 u14 14) u38 38),(R (R Z2374 u14 14) u38 38)⟩,Z3420,(R Z5150 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5390 u90 90),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1472,(R (R Z6492 u64 64) u128 128),Z1472,Z1472⟩,(R (R Z2714 u84 84) u124 124),Z3791⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5659 u38 38) u102 102) u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u4 Z1837 4),Z6940,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R Z2883 u64 64),(R (R (R Z4267 u38 38) u90 90) u102 102)⟩,⟨⟨(R u15 Z719 15),(R Z5774 u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z2212 u47 47),(R (R Z7306 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u57 (R u53 Z3123 53) 57),Z4634⟩,⟨⟨Z1114,Z6094,Z1114,Z1114⟩,⟨Z2454,(R (R Z7790 u64 64) u128 128),Z2454,Z2454⟩,Z3540,(R (R (R Z5196 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5417 u90 90),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u15 Z1573 15),(R Z6642 u47 47),(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R u117 Z2738 117),Z3860⟩,⟨⟨Z450,(R (R Z5675 u38 38) u102 102),Z450,Z450⟩,⟨(R u53 Z1887 53),(R (R Z7015 u64 64) u128 128),(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u57 Z2922 57),Z4414⟩,⟨⟨Z859,Z5818,Z859,Z859⟩,⟨Z2242,(R (R Z7473 u64 64) u128 128),Z2242,Z2242⟩,(R Z3233 u64 64),(R Z4724 u124 124)⟩,⟨⟨Z1161,Z6186,Z1161,Z1161⟩,⟨Z2493,(R Z7837 u47 47),Z2493,Z2493⟩,Z3620,(R (R Z5258 u103 103) u106 106)⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z5540 u103 103),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u65 Z1689 65),Z6716,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2758 53),Z3883⟩,⟨⟨(R u15 Z613 15),(R (R Z5691 u38 38) u102 102),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R Z2053 u38 38),(R (R Z7144 u64 64) u128 128),(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z2946,(R (R (R Z4501 u38 38) u102 102) u124 124)⟩,⟨⟨Z956,Z5858,Z956,Z956⟩,⟨(R Z2319 u47 47),(R (R (R Z7565 u47 47) u64 64) u128 128),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3352,Z5113⟩,⟨⟨(R u96 Z1210 96),Z6298,(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2576,Z3706,Z5293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5309,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1231 u84 84),Z6326,(R Z1231 u84 84),(R Z1231 u84 84)⟩,Z2602,Z3718⟩,⟨⟨(R Z277 u102 102),(R (R Z5548 u106 106) u124 124),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1720,Z6787,Z1720,Z1720⟩,(R u117 Z2783 117),(R Z4126 u90 90)⟩,⟨⟨(R u78 Z633 78),(R (R Z5696 u38 38) u102 102),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z2078 u102 102) u103 103),Z7180,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,(R u57 Z2951 57),(R (R Z4506 u38 38) u102 102)⟩,⟨⟨(R u4 Z976 4),Z5871,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2334,(R (R Z7622 u64 64) u128 128),Z2334,Z2334⟩,Z3372,(R (R Z5130 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5361 u38 38) u90 90) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u92 (R u91 Z1370 91) 92),(R (R Z6446 u64 64) u128 128),(R u92 (R u91 Z1370 91) 92),(R u92 (R u91 Z1370 91) 92)⟩,Z2665,Z3762⟩,⟨⟨(R u4 Z351 4),(R Z5574 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1813 u103 103),Z6913,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u117 Z2834 117),(R Z4212 u103 103)⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5733 u103 103),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z2145,(R (R Z7264 u64 64) u128 128),Z2145,Z2145⟩,(R u121 Z3037 121),(R Z4552 u103 103)⟩,⟨⟨(R u117 Z1065 117),Z6034,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R (R Z7747 u64 64) u94 94) u128 128),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3470,Z5167⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5395 u90 90),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1498 u94 94),(R Z6562 u94 94),(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u53 Z2721 53),Z3826⟩,⟨⟨(R u1 Z405 1),(R (R (R Z5664 u38 38) u102 102) u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u68 Z1854 68),(R (R Z6958 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R Z2907 u128 128),(R Z4290 u90 90)⟩,⟨⟨(R u15 Z765 15),(R (R Z5780 u106 106) u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2222,(R (R Z7369 u64 64) u128 128),Z2222,Z2222⟩,Z3158,Z4678⟩,⟨⟨(R Z1127 u94 94),Z6114,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z7802 u64 64) u128 128),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3563,Z5233⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5525 u38 38) u102 102),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R (R Z6670 u64 64) u128 128),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,(R u117 Z2743 117),Z3868⟩,⟨⟨Z493,(R (R Z5680 u38 38) u102 102),Z493,Z493⟩,⟨Z1978,(R Z7028 u47 47),Z1978,Z1978⟩,(R u121 Z2930 121),(R (R (R Z4476 u38 38) u102 102) u106 106)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5829 u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2258,(R Z7483 u47 47),Z2258,Z2258⟩,(R Z3259 u128 128),(R (R (R Z5076 u38 38) u90 90) u102 102)⟩,⟨⟨Z1177,Z6218,Z1177,Z1177⟩,⟨(R Z2505 u128 128),(R (R Z7845 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3642,(R Z5266 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5333 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 Z1253 57),(R (R Z6346 u64 64) u128 128),(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2609,Z3733⟩,⟨⟨(R Z328 u79 79),Z5559,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1736,(R (R (R Z6847 u64 64) u94 94) u128 128),Z1736,Z1736⟩,Z2806,Z4158⟩,⟨⟨(R u78 Z679 78),(R (R Z5700 u38 38) u102 102),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u57 Z2086 57),Z7193,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2955 57),(R (R Z4510 u38 38) u102 102)⟩,⟨⟨(R u4 Z989 4),Z5970,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2346,(R (R Z7659 u64 64) u128 128),Z2346,Z2346⟩,Z3378,(R (R (R Z5135 u38 38) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5369 u90 90) u103 103),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u92 (R u91 Z1377 91) 92),Z6470,(R u92 (R u91 Z1377 91) 92),(R u92 (R u91 Z1377 91) 92)⟩,Z2671,Z3780⟩,⟨⟨(R u68 Z365 68),(R Z5585 u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u4 Z1822 4),Z6923,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2847 117),Z4240⟩,⟨⟨(R u15 Z707 15),(R Z5748 u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z2154,(R (R Z7289 u64 64) u128 128),Z2154,Z2154⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4578 u106 106) u124 124)⟩,⟨⟨Z1087,Z6050,Z1087,Z1087⟩,⟨Z2439,(R (R (R Z7765 u64 64) u94 94) u128 128),Z2439,Z2439⟩,Z3493,Z5173⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5401 u90 90),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1509,Z6570,Z1509,Z1509⟩,(R u53 Z2728 53),Z3830⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5668 u38 38) u102 102) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u68 Z1862 68),(R Z6997 u94 94),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R Z2911 u128 128),(R (R Z4376 u38 38) u102 102)⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z5787 u106 106) u124 124),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z2234,(R (R Z7433 u64 64) u128 128),Z2234,Z2234⟩,Z3183,(R Z4684 u124 124)⟩,⟨⟨Z1135,Z6150,Z1135,Z1135⟩,⟨Z2481,(R (R Z7826 u64 64) u128 128),Z2481,Z2481⟩,Z3591,(R (R Z5250 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z5529 u38 38) u102 102) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 (R u92 Z1637 92) 96),(R (R Z6685 u64 64) u128 128),(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,(R u117 Z2748 117),Z3876⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5684 u38 38) u102 102) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z2002 u47 47),(R (R (R Z7035 u47 47) u64 64) u128 128),(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u121 Z2936 121),(R (R Z4488 u38 38) u102 102)⟩,⟨⟨Z917,(R Z5836 u124 124),Z917,Z917⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z7510,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,Z3325,(R (R Z5085 u90 90) u124 124)⟩,⟨⟨Z1181,Z6234,Z1181,Z1181⟩,(R u57 (R u53 Z2525 53) 57),Z3683,Z5278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5353 u38 38) u90 90) u102 102) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6374,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2622,Z3739⟩,⟨⟨Z334,Z5564,Z334,Z334⟩,⟨(R (R Z1764 u102 102) u106 106),Z6885,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,(R u53 Z2810 53),(R Z4178 u124 124)⟩,⟨⟨(R u78 Z685 78),(R (R Z5704 u38 38) u102 102),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u57 Z2102 57),(R Z7199 u47 47),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z2999,(R Z4530 u103 103)⟩,⟨⟨(R u53 Z1038 53),(R Z5990 u94 94),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2351,(R (R Z7681 u64 64) u128 128),Z2351,Z2351⟩,Z3413,(R Z5144 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5380 u90 90) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1469,(R (R Z6489 u64 64) u128 128),Z1469,Z1469⟩,Z2693,Z3786⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5655 u38 38) u102 102) u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u4 Z1833 4),(R (R Z6931 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2878,(R Z4258 u90 90)⟩,⟨⟨(R u15 Z713 15),(R Z5759 u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z2189,Z7299,Z2189,Z2189⟩,(R u57 (R u53 Z3110 53) 57),(R Z4610 u124 124)⟩,⟨⟨Z1098,Z6078,Z1098,Z1098⟩,⟨(R (R Z2451 u79 79) u103 103),Z7782,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3530,Z5189⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5405 u90 90) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u15 Z1567 15),(R (R Z6626 u64 64) u128 128),(R u15 Z1567 15),(R u15 Z1567 15)⟩,(R u53 Z2735 53),Z3854⟩,⟨⟨(R u65 Z430 65),(R (R Z5672 u38 38) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1871,Z7005,Z1871,Z1871⟩,(R u57 Z2918 57),Z4408⟩,⟨⟨(R u65 Z840 65),Z5800,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2239,Z7457,Z2239,Z2239⟩,(R (R Z3208 u94 94) u128 128),(R Z4700 u124 124)⟩,⟨⟨Z1153,Z6170,Z1153,Z1153⟩,⟨Z2487,(R (R Z7832 u64 64) u128 128),Z2487,Z2487⟩,Z3596,(R (R (R Z5255 u38 38) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5536 u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z6702 u47 47),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,(R u53 Z2754 53),Z3880⟩,⟨⟨(R u4 Z561 4),(R (R Z5688 u38 38) u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z2038,Z7053,Z2038,Z2038⟩,(R u121 Z2943 121),(R (R Z4496 u38 38) u102 102)⟩,⟨⟨(R Z941 u27 27),Z5848,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2295,(R (R Z7538 u64 64) u128 128),Z2295,Z2295⟩,Z3339,Z5107⟩,⟨⟨(R Z1206 u32 32),Z6278,(R Z1206 u32 32),(R Z1206 u32 32)⟩,(R u121 (R u117 Z2551 117) 121),Z3691,(R Z5289 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5357 u38 38) u90 90) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1305,(R (R Z6398 u64 64) u128 128),Z1305,Z1305⟩,Z2660,Z3758⟩,⟨⟨(R u4 Z341 4),Z5568,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1789,Z6901,Z1789,Z1789⟩,(R u53 Z2820 53),Z4200⟩,⟨⟨(R u78 Z693 78),(R (R Z5713 u103 103) u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u121 Z2125 121),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3010 57),(R Z4540 u103 103)⟩,⟨⟨(R u117 Z1056 117),Z6010,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2377,(R Z7733 u94 94),Z2377,Z2377⟩,Z3422,(R Z5155 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5391 u90 90),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1473,(R Z6533 u94 94),Z1473,Z1473⟩,(R Z2715 u84 84),Z3801⟩,⟨⟨Z384,(R (R (R (R Z5660 u38 38) u102 102) u103 103) u124 124),Z384,Z384⟩,⟨(R u4 Z1838 4),Z6942,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2895,(R (R (R Z4268 u38 38) u90 90) u102 102)⟩,⟨⟨(R u15 Z722 15),(R Z5775 u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z2215 u47 47),(R (R Z7342 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u121 (R u117 Z3136 117) 121),Z4644⟩,⟨⟨(R Z1123 u94 94),(R (R Z6097 u64 64) u128 128),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2465,(R Z7791 u47 47),Z2465,Z2465⟩,Z3543,(R Z5202 u90 90)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5521 u38 38) u102 102) u103 103),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6646,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,(R u117 Z2739 117),Z3861⟩,⟨⟨Z456,(R (R Z5676 u38 38) u102 102),Z456,Z456⟩,⟨(R u53 Z1888 53),(R (R Z7021 u64 64) u128 128),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u57 Z2926 57),(R (R (R Z4472 u38 38) u102 102) u103 103)⟩,⟨⟨Z864,Z5819,Z864,Z864⟩,⟨Z2243,(R Z7476 u47 47),Z2243,Z2243⟩,(R (R Z3234 u47 47) u64 64),(R Z5057 u90 90)⟩,⟨⟨Z1163,(R Z6194 u94 94),Z1163,Z1163⟩,⟨Z2495,(R (R Z7839 u64 64) u128 128),Z2495,Z2495⟩,Z3633,(R Z5261 u103 103)⟩⟩,⟨⟨⟨(R (R Z250 u14 14) u38 38),(R Z5541 u103 103),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u65 Z1694 65),Z6725,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2760 53),Z3884⟩,⟨⟨(R u15 Z615 15),(R (R Z5692 u38 38) u102 102),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z2056 u38 38),(R (R Z7157 u64 64) u128 128),(R Z2056 u38 38),(R Z2056 u38 38)⟩,(R u57 Z2947 57),(R (R (R Z4502 u38 38) u102 102) u124 124)⟩,⟨⟨(R u91 Z958 91),(R Z5860 u124 124),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2320,(R (R Z7577 u64 64) u128 128),Z2320,Z2320⟩,Z3353,Z5114⟩,⟨⟨Z1212,Z6302,Z1212,Z1212⟩,Z2581,Z3707,Z5294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5328 u38 38) u90 90) u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1235,Z6330,Z1235,Z1235⟩,Z2606,Z3719⟩,⟨⟨Z281,(R Z5550 u106 106),Z281,Z281⟩,⟨Z1726,Z6797,Z1726,Z1726⟩,(R u117 Z2784 117),Z4134⟩,⟨⟨(R u78 Z634 78),(R (R Z5697 u38 38) u102 102),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z2079 u102 102) u103 103),Z7183,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,(R u57 Z2952 57),(R (R Z4507 u38 38) u102 102)⟩,⟨⟨(R u4 Z980 4),Z5954,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2342,(R (R Z7632 u64 64) u128 128),Z2342,Z2342⟩,Z3373,(R (R Z5131 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5362 u38 38) u90 90) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 (R u91 Z1372 91) 92),(R Z6454 u94 94),(R u92 (R u91 Z1372 91) 92),(R u92 (R u91 Z1372 91) 92)⟩,Z2666,Z3763⟩,⟨⟨(R u4 Z352 4),(R Z5581 u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1814 u103 103),(R Z6914 u47 47),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u117 Z2836 117),Z4220⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5734 u103 103),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z2147,(R (R Z7277 u64 64) u128 128),Z2147,Z2147⟩,(R u121 (R u91 Z3038 91) 121),(R Z4566 u106 106)⟩,⟨⟨(R u117 Z1067 117),Z6038,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2428,(R (R (R Z7753 u64 64) u94 94) u128 128),Z2428,Z2428⟩,Z3471,Z5168⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5396 u90 90),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1499,(R (R (R Z6565 u64 64) u94 94) u128 128),Z1499,Z1499⟩,(R u53 Z2724 53),Z3827⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5665 u38 38) u102 102) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u68 Z1857 68),(R (R Z6970 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2908,(R Z4298 u90 90)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5783 u106 106) u124 124),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z2224,(R (R Z7387 u64 64) u128 128),Z2224,Z2224⟩,(R Z3179 u64 64),Z4679⟩,⟨⟨(R Z1128 u94 94),Z6122,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z7807 u64 64) u128 128),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3566,(R (R (R Z5247 u38 38) u102 102) u103 103)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z5526 u38 38) u102 102),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u96 Z1588 96),Z6674,(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u117 Z2744 117),Z3873⟩,⟨⟨(R Z517 u27 27),(R (R Z5681 u38 38) u102 102),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1984,(R (R Z7030 u64 64) u128 128),Z1984,Z1984⟩,(R u121 Z2932 121),(R (R Z4480 u38 38) u102 102)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5832 u124 124),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2264,(R (R Z7485 u64 64) u128 128),Z2264,Z2264⟩,(R Z3260 u128 128),(R (R Z5078 u90 90) u106 106)⟩,⟨⟨Z1178,(R Z6222 u47 47),Z1178,Z1178⟩,⟨(R Z2506 u128 128),(R (R (R Z7847 u47 47) u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3644,(R Z5269 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5336 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1254 57),Z6350,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2610,Z3735⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z5560,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z6855 u64 64) u128 128),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u53 Z2807 53),Z4166⟩,⟨⟨(R u78 Z680 78),(R (R Z5701 u38 38) u102 102),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u57 Z2089 57),Z7194,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2956 57),(R (R Z4511 u38 38) u102 102)⟩,⟨⟨Z1023,Z5974,Z1023,Z1023⟩,⟨Z2347,(R (R Z7666 u64 64) u128 128),Z2347,Z2347⟩,Z3380,(R (R Z5136 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5374 u90 90) u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z1393 91),Z6474,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2674,Z3782⟩,⟨⟨(R u68 Z366 68),Z5586,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u4 Z1825 4),Z6924,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2859,(R Z4244 u124 124)⟩,⟨⟨(R u15 Z708 15),(R Z5749 u103 103),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z2157,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2157,Z2157⟩,(R Z3073 u64 64),(R Z4584 u106 106)⟩,⟨⟨Z1088,Z6054,Z1088,Z1088⟩,⟨(R Z2448 u103 103),(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3498,Z5174⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5402 u90 90),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1518,Z6581,Z1518,Z1518⟩,(R u53 Z2729 53),Z3833⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z5669 u38 38) u102 102) u106 106) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u68 Z1863 68),(R Z6999 u94 94),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2914 57),(R Z4382 u106 106)⟩,⟨⟨(R u96 Z804 96),Z5789,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2236,(R Z7444 u94 94),Z2236,Z2236⟩,(R Z3205 u128 128),Z4688⟩,⟨⟨Z1137,Z6154,Z1137,Z1137⟩,⟨Z2482,(R Z7827 u47 47),Z2482,Z2482⟩,Z3593,(R (R Z5251 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5530 u38 38) u102 102),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 (R u92 Z1638 92) 96),(R (R Z6686 u64 64) u128 128),(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,(R u117 Z2751 117),Z3877⟩,⟨⟨(R u4 Z551 4),(R (R Z5685 u38 38) u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z2003 u47 47),(R (R Z7036 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u121 Z2937 121),(R (R Z4490 u38 38) u102 102)⟩,⟨⟨Z924,Z5837,Z924,Z924⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R Z7511 u64 64) u128 128),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,Z3327,(R Z5087 u90 90)⟩,⟨⟨Z1182,Z6258,Z1182,Z1182⟩,(R u121 (R u117 Z2538 117) 121),Z3684,Z5285⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5354 u38 38) u90 90) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 Z1279 121),Z6378,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2623,Z3741⟩,⟨⟨(R u4 Z335 4),Z5565,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1765,Z6886,Z1765,Z1765⟩,(R u53 Z2817 53),(R Z4180 u124 124)⟩,⟨⟨(R u78 Z687 78),(R (R (R Z5705 u38 38) u102 102) u124 124),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z2105,(R (R Z7201 u64 64) u128 128),Z2105,Z2105⟩,(R u57 Z3000 57),(R Z4534 u103 103)⟩,⟨⟨(R u53 Z1041 53),Z5994,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2354,(R (R Z7684 u64 64) u128 128),Z2354,Z2354⟩,Z3417,(R Z5146 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5381 u90 90) u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1470,(R (R Z6490 u64 64) u128 128),Z1470,Z1470⟩,Z2698,Z3787⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5657 u38 38) u102 102) u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u4 Z1834 4),Z6937,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R Z2880 u64 64),(R (R (R Z4265 u38 38) u90 90) u102 102)⟩,⟨⟨(R u15 Z716 15),(R Z5760 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z2198,Z7302,Z2198,Z2198⟩,(R u57 (R u53 Z3116 53) 57),Z4622⟩,⟨⟨Z1099,Z6082,Z1099,Z1099⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z7786 u64 64) u128 128),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3534,Z5192⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5408 u90 90),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1568,Z6634,Z1568,Z1568⟩,(R u53 Z2736 53),Z3858⟩,⟨⟨Z436,(R (R Z5673 u38 38) u102 102),Z436,Z436⟩,⟨(R u53 Z1883 53),(R Z7006 u47 47),(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u57 Z2920 57),(R Z4410 u124 124)⟩,⟨⟨(R u65 Z843 65),(R Z5815 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2240,(R Z7458 u47 47),Z2240,Z2240⟩,Z3211,Z4704⟩,⟨⟨Z1155,Z6174,Z1155,Z1155⟩,⟨Z2489,(R Z7834 u47 47),Z2489,Z2489⟩,Z3603,(R (R Z5256 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5538 u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u1 Z1663 1),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2755 53),Z3881⟩,⟨⟨(R u4 Z564 4),(R (R Z5689 u38 38) u102 102),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z2047,(R (R Z7117 u64 64) u128 128),Z2047,Z2047⟩,(R u121 Z2944 121),(R (R Z4498 u38 38) u102 102)⟩,⟨⟨(R Z942 u27 27),(R Z5851 u124 124),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z2316 u47 47),(R (R Z7551 u64 64) u128 128),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3341,Z5108⟩,⟨⟨(R Z1207 u32 32),Z6286,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2560,Z3692,Z5290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5358 u38 38) u90 90) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1310 u28 28),Z6422,(R Z1310 u28 28),(R Z1310 u28 28)⟩,Z2661,Z3759⟩,⟨⟨(R u4 Z345 4),Z5570,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1793,Z6902,Z1793,Z1793⟩,(R u53 Z2821 53),(R (R Z4206 u38 38) u102 102)⟩,⟨⟨(R u78 Z696 78),(R Z5718 u103 103),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u121 Z2126 121),Z7260,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3011 57),(R (R Z4544 u103 103) u124 124)⟩,⟨⟨(R u117 Z1058 117),Z6022,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u78 Z2378 78),(R Z7736 u94 94),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3430,(R Z5156 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5392 u90 90),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1495 u94 94),(R Z6542 u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R (R Z2716 u84 84) u124 124),Z3806⟩,⟨⟨Z387,(R (R (R Z5661 u38 38) u102 102) u103 103),Z387,Z387⟩,⟨(R u68 Z1848 68),(R Z6943 u47 47),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2901,(R (R Z4274 u90 90) u106 106)⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R Z5776 u106 106) u124 124),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z2219,(R (R (R Z7361 u64 64) u94 94) u128 128),Z2219,Z2219⟩,(R u121 (R u117 Z3142 117) 121),Z4650⟩,⟨⟨(R Z1124 u94 94),(R (R Z6098 u64 64) u128 128),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2467,(R (R Z7793 u64 64) u128 128),Z2467,Z2467⟩,Z3546,(R (R Z5223 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u84 84),(R (R (R Z5522 u38 38) u102 102) u106 106),(R (R (R u68 Z174 68) u76 76) u84 84),(R (R (R u68 Z174 68) u76 76) u84 84)⟩,⟨(R u96 Z1581 96),(R (R Z6650 u64 64) u128 128),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u117 Z2740 117),Z3862⟩,⟨⟨(R Z461 u14 14),(R (R (R Z5677 u38 38) u102 102) u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u53 Z1891 53),Z7023,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 Z2927 57),(R (R (R Z4473 u38 38) u102 102) u106 106)⟩,⟨⟨Z879,Z5821,Z879,Z879⟩,⟨Z2245,(R (R Z7478 u64 64) u128 128),Z2245,Z2245⟩,(R (R Z3235 u47 47) u64 64),Z5059⟩,⟨⟨Z1165,Z6206,Z1165,Z1165⟩,⟨Z2498,(R (R (R Z7841 u47 47) u64 64) u128 128),Z2498,Z2498⟩,Z3635,(R Z5263 u103 103)⟩⟩,⟨⟨⟨(R (R Z254 u14 14) u38 38),(R Z5543 u106 106),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u65 Z1698 65),(R (R Z6730 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2762 53),Z3885⟩,⟨⟨Z618,(R (R Z5693 u38 38) u102 102),Z618,Z618⟩,⟨Z2073,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2073,Z2073⟩,(R u57 Z2948 57),(R (R (R Z4503 u38 38) u102 102) u124 124)⟩,⟨⟨(R u91 Z961 91),Z5864,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z2321 u47 47),(R (R (R Z7596 u64 64) u94 94) u128 128),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3355,(R (R (R Z5127 u38 38) u102 102) u103 103)⟩,⟨⟨(R u96 Z1217 96),(R Z6310 u94 94),(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2582,Z3710,Z5296⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18927 ok18927)
