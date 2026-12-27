import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s35076 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277145) (lf 122060555796494) (lf 90117)) (node (lf 12148056227) (lf 810743593928343580) (lf 999903583229427768) (lf 12148056227)) (node (lf 98530627489893313900199942) (lf 9298167918430513791028) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282128667113555558440) (lf 138003608682518) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1646745) (lf 9060139036) (lf 6125039690877872898070) (lf 1646745)) (node (lf 96768433094796) (lf 1035951066443415580) (lf 96768433094796) (lf 96768433094796)) (node (lf 12396644407632502259728) (lf 8486466146488078221370) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023669) (lf 1130517868027969592) (lf 2023669) (lf 2023669))) (node (node (lf 12013723795) (lf 1135006071070359604) (lf 999889287967440928) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 963857189729648670) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976533143) (lf 1080989269256601686) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549821) (lf 7969633027961332547596) (lf 16980549821) (lf 16980549821))) (node (node (lf 33537319477269) (lf 131956025802759) (lf 990895283120865316) (lf 33537319477269)) (node (lf 2072765) (lf 1080981569990737966) (lf 2072765) (lf 2072765)) (node (lf 15101321437) (lf 1022418279878557708) (lf 15101321437) (lf 15101321437)) (node (lf 3178785) (lf 7010429358823966933006) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597573) (lf 3457381) (lf 7231844334202947633172) (lf 1597573)) (node (lf 8486285992611741450374) (lf 1026919677798285340) (lf 999907981544439868) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 131953878057014) (lf 7047028807) (lf 7047028807)) (node (lf 893003) (lf 124809335013408) (lf 893003) (lf 893003))) (node (node (lf 1206973497100812292) (lf 8053293061) (lf 7969741119849947774998) (lf 1206973497100812292)) (node (lf 105015240155279) (lf 138546787581980) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107586627) (lf 8486529196882861523002) (lf 6107586627) (lf 6107586627)) (node (lf 2007157) (lf 124809469460540) (lf 2007157) (lf 2007157))) (node (node (lf 84022336846697872777953286) (lf 138547525812278) (lf 7010591498306157215776) (lf 84022336846697872777953286)) (node (lf 9002857885867424645268) (lf 1026907584512950302) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103972048137830297584074776) (lf 9298185953719744233562) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2089201) (lf 8559964867118130970636) (lf 2089201) (lf 2089201))) (node (node (lf 10805829783) (lf 1035953267681312868) (lf 999902482509824038) (lf 10805829783)) (node (lf 12819325087) (lf 9371972905825460846638) (lf 12819325087) (lf 12819325087)) (node (lf 15101272225) (lf 1022418280012775438) (lf 15101272225) (lf 15101272225)) (node (lf 3178801) (lf 6789122473134578204686) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1155205) (lf 3424633) (lf 6936768486617095995412) (lf 1155205)) (node (lf 11879653543) (lf 139646432886812) (lf 8560226106682844512324) (lf 11879653543)) (node (lf 15638143177) (lf 1135024762163740726) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 1044959919126413348) (lf 1663147) (lf 1663147))) (node (node (lf 783705509597364358) (lf 1144001175226662917) (lf 999900282412793878) (lf 783705509597364358)) (node (lf 167129056083984) (lf 8043591150937750011934) (lf 167129056083984) (lf 167129056083984)) (node (lf 14832836757) (lf 131955757334606) (lf 14832836757) (lf 14832836757)) (node (lf 8121147447) (lf 138003609059396) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972893719) (lf 1135009369605242938) (lf 7305793446681575456800) (lf 5972893719)) (node (lf 11511025036863824265240) (lf 8264952088618760306734) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14832853203) (lf 9298194964217533874272) (lf 14832853203) (lf 14832853203)) (node (lf 3293449) (lf 990888684440387596) (lf 3293449) (lf 3293449))) (node (node (lf 8191210140627843072142) (lf 1135033558995271782) (lf 7010609521500759752752) (lf 8191210140627843072142)) (node (lf 1564833) (lf 1135006070465806388) (lf 1564833) (lf 1564833)) (node (lf 134705812644005) (lf 1022413882368851988) (lf 134705812644005) (lf 134705812644005)) (node (lf 3440955) (lf 8560036925811680657422) (lf 3440955) (lf 3440955)))) (node (node (node (lf 598033) (lf 3441023) (lf 7969849205141493235732) (lf 598033)) (node (lf 1532075) (lf 138546787237916) (lf 127558248792168) (lf 1532075)) (node (lf 14027366541) (lf 1135032458745249846) (lf 14027366541) (lf 14027366541)) (node (lf 1144046262788341934) (lf 1022421580829409328) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 11879456911) (lf 1135002772535476270) (lf 990900779739562006) (lf 11879456911)) (node (lf 3959873587) (lf 1144001175226859550) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419557713788998) (lf 126451891093582) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 13872496543862660726840) (lf 138003609223256) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14564139161) (lf 8926462030) (lf 8560262115688654241824) (lf 14564139161)) (node (lf 12819325099) (lf 8264979110216524578862) (lf 12819325099) (lf 12819325099)) (node (lf 123710025162911) (lf 1144046262183510118) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326229) (lf 8560172032700990390284) (lf 3326229) (lf 3326229))) (node (node (lf 1008894837821472912) (lf 139646433427461) (lf 990906279042613296) (lf 1008894837821472912)) (node (lf 14161600707) (lf 8043744285419708792884) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 1130491477466808342) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211591) (lf 990895281644470286) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155655) (lf 3391835) (lf 6493929535256949604372) (lf 155655)) (node (lf 15369412773) (lf 1008901980485435420) (lf 990900782021263416) (lf 15369412773)) (node (lf 118210990497987) (lf 9371972909123995729972) (lf 118210990497987) (lf 118210990497987)) (node (lf 132506789404873) (lf 1022408385615937568) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1006739467) (lf 117656804573212) (lf 7231844335302459260950) (lf 1006739467)) (node (lf 1433647) (lf 1144037459110920220) (lf 1433647) (lf 1433647)) (node (lf 15101206729) (lf 9371909862027747311674) (lf 15101206729) (lf 15101206729)) (node (lf 2007219) (lf 124809469427768) (lf 2007219) (lf 2007219))) (node (node (lf 1220629) (lf 1144013269854748679) (lf 7969741125347505913888) (lf 1220629)) (node (lf 99517816152213) (lf 8486484145493424947230) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 1135039061855010902) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1720444884832141422) (lf 5903624713299868942348) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1279039888305586188) (lf 1026943869269082208) (lf 7674638259462424887334) (lf 1279039888305586188)) (node (lf 34638576148511) (lf 1080983769014026286) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025179297) (lf 1022431474018287628) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178789) (lf 5903633721598635327502) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597575) (lf 3457383) (lf 990879888884105236) (lf 1597575)) (node (lf 1384489) (lf 1135006070465789980) (lf 1044956072446328892) (lf 1384489)) (node (lf 5973352521) (lf 117653516173366) (lf 5973352521) (lf 5973352521)) (node (lf 811083) (lf 1022408385884373028) (lf 811083) (lf 811083))) (node (node (lf 1171471) (lf 139646432673797) (lf 6789194535126662774806) (lf 1171471)) (node (lf 131403384938639) (lf 783713200205316126) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728707) (lf 1035930176930496570) (lf 1728707) (lf 1728707)) (node (lf 8389566565) (lf 1022425979815510078) (lf 8389566565) (lf 8389566565))) (node (node (lf 118207768879251) (lf 139647037456438) (lf 990893083829141536) (lf 118207768879251)) (node (lf 31339772698647) (lf 9298194927933650157598) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384921) (lf 131956026048602) (lf 14564384921) (lf 14564384921)) (node (lf 1974497) (lf 7305631306099873546252) (lf 1974497) (lf 1974497))) (node (node (lf 88521357582479) (lf 125352379449351) (lf 999906880556400678) (lf 88521357582479)) (node (lf 17114325151) (lf 131953073258542) (lf 17114325151) (lf 17114325151)) (node (lf 843875) (lf 1022425976594284558) (lf 843875) (lf 843875)) (node (lf 3309873) (lf 7674566188674247294990) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1105927) (lf 3187075) (lf 999895884231999508) (lf 1105927)) (node (lf 12416524453) (lf 1026922976333217820) (lf 990906280519008326) (lf 12416524453)) (node (lf 6107521035) (lf 131956025802806) (lf 6107521035) (lf 6107521035)) (node (lf 8523735143) (lf 1022421580158320678) (lf 8523735143) (lf 8523735143))) (node (node (lf 1140973581) (lf 95666571755566) (lf 7969840199041750106134) (lf 1140973581)) (node (lf 11879702673) (lf 1080962877219045406) (lf 11879702673) (lf 11879702673)) (node (lf 16443482309) (lf 1008926169741606990) (lf 16443482309) (lf 16443482309)) (node (lf 7986798679) (lf 124809335324742) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825475609) (lf 117656670355534) (lf 8560172043696106668064) (lf 3825475609)) (node (lf 12416622745) (lf 837765192095285294) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675210) (lf 1144046261780856928) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244301) (lf 7969822179145682452492) (lf 3244301) (lf 3244301))) (node (node (lf 53328528793629) (lf 1144040758250029158) (lf 7969840213335401267248) (lf 53328528793629)) (node (lf 1548465) (lf 8264979113515059462196) (lf 1548465) (lf 1548465)) (node (lf 1099005867797004452) (lf 1130506870495608852) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3195197) (lf 7969786151448175050766) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1187975) (lf 8926117895) (lf 7305793440084505690132) (lf 1187975)) (node (lf 11745452171) (lf 131955757334556) (lf 11745452171) (lf 11745452171)) (node (lf 114362766885004) (lf 16107110454) (lf 114362766885004) (lf 114362766885004)) (node (lf 16175145169) (lf 1022431476434206768) (lf 16175145169) (lf 16175145169))) (node (node (lf 14026940557) (lf 1144009971319816199) (lf 999913476552523798) (lf 14026940557)) (node (lf 12550824099) (lf 8486340030305348829214) (lf 12550824099) (lf 12550824099)) (node (lf 122610110882003) (lf 138546787582030) (lf 122610110882003) (lf 122610110882003)) (node (lf 1007707) (lf 14899970171) (lf 1007707) (lf 1007707))) (node (node (lf 12550660235) (lf 139646433083399) (lf 6494001601647080685604) (lf 12550660235)) (node (lf 68723570860085) (lf 837765196256067630) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699579551) (lf 139654083887224) (lf 140202699579551) (lf 140202699579551)) (node (lf 3277079) (lf 7969930265536739541004) (lf 3277079) (lf 3277079))) (node (node (lf 12013838499) (lf 783713199668314140) (lf 999917876343930928) (lf 12013838499)) (node (lf 11953940559313576148996) (lf 9371909858729212428340) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266394278) (lf 1130500273559961622) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440975) (lf 999903580410855438) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 286731) (lf 3539291) (lf 7969669061156398088212) (lf 286731)) (node (lf 56628540203047) (lf 1135002771930857500) (lf 122060556140600) (lf 56628540203047)) (node (lf 1035937878814244998) (lf 1135039059573309492) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1080992019110461640) (lf 1130504672277626912) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624254603) (lf 123154362794012) (lf 990879889018322966) (lf 13624254603)) (node (lf 34637904994319) (lf 1144039658134208540) (lf 34637904994319) (lf 34637904994319)) (node (lf 16174948497) (lf 9298140900131284402234) (lf 16174948497) (lf 16174948497)) (node (lf 2023603) (lf 1130507972691607612) (lf 2023603) (lf 2023603))) (node (node (lf 10182836929063844724740) (lf 123154362794038) (lf 6936768493214165762080) (lf 10182836929063844724740)) (node (lf 134702591025317) (lf 9371927861033094037534) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 9372081014206750490710) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884496544902529086) (lf 7231790286609372577804) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1302559) (lf 123153356161029) (lf 6936804525309719674918) (lf 1302559)) (node (lf 69823216705567) (lf 8486511175887282241582) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709890961617) (lf 138003608600588) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309861) (lf 6936651389728249266190) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3285391) (lf 7010501419716539875348) (lf 1335443)) (node (lf 7046766631) (lf 117653515976732) (lf 990906279982137406) (lf 7046766631)) (node (lf 14027399367) (lf 8053702710) (lf 14027399367) (lf 14027399367)) (node (lf 1958115) (lf 1022420480512458788) (lf 1958115) (lf 1958115))) (node (node (lf 81604190059559036492267526) (lf 1008893187010068510) (lf 990888685111476246) (lf 81604190059559036492267526)) (node (lf 8781505959783715651726) (lf 8264925058224903012382) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 1135039059975962682) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 138003474792510) (lf 16980549813) (lf 16980549813))) (node (node (lf 7895918115861830975622) (lf 1026922978548154426) (lf 999902482107170848) (lf 7895918115861830975622)) (node (lf 93696104703966975552176150) (lf 1144046257351671838) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1008925627905540248) (lf 1144034160576233562) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3326211) (lf 8560009903114404757516) (lf 3326211) (lf 3326211))) (node (node (lf 10671546511) (lf 1144039658604183652) (lf 122060555993126) (lf 10671546511)) (node (lf 140200551768223) (lf 1144009971320422446) (lf 140200551768223) (lf 140200551768223)) (node (lf 1859779) (lf 124809469083662) (lf 1859779) (lf 1859779)) (node (lf 3473719) (lf 8560009904213916385294) (lf 3473719) (lf 3473719)))) (node (node (node (lf 581639) (lf 3416479) (lf 7969822183543728963604) (lf 581639)) (node (lf 15637881001) (lf 1135009369000722460) (lf 122060556255302) (lf 15637881001)) (node (lf 14698504387) (lf 1035951066443415606) (lf 14698504387) (lf 14698504387)) (node (lf 8523735087) (lf 1022435873809694758) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731789) (lf 963865986829303854) (lf 7674701301061115166742) (lf 2214731789)) (node (lf 1450129) (lf 837756396002263070) (lf 1450129) (lf 1450129)) (node (lf 990910679371776148) (lf 131956428505166) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 17114783959) (lf 1022435876628267088) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805780631) (lf 123154362794062) (lf 999907979665391648) (lf 10805780631)) (node (lf 11585104751533025091634) (lf 1026916379263418414) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16980353243) (lf 1035953266674679908) (lf 16980353243) (lf 16980353243)) (node (lf 3244303) (lf 990895281510252556) (lf 3244303) (lf 3244303))) (node (node (lf 53328528777233) (lf 138554572316796) (lf 990896383437815856) (lf 53328528777233)) (node (lf 1515681) (lf 837768494790950964) (lf 1515681) (lf 1515681)) (node (lf 108203214782563847118798918) (lf 1022425976996937748) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3547567) (lf 6936804512115580141582) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187973) (lf 16107216903) (lf 990900779605344276) (lf 1187973)) (node (lf 12684976293) (lf 1008926169741606940) (lf 12684976293) (lf 12684976293)) (node (lf 44535523106831) (lf 1144052852273938486) (lf 44535523106831) (lf 44535523106831)) (node (lf 1085498367650955440) (lf 138003608895536) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1204243) (lf 98961281417223) (lf 1044956069896192022) (lf 1204243)) (node (lf 33538661834773) (lf 9371783745845017919518) (lf 33538661834773) (lf 33538661834773)) (node (lf 122610110881943) (lf 1080983771698380886) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056411) (lf 127558584352872) (lf 2056411) (lf 2056411))) (node (node (lf 14698373259) (lf 1035945571099918422) (lf 6936768495413189017636) (lf 14698373259)) (node (lf 12685107381) (lf 981880382318821422) (lf 12685107381) (lf 12685107381)) (node (lf 1144037465621479582) (lf 1022398488668962828) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3391773) (lf 999917873928011788) (lf 3391773) (lf 3391773))) (node (node (lf 1351717) (lf 86866653331484) (lf 7010609525898806263864) (lf 1351717)) (node (lf 15369543875) (lf 1080983769416679476) (lf 15369543875) (lf 15369543875)) (node (lf 1908841) (lf 1022424877619511318) (lf 1908841) (lf 1908841)) (node (lf 3244369) (lf 8560172033800502018062) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548899) (lf 3473761) (lf 6125039689778361270292) (lf 548899)) (node (lf 88859811120685952419553286) (lf 98961281417244) (lf 999903583497863228) (lf 88859811120685952419553286)) (node (lf 1646665) (lf 9372080995515052818484) (lf 1646665) (lf 1646665)) (node (lf 1080992019110232232) (lf 1022424878290599968) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1400971) (lf 16106356741) (lf 6789149499130388987926) (lf 1400971)) (node (lf 91277957943849737030778894) (lf 1144040757645852700) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728595) (lf 1080987068354265146) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 1022431477239513148) (lf 1859795) (lf 1859795))) (node (node (lf 810731505810817156) (lf 16106569735) (lf 7969786161343779700768) (lf 810731505810817156)) (node (lf 9002857885867424759972) (lf 1008893186003435550) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769417) (lf 1008926171352268890) (lf 66526963769417) (lf 66526963769417)) (node (lf 17114718399) (lf 7010438364923710062604) (lf 17114718399) (lf 17114718399))) (node (node (lf 34636696838159) (lf 1135030260460388448) (lf 7010609516003201613862) (lf 34636696838159)) (node (lf 69823216607263) (lf 9371954891426951331886) (lf 69823216607263) (lf 69823216607263)) (node (lf 123709890896033) (lf 1022405085873045518) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227943) (lf 990874390923231246) (lf 3227943) (lf 3227943)))) (node (node (node (lf 106501) (lf 3506547) (lf 6789149498030877360148) (lf 106501)) (node (lf 3825606697) (lf 126450682740764) (lf 122060556189758) (lf 3825606697)) (node (lf 14564270277) (lf 1026938369496236086) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 1022431475628900388) (lf 1859787) (lf 1859787))) (node (node (lf 96217938927759) (lf 131951998779399) (lf 7231952421693516349462) (lf 96217938927759)) (node (lf 1369121227842846736) (lf 9371729702649489375262) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14564352149) (lf 9372080998813587701818) (lf 14564352149) (lf 14564352149)) (node (lf 2023543) (lf 1022431477776384068) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 1035930177937129530) (lf 7969849211738563002400) (lf 1253401)) (node (lf 66524279136309) (lf 810743594062610478) (lf 66524279136309) (lf 66524279136309)) (node (lf 190223699632202) (lf 9298185957018279116896) (lf 190223699632202) (lf 190223699632202)) (node (lf 3178761) (lf 6936768482219049484300) (lf 3178761) (lf 3178761))) (node (node (lf 14966579343) (lf 131956831207431) (lf 7674674293757002055728) (lf 14966579343)) (node (lf 12819308705) (lf 1008905279020384308) (lf 12819308705) (lf 12819308705)) (node (lf 107598678076773038304280644) (lf 1022405086275698708) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277113) (lf 7010510423617259749390) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1630343) (lf 3539325) (lf 7010609506107596963860) (lf 1630343)) (node (lf 3959775267) (lf 125351037091868) (lf 1044956073788506192) (lf 3959775267)) (node (lf 14832722117) (lf 1144037459110920246) (lf 14832722117) (lf 14832722117)) (node (lf 16175194287) (lf 1022418282294476848) (lf 16175194287) (lf 16175194287))) (node (node (lf 5436088337) (lf 1026916381612605486) (lf 7305793441184017317910) (lf 5436088337)) (node (lf 16174686353) (lf 1026907583170396190) (lf 16174686353) (lf 16174686353)) (node (lf 1098999269854576788) (lf 131956696973390) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 66527500640313) (lf 1044959922079203408) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416393365) (lf 16106766341) (lf 999913477223612448) (lf 12416393365)) (node (lf 12819341499) (lf 1144009971319881774) (lf 12819341499) (lf 12819341499)) (node (lf 123710025195735) (lf 1144046262049292388) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195157) (lf 999903580276637708) (lf 3195157) (lf 3195157))) (node (node (lf 10625756950164750401552) (lf 139654083887111) (lf 999906881227489328) (lf 10625756950164750401552)) (node (lf 4765294659) (lf 131953475567668) (lf 4765294659) (lf 4765294659)) (node (lf 135805726957799) (lf 124809334915092) (lf 135805726957799) (lf 135805726957799)) (node (lf 3260741) (lf 8560117990604973473806) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1253521) (lf 98959536390151) (lf 8560226080294565445652) (lf 1253521)) (node (lf 11879620749) (lf 119854821228572) (lf 11879620749) (lf 11879620749)) (node (lf 12322920480632667160590) (lf 131953878220858) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974931) (lf 1022421581366280248) (lf 974931) (lf 974931))) (node (node (lf 1220755) (lf 1035926877187244037) (lf 7010501426313609642016) (lf 1220755)) (node (lf 33538661720085) (lf 86869472296990) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976631495) (lf 8412724221582542372950) (lf 122609976631495) (lf 122609976631495)) (node (lf 14020088513050675347516) (lf 6493893502061884063756) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 119859250970762) (lf 117656804851798) (lf 6936804524210208047140) (lf 119859250970762)) (node (lf 139100906021045) (lf 95665565319214) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332287299617) (lf 1022407284762116108) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408159) (lf 5903624714399380570126) (lf 3408159) (lf 3408159))) (node (node (lf 88255274414891845003001860) (lf 131951998779420) (lf 999902483717783608) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 8412724202890844700724) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 1022435872735952918) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490135) (lf 999913476015652878) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155653) (lf 3293529) (lf 1044956069359321102) (lf 155653)) (node (lf 15369281699) (lf 95661135872028) (lf 8560145035292481929272) (lf 15369281699)) (node (lf 98531217785703672605851654) (lf 9371954894725486215220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 1044959918186889238) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1646761) (lf 102263641554972) (lf 6493974572352735019030) (lf 1646761)) (node (lf 103365905563788) (lf 131956428505116) (lf 103365905563788) (lf 103365905563788)) (node (lf 1513254010252492816) (lf 1080981570796044346) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2056437) (lf 1022435875017654328) (lf 2056437) (lf 2056437))) (node (node (lf 14161207443) (lf 1135006071204577332) (lf 6494001599448057430048) (lf 14161207443)) (node (lf 101716973740197) (lf 9298122870339612098590) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068439) (lf 1026938370838528086) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980353213) (lf 990869992742436876) (lf 16980353213) (lf 16980353213))) (node (node (lf 33537319477261) (lf 131956026171482) (lf 999903581887250468) (lf 33537319477261)) (node (lf 16980091061) (lf 963865985822670894) (lf 16980091061) (lf 16980091061)) (node (lf 123710025212065) (lf 1022420478901846028) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211553) (lf 7969660050658608447502) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1138823) (lf 3359079) (lf 7305631310497920057364) (lf 1138823)) (node (lf 1035920284480454790) (lf 1035926877187244060) (lf 990906279847919676) (lf 1035920284480454790)) (node (lf 5436416069) (lf 102262634922038) (lf 5436416069) (lf 5436416069)) (node (lf 892971) (lf 124809469231136) (lf 892971) (lf 892971))) (node (node (lf 1206980094371930116) (lf 8053293063) (lf 990883187553255446) (lf 1206980094371930116)) (node (lf 131403519221903) (lf 139646433427484) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107586579) (lf 1080989267377553466) (lf 6107586579) (lf 6107586579)) (node (lf 8389599349) (lf 138003608993852) (lf 8389599349) (lf 8389599349))) (node (node (lf 84023517438318590189256710) (lf 139646432886789) (lf 7305739403486046912544) (lf 84023517438318590189256710)) (node (lf 31339772796951) (lf 9298185920734395400222) (lf 31339772796951) (lf 31339772796951)) (node (lf 12691900407449987383320) (lf 9371972930014716657754) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2089185) (lf 6125039685380314759180) (lf 2089185) (lf 2089185))) (node (node (lf 10805829775) (lf 131956697243748) (lf 7674701309857208188966) (lf 10805829775)) (node (lf 17114325179) (lf 1080990366083891246) (lf 17114325179) (lf 17114325179)) (node (lf 15101206689) (lf 1022420479036063758) (lf 15101206689) (lf 15101206689)) (node (lf 3211569) (lf 6936696425724523053070) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1220741) (lf 3449251) (lf 7010555462912068419604) (lf 1220741)) (node (lf 12416524455) (lf 102259816349724) (lf 8560262135479863541828) (lf 12416524455)) (node (lf 8560262142083443769540) (lf 1144031961552699446) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1126030763894587562) (lf 1022413883576811558) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 783713206245908614) (lf 1144001175226662919) (lf 8560117995003019984918) (lf 783713206245908614)) (node (lf 1450159) (lf 8264952079822667284510) (lf 1450159) (lf 1450159)) (node (lf 16443449541) (lf 117655797940302) (lf 16443449541) (lf 16443449541)) (node (lf 8523800679) (lf 1044959921273897028) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797333) (lf 1135009369739460666) (lf 7674728328156437577760) (lf 2214797333)) (node (lf 11511308765289750265880) (lf 1080962878292787246) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14832853195) (lf 9371981940512506298464) (lf 14832853195) (lf 14832853195)) (node (lf 3326217) (lf 999895883695128588) (lf 3326217) (lf 3326217))) (node (node (lf 1318945) (lf 1144040757645852677) (lf 7231970450385677025328) (lf 1318945)) (node (lf 12685090993) (lf 1144013269854765108) (lf 12685090993) (lf 12685090993)) (node (lf 128108474179749) (lf 1130500273425743892) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473723) (lf 6789194530728616263694) (lf 3473723) (lf 3473723)))) (node (node (node (lf 335897) (lf 3473791) (lf 990896381558767636) (lf 335897)) (node (lf 1400971) (lf 139646433083420) (lf 1400971) (lf 1400971)) (node (lf 14832771213) (lf 1144039658134208566) (lf 14832771213) (lf 14832771213)) (node (lf 16175194345) (lf 1130507971886301232) (lf 16175194345) (lf 16175194345))) (node (node (lf 14026940559) (lf 1135002772669693998) (lf 999907978994302998) (lf 14026940559)) (node (lf 12550840499) (lf 837756397344473118) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419557713788950) (lf 16107110478) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 13872496542763149099064) (lf 1044959922616074328) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 7969822190145161576596) (lf 138546787237893) (lf 122060555943968) (lf 7969822190145161576596)) (node (lf 9224227824150620029098) (lf 8412553062806469427246) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140202699612375) (lf 1144040757646000230) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162391) (lf 7674737324360576057356) (lf 3162391) (lf 3162391))) (node (node (lf 1335331) (lf 139646433427463) (lf 999913478297354288) (lf 1335331)) (node (lf 8338874188302428700867) (lf 1080981570393391156) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 1022407285433204758) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227975) (lf 999902480899211278) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286727) (lf 3440987) (lf 6789077440436839301140) (lf 286727)) (node (lf 8412526037914533249156) (lf 1026916379263352860) (lf 990906279579484216) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 1080990366486544436) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404841) (lf 1022413883174158368) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9597722763) (lf 119855827861532) (lf 7305631311597431685142) (lf 9597722763)) (node (lf 34637904994343) (lf 131956696973340) (lf 34637904994343) (lf 34637904994343)) (node (lf 16174948553) (lf 8265123232001670463546) (lf 16174948553) (lf 16174948553)) (node (lf 2056439) (lf 138003608961080) (lf 2056439) (lf 2056439))) (node (node (lf 29139004497941) (lf 102263641554998) (lf 990883188224344096) (lf 29139004497941)) (node (lf 103916265447589) (lf 1080983767940284446) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571222) (lf 1144046261109768278) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14093884496544902529086) (lf 6051198665889813790732) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1279055281669775380) (lf 1026943869403299936) (lf 990888686185218086) (lf 1279055281669775380)) (node (lf 69823216705591) (lf 9298140893534214635566) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321425) (lf 1022435872064864268) (lf 15101321425) (lf 15101321425)) (node (lf 3195173) (lf 6051207674188580175886) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1204363) (lf 3228009) (lf 999887088138846228) (lf 1204363)) (node (lf 2751782949) (lf 1144013269854748700) (lf 7969885257028256448574) (lf 2751782949)) (node (lf 7047094345) (lf 123151745400886) (lf 7047094345) (lf 7047094345)) (node (lf 811051) (lf 1022413883442593828) (lf 811051) (lf 811051))) (node (node (lf 25840603766799) (lf 139646432673799) (lf 6936768487716607623190) (lf 25840603766799)) (node (lf 7010555477762724118670) (lf 6862972508620426952734) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728659) (lf 9298194943326812946490) (lf 1728659) (lf 1728659)) (node (lf 8389566517) (lf 1022431477373730878) (lf 8389566517) (lf 8389566517))) (node (node (lf 118208171548823) (lf 102263507501114) (lf 999900283083882528) (lf 118208171548823)) (node (lf 34638307581975) (lf 9371981904228622581790) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509721) (lf 1135039062123446362) (lf 123709622509721) (lf 123709622509721)) (node (lf 139654890127584) (lf 7674566187574735667212) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 122606352326807) (lf 125353386246244) (lf 999907980068044838) (lf 122606352326807)) (node (lf 105015911243935) (lf 1135039059170656302) (lf 105015911243935) (lf 105015911243935)) (node (lf 811075) (lf 1022431474152505358) (lf 811075) (lf 811075)) (node (lf 3424565) (lf 7969714093854136991758) (lf 3424565) (lf 3424565)))) (node (node (node (lf 122887) (lf 3219847) (lf 7010591491709087449108) (lf 122887)) (node (lf 15637749925) (lf 1035930175722176540) (lf 8560226107782356140102) (lf 15637749925)) (node (lf 1663171) (lf 1135026961187029046) (lf 1663171) (lf 1663171)) (node (lf 7449927759) (lf 1022424878693253158) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731791) (lf 837765197262700590) (lf 990895282181341206) (lf 2214731791)) (node (lf 16174686383) (lf 810734802398773278) (lf 16174686383) (lf 16174686383)) (node (lf 14832672917) (lf 131956025802830) (lf 14832672917) (lf 14832672917)) (node (lf 7986798647) (lf 124809469542470) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972959257) (lf 117656804573262) (lf 7674737335355692335136) (lf 5972959257)) (node (lf 101716906541208) (lf 95662746550318) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101305051) (lf 1135030259722158176) (lf 15101305051) (lf 15101305051)) (node (lf 3260685) (lf 990893082486964236) (lf 3260685) (lf 3260685))) (node (node (lf 53328528793625) (lf 16107217016) (lf 990895283926171696) (lf 53328528793625)) (node (lf 1548449) (lf 8412553066105004310580) (lf 1548449) (lf 1548449)) (node (lf 1099004218327990436) (lf 1022421578950361108) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3211583) (lf 990888684574605326) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1253511) (lf 125353386082309) (lf 7674728321559367811092) (lf 1253511)) (node (lf 12550758563) (lf 117655797940252) (lf 12550758563) (lf 12550758563)) (node (lf 120960239353996) (lf 138554572242998) (lf 120960239353996) (lf 120960239353996)) (node (lf 16175145137) (lf 1022435874480783408) (lf 16175145137) (lf 16175145137))) (node (node (lf 14027071633) (lf 1144009971924451374) (lf 990910675344359446) (lf 14027071633)) (node (lf 12550824083) (lf 1080966175753977886) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 139646433427534) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007675) (lf 16846143708) (lf 1007675) (lf 1007675))) (node (node (lf 14698143883) (lf 139647037456462) (lf 7674593222366639472676) (lf 14698143883)) (node (lf 68723570860061) (lf 9297996778346138517550) (lf 68723570860061) (lf 68723570860061)) (node (lf 1144037465621479638) (lf 1144052859924365436) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3293463) (lf 990906276626694156) (lf 3293463) (lf 3293463))) (node (node (lf 11476983971) (lf 810734797835190300) (lf 122060556075056) (lf 11476983971)) (node (lf 1459221259681832964) (lf 8265123228703135580212) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 8781695141208057757862) (lf 1022418280549646358) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457359) (lf 8560145012202737745934) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 548875) (lf 3318163) (lf 990874391325884436) (lf 548875)) (node (lf 88858040197222780681601030) (lf 1144009971319816220) (lf 1044956072177893432) (lf 88858040197222780681601030)) (node (lf 8486466154191170060422) (lf 1144046258828066868) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461608) (lf 1022420480244023328) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1171595) (lf 125353386082332) (lf 999887088273063958) (lf 1171595)) (node (lf 34637770711055) (lf 131956831207452) (lf 34637770711055) (lf 34637770711055)) (node (lf 132506252353737) (lf 9371927876426256826426) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056419) (lf 1022424880169648188) (lf 2056419) (lf 2056419))) (node (node (lf 10182836931263069331460) (lf 125351036895237) (lf 7010555469509138186272) (lf 10182836931263069331460)) (node (lf 103915996881045) (lf 8412724190796216795166) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 8412724223781565628506) (lf 1777753) (lf 1777753)) (node (lf 17114783983) (lf 990873291277369356) (lf 17114783983) (lf 17114783983))) (node (node (lf 18144022421519) (lf 123154228772960) (lf 7674674288259443916838) (lf 18144022421519)) (node (lf 34638307647519) (lf 1080987067548958766) (lf 34638307647519) (lf 34638307647519)) (node (lf 15101305049) (lf 1044959917515800588) (lf 15101305049) (lf 15101305049)) (node (lf 3326245) (lf 7010438366023221690382) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597587) (lf 3482023) (lf 7231862348601457147924) (lf 1597587)) (node (lf 3288670245) (lf 119852807667740) (lf 999913479236878398) (lf 3288670245)) (node (lf 14564270279) (lf 138546787237942) (lf 14564270279) (lf 14564270279)) (node (lf 2056431) (lf 1022421580024102948) (lf 2056431) (lf 2056431))) (node (node (lf 81605370651179753903570950) (lf 1026907585519583262) (lf 999895884366217238) (lf 81605370651179753903570950)) (node (lf 8781505959783715618958) (lf 1080959578684112926) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569923) (lf 1144046259230720058) (lf 14698569923) (lf 14698569923)) (node (lf 2007269) (lf 122058542374974) (lf 2007269) (lf 2007269))) (node (node (lf 963853893275631750) (lf 1035930175722176517) (lf 7231979448788838760480) (lf 963853893275631750)) (node (lf 93696104730988573316399126) (lf 1134993975838441502) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794139) (lf 9372081016405773746266) (lf 1794139) (lf 1794139)) (node (lf 3416479) (lf 7010501415318493364236) (lf 3416479) (lf 3416479))) (node (node (lf 12819095703) (lf 1144039658134208519) (lf 1044956070969933862) (lf 12819095703)) (node (lf 1144019321196232862) (lf 9372080992216517935150) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1859747) (lf 138003608616974) (lf 1859747) (lf 1859747)) (node (lf 3178809) (lf 999889286759481358) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1171591) (lf 3441021) (lf 990893083023835156) (lf 1171591)) (node (lf 8560118009301034123428) (lf 1144016568389681180) (lf 990910679236673616) (lf 8560118009301034123428)) (node (lf 14698504331) (lf 131956428505142) (lf 14698504331) (lf 14698504331)) (node (lf 7449731119) (lf 124809335062566) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473613) (lf 981880385204600878) (lf 7969849206241004863510) (lf 3288473613)) (node (lf 1974449) (lf 86866653528094) (lf 1974449) (lf 1974449)) (node (lf 1098999269854691476) (lf 123153356161102) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16577781975) (lf 124809335406672) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393367) (lf 125351037091845) (lf 8560181050895361425440) (lf 12416393367)) (node (lf 11585104751533025091626) (lf 131953072717870) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 16980353243) (lf 9371981942711529554020) (lf 16980353243) (lf 16980353243)) (node (lf 3293455) (lf 999902480764993548) (lf 3293455) (lf 3293455))) (node (node (lf 10625473221738958618640) (lf 138554572242951) (lf 999903582692556848) (lf 10625473221738958618640)) (node (lf 1450145) (lf 9297996781644673400884) (lf 1450145) (lf 1450145)) (node (lf 108203214782563847118798886) (lf 1022431474555158548) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178821) (lf 7010591488410552565774) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1253509) (lf 139646903238663) (lf 999907978860085268) (lf 1253509)) (node (lf 11476967565) (lf 1026940568519524380) (lf 11476967565) (lf 11476967565)) (node (lf 12322785372643846045710) (lf 963872580610670650) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 974965) (lf 1044959919931719728) (lf 974965) (lf 974965))) (node (node (lf 1543675923) (lf 98965106835508) (lf 1044957169407819798) (lf 1543675923)) (node (lf 33538930286629) (lf 981871586225799198) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415303) (lf 981902374564741206) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056379) (lf 5460875833932270125068) (lf 2056379) (lf 2056379))) (node (node (lf 102265185779850) (lf 131955757719638) (lf 7674638258362913259556) (lf 102265185779850)) (node (lf 1548475) (lf 1008901980485697582) (lf 1548475) (lf 1548475)) (node (lf 1144037465621446814) (lf 1022399588180606988) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3490077) (lf 122060555780108) (lf 3490077) (lf 3490077))) (node (node (lf 55528894308389) (lf 1008893184392282140) (lf 7674692312553558081592) (lf 55528894308389)) (node (lf 1646789) (lf 981883682867068980) (lf 1646789) (lf 1646789)) (node (lf 66527500755045) (lf 1022425977131155478) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342673) (lf 990900779202691086) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 6493974571253223391252) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 963869282075574300) (lf 8560145037491505184828) (lf 127005338443943)) (node (lf 4899528773) (lf 102259816349750) (lf 4899528773) (lf 4899528773)) (node (lf 1080992018976014504) (lf 1022425977802244128) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1663115) (lf 16107216924) (lf 6936723451720333836310) (lf 1663115)) (node (lf 97318524510351) (lf 16107110428) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107619411) (lf 1008908579166224442) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 1022435875286089788) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 16107233334) (lf 990888685782564896) (lf 1237015)) (node (lf 9002857885867424759956) (lf 9298167906335885885470) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769369) (lf 9298167939321234718810) (lf 66526963769369) (lf 66526963769369)) (node (lf 17114587327) (lf 7969669056758351577100) (lf 17114587327) (lf 17114587327))) (node (node (lf 1288063580436160534) (lf 1144037459110920199) (lf 7674692302657953431590) (lf 1288063580436160534)) (node (lf 11732412989545260630046) (lf 1080989266572247086) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101304993) (lf 1022407284896333838) (lf 15101304993) (lf 15101304993)) (node (lf 3260711) (lf 999881590177972238) (lf 3260711) (lf 3260711)))) (node (node (node (lf 172037) (lf 3252619) (lf 7010510426915794632724) (lf 172037)) (node (lf 7046832169) (lf 16106569756) (lf 990900782826569796) (lf 7046832169)) (node (lf 15638012101) (lf 1035945568885194806) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 1130517866685792292) (lf 1859755) (lf 1859755))) (node (node (lf 96217938911371) (lf 131951999639582) (lf 7674674279463350894614) (lf 96217938911371)) (node (lf 167129056133160) (lf 810734797969588254) (lf 167129056133160) (lf 167129056133160)) (node (lf 14161584277) (lf 1008923970718318670) (lf 14161584277) (lf 14161584277)) (node (lf 8523817079) (lf 1022435875822960708) (lf 8523817079) (lf 8523817079))) (node (node (lf 1677910037) (lf 131953878671418) (lf 990896382364074016) (lf 1677910037)) (node (lf 66524279136297) (lf 6862999539014284247086) (lf 66524279136297) (lf 66524279136297)) (node (lf 1558312547387064394) (lf 9371972933313251541088) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3211529) (lf 7010555458514021908492) (lf 3211529) (lf 3211529))) (node (node (lf 14966841503) (lf 131956831477862) (lf 990893084902883376) (lf 14966841503)) (node (lf 1564857) (lf 1026919677798301748) (lf 1564857) (lf 1564857)) (node (lf 107598678076773038304280612) (lf 1130491477332590612) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309881) (lf 7305658328797149446158) (lf 3309881) (lf 3309881)))) (node (node (node (lf 598023) (lf 3359103) (lf 990895282047123476) (lf 598023)) (node (lf 3959775243) (lf 126450682937372) (lf 122060556402776) (lf 3959775243)) (node (lf 13624713357) (lf 1035953265466703926) (lf 13624713357) (lf 13624713357)) (node (lf 17114718439) (lf 1130504673351368752) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436219409) (lf 131953073365038) (lf 990899680227917846) (lf 5436219409)) (node (lf 1466419) (lf 131951998976030) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 125352379449422) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164312) (lf 124809335472216) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14563877013) (lf 16107216974) (lf 8560226086891635212320) (lf 14563877013)) (node (lf 12685107379) (lf 837765193437495342) (lf 12685107379) (lf 12685107379)) (node (lf 140202833862875) (lf 1144039658134372452) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227925) (lf 8560145011103226118156) (lf 3227925) (lf 3227925))) (node (node (lf 10805829785) (lf 139654083960958) (lf 8560172052492199690288) (lf 10805829785)) (node (lf 5033746499) (lf 98964100202548) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777095) (lf 138003608666132) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293509) (lf 7010609502809062080526) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1384593) (lf 98965106622492) (lf 990910675210141716) (lf 1384593)) (node (lf 12685025421) (lf 1135026961187029020) (lf 12685025421) (lf 12685025421)) (node (lf 1712209) (lf 102262635085882) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 1022424879901212728) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 1035926879402246196) (lf 7674584212968361459744) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 1134993975838097438) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976631447) (lf 1080987070233313366) (lf 122609976631447) (lf 122609976631447)) (node (lf 1711436586065756220) (lf 6789041407241773760524) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 119859250872458) (lf 1008926172224684122) (lf 7010591500505180471332) (lf 119859250872458)) (node (lf 16980091067) (lf 1135002771931119662) (lf 16980091067) (lf 16980091067)) (node (lf 193520556769360) (lf 1022408384273760268) (lf 193520556769360) (lf 193520556769360)) (node (lf 3440927) (lf 6051198666989325418510) (lf 3440927) (lf 3440927))) (node (node (lf 10773348927599102173188) (lf 86869471903772) (lf 7231979461982978293816) (lf 10773348927599102173188)) (node (lf 47834058006599) (lf 8486511179185817124916) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500754985) (lf 124809334931478) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178841) (lf 8560226076996030562318) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 286725) (lf 3342681) (lf 1044957168870948878) (lf 286725)) (node (lf 125906229436579) (lf 837765192095219740) (lf 7674728341350577111096) (lf 125906229436579)) (node (lf 98531217821732469624815622) (lf 1080989266974900276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196222757233557544) (lf 1022407286104293408) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 7379454317793767374980) (lf 5234720773) (lf 6789122477532624715798) (lf 7379454317793767374980)) (node (lf 103365502861452) (lf 123153356161052) (lf 103365502861452) (lf 103365502861452)) (node (lf 12396644407632502259728) (lf 963872582892437562) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007267) (lf 124809335210040) (lf 2007267) (lf 2007267))) (node (node (lf 1466515) (lf 1144013269854748677) (lf 6789149504627947126816) (lf 1466515)) (node (lf 101716973740181) (lf 9371909846634584522782) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 1080990368768245846) (lf 135804116066455) (lf 135804116066455)) (node (lf 1139548161054572732) (lf 999877191997177868) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 33537050976269) (lf 119855693889626) (lf 6789194543922755797030) (lf 33537050976269)) (node (lf 1564735) (lf 9371909855430677545006) (lf 1564735) (lf 1564735)) (node (lf 123710025179345) (lf 1022424876948422668) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244321) (lf 990873291411587086) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1204359) (lf 3408231) (lf 7674566191972782178324) (lf 1204359)) (node (lf 1035923583082487942) (lf 131953475354652) (lf 990910677894496316) (lf 1035923583082487942)) (node (lf 5973286981) (lf 1135009369000722486) (lf 5973286981) (lf 5973286981)) (node (lf 909387) (lf 138003608764448) (lf 909387) (lf 909387))) (node (node (lf 1155211) (lf 9060679708) (lf 999890386807996438) (lf 1155211)) (node (lf 96218744414351) (lf 1144052852273938460) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761491) (lf 9371972912422530613306) (lf 1761491) (lf 1761491)) (node (lf 8121131109) (lf 1044959920737026108) (lf 8121131109) (lf 8121131109))) (node (node (lf 84023517546404981246148614) (lf 139646903238710) (lf 7674674284960909033504) (lf 84023517546404981246148614)) (node (lf 34638441930791) (lf 9371972897029367824414) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272279) (lf 1080990369036681306) (lf 15101272279) (lf 15101272279)) (node (lf 2072817) (lf 6493974566855176880140) (lf 2072817) (lf 2072817))) (node (node (lf 12819112095) (lf 131956697260132) (lf 990896382766727206) (lf 12819112095)) (node (lf 12819226783) (lf 9298194936729743179822) (lf 12819226783) (lf 12819226783)) (node (lf 8302034753247350751392) (lf 1022421578547707918) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3244337) (lf 7010483402019495477262) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1351813) (lf 3473785) (lf 7674638249566820237332) (lf 1351813)) (node (lf 15637749927) (lf 963872580610506780) (lf 122060556238916) (lf 15637749927)) (node (lf 1663051) (lf 1008926169741606966) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 1022418281623388198) (lf 8389501029) (lf 8389501029))) (node (node (lf 783713206178758790) (lf 1144001175831429150) (lf 7010609507207108591638) (lf 783713206178758790)) (node (lf 16174686383) (lf 8412526032412612132894) (lf 16174686383) (lf 16174686383)) (node (lf 14564237461) (lf 1135024762163740750) (lf 14564237461) (lf 14564237461)) (node (lf 8523800663) (lf 1022431477910601798) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825410069) (lf 1144016568860000314) (lf 7969876233336327274528) (lf 3825410069)) (node (lf 11511308765289616048152) (lf 9297969756748374245422) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14967070931) (lf 131956428701792) (lf 14967070931) (lf 14967070931)) (node (lf 3178765) (lf 7010591487311040937996) (lf 3178765) (lf 3178765))) (node (node (lf 18144022470681) (lf 1144040758115811430) (lf 7305757426680649449520) (lf 18144022470681)) (node (lf 12685090977) (lf 837768491972378676) (lf 12685090977) (lf 12685090977)) (node (lf 134705543946405) (lf 1022418280415428628) (lf 134705543946405) (lf 134705543946405)) (node (lf 3506491) (lf 6936768483318561112078) (lf 3506491) (lf 3506491)))) (node (node (node (lf 598057) (lf 3506559) (lf 999903580813508628) (lf 598057)) (node (lf 11745452195) (lf 1008923970718318620) (lf 11745452195) (lf 11745452195)) (node (lf 14832672909) (lf 126451891093558) (lf 14832672909) (lf 14832672909)) (node (lf 132507192074449) (lf 1022424879364341808) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10805715085) (lf 1144009971319816197) (lf 7969930271034297679894) (lf 10805715085)) (node (lf 12148170915) (lf 8043618172535514284062) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419557713690646) (lf 138554572243022) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1024123) (lf 14899970147) (lf 1024123) (lf 1024123))) (node (node (lf 12550660243) (lf 138546787237895) (lf 1044956070567280672) (lf 12550660243)) (node (lf 1548349) (lf 8486340039101441851438) (lf 1548349) (lf 1548349)) (node (lf 122610245099679) (lf 9372081023002843512934) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211543) (lf 7969885229540465754124) (lf 3211543) (lf 3211543))) (node (node (lf 2617548835) (lf 1144052852743716988) (lf 8560226095687728234544) (lf 2617548835)) (node (lf 1613893) (lf 963869284357554228) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 1022408384944848918) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293511) (lf 7969849201842958352398) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548871) (lf 3473755) (lf 7010438369321756573716) (lf 548871)) (node (lf 1368103) (lf 131953072652316) (lf 8560226100085774745656) (lf 1368103)) (node (lf 127008023044291) (lf 9371981916323250487348) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789388489) (lf 1130500274231050272) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1155211) (lf 123151744991237) (lf 7674566193072293806102) (lf 1155211)) (node (lf 26941189316623) (lf 125352379449372) (lf 26941189316623) (lf 26941189316623)) (node (lf 16175079633) (lf 8486484160886587736122) (lf 16175079633) (lf 16175079633)) (node (lf 2023651) (lf 1044959920468590648) (lf 2023651) (lf 2023651))) (node (node (lf 83417800140907063963435012) (lf 5234933767) (lf 999890387479085088) (lf 83417800140907063963435012)) (node (lf 103916265447573) (lf 981871588239163422) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076770979996205891734) (lf 1135024762164019286) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720444884832141374) (lf 6493920523659648335884) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1279055281669775372) (lf 1035951068658057312) (lf 999895885439959078) (lf 1279055281669775372)) (node (lf 34638576082975) (lf 9371927869829187059758) (lf 34638576082975) (lf 34638576082975)) (node (lf 123710025113761) (lf 124809334849548) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227941) (lf 6124994650483552600078) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335435) (lf 3309929) (lf 6493992585651732906004) (lf 1335435)) (node (lf 3288670247) (lf 102258474139676) (lf 990900782423916606) (lf 3288670247)) (node (lf 7047159881) (lf 125351037091894) (lf 7047159881) (lf 7047159881)) (node (lf 614443) (lf 1130500274499485732) (lf 614443) (lf 614443))) (node (node (lf 43432789811215) (lf 139647037456412) (lf 7674638250666331865110) (lf 43432789811215)) (node (lf 8781505959783715651750) (lf 783713201815928862) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698602707) (lf 9371981919621785370682) (lf 14698602707) (lf 14698602707)) (node (lf 7852564533) (lf 1130517868430622782) (lf 7852564533) (lf 7852564533))) (node (node (lf 118208171532435) (lf 102259816349703) (lf 7010609512704666730528) (lf 118208171532435)) (node (lf 93696104730989123407855654) (lf 131951999516702) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272265) (lf 1144046261378203738) (lf 15101272265) (lf 15101272265)) (node (lf 3162371) (lf 990879888347234316) (lf 3162371) (lf 3162371))) (node (node (lf 122606352326799) (lf 1135032459483644004) (lf 990906278371524646) (lf 122606352326799)) (node (lf 140200551866543) (lf 1144046258425413678) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876195) (lf 1022435872199081998) (lf 1876195) (lf 1876195)) (node (lf 3408183) (lf 990879888481452046) (lf 3408183) (lf 3408183)))) (node (node (node (lf 188423) (lf 3375485) (lf 7231952420594004721684) (lf 188423)) (node (lf 12416589993) (lf 131953878056988) (lf 990910678565584966) (lf 12416589993)) (node (lf 1794251) (lf 1144034160575987766) (lf 1794251) (lf 1794251)) (node (lf 7449927727) (lf 1022425978204897318) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473615) (lf 95666437734446) (lf 999902481436082198) (lf 3288473615)) (node (lf 1450153) (lf 9297969747952281223198) (lf 1450153) (lf 1450153)) (node (lf 16443285653) (lf 119854821228622) (lf 16443285653) (lf 16443285653)) (node (lf 7986667575) (lf 138003609075782) (lf 7986667575) (lf 7986667575))) (node (node (lf 5973155865) (lf 119855693643854) (lf 7969885240535582031904) (lf 5973155865)) (node (lf 1531963) (lf 981880382318624814) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 1144037459111116896) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 999900281741705228) (lf 3162383) (lf 3162383))) (node (node (lf 53328528793617) (lf 16107233400) (lf 999902483180912688) (lf 53328528793617)) (node (lf 12416589985) (lf 8486340042399976734772) (lf 12416589985) (lf 12416589985)) (node (lf 1892455) (lf 1022424877485293588) (lf 1892455) (lf 1892455)) (node (lf 3244351) (lf 999895883829346318) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1384583) (lf 126452897726469) (lf 999906879348441108) (lf 1384583)) (node (lf 12550758539) (lf 1135024762163740700) (lf 12550758539) (lf 12550758539)) (node (lf 120959836651660) (lf 139654083887158) (lf 120959836651660) (lf 120959836651660)) (node (lf 132506789224625) (lf 124809335144496) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14027202705) (lf 98961281417221) (lf 999917874599100438) (lf 14027202705)) (node (lf 837768498751226002) (lf 837756400163045406) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610110881991) (lf 1144052852273938510) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072827) (lf 127558584336488) (lf 2072827) (lf 2072827))) (node (node (lf 14698373279) (lf 1008923973201428566) (lf 8560036937906308562980) (lf 14698373279)) (node (lf 68723570810909) (lf 9371783754641110941742) (lf 68723570810909) (lf 68723570810909)) (node (lf 1008928926708973726) (lf 1144052852273938552) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3326231) (lf 999913475881435148) (lf 3326231) (lf 3326231))) (node (node (lf 12013854883) (lf 86865042718748) (lf 1044956071641022512) (lf 12013854883)) (node (lf 1614019) (lf 8412697181293080428596) (lf 1614019) (lf 1614019)) (node (lf 9076843046387410583718) (lf 1022420479572934678) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490127) (lf 7305793436785970806798) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 286739) (lf 3375457) (lf 999881590580625428) (lf 286739)) (node (lf 88859811084653856798556166) (lf 98959670804508) (lf 7969849227131725791292) (lf 88859811084653856798556166)) (node (lf 1035945575462789254) (lf 1135006070466347060) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8855486620552901755048) (lf 1022421579755667488) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476787339) (lf 126450682527749) (lf 990882088041611286) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 126451891093532) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132506252353681) (lf 8412724206189379584058) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056403) (lf 1130511271226540092) (lf 2056403) (lf 2056403))) (node (node (lf 12147925139) (lf 125351036895239) (lf 7231916398394055458848) (lf 12147925139)) (node (lf 134702322458773) (lf 8486511167091189219358) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348809) (lf 8486511200076538052698) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114783967) (lf 999880490532110348) (lf 17114783967) (lf 17114783967))) (node (node (lf 34636831121431) (lf 123153356161031) (lf 990893084231794726) (lf 34636831121431)) (node (lf 69823216672815) (lf 1008901982096457774) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709890961569) (lf 1022398488803180558) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162407) (lf 7305586271203111387150) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3359091) (lf 990882087907393556) (lf 1597603)) (node (lf 3825541157) (lf 123151745204252) (lf 990910678028714046) (lf 3825541157)) (node (lf 15638012103) (lf 139646433083446) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 1022424878559035428) (lf 1958091) (lf 1958091))) (node (node (lf 81605370723237347941498886) (lf 1035914784774340638) (lf 6936804516513626652694) (lf 81605370723237347941498886)) (node (lf 8781505959233624260750) (lf 783713204634501150) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832836819) (lf 1135009369001230394) (lf 14832836819) (lf 14832836819)) (node (lf 16443547829) (lf 1044959920871243838) (lf 16443547829) (lf 16443547829))) (node (node (lf 963857191877664902) (lf 1035930177802911802) (lf 7305766425083811184672) (lf 963857191877664902)) (node (lf 1515577) (lf 1144001175227400222) (lf 1515577) (lf 1515577)) (node (lf 1558312547387064394) (lf 1080989269927690336) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3514795) (lf 7010510422517748121612) (lf 3514795) (lf 3514795))) (node (node (lf 14966579351) (lf 1144039658738401380) (lf 6936804530807277813808) (lf 14966579351)) (node (lf 1564861) (lf 837768490630168628) (lf 1564861) (lf 1564861)) (node (lf 1876069) (lf 1044959917650018318) (lf 1876069) (lf 1876069)) (node (lf 3211577) (lf 6789149494732342476814) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1237127) (lf 3473789) (lf 999900282278576148) (lf 1237127)) (node (lf 1400875) (lf 117653516173340) (lf 8560262142076933308496) (lf 1400875)) (node (lf 14832771275) (lf 123153356161078) (lf 14832771275) (lf 14832771275)) (node (lf 16175194343) (lf 124809469280294) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957261) (lf 1008901983103090734) (lf 990896381692985366) (lf 5435957261)) (node (lf 16174686353) (lf 981871586225602590) (lf 16174686353) (lf 16174686353)) (node (lf 1098997070428668052) (lf 1135030259721961550) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 139654554501334) (lf 124809469624400) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 14563877015) (lf 125353386082382) (lf 7969930276531855818784) (lf 14563877015)) (node (lf 11585104750433446281258) (lf 95665565122606) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1843421) (lf 131956697137252) (lf 1843421) (lf 1843421)) (node (lf 3326223) (lf 7674701295563557027852) (lf 3326223) (lf 3326223))) (node (node (lf 87046200935750735069642768) (lf 138554572333180) (lf 8560145030894435418160) (lf 87046200935750735069642768)) (node (lf 855787295642878112) (lf 9371783757939645825076) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 108203214755541699262988326) (lf 1130517865612050452) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3195205) (lf 990893082621181966) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384581) (lf 86870478536732) (lf 990906277163565076) (lf 1384581)) (node (lf 12684976269) (lf 1035947767908483100) (lf 12684976269) (lf 12684976269)) (node (lf 12322920481182758551566) (lf 1008908577555464250) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 958547) (lf 1022420481854636088) (lf 958547) (lf 958547))) (node (node (lf 3422740499) (lf 981883683739484212) (lf 6125057710773940551712) (lf 3422740499)) (node (lf 33538930286613) (lf 1026907583170592798) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441649815) (lf 9298140915524447191126) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 5903597691702104670220) (lf 2072701) (lf 2072701))) (node (node (lf 119857371824266) (lf 131955757736022) (lf 990888686051000356) (lf 119857371824266)) (node (lf 16980091067) (lf 1035923578652573742) (lf 16980091067) (lf 16980091067)) (node (lf 1144036915530088606) (lf 1130485979237498892) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3522845) (lf 1044956069225103372) (lf 3522845) (lf 3522845))) (node (node (lf 10773132748219717271556) (lf 1026907583170199580) (lf 7969840217733447778360) (lf 10773132748219717271556)) (node (lf 15369576645) (lf 9298140896832749518900) (lf 15369576645) (lf 15369576645)) (node (lf 57731273498697) (lf 1022431474689376278) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424599) (lf 8560181040999756775438) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 6789122476433113088020) (lf 1138821)) (node (lf 127005338427555) (lf 981883680853491740) (lf 7674728343549600366652) (lf 127005338427555)) (node (lf 5436416071) (lf 1008908577555300406) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 1022431475360464928) (lf 909421) (lf 909421))) (node (node (lf 1155085) (lf 16106356743) (lf 7305658333195195957270) (lf 1155085)) (node (lf 105015240155303) (lf 138554572242972) (lf 105015240155303) (lf 105015240155303)) (node (lf 5839151171) (lf 9298167921729048674362) (lf 5839151171) (lf 5839151171)) (node (lf 1728691) (lf 124809335242812) (lf 1728691) (lf 1728691))) (node (node (lf 30238650327059) (lf 8053506055) (lf 999895885037305888) (lf 30238650327059)) (node (lf 9002839869819446395028) (lf 9371954882630858309662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691792317210438467608) (lf 9371954915616207143002) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9408965512754617893054) (lf 990874390789013516) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1288063580436160526) (lf 1144037459715145824) (lf 7969840207837843128358) (lf 1288063580436160526)) (node (lf 11732696719070564040734) (lf 1026916380605972526) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101272273) (lf 1022408384407977998) (lf 15101272273) (lf 15101272273)) (node (lf 3309863) (lf 6125039686479826386958) (lf 3309863) (lf 3309863)))) (node (node (node (lf 303109) (lf 3375481) (lf 7674593213570546450452) (lf 303109)) (node (lf 7046897705) (lf 8053506076) (lf 999907982081310788) (lf 7046897705)) (node (lf 14564335817) (lf 131955757334582) (lf 14564335817) (lf 14564335817)) (node (lf 2056395) (lf 124809335046180) (lf 2056395) (lf 2056395))) (node (node (lf 6420178585566483398790) (lf 86870479274014) (lf 7969822184643240591382) (lf 6420178585566483398790)) (node (lf 167129056133136) (lf 6862999530218191224862) (lf 167129056133136) (lf 167129056133136)) (node (lf 14832836805) (lf 1026938369496236110) (lf 14832836805) (lf 14832836805)) (node (lf 8121147495) (lf 124809335308356) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214797335) (lf 131953878056967) (lf 999903581618815008) (lf 2214797335)) (node (lf 66524279119913) (lf 810743595673223214) (lf 66524279119913) (lf 66524279119913)) (node (lf 1558312547387064394) (lf 1080990369439334496) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3227913) (lf 7674638245168773726220) (lf 3227913) (lf 3227913))) (node (node (lf 122606218043535) (lf 126451891093509) (lf 999900284157624368) (lf 122606218043535)) (node (lf 12819243169) (lf 131953475371060) (lf 12819243169) (lf 12819243169)) (node (lf 107598678076771388835266596) (lf 1022407285298987028) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359035) (lf 990883187016384526) (lf 3359035) (lf 3359035)))) (node (node (node (lf 204817) (lf 3383707) (lf 999902481301864468) (lf 204817)) (node (lf 1433771) (lf 16106766364) (lf 1044956074325377112) (lf 1433771)) (node (lf 14832722061) (lf 131956696973366) (lf 14832722061) (lf 14832722061)) (node (lf 16040911023) (lf 1022420481317765168) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956877) (lf 131953073381422) (lf 999906879482658838) (lf 9731956877)) (node (lf 3691421747) (lf 86869472100382) (lf 3691421747) (lf 3691421747)) (node (lf 48934106587159) (lf 1144039658134208590) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872496543863466164280) (lf 138003475005528) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416458905) (lf 16106766343) (lf 990910676015448096) (lf 12416458905)) (node (lf 12685107371) (lf 7896044228741662457902) (lf 12685107371) (lf 12685107371)) (node (lf 123710025195679) (lf 9372081021903331885156) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277077) (lf 7969876222341210996748) (lf 3277077) (lf 3277077))) (node (node (lf 10805829777) (lf 138547391594616) (lf 7674737344151785357360) (lf 10805829777)) (node (lf 13356277955) (lf 1135006070466002996) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288199) (lf 1044959918052671508) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342661) (lf 7674692289463813898254) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646737) (lf 3624108037) (lf 122060555845652) (lf 1646737)) (node (lf 12684927117) (lf 1144034160575987740) (lf 12684927117) (lf 12684927117)) (node (lf 53331750412361) (lf 1135009369000886330) (lf 53331750412361) (lf 53331750412361)) (node (lf 679987) (lf 1022425979412856888) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 131953476018228) (lf 7969732118148251156512) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 1144001175227056158) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 9298167937122211463254) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436586065690684) (lf 7010402336126691033100) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 981886983952547978) (lf 131956025802757) (lf 990893084097576996) (lf 981886983952547978)) (node (lf 1548469) (lf 1144009971320078382) (lf 1548469) (lf 1548469)) (node (lf 193520556769312) (lf 1022413881831981068) (lf 193520556769312) (lf 193520556769312)) (node (lf 3490079) (lf 6124985643284297842702) (lf 3490079) (lf 3490079))) (node (node (lf 11342749859) (lf 1134993975837704220) (lf 7674701319752812838968) (lf 11342749859)) (node (lf 56630687899719) (lf 1080987067951611956) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 138003474464790) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211609) (lf 990910674807488526) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 90119) (lf 3359067) (lf 5903633724897170210836) (lf 90119)) (node (lf 12148088997) (lf 95662746484764) (lf 8560172056890246201400) (lf 12148088997)) (node (lf 98531217821735768226848774) (lf 1026919679140855860) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132506789404901) (lf 1130493677161185312) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1138699) (lf 9060335644) (lf 7010483406417541988374) (lf 1138699)) (node (lf 103365905514636) (lf 1135030259721961500) (lf 103365905514636) (lf 103365905514636)) (node (lf 1513262256791027728) (lf 9298122885732774887482) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 2007251) (lf 138003474743352) (lf 2007251) (lf 2007251))) (node (node (lf 1728659) (lf 1144013270325116980) (lf 7010510433512864399392) (lf 1728659)) (node (lf 103915996995733) (lf 8412697169198452523038) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061571270) (lf 131955757613142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089087) (lf 5534689831825006821388) (lf 2089087) (lf 2089087))) (node (node (lf 10478020867438799912972) (lf 1026943867054456837) (lf 6936768496512700645414) (lf 10478020867438799912972)) (node (lf 34638576148527) (lf 8265123225404600696878) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321433) (lf 1022425976460066828) (lf 15101321433) (lf 15101321433)) (node (lf 3277089) (lf 999880490666328078) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335431) (lf 3424615) (lf 7969714097152671875092) (lf 1335431)) (node (lf 1035923583015338118) (lf 98964099989532) (lf 122060556173372) (lf 1035923583015338118)) (node (lf 7047028805) (lf 1144016568389681206) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 1044959918857977888) (lf 909355) (lf 909355))) (node (node (lf 1187981) (lf 138547525812252) (lf 8560036930209727168534) (lf 1187981)) (node (lf 105015105872015) (lf 6641611579735509680158) (lf 105015105872015) (lf 105015105872015)) (node (lf 1794259) (lf 1080990366889197626) (lf 1794259) (lf 1794259)) (node (lf 8121131061) (lf 1022424880303865918) (lf 8121131061) (lf 8121131061))) (node (node (lf 84023517546408279848181766) (lf 139646432886791) (lf 7969822190140798730272) (lf 84023517546408279848181766)) (node (lf 34638441930775) (lf 1080990365010149406) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564384969) (lf 1035947769116541018) (lf 14564384969) (lf 14564384969)) (node (lf 2072801) (lf 7010483400919983849484) (lf 2072801) (lf 2072801))) (node (node (lf 14966595743) (lf 125353252028516) (lf 999903582021468198) (lf 14966595743)) (node (lf 17114325167) (lf 9371981913024715604014) (lf 17114325167) (lf 17114325167)) (node (lf 827491) (lf 1022424877082640398) (lf 827491) (lf 827491)) (node (lf 3260721) (lf 7305631307199385174030) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1613957) (lf 3506553) (lf 990888684977258516) (lf 1613957)) (node (lf 11879653541) (lf 1008908577555300380) (lf 7969930297422576746566) (lf 11879653541)) (node (lf 6107553867) (lf 1026940568519524406) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 1022420480646676518) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 95661135872005) (lf 7674692293861860409366) (lf 1187857)) (node (lf 11879702697) (lf 8486313008707584557086) (lf 11879702697) (lf 11879702697)) (node (lf 16443449493) (lf 1144031961552699470) (lf 16443449493) (lf 16443449493)) (node (lf 8523800631) (lf 1022435875957178438) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972893717) (lf 1144016568994218042) (lf 999906880153747488) (lf 5972893717)) (node (lf 12416622761) (lf 9371756733043346669614) (lf 12416622761) (lf 12416622761)) (node (lf 14967070923) (lf 1135039062526099552) (lf 14967070923) (lf 14967070923)) (node (lf 3195149) (lf 7231952416195958210572) (lf 3195149) (lf 3195149))) (node (node (lf 18144022470673) (lf 1144040757645852679) (lf 7674692308155511570480) (lf 18144022470673)) (node (lf 1548473) (lf 7896044232040197341236) (lf 1548473) (lf 1548473)) (node (lf 1099005867797004484) (lf 1022420479438716948) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3522875) (lf 7674638246268285353998) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79791760605869320014184452) (lf 3539327) (lf 8560145015501272629268) (lf 79791760605869320014184452)) (node (lf 12550791339) (lf 1035945568885194780) (lf 12550791339) (lf 12550791339)) (node (lf 120960239354052) (lf 1144040757645852726) (lf 120960239354052) (lf 120960239354052)) (node (lf 16175194321) (lf 1022425978875985968) (lf 16175194321) (lf 16175194321))) (node (node (lf 11879456909) (lf 1144009971790233646) (lf 990906277297782806) (lf 11879456909)) (node (lf 12148170899) (lf 8264979101420431556638) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419007622332438) (lf 139654083887182) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1040507) (lf 15235530972) (lf 1040507) (lf 1040507))) (node (node (lf 14698143891) (lf 138547525812302) (lf 1044957170078908448) (lf 14698143891)) (node (lf 33539064504349) (lf 1080966176827719726) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699612319) (lf 138554572243064) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227927) (lf 990900779068473356) (lf 3227927) (lf 3227927))) (node (node (lf 11208532131) (lf 1144052852877934716) (lf 990910677089189936) (lf 11208532131)) (node (lf 1459205866317692932) (lf 9298122882434240004148) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 9076870068535266394310) (lf 1022413882503069718) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342663) (lf 990896381156114446) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3490139) (lf 7674521155976508391444) (lf 155659)) (node (lf 30239724216359) (lf 95665565057052) (lf 990910677626060856) (lf 30239724216359)) (node (lf 963880284776317062) (lf 131953475911732) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 132506789388457) (lf 1022418281220735008) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476770955) (lf 123151744991239) (lf 7969714098252183502870) (lf 11476770955)) (node (lf 61026184060967) (lf 1135032458745249820) (lf 61026184060967) (lf 61026184060967)) (node (lf 15101206673) (lf 1080983769819332666) (lf 15101206673) (lf 15101206673)) (node (lf 2023635) (lf 1022421581634715708) (lf 2023635) (lf 2023635))) (node (node (lf 10182728842672787832836) (lf 9060335670) (lf 6789194540624220913696) (lf 10182728842672787832836)) (node (lf 101716973625493) (lf 9298140884738121613342) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061472918) (lf 1144031961552978006) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1720444884832075838) (lf 7010429357724455305228) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1279055281468375052) (lf 131956428824672) (lf 8560081975002093977638) (lf 1279055281468375052)) (node (lf 69823216705583) (lf 8412724199592309817390) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321377) (lf 124809469067276) (lf 15101321377) (lf 15101321377)) (node (lf 3260709) (lf 6789077437138304417806) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597579) (lf 3359083) (lf 6936714443421567451156) (lf 1597579)) (node (lf 3825541159) (lf 5234933788) (lf 999907981678657598) (lf 3825541159)) (node (lf 13490512069) (lf 16106766390) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133264657432618) (lf 1022418281489170468) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 43433863667727) (lf 86870478929950) (lf 7969786155846221561878) (lf 43433863667727)) (node (lf 8781442908838841073806) (lf 8043564129339985739806) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134467) (lf 131953878564922) (lf 14430134467) (lf 14430134467)) (node (lf 2072821) (lf 1022435875420307518) (lf 2072821) (lf 2072821))) (node (node (lf 711652314142883974) (lf 981886982274367546) (lf 990895282852429856) (lf 711652314142883974)) (node (lf 93696104730989123407855638) (lf 1135039058096914462) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272217) (lf 1135026961187274842) (lf 15101272217) (lf 15101272217)) (node (lf 3195139) (lf 999887087601975308) (lf 3195139) (lf 3195139))) (node (node (lf 122608365609119) (lf 1144039658134208517) (lf 990910676418101286) (lf 122608365609119)) (node (lf 140200551866527) (lf 1135002771931463726) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892579) (lf 124809334865934) (lf 1892579) (lf 1892579)) (node (lf 3424567) (lf 999887087736193038) (lf 3424567) (lf 3424567)))) (node (node (node (lf 319495) (lf 3391869) (lf 7674674278363839266836) (lf 319495)) (node (lf 15637815465) (lf 102262634922012) (lf 8560262136579375169606) (lf 15637815465)) (node (lf 1663115) (lf 1026943867054456886) (lf 1663115) (lf 1663115)) (node (lf 8523735119) (lf 1022431475763118118) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957263) (lf 95666571952174) (lf 8560136009401529499670) (lf 5435957263)) (node (lf 16174686377) (lf 9371756724247253647390) (lf 16174686377) (lf 16174686377)) (node (lf 1098999269854691524) (lf 1135026961187029070) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 17114783975) (lf 1044959921408114758) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893333) (lf 123154228576334) (lf 990900780410650656) (lf 10268893333)) (node (lf 94905178124558541550665770) (lf 1008901980485500974) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810651) (lf 9372081019704308629600) (lf 1810651) (lf 1810651)) (node (lf 3211535) (lf 7010609501709550452748) (lf 3211535) (lf 3211535))) (node (node (lf 53328528777241) (lf 138554572242949) (lf 8560136023695180660784) (lf 53328528777241)) (node (lf 1515697) (lf 1080966177230372916) (lf 1515697) (lf 1515697)) (node (lf 57731273252903) (lf 1130511268542185492) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 8560081961807954444302) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646727) (lf 16107233285) (lf 7969885233938512265236) (lf 1646727)) (node (lf 11879669901) (lf 1144031961552699420) (lf 11879669901) (lf 11879669901)) (node (lf 120960239304844) (lf 139646433427510) (lf 120960239304844) (lf 120960239304844)) (node (lf 16174948529) (lf 124809469362224) (lf 16174948529) (lf 16174948529))) (node (node (lf 7674638256168252850316) (lf 98964972617780) (lf 122060555862038) (lf 7674638256168252850316)) (node (lf 1482805) (lf 9297996769550045495326) (lf 1482805) (lf 1482805)) (node (lf 135804653084887) (lf 8265123247394833252438) (lf 135804653084887) (lf 135804653084887)) (node (lf 2089211) (lf 138004280344680) (lf 2089211) (lf 2089211))) (node (node (lf 14698373267) (lf 1026938371845161046) (lf 6789194542823244169252) (lf 14698373267)) (node (lf 1423205656064114716) (lf 963865983540903982) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 9371954918371161194654) (lf 1022395190134030348) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3375389) (lf 990910674673270796) (lf 3375389) (lf 3375389))) (node (node (lf 8338730055520019054755) (lf 837756396002066460) (lf 1044957171152650288) (lf 8338730055520019054755)) (node (lf 15369543875) (lf 8486484157588052852788) (lf 15369543875) (lf 15369543875)) (node (lf 9076870067985174806694) (lf 1130506870629826582) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211601) (lf 999906878945787918) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548883) (lf 3408225) (lf 8559964871516177481748) (lf 548883)) (node (lf 88859811120682653817520134) (lf 837768490630152220) (lf 990896384243122236) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 1144013269855305780) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1049465172316979368) (lf 1130507970812559392) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624270987) (lf 126452897726492) (lf 999889287296352278) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 1135033558256893980) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1080987069898621072) (lf 8486511182484352008250) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2056371) (lf 1022425979681292348) (lf 2056371) (lf 2056371))) (node (node (lf 12147957909) (lf 16107216950) (lf 7674638256163890004000) (lf 12147957909)) (node (lf 6936804533563976614036) (lf 1080987066475216926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769431) (lf 1080987070501748826) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114718431) (lf 6493929530858903093260) (lf 17114718431) (lf 17114718431))) (node (node (lf 34636831121423) (lf 123154362990688) (lf 8560118003799113007142) (lf 34636831121423)) (node (lf 69823216672799) (lf 9298167915131978907694) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305041) (lf 1022399588314824718) (lf 15101305041) (lf 15101305041)) (node (lf 3211559) (lf 7674521152677973508110) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 6494001592850987663380) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 125351036895260) (lf 999917877283455038) (lf 7046766629)) (node (lf 14027399365) (lf 1008923970718318646) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 1022425978070679588) (lf 1958059) (lf 1958059))) (node (node (lf 81605370723245044590043142) (lf 131951999623198) (lf 7010591492808599076886) (lf 81605370723245044590043142)) (node (lf 1450033) (lf 9297942726354516951070) (lf 1450033) (lf 1450033)) (node (lf 14564352197) (lf 1144016568390189114) (lf 14564352197) (lf 14564352197)) (node (lf 2007221) (lf 1022425980218163268) (lf 2007221) (lf 2007221))) (node (node (lf 963857191810515078) (lf 1035930175722176519) (lf 7674701306558673305632) (lf 963857191810515078)) (node (lf 31339772813353) (lf 9372080983420424912926) (lf 31339772813353) (lf 31339772813353)) (node (lf 190223699632210) (lf 1026943868396666976) (lf 190223699632210) (lf 190223699632210)) (node (lf 3383707) (lf 7969741114352389636108) (lf 3383707) (lf 3383707))) (node (node (lf 12819095695) (lf 131956831207429) (lf 7231952435987167510576) (lf 12819095695)) (node (lf 12819308721) (lf 98961281433652) (lf 12819308721) (lf 12819308721)) (node (lf 57731139018789) (lf 1022399588717477908) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227961) (lf 6936723447322287325198) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1368199) (lf 3506557) (lf 8560117993903508357140) (lf 1368199)) (node (lf 3959808043) (lf 123151745400860) (lf 122060556337232) (lf 3959808043)) (node (lf 14027415693) (lf 1135030259721961526) (lf 14027415693) (lf 14027415693)) (node (lf 17114734831) (lf 1044959919260631078) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288604689) (lf 1026916381478387758) (lf 999903580947726358) (lf 3288604689)) (node (lf 16174686377) (lf 1008893184392478750) (lf 16174686377) (lf 16174686377)) (node (lf 1098999269451923604) (lf 1144037459110920270) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 66528440295481) (lf 138003609157712) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10805780629) (lf 126450682937349) (lf 990906277968871456) (lf 10805780629)) (node (lf 11585104751532957909034) (lf 1135002771930923054) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2072797) (lf 1135039062794535012) (lf 2072797) (lf 2072797)) (node (lf 3178773) (lf 990896381021896716) (lf 3178773) (lf 3178773))) (node (node (lf 10625756950164884619280) (lf 139654083944574) (lf 7674728336952530599984) (lf 10625756950164884619280)) (node (lf 1597507) (lf 963869282075787316) (lf 1597507) (lf 1597507)) (node (lf 108203214782563297027211302) (lf 1022435872601735188) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227973) (lf 999900281875922958) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646725) (lf 98964972404764) (lf 999913476418306068) (lf 1646725)) (node (lf 12685025445) (lf 131956025802780) (lf 12685025445) (lf 12685025445)) (node (lf 12322920481182758518798) (lf 1035930175722340410) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 958515) (lf 1130506872911527992) (lf 958515) (lf 958515))) (node (node (lf 10134659219) (lf 1026919680013271092) (lf 6493992592248802672672) (lf 10134659219)) (node (lf 31339638464533) (lf 131951999172638) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 9371927891819419615318) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436586065756268) (lf 6124958620587021942796) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 119859250970770) (lf 117656670634070) (lf 8560081973902582349860) (lf 119859250970770)) (node (lf 12685107381) (lf 131953072914478) (lf 12685107381) (lf 12685107381)) (node (lf 1843297) (lf 1022405085738827788) (lf 1843297) (lf 1843297)) (node (lf 3359007) (lf 5534689832924518449166) (lf 3359007) (lf 3359007))) (node (node (lf 10773348921001831055364) (lf 1035914782559158300) (lf 990895284463042616) (lf 10773348921001831055364)) (node (lf 1876165) (lf 9371927873127721943092) (lf 1876165) (lf 1876165)) (node (lf 57731273498665) (lf 1130517865746268182) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473751) (lf 990906276760911886) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 7010483405318030360596) (lf 1204357)) (node (lf 783718705347707014) (lf 1008905279020367900) (lf 990900782289698876) (lf 783718705347707014)) (node (lf 5973286983) (lf 1026922976333217846) (lf 5973286983) (lf 5973286983)) (node (lf 893027) (lf 1022435873407041568) (lf 893027) (lf 893027))) (node (node (lf 9887580933094851559428) (lf 16107233308) (lf 7674593214670058078230) (lf 9887580933094851559428)) (node (lf 97318524477583) (lf 139654083887132) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839151123) (lf 9371954898024021098554) (lf 5839151123) (lf 5839151123)) (node (lf 9224480056518695862450) (lf 138003474776124) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 47832447049751) (lf 9060679734) (lf 8560081971703559094304) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 1080989265498505246) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691900403601495359512) (lf 1080989269525037146) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2089213) (lf 999881590043754508) (lf 2089213) (lf 2089213))) (node (node (lf 1288063580368977934) (lf 1035953265466703877) (lf 990895283255083046) (lf 1288063580368977934)) (node (lf 12819325103) (lf 9298185929530488422446) (lf 12819325103) (lf 12819325103)) (node (lf 123709622460577) (lf 1022413881966198798) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457327) (lf 6493974567954688507918) (lf 3457327) (lf 3457327)))) (node (node (node (lf 565253) (lf 3408249) (lf 6789194534027151147028) (lf 565253)) (node (lf 11342766245) (lf 138546787041308) (lf 7969930296323065118788) (lf 11342766245)) (node (lf 15638077641) (lf 117655797940278) (lf 15638077641) (lf 15638077641)) (node (lf 2056363) (lf 124809469263908) (lf 2056363) (lf 2056363))) (node (node (lf 711647915559436422) (lf 1134993976576671774) (lf 990893083158052886) (lf 711647915559436422)) (node (lf 1369121227842846736) (lf 810734799580200990) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 16443482329) (lf 1035945568885194830) (lf 16443482329) (lf 16443482329)) (node (lf 8121147479) (lf 124809469526084) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825410071) (lf 131953878687802) (lf 8560145022098342395936) (lf 3825410071)) (node (lf 66524279119897) (lf 8043591159733843034158) (lf 66524279119897) (lf 66524279119897)) (node (lf 14967087323) (lf 1035951067651424352) (lf 14967087323) (lf 14967087323)) (node (lf 3260681) (lf 7969786150348663422988) (lf 3260681) (lf 3260681))) (node (node (lf 122608365592727) (lf 1135033558256893957) (lf 8560118009296671146032) (lf 122608365592727)) (node (lf 1564849) (lf 98964100005940) (lf 1564849) (lf 1564849)) (node (lf 134705812644037) (lf 1022408384810631188) (lf 134705812644037) (lf 134705812644037)) (node (lf 3391803) (lf 999890386271125518) (lf 3391803) (lf 3391803)))) (node (node (node (lf 335889) (lf 3408255) (lf 7674701299961603538964) (lf 335889)) (node (lf 1400995) (lf 8053702684) (lf 1044957173837004888) (lf 1400995)) (node (lf 14832771269) (lf 125352379449398) (lf 14832771269) (lf 14832771269)) (node (lf 17114718383) (lf 1130506872374657072) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805715087) (lf 95665565057029) (lf 7969885235038023893014) (lf 10805715087)) (node (lf 3959857203) (lf 1134993975837900830) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 131956831207502) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466033208) (lf 124809469689944) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14563942553) (lf 16107233358) (lf 999917875270189088) (lf 14563942553)) (node (lf 12819325107) (lf 8043618181331607306286) (lf 12819325107) (lf 12819325107)) (node (lf 140202833862871) (lf 1135039062928752742) (lf 140202833862871) (lf 140202833862871)) (node (lf 3293461) (lf 999906878811570188) (lf 3293461) (lf 3293461))) (node (node (lf 15100813471) (lf 138547525812344) (lf 990900781484392496) (lf 15100813471)) (node (lf 13624729795) (lf 1144013269854961716) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 1022405086409916438) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162439) (lf 7969840194643703595022) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1384601) (lf 3624108039) (lf 1044956069761974292) (lf 1384601)) (node (lf 103365905563812) (lf 1026943867054456860) (lf 103365905563812) (lf 103365905563812)) (node (lf 53331750412305) (lf 8265105217603160948794) (lf 53331750412305) (lf 53331750412305)) (node (lf 111830139851395718072385586) (lf 1022431476971077688) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237139) (lf 131953476034612) (lf 990882088712699936) (lf 1237139)) (node (lf 93091568007182266614972436) (lf 1080981568916996126) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 135804653068487) (lf 9371954913417183887446) (lf 135804653068487) (lf 135804653068487)) (node (lf 14020088513050675347516) (lf 7674485122781442850828) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 18143888187405) (lf 131956026155098) (lf 8560118002699601379364) (lf 18143888187405)) (node (lf 16980091061) (lf 8265105211006091182126) (lf 16980091061) (lf 16980091061)) (node (lf 193520556703776) (lf 1130500272888872972) (lf 193520556703776) (lf 193520556703776)) (node (lf 3522847) (lf 6789068429939049660430) (lf 3522847) (lf 3522847))) (node (node (lf 99517145063587) (lf 1144001175226662940) (lf 990896383974686776) (lf 99517145063587)) (node (lf 56630687948871) (lf 1008905280631341108) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738601) (lf 124809469149206) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227993) (lf 999917874062229518) (lf 3227993) (lf 3227993)))))))
set_option maxRecDepth 524288 in
private def p35076 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4eee35486450b4e0c7418d81f106ca16ec37c881f903e210c42953b989da13d40e053b783ae4e9429053b58ff61d8e4248762a7631bc437793b0a7474e8c3b353b38ffa1d664258758a76315ac76653af8e8e1cea3a9c7a910261d4a9d6c0f302454eae0aa812ea7531edc3d24495892a02129cdcc25273631c23d7c8430f5d4e9e3568837908620dc33f47ff90761ffa3a6c8490e994e963ff93a390761e129d0c8290f854e7e1c38c70a6071b2427093030ba11d1e4258746a73b0e2c9cdc38f16ad4e660758084931726244c58084a72f1e2c39d5395a4f61eb29c9c5230e7f019c39f8800a71f4e3c39e53918ffe4e3e41d87f0a71b014c15a478d90761e324d8c9b1136a021216cc0e3010905e60b0808482ef05e4015817685af0b6416b8084a7170b149c4c659056114f609f814d09c513661a993810a791346268868709b14e1e0e4857ea70b0f841ee84cea7070bac174931ca7031f1c3e88810a5331bac1c5881a900f4a64403536d8d9a4db23fac8430fe94dfe0768084a6fb1f443e3537b85860ab2980c2c3056120a6419882890b71bac1c593008e17216c3de86e70e1619ec1a75379a53a21329bbc36b144d49a63759268a6eb1bac29c5373a62e190a9a1c851102d4cd699a8c16a60b16a4982533da67a4d0a9b8c6c30c921c229a1c6e726854dbe07080bea6db047c199536b87fe174298cc6f726314da634482e9099e0fb401b536787ee11b29b2c43b01094d8e29284ce8a6b126c29a53618f0e4d7e39f80668f6f20ec3db535d84961862401c8030f77204c3dd535b8936138a9a9c52526a54d662f08616a5531cdc38447338e66213a39bc6e910b6217c39b8733109a2024954535784ce190a9aac3f708cd4d4e252850aa6a31a2434e84d2a69f1bcc13383ad0cbe0d8c348871ca69b144c269534b90ba201a98cc6e90a7214dc31293188e1f1b9c387534980fa02040f05347902e15fa9a2c3c124714d0e40d8bbea683193c387533f815e3fa240dc6c70e191bde372885b10be1cdc399884d10121bda39ac73510354bae03392eb06891bde29c85370c4219d437b533d872e2efa99dc0ff026d4c269848c14a67308448d353378d5e134a99ac721181d4cce25484ab006d143e37983af0e391426287868f0a114cc632886e70d8e0e54385532f8dce1bdc985932d8dce1b0c324870aa657093c30b45d78b52175a994c245047e1722417c5af0b660882317c62f109a2174417480f8e6a203a993c6e726461bdc992c84d0e6e201c42d9288a647111c32786e70ce619d438492970a694c864288808a63f026c0b78451006d4c76227844b006d4a5e94b8808a63700cc0ba5307a60e218298cc6790e114c5e2d885b3006d4c563628708a2f708f411b917aa6271b9c385531183da089a987c26705614c362d692d2a6174bdc42d53098e4a303a983c843104d4c161ff85d6a60720a441987f6a51b4a34388530185c20d3a97fc25705c20d5a97ec6e50ded1c263738708a5f7053497652f9900e4bde42e884c852f1b9c38892f5052d1e7e419879ea5eb1e7c4198862a5e7087c32e8222a5e3015c10f865d25654bbe02080fb02314bb61a1806725d71ee439fc8310e7d4ba61ee84108643011411f81e704150c5e18b8689064103f606881d281f703f407d869ea5cf0b8c1b152e58d221a7428344e989d213bc34f514ba296453420e9154a2b7456c8b0842b22a9456e216842922b5452e20f84292295178e2d785e30c854b8e18d83170d6a092c30b52e18d6e0c6a96dc05925b54b7e96986430de205f296cc241047e09fa8a4d2d92292108c8ad5141a282107420d9142a283452c2119140a5bb386c20e8e1ca2a74b748a9841b22914b76210842722814b6e1ef840ea5b310ac2139142a5af184c20a92d5885e10c423352d38de6098432152bf84ba4afa87ac22d046643d2968c05704860212967c0f902314b3611c8340a59705cc0ba83610a8e190a964c0f902b20462963c6f1258b0974961c44d0c8513e627f84f90d3d4b062188496a57f197415752bd80b210d404252bb80824ada95cc5af0dde1b3c34f52b781f20c3c08c52b5887e19a430c478b90961e2a959c23f25650f161dc83cd078a4702959c05703ce088a14ec29d2563015c12082248fbf21243ef52af89120212956c357033e1efe3df88510ef11bfe39b884d0dfd4aae37287bd0f8a1cdc39a884d101e4aa629b85390cea188437f52a7871a4a96057819ca5471b9c36383970e214a8641b88430f814a7e0b3816b006d4a7642e87bca5371b9c17086c706ae49f4385529990ba205294bc73310bd1c1637885510e094a5637387bf0f8a1ccc39a885f101e1c243128538a527357c935c6ed0d5e0e04935529187020a0a947c6e7071e194412b870f251b49f41a9528b85c60c7a2e3c5ad0b8d4a26373864f088e1c2433c8534a50f499c40a5285823e066a941c209250316b41fb85caa4ff1b9c386870f0ce6187437c52798dce49e439b884d0df619cc33b870d06a249f642f927b90a21efa93cc6e70f7a216c1a8867b0e1949de16f834ea4eb1bb4357926a8d631ac4939c6ed0e0949c621d8618a4df1b9c40388090e6e1ccc426885f0dee1874384526d8de609841b1526b8aae1c12934c2e106a9499e42e885aa4cb1abc38252638e6a2192309c3df082d184630880830c25) (ReplayFast.packedGroup 6 0x2054a2ac73324ce514e97e861d0e115146933853b0c4a1c22a27c02d05d95136350864f0d6631a462e86bb0c8a512e384944990be1ccc97e54478c8a4bf2a22c44d07ee502c2c28466a887144c36d5441894e133aa1fd30b0df150f632e85e6a8770f7420753f98a9e129ca0593f907ee1104298815b09ad50e637c92f5a6f20d423fcd2fd10ae1cd497a467f8ff219faa1bc65b0d9e17bc2f382450c3550d625284cea867091410f543190ae4bf2a17c36d0df150b61f387cf00cd50ae409883c87eb0fd42e35429866a0c62a13c80f0cfd5096399883ea84703fca10c153025d507e1288614a83b1a942f986dca83713843fa880aa833099c1b15417812603128b0d1090b9e4582a0ac5ad07ee1354a09c0fb0231504606b940f8e761ea415f540d84120c62a05c4a70a9e0fdc2675409824a1d8c39854078d66171aa02c55507ee129429286b3099d4dbe049936ea807024c05f42c981fe05ca163c2c9058e0212a00c54f27ff129c2a44807900e15f29fec6450b714fee35993f987ee171a9fbd2f90df54fd69bc8352a7e7038c06153f181d607829f4c4ed0a614f4e2a68548a777093c30a53ad888e14ea9b5c2d1059a02129b4c0ff025d4c0e39d87a905814bfe2568548a5eb4fa42be52ef8a2e1b6a96bc25706ad4b2e1278618a56f038406152ad87ba104a94dc5f30db549e617593689eb706ec96540a38072028a42ec6e52775136637584d890a31bac956484b8b5a4f4a424c5a92605210e0ab92ee852f194414b484187264bd241dc6c926d520e602c92d6906b0dac93c483387164a6a3f6c5a90fd920c63758f5a905b01349d6482b8dce20ca29ac6e90a69208e1c392fe90371b9c40d481d82b24ada2eac5a90ba90d4e37583528b73169c2dc410d807604322e8c5a90ba107de01e81f683f300f40fc41f5807a07d21f3c03f07cd0fa601f83e8814300e4050409f8072027a092c04d0249048e0268122824f01340934121809a0482088c03b022102c602580b0816b012c05a40b3809602ca05bc04b016d08560278214842f013c10b4213809e084a089c03b02250fae01f83ea83f700f40fd4219809e0862087c03b021d100e0288402880b0144202440180a21002203c051080d1c36373870c8ba716a42e9477190a21dc23a0c85d0e81204e42e88228eef21743bb47d990621f623cdc8310f351e3e418878e8e9720c43a547a790621e9a3f1c83b10551f5e41d87d68f3320ec3cc476790761d9a3adc83b0eb51f4641d87e28eff1f443bf47758fa21dd23fcc81d0ff11df640e877c8ee720743b947dd908621023d5c8430f551f3e3e787dc900b1f3c40247f38f9e1fca3f3c7cf0fcd1f56409882c8f53204c3d4479d90261e723c8c8130f211cbe425872e8f93212c3ea479590961f22396c8490e591d0e42487948cff20e433f4741906a19fa033c74300cd1cee3a080668e731cec03347318e72019a00dc73100351cbe397801aa7df0e3c946c6510dce095c946480987220d4433e86e706a618b433d86272626217c42888090a754d063739340869f1bac1a743578dd60d5a1a8c6eb06a10d5637583548dfb1b9437e45398dd214e229bc6e90a6d14ee374853a8b77169c2dd45bd8b4e16f29edc05927b54f6602993d8a79716c49e553ab80aa4eaa9b7c05326dd209e2d78826a7db09749c5531180ae4c42978c23f25e14bce02b92f2a4cb1bb493253298b5a4ca2974c05925d14cee02a933aa7d7193c98a52e78de64b9a964c04325914b3e02192cea577056495d52b584a24ad210fc057043d088602b82208447015c111422780ae089a209c0590825105e02c841688230164208440f80b2103a20ac0590829184e02c86128e3b1bbc38e422580ae08922a4c6f10a9107be2d981ee87c716c41f1411980860462060c0530181031602980c48bdf16bc2f7413180aa04c2099c055026504de02a8136826b015409a40c380a6030a05ec053017902fe02980be825f015409745c98b5a17222f6c5af0bd917ae2d785ea8bd316bc2f445e78b5e179a105c04504150d8e37983628b9716b42e553dd80a64f72013c045004d20be02b882e8e5b1cb400d53e9839228ea9f3c0970c854f9629f817687c3104c2d883e10d3d4f8e31d826d04d61a7c9f0c4af096200da9efd187236a0ca48555263a43e173c8cf47ed8c92174a388c6e70c9e11d438892630fd94f7607193d8a7b70f7c20853d9812e02fa9ebc05300ae0aba97ac651015e4a8c97a8298a7ab016428453d38b6618ec1058280a7a311949e7c4a509a94f367ab906302fe44ea9e5c43308720f8a9e4d07d02fe3dca013c06d004e082a839d0771f0e11c4839522f9fd248cc238922e9f4b44d47d28471226d4f06011802502e91f1e3e387d127811bfe37286fe924b0e3c1c38924a68716a432686cb2791213e9a1884ea79308442e953c785a60a1a385c6e50e154bde35486450df31b9437c527785a6098414046fb8dca1bea7adc25724ed20ce24d85368e171be497b870a8fd720cc3f547bda0ce3d6c0bf913e8dff1bfc3de44eb89d61a7a9e2c2ed0d3d4f0e3758257070e0d3a9e0c86726594efe0208045058a097414052a1a54219fa9dec22b1cad4ebe9d780668147019c9d780a2904f19542f447e9904e210c3f448219066208239ec83b0e7a019a9c7d38f00cd4e5e033939703e9)) (q (ReplayFast.packedGroup 6 0x2182a83c1e503e95416354932eaa071c3c943857e841f14fc1075501a61652e2a7fc07d03c153f606f80c2a9c71d643b2420f8b02083ca7154fb811a05d2a7cc09302e953de3289312841f1c7c10754f58f560bf2107c53f041d53ce11b935e841f064410754f18d461beaa77c6bb0e194f8e9f18362a9db19e4a75c6250a7553a616e832ea9cf219442b870f0e1a187433992fca9cb1adc34f54e3832215c2a70c3971035537e16e8836a9bb0e6438654d987325362a6dc36910615366328870ea9af0dcc93654d58c460d52a69c36b06d22892a68c25d0505533e12e82b0a99b197c1d6871ca9970b8c9f192e6a9930d6c34f54c7a82e4cfaa62c7a50f6e0d12a06c6b52819530e97e94c1a6161c32a4ec36b293952ee1b58a9ea96b1b4c34f54af8c5214ea15ec7a7057952ae1c99338a92f022c01b54798cbe51e2a17c39f29755066355942ea54b1b1c3608d68a507193c951420f8b02083c2b84ccb8d56516a4c0c14f025d25f610485c88eef4c1c9a1451b8da617a2241c3891965112637b870c841f066c38d820f165a2cbc3518b0b13f252ac224884d269623fc57b4449a9725194564420f83361c6c38b820f1a56351c54e81c919ca11245d5817713aa274424183732831120e34d938325a511261c99496841f083c68b8a7702ee34a435186c10392260c4be898112fe1c6c38b86ef0892214c42688570f561f7439a93870afa146c28c8ccb08fe120c5c4826729762fc416e833906da1b7417d82370e7a1e9415f877728320f1c1e483cb221d1dde34d93830c85120e3bb83932549112637d92fd06ca52ba107c71b0e2e52d4351820f0892120c426929d26964a0ca5fc539088e31e2941c38905c20d5c316937489071bec97e86450906293465187ef12b31acc94144838c42188c1c482e106ae4e049ba44498d46120c426934b12b252fc224836d0a720d94a32844516864b4c34d9418a97f297447fc4470a71120e37d92fd06ca191424194b928ca2d0c60288fd28324c3447f93828907226c44f8a0d151650649c1930c841f05dc38d94b5041e2a0c241884d2696256629c844719a1120ea5c82b7a8ca2ff2107c3930d461c6c1078365078e0f2c1b886fb10aa214c42b87eb0fba1cd415b94c114ba2f640e4833922410ade36086df0afa0ce40e48a24841f0e4c35186c1297e2154429884d10ae1e7c3f587af0fba1ddc9a58735056e146c28c94c114ba25644ae81c9270e14dc0ce867d0156120c3f8873d0676083c19642b787261b0436f857d066a0ce40e181c907aa289452e82b728ba0954a5854bf8d464bf431186210a722034a5f87eb29822974a5c826128ba2f62a60d4970af25282a5fc80d10164d2c3cf87dd102a1b7c2be8335038607241ea8a5d056e52c2a5acd4515360724a5a8ba929222044407937d10ae52e460794bb195e52f61c482e106d60d42a5dc26728b952e61b694b78d561beaa5ac393292e338aa59c7dd0dbd52c60578653052952be4c1897f0c8a347c130930d27060d8aa56c741109952ae575926986d64aac37d9269109a18b49a58538a95303649b0d36103a5529e39e8750a94b0b849b654a38c820a0aa50c447015e194c23a549f85c20d42a4ed2ab06a1526e0aa8134a9330e4c1c48b66a92f111c0578539033a1dfc4084bcf81ca11a23f7c7ef18220d9c65847ef86da0dac5e7444983921a8c37d884d10ae4d2c3b987350a7206349c3857d088e112421480d509061fbc3a380a0a92b090c112549380f601fc0f054918a72111c671537382e205bc1b0937295b715443fcc38124c9066ea48819b0e4e314c3fc8adb147607248b183cb24c952462ab819aa91f12942695489a5f214e20cdc19b0ff25224a46c4a727a55226a448c48a9170fb4267548998d6066c63486a30e4631b435d945a83371fe4a44819b094e521aa44c54f0337066c395546785c60c6a0cdcadb18a6312463587f903352ef61ac8176833731a43518a3b03360e14a338447185d066e0e48bbd0df6213442b877726961cd40cd85370afa046c24c849b0a2630f4368850aa90f11342a45485877e1c72876d0ed03263ffaa3ec151025d51e61d3871ca8db08242e54bbd86d60db46108bbd28d30e8ca32544d8c424bf23fcc7f90e4e51a43fc8c690ab230f42ad8c6d185e4fac42f87330b0e31ac351944d28f91fe6a3687f90d5e1caa3fcd46d28d22b6c2b1871f187a314c63485170d4231ac35987f8a8ef0b7c1aa546da8f231ac629946915b651b463494771475520e269831b0a260cd436f547798da1aec0e48c2f0aa2193c384886528ee0d949395481a50e15f2a36d46d28f31bd456d946928f21caa41ac391106951fe253854f02e249e2a3ed2fd0c8a502c62e547b85c61a7aa3cc563187a314c63486a30a2e4fe43fccc5d0c8a1fe2a3bc4a70ee61cd42be85130a9e134c084818b147551d6215823d28e74e3c24154718d761a8c9375469989251a43918c6d18d21aec617864f088e1c24a35d46b10bd51a6a348570a8df191435492fca8d351a4a36c71f18d551ae9908538a8d331a43518c490e3630bc2238a3b28cf14e440788570df60db41b58bbd18425196130945ca8c709ac1369332a8c3080413f53d3889a4f4aa2fd4570af951761b892e6a8970e7ca0c526fa4de14ec31086252895516e9379318a8b3145c2be5457902e) (q (ReplayFast.packedGroup 6 0x1ee41a256858b5a16cca92568381b603346d556818636082ab3fc6d9181d59f61948df09c6338c46e382f31b7938c617a82f71c6159ee72382f51b7d59e639286109c5308dc1188e28acef00fc01e8e34aceb10ac2138eb8ace707949cb566facde1ce2b38c0d101b23622b21d6431509550e3ac9542acdf1d64089566d807600fc6e6565dacba360c0bf8dc6acbb0604b2e566b839e58dab34c27f2ccf0c3cb2256659db215e47715663809e012c6ce566181160302b2fd2d9044559760c18d70acb7596c739822d1cad596e11d82311c8558862199620acb3388cb2bced50af23b7ab2acdd70af2374ab29c28d1b6959462d78d04ac9f04f40a18df926b2375a9dac123276a1472b18d631153559362f98c0aac9720042915649a59e01acb035359829e4d62b23c74d016159162d685b32c1d590e2d685af150217cc53f56419a7a17cc69a563f8b6e3862b1ec13d024558ee3ec8768ac7301440268df2ac6f035c981563580560462b19c68d0d3216bc2d884110a1958c62d685af2c5f2a4c2f98a8aac5b16bc2d98222ac573b4c2bc8edaac5318b429d56278b5a16cc125820aac4b126c29b562380e201ec07480ed109558862d785b109da104a43dc28d281d21de43b887b0109587e1948ddeac0f010cb03561d9c82377417b8e8cac37019c3e783ea8f8f0e3c3e38830ac3301ac96756179b1a05fc6ec56159c4236340bf95eb1bb1584e19082acac2305ac0b39316ac1f0924105560d828608c4abd46ad8d5a16dc17d560b9c1e381417b8db8ac133b2c76f84df1bfd581e07c9605811a4c5ab01c08100fe1852b00c43f0cda57fe076849692fb1ad44be49a9886a26a239fc73f0a3957f61a188030a3d57ee2e38320aa7f0554a9f535981ee04624d4c24526b1141636c85b7135113f627e85050d3d57e61218222abef03dc0a78132abe757cc14895f58526461aaf9d5f305163f140dc91ccabe746840dc8fb6aa3f126ca8f55f185d209ac1b155ef8bde50cc2f355ed8b96092c2e340218a9e0082a3fc3ef0b95008601082e30d3a1a24a3f83ed09ae57ae0ad92ceab6f039c0768468979f03ac5e755b58922039423555b38cde0f52a59d4b310c1568e08f90ee94171b1c9894a01abba284c50595dd142656d450895b7141e1aec97e8a010c3a511ead1883c9417213493395b2940356dc50686bb288e282c50095b90db957a60dd8570abcf19142f99428abcb16bc36994e4ab67283c35d95b30e11578e26a846509a5539625294e4a4df1b1424d926eabc350fc38455df8936576a00dc7cf003520ee2d4883aabbb1c8450655dba5fa4be49d655d98d7e145caebd2fd2bab509436d55d38062087aae8c5630e39573e08f9092ab9b054c09a481390262132ae5c5130a155726a2493ea8aa3154493255c78fba1b6aae2c84d253a0d52940c6b325012806169826106e609fc501820914020ce450755c38ab24f4aae0c0d30572027ca15c7470f45174636d942b0ba156fe9898627069d56f6a849312ab774be429b484987fe2122adbd5b7141d56e62f893faab6f1a8c50895b58e4a2832ad9c64f140d56c635d8708ab5f0fb41f15285872e4a12a14c86310c220843ee85bb0dba07c4a1455ad8d220c62ad5c5c309a956a6104827eab4f0a1c141820104c600daad2c36b0df9568e9338708ab431aac1b486f8a50f4a1c384559f87ee135aa65c6f329955676018802b02525432acdc2f703e9040e08181010d3d56661329597843a565632e82acab27560c398559181e60442ac7c63508d1563622e8642ab1704341a095898f761d7aab3c41b07b2043cab383e6ab0f173c10a55858656173c10b55838ec61d0c090821303220a2405e558180720354398557f8bb61042abec5dd09e6104aabdc0d10072013407987390eb255e2332c6650c8555e60bf810e83e707cc1f447e78fce1db2abbc3d907cd55d6028804d21c555ce32d871caae301fc298556f81d2125aab6c121002a084aa00c44d280155ae340868f09a555a631a846aaacf1f3c3b0556582be14c2ab1c08300f6125aab0c0ff2755557e210873caabb190413f555b868e0f52aacc4570c85555e11a803d009a04fc9af5555828e03cc26f8124896f12dc261869eaaa70414046835b02f55546173834aaa9f1674298554d820a1a7aaa5c033081d5526079810eaa8f07a410555458612046218ac24b006203ec18a953b8b82082a89cc23f043d44d62e1861aa26744ec89a91332a7612f489c5543821a5506007809eaa7f13d40995135a27644d489e553d8bba185aa9dc425226610a489b845f227554e604c8174aa6f1d0c3c45535811202cc04f87470e9d54ce2ce8496aa630434a718122aa5f19a424b513f811202d289ac423226e109489c8591083644d420c84ed227e125ca96c0790a6144fe2119137084e19a489f552b8116037405f5529a626549e93e834eaa4b091c105552383ca07e410b85b52a43173430b5365808e4d926e7c03b007e373aa8fc6bf0a2e1382a8ec6b726661352a8dc81f0b7119ee33d834ea2e708b41159172aa3303340659116aa2f03640678f9eaa2b00ec01f803d2065544e2148ed8aa233b1c72885cf1dc5181639d87d50c09543e35e86a30dba211441f88290e66174430e86f8a3cf446c8f3857923c154369f0850aaa171a4434e850aa55b10bc95655098fba) (ReplayFast.packedGroup 6 0x10d409d80f100660fac3e987c90f9e1d8c3fe87612b22103c26d81250672147a971c5b50276013401d815925c6586aaa8c07906954b8e21a801f0066397472f80c7257a057488880d101b23ce48e382732afe55622f0c315238a10d4820813b009a046c01d815901e200c410582ef05ce56443ab875d0ec61d0c9af80c72aa24b8c2e685e1230e4f7c0908219032202acb8b55518062082c21a80331cba397c30b85dd060612c4207551d8056009400f80312a3954f621a802b004a007c01885c32666082c17386b72a7a1a7a18ad0410276013401d815901e200ac012801f0062554418a91c9015a470c2e1933304160bbc35b811109a6578c3ae845f1e724d7ca90c0d5238d02b626f813b009a00ec0ac80f1005600c41ec84012b220bbc10585b507d21f4c3e487df0ec602b439c440189be01340ac80f100561d5c3ae87df0ec64d7c056c4012d86031c05693a583225c2218ad551062a41040188441274a470cb63963b2a42082ab63c11b004a007c01880c7010a05840af91b527be4444193821f01965bcab1dc5b507b204ec026803b02b2019c3e783e8aaa3107c20d91c9274a470a18ad0410276013401d8159062a472422093a523860f64b1d80670f9e55442da83e8aaa300c4aa8820aac77009400f80c7010a057c88880d101b23ce48e395ab88c6472aaa8d041062a54848e4553b824a1f9c202552185ce110472f86b706365c3caf28616a74b00c42e1820b05ce55449704315827603c401895550eca1d6418a91c30b86082c1778110862b55543b2875902764e94ac885b505de082a0f9c43b2d8e470a0acc159236a08f48e7823522e208bc8c382290062397472f81f32e5e0c529d2c3d92aaa58ec1f452b9820a041c34f45df82be5b220f9c15903e60b9c97041f3806205648da823d239e08d48b8822f230e08a4a9d822302b246d411e91cf004a007c018802b266608bc8c38e5d1cbe177caa6415982b2473c11b9171006208a40f993fb041507ce114803102b2473c1189187044608dc8b88025003e00ac999806500c603c472e8e5f05de0b9c35b81150606579495c90410bca04448e287570eba1d843ec880503e647240b096f10a6210e4abb91c283e71d8c07f90ab00ca018c07884df2d8614740c885770ae647320acc025003e00c40159333045200cc72e8e5f02b241040f991c5086a5c748c3822b22e24e9435b83030bba55f4ad58616a74b5c7c105953b2b55056608a815883e7009400f803100564ccc07f90ab04520424b8882ef2e3e472426f93a523861354a9d86b3069645c4040952103e54e9611480ff21560194031805f2e3e47241a5815d22224e942bc9733a38e117c8e55711821203fc855806500c608a4078802b1cba397c08887570ec21d8c4029711238655448e484df2d8614740c88577239a5ccc1a5807902ba02fc88897051f895cce21d8025003e00c4015933305ce1adc18f84d30d3e170c29f86170da615b2aa8c43b1cbe0584b8784c32e3e554418f95e52e63170c30b571181fe5c44855572f8bbe088ab88c0632b221d743ec9710ae5b068ca95572baa56533ab94c17f2e4f0764aa18782ae4b11948e5415982b20d2ab91c1912e0a5c22b90c3bb23815c7e0b0834a83e70f6403284df080a1f843ac87c903e55c762f08222a74b4e94b8a571b8af2471c218840eae33087c8c35717a8063f12b8ac1d903ae05fcb768f38ae2713b48e6571180ca55da0f9c06500c607ccac8570f82c21104b86d6f10a615c2e2e3820aade75bcc7e25709817e3f12b83c3d122215c160c9970381fe42aab80c6d92dff0f448da56fd883a1002b7dd1cb097a470ab7cc13f047a04841a196f78f761daab4cc13b2d5a5a62b7ac1a102695bce15391c0ade3161c8e656ef8f060762b76c191032654ac7e2413381fe04cab75c24b25795ba621e859f0a61557e028955eadcf007c0128084adcb07a41764311803a008c042430386220c0c34f56d5836a5b52aa1c7472a855626ac48112adc7013409d968cadc310f4b6fc4ed081d5b7602883d928595b6e181820aadb3094430b56d7820e129c0bd4091861a4b22047c08f0122190ab6ac4f129355b4e01d81d90f061e143ac873d0012043a401c52310060d12b68c29301615a3601d968cad9f00ec0a384292d195b360db80c2ad97129428856c980820394042438387061ac214dc29b0546190ab63c4190fa655dab62c1b502695b0e26f8122ad2f08bcb4b56c1886a17849ed5135887644d29d2d3a50a395afe2c181e08b83170419056bd8e765aee3dd8340ad73013c21085cf0e765ade3ce8216ad6b00f40a0804d085a53cab59c10f27661472b58c235064e0d02b57c02f018107e611581e503f15ab6a71810ead57025414d80c0a87710bca1d56a9807e10949af56a789be380ab02c63b2d1216b4b4f80272c095a960499316ad3f18ecb4f56a39c6238bc73a82f91b895a860658daaad3f0a14b428282ad3b0bd40a2810cad3704ecb4cc0f302415a5e1928340aceb16b460253bdacea3b0c2118ed89c5338a49de8e40ad2b00540fa569385f2541ab48c66b0c215a3e0a581431bad5a369af875d021d4bae0c18d931b0a362c6b7842d047a4baab45ce7503063602b44c04500820a12975c03f0db2012c06592eaad0318ec34d85ad0b661a14141827f2c0e5a02b43d35f0db2)))) (q (q (ReplayFast.packedGroup 6 0x1d8440287570ec610b418a882d0a3a1b640e6970723690c5608793b30a3d02b6855804d0252473c05991c9085a07cc820803b02b200c418a91c509be165488880ad23864b8c06380e501be03acaaf87311e723f148e387510fbe11c489f84070512173cb8c40ad8166472426f8129239e10b40f9904107b202b48b885b707d21f243fe97010a3d4b8eb998129239e02cc8e481f320824b8ca8397251e71541e09491cf016647240ae91b50db2013421681f3208200ec0ac80d526be200428f52e3809a10b401d81592396119479c80d52b024d7c3b18801105a06440f085772e0214822cad1cf239210b42ca4315a1560c54218842f238e470c8e692e329ff03642ee9110a5c702cc8e49041009a04a48e7842d03e600ec0ac803126be1ce43ae87c92b220fac17785b50b6e082c8b845dd81aa033c79c8fc5035a54aa18ad0ab009a04a48e780b3239210b40f990412a96136c2ca9111062a47322cac03b02b205fc3ec8f392396471c2ca85790e7d0c56aa584db2156013409491cf0166472421681f3208200ec0ac80f1004a007c18a81230ed21db49af8805018e02140ae91b507f71b6428f4315a3960644855810527ca512c1e091c1033253f47e240b38166471421992e281675c0c82080b322220c548e387d9087a07cc09491cf02b203c4012801f1cba397c2ef83fb018e0344b6380cb010a3ce40908fc502c21dac3b291b50f3a1d6408682f722e209ccb3082892ab20aa42ee43fb8166444418a91c70bbe41043ec83fa8bbf06442ef47d982fe56ac79c45df80565c147e2840181c602fa18ac401062917768c385bf8b9e0862200c1910252473c820803b03e60564059911101b2557c3a88031239a06e40dd8fc5238211c405b8289043e57ca1fdc05102b204a48e7842103e6410401d80b326c2444218ad703239a41040f980b3222204a48e7842101b2014401d81590e621d8caaf8785020a02cc88880d903e641040ac80f100625c548e593e52896087c18a812103925b8a18ac11b230e4f7c1959720816707cc09491cf02b2009400f815f062a471c21580ff215601341fd91c5239a16240d384012d92021479c80c701be56047e2874d08e20224059819907824702200c15f29fd0fee8e6843302be13b42c48530862b10f4b1d41f3a08205148da81432e0d04a68208025025207cc0a18147222207d48e441f3825207cc18a9171208203c4012801f0802472422081f522220fec042970d01ba136c7e297052d5a20b4b8143fb804a07d488884412a7a00ec0ac80f1006205540b090ab236a0bdc08687570eba1d7c3a687630e861e3c3dd957f2d6247148e085bf0bba5b1c10f935f05120a9c7e29705016e0fec41645dd81e204343ab876322225bb409045bfa30e4f7ca914401825254f40f9904102b203c400f810f0eae1d743a187d908025c948e184252d5255dc1f583e7238a16d400c8435257a26a430b91870b9a085410b82890b7e444406596611f8916fe0a8815d27bd10060ac80f1018e03a4b6791c6825341040f9953d1e7210042ee91c9028e541c078810f0d02056401985bf0252177cb46841f274b103c8e245dfadce47240a380d1019244447e281510bbe4e948e2550782b203c420c843f2a425a32094c4db1e7207cc0789041080217748e48147021e1d5c3b186870d0216fcb7381292156048c092850d032200c4a01971d1f8a4f7cb82815d222116fe0788147021e1d74a9e8159018e5b3cb5491c7238616fc248861a8bbb54f40ac80f1004a007c22084c3238603fc855813b0bba0214b8680c72d1a106cb8991c48bbb04ec0ac815f2afe44448e2841b2af510068208e5d1cbe100409d8147028a42ac8e491b52de2040a200cf3903e641040788025003e00cc08785dd018e034406a80c92222471c7e2843f2c7602148e48151274a471420085dea74b42ac3ab876301e200acb618191017d177e0158025003e00cc20780bf035a56722eec1f301e24104a9e81590056009400f80310066397472f968d0832177420f91c526661004aa645dda08207cca9e80f102b25a348e496fb0066106c21196df238910062ee841083eb11042ef41f3a08200ec0ac80f101fe42ac09d81f3222205fc79c91cb2dda07d48e48401238a16549d28429084a471c22f91c2a74b04ec026803b02b203c4019935f0f0e1da4b1e84db2e365c522cac0d908c6471a200c04d083e137cb6187690eda4d7c40281d10a3907d6888813b0076056425e91c32afe471420d84632dba03648e341f3a08207cc07f90ab02760c548b8803b02b2397472f8107020a472c0fa96e7018e03ac8e384012392165429884bf097a1a7c8e184f308465b748e2440181d6471c063813b009a00ec0ac80f108524d7c3ae811105ee5bfa0fad041062a03fc855813b22e200ec0ac80f10062057c0ae91c9236a0bdc088875d0f1e07d4a838019230e1004b8e91c48803107c20041f3ae0611048e481470876470c21a91c507b210fc8e3807d01e200ac26f81f30fbe1d8cb7e96c308e24e9218ac3152e055bc627b970eaa7b00c4028804f238a5c748c345e189ea103a18ac0331cba397c18a91c52a7a470c2f0842508464724b6fd1c72dc24732b1dc15f01d65b9a2f0c315238a1784abfc43525c700ccb6f91cc8bc3397c72e8315238a54f48e190412392178497191b50b6a) (ReplayFast.packedGroup 6 0x179abb1c6d10cbe5d8abb4c5690e395d8e2b49762aecf1b4428357658cbe5d8e1d8871caec31134235575f885a0f12baed3df0d3d5d6e02b80590bdd5d66109879b0ed15d5e041822083cf079c1105755994225f45e653c5806600d49e2575388a611449ef803704020c62ba8c0b901dd5d3e32a8670ae9b541c338574b8a7618b41a95749815a05fc79c9747811a05eaba2d2b902f55d0e400855d09655d06259929eae7f14ec3148836ae7b1bac4058811106e4df43158356ae770114020828682fb00cc0be54df8d82537ab9cc6d3104d5cde82d8f5102fe44bab9ac185225d5cce86681931fc55ace89590c1ad664302b98cf2f030a40aab97cd671aae17cc6af445b88b6190ab92d5c302e95c8e31a8466ae433f84897819321954c6e017931aae3b0eacb84571b8be207c42e4571980b2103401b52afa55e1522b8bc09b011a11aab8ac05500a60702b89d5ed0c32171ab88c46f08d6011c98e570f9052175ab86c79f0f6156b634095aca8c3097ca30570984ce4b9a098c0f702615c1eae68135029e0c6ab82c44d26e55c0e32286a90b755c062298036896712cc2288548adff113496952af8d32190a247c48f255d5bf693d8356adf7098413f56f38be64d0ab78c65904ba0b14156832104fd5bb612e864289b31c3c38686270c4a19e426c56e9886a103a421c651015e210c98955c3895a570aa92c2852a4a0a0aa1fc02d006205d224ad43f2625124e2498494adc756849bc94da8ffb0b7c3fe56dd86721b0436e56d382865b4aafec14d2bf94f8e37993e2a82b1acca0a53738de64dca93cc69d24f15aee11a96baad73106cb6e56ad84625ae2ac5c1452b150f8602c83e08d6b1ad4b565549885a5522b58c13d2d611db635d876caaf704f4abd498181ee2602a22c55528894fe635993f8ad8f196cb63552d885a54b2a91c1452a454e5602a9394ad87034c05056bf82825b0ab49c1a72d7d593e1159692ab37052cb275579828655e2a9ac0c92a69561e1189586ab0b08d4acd541d8d7a5072358c6cf2b09133612584cc8b87092c2e1437986f21ac2b70c15f2dd1547608a951cadb70924b6d5135849644d2b6fc2512e3d20ee325883aa27f032489f5519819e5462a8bc0db2a2d502e359940a8fdb1b0c3f6482d827620b2411c6eb10452076021881cac8f0334502c2bf2c8e1e82500ca011409598606e9660aae71b3cab9546d8d6a51b2b67c43127b54bc60f392f0a5d310bc97456c78d9e57bab59c1931fad4f7e17393dead5b0824a36846505095aae21681472d65534616294d0ad334df442c86faac7714e4af9d297262556ae30e86232a515676057865307324c4c431879f0fd60a643168478ab0b15a4ab9558198d632c41c38baa82f309340bc44cd88765cc225dc4bb099a1a7aabfc1b1280555f602681410e7907de11885b703ca07da9f3c0e101825aac9f3555784d20aa49f3554d81c6552e0dc94028b87170c1055549847a54f60a6873caa5b053436c8522801b00fc3eb873d001a0f9aa91c2f7022554863a38158aa0f18dc13f47a78f4e1e1aa7fc0e3018151ee04d80990c854ca69948222a7bf0b9401b513983ce44e29d9c5570e554e660b78036a72b05449cc433385c20ccc9ca834ea74b1bcca3d52e38b6216bc34c868d0a0e4a162188410856701f4a9642ab856618dc15551cf90ce1c3a8e2c3cb0635470e42a88210b79210e421819ca36b05449b4518781be500a8b8c4ad0ac61522855d4e1250a210e3be886490071a04348831a900300bc01981728ffb0d9c1a847d987a619c23b6c6a32bc11dae32a85e68bc3069c2a445df8aca4bfa2dfc0f32d310fee09d9548878b4d7c400852083571b6417b8be4825300cc2f040adae0604a4056808309b601fc0d5970d239106ae09484db015a020c01984df2749056604487fc825306ac8888129078a46d2094c129239205040d59111023602b40ac80f1066a0fec091812503224f7ca49823f048a15dc07c9171239e410421686d905ee200a1fdc129239205042ef876d100a1d943ac80ad01e2044417b91710496473c21683fa825342ac7e287d9236a04fc0d591110252167c056807f00f6056407880331cba397c0f0819102461dac3b4879d0f764734b7081af238a4704193834105de5ba427795630cd2473c21085bf230e08fc8b8955705ee03248208f39098e210a2dfc2930b7d42ae0d591110252167c056807f00f6068c0f047fd8192027a3ecc1ab22220f161e280ad0486461c124917103ca09448e7808302b200cc19587d90ed61e7410b95850b9a10448e247d981e21f640924129a38e04a43ecc13b0bbd04a609485df81f241022eec2730c8504a60d59111025206ac888804d015a01fc03d85df105a06442ee45df8eca1da43ac803b02b24d7c05680f10856473c125825122e246d417b81108bbb4734b5f91ca83570134056807b02b200ac019813d020e041407c9041007617748e380d903564d7c3b497231059177607c9041027a03c42ef87d92d5a58f22cac1e504250c5601f842326bd02b607c80ac83e710cc04241ab883210ac20e91cf238a397472f84230852470c8e484c32afa1a7a094c5dd239902b607f80ac816706ac0f040ad8252473c05991c9085a07cc820815901e200cc855804d015a5a3418a84db09be47348e2840f086253fc8e34315821e)) (q (ReplayFast.packedGroup 6 0xd9c289851714da1acc25293d12699520ea4f97cb0b5a2834c0d94832f123042a41ca0d30360e2c36082e129a61acca4154d390c25e1c98983670c9e2982a41c4a70d4e0ce4a4f825d058609fc0f886c105c2153c9a6547f85860974506981b293e304432c96f104fe0a0c1d2832127694d363d587dd269a0bfaa21c6552ee94ed6a9582aea6c75184b9d86b70cb209749eb827f0506081c05380a508ca118c22e86710be21b6c289951d09aa00dc08b92bd07c50cee169825d04fe081c169827f0cb24f5cbc4833b07765a02962c6b70b7616f42f883e50ce234e626b848b30292836351838b0d825cf431194c294131e9c0e949d38d664fec1fb85f12886133a4e7c1412769223e35b84cf09a60fccc0a41c78302404a00dc1c730060dac00d8a830036071cc01836b0d46527c36082e10dd6227c44d94d30d6e5f1c506825d05865ee454585a70c8a223c53b855504fe0a0c0f88201014a4ccc94c886310c2208441b85bd09360f949b18a68911f0b0c35b949f07161b04253854b14ba193c98988610fba223c08a82e72905223e1a6974304ba226c44f86e784fe0a0c10084a1811a00da00dc1c70dce1ca417086c107161a8cc01836906d6527c3758a1f111e2234169895914fe169c32297c71412097413f81f12532218c430885f104220dc93d85bb0b7a128c25083570bfa0f9c12d825900351cb632285bc8dcf071c394980306d20daca4f8a71143e0b4cbe38a0904ba5ee413f8a7f03e20cec1d286e710c62084b8196432f111b9e4f9928314ad0cee378980f258a16bc95941c7b03634e46a3981b038e34ac1c586c105c258ecc0041c78d820e2cc0d980110c21eaca4f82e1069a2a740e38d572fea0b0c12e97b904fe30443f781f106721a9c17d41c7b0361b041c5980110be49ec54e88610f5e3394327854b13a6273c17086eb0b4e1a9441b97f505120b0c3738b2f06ae096c12c95c31a124cec24e849f023e42ac396832f038e1e8419d82b921611b9e2ae86e69a7351fc69c563b90be49ecb1d4d398d820e2cc0d87292f7a21843d5886310520b4ca4f82e1150e5dc469c9823172e0974bdc827f180207c419c86a706ce0beac11c2e12a520d9c600897d0be2181c9a18d40aee31b041c5981b0e52346cbde886310420b4ca4f86a52e7a5f1c12a8623172e09fcbc481f10b5e5dc42dd57bdaf7a4c4aa22d4452801608695c82ecb03f1a9cb6e581d90be49ec1c587fcb037527c93a547f87161b04a06c2e1252b4a54b1d46b58d6a0824bf3826328fe0f3ca065819adda0ecac0bc43909ad58ee1ab86270c5a58eac0ac1170109604e1f284d6b02351acbff527d84ba09fa404c42d0e791366404927d09b1603e12e8659058a0ab2a75d37d10ce1f14407849b29d64c4ac06c6d325d1602e1d282acb013129429298078a12142c34086d3300b4ba426a58038d821a8cbf5534d8dbe04249a65801a626193c672549f86ca0e2c94c885f24f6527abffc64f26255fe632897f8afdb06cc28857eb85c20e2cad586f92fd65fb2bfec36716891976369865d0bd1554603d9550aff71b4c2058506aff3193c5bd45eb8caa17aa419c6090da6195420585e68dcf0b8437393d3093220dc3158832afef1e9415c57f5af8e2eaaa06d3df28195e7698e979d006d5fce1308282afe3046c369850aaf9312b437886d3296a5f2428357c380f25f0abcec3ef08cd4fd61b593f52f395fbe390819aa9d30ce4a7457edab561252bf5c84d0c4e4a7442d57e985a656a29b9c54726e552d62d794b4afcf0824a368465050d5f9632a86d30c0e179abf1c85f2fc31ccca3757dfab56125431386feafbb0b841ab4101820204da37fc6ff069d5f6e31a82aea603197c98054f9837253e2becd2b3050d143e31d86370de6143c36892b92a715f5e0da933aafab214ca5c57d38c9e3342be8c15d03c15f3e1939210a9eb53d442957cdaf021c22be5c2c32f715f26172840d253d52d625694b4af8f095c3288832ae7b0e2c170973d0e195f1610887c10f5e0cb2be1c12b03b65e0abe0c03102e55c3e08181368fef5c3c3fb57bf909a499c9f58c74a743208c9d09342af7b193c66a52f586d64bd4bce57bbaa5655342354fb9842202bc7dc57b984ba56a2bdbc721151158a6b148356a95f214c4268837269652ba2efc44d0aa6177ab9ed27d06ad4a8612282248c5318b431492a106ad4c561c482e12e794a5e415929726295ed6a3d817a86030b7c18057b385be1aeca94c38f0ca2095ca9457b1a8f605cabd7c2cb05555eb631b8282af570b4c1ea57a987de0f8ab80c4b32e021522bd3c64f0e115e962f987ecaf4719242eb57a190ae52e2bcfc25706a95e761b586faaf3711348b84fe5871a02bc7f2569986d25a62a56c2df295a5682bccc64108a2114cb448036af2f1b4434f5795af021252bc9c565095a06cc2855791808a010c18f578f8cbe5742ae5c11b2b95574636895d08263053c098578d8d221c72bc5c2110bad5e063289780af131bc4962c65925895e1e3e088612b7d5e160548298af07070404980c0af03193c5b95699ad3220c2bbfc65926ad5df604480c901415bb632c96ecaef71a1c28857798dde197c962577786ba190abbac6070ce1143e36885690a1d5dce023804108d95dc62f98d40aedf3f9c86a819322755d16a3d9744aedb5c64af7576b8cb6) (q (ReplayFast.packedGroup 6 0x334a4cac7211a89175e2238cd2852f35142eb8a850cae353432a8d3f0d86334c32c8b95132a34640b68b19015e5374431882918aa084414b9342932b195c6a686551a7e1b0c6699465070a111cc0845d7a8ca175c1d18d4c8baf1fa42eb8993a4d6352a2ebd465070a175c2d785ad1a7e34dc4c8c6452a09175ea32899713265c1468c838525a6334c2229810852f1944a6e88631052175c21088650efa0e644ca8991052e067411d81c52c6d1fa63638c5488f35b6c3f484788fcf571437c440381260702191c4e126b6100c19187e7024161563908d2ab0a71c84672585184c20ddc13f584faab6087a37fc36b0dfd61361aa867d0a6d52869bc92f6a54f0e342238779254e1f0c406984ca54f072c0578653071a095c3cf87eb29620a64a50822d08fa58da3bcc447254e1de4990927b309b14ec33e92d6b0971afc1ff864b0ba161260f89702b08f0daca1c52ef8d7e4bbaaf7c6552bdd207e322881f0b7114ae2b086870d0214ac095850aa8b351649c351878346461ac22c5f107f258eaa2cc84f28dd321e0e494589883321c00d8c409853006c61457a590aa214c41487dd2f4a0c94a0e45d18be61742c21d7e3266151469a59450b08331f400d8c32b07f32c400d8c6ab07b0e641ca89ecab3b1954b9c85e7041a5672c1dd2672f4d60e6327865116b560de00d8a3eb06b006c56f58338e5227e2acec3f92b3960c6577942f156d60ae328982ab05f4c2c387582d871a0d4ac15c38f0e1d60a61b58a84b04f472c7f0828d233d60965aa838b16d1608e40794e6afd7283c9988a3c8cf71c3c38686270cf55e3e2b397648fef218ca6c44e78fee139aaf9c38b18a9576e9988c3e99534a0c6344851823e2142653c6452bb5325e36397ea9353196496141ef935207ba646c3a328ba18dc38e4c778cb20b2c3384b65abe620aa574c3971845292e04982c892730e9cbc74933994e32a4646854f126631da49ac11f015e3e62499cca9191a1134a0089332f762004c138c9714962ba40e484a70de224d449c87210ae6608c7108fad015e2d92c11d493269256d4042841102ae057c0a8956b0a19606e0498172aeab0d24298543185a60a0a656c6a328b532aea07823904761b72654c9330a6605da650c6f726321124387880f0ce61874a184c818e4215c25e6c6b307ee11bcaf6848e96cb5bb45b249378ace5002499d825304e325c5e68c811266145c65449339956609c64b9829195a2f3464086c5032224dc499981b0af615f406c8ca1107a2134a378ca90d461b6c36f86fb0be210ac11e81492eaa0db49b04ca1b0523284656581bb046515a650d267179a32049f58c76979b2f34c128caa979b32a4c148cad30361aec384885f0e661a8c97e8645194225645e694b9149560a63908ca6b04f1ca465358258e4a329ac11c6a31951607633a92fcb037329cc0d8b650ca21c84656581baec632b43278c76b02b00b4018817ab0071fac23c5673845659caab6c7670f3255b2c00c08901615fd634f92b90a8205eabe5c439008e014c0708178ad5b0794b56437b86f64992be4c157259d5dce2269772af8b50042d693f909d2502abdec49b27595ee62f89703ae06207e40f946eaf4703ccb465787aa560a0226cc39109b15dfe379977eae6b05fcb9a52c38de24b0a010c02900414fe69fc94458d665112bbac37d2f9552d637894b4adb71b0cbd141e983d25b6aac9c04f2b25579e35495e6a5d7052497554298d4a50a293ec2c324f95dc630393faaed7050cb4657438be63562b9ed78301c207029e4d3c922c55cee17097c516895b761c48ab8ac771b3cbb54823871258ea3dfc1c910461efc953563b870e2ae2b14c80b102220dc9be862b06a92f8e3908be28d6b0df435a553183d6089aa69c7211449527e3908c10a907159c695547f8e4234229e8c65505a619c29e1d3210a694d8ea37884d253a208a9a6c38715654b16390871f15394a569bc8b449a73006c54f4d21870e2d1a409d46f10265bca5cfc3a90d612d1617093c2952f03cca984a0d84ae0d3a2ddd27b264258a219dd42b0571006e506981b07161b04170801b2906006c506981b07161b04a6986eb05c2218419d86a50d82169c41b849910be49ec431882100362834c0d949f0716153cb9e97c706a209543118a1111c2238c1b38b4517560b4c141827f014e07c410385bb258a17cc32a8ba48677006c9a68a0d30360cea536c5652f911976be38b7a86775f1c5cf401ba5320b84360838b303628349a6801b14da1a942d382c3293e1bac430865d0fba4f4441b84990676097432c93d704fe081c14180a72e761adc9b1888f0a261b6c2f8867108c234e2536d2951a410cee94a8d2a8037527c00d857730361c1c536833b0e552a3e2bb872a94db29b49a6947e94db4a6432ec6a706724d34506801b30360e2c36082e110c21ebc3ee832d2dba1b7c10685f10a2e60745368a8f0cba507454b5483af8e4a545c5534da69a58eca418a0d303625645a2d7c7168958ee506981b07161b04a69d7f92625520e3538339141a006cc0d838b0d820b8443087af0fba0cb4b6e86df041a17c428b981d14da28441088a972e722a729a6ca0d3036527c1c586c105c25f2ca41934d27a34a545fa534da93e0974161827f03e20a0c506801b30360e2c36082e10672534c35387ab0fba0bfc17d86df0212) (ReplayFast.packedGroup 6 0x4c0a4e3c5ad0b5e270c4e38d531ac617f498146ff84ae0b8414485ad0b5e0844c2c8d531aca1a9432286ff26095b6eafc83bb30ba617cb6d83872eba3922b6dd6db0c620f3c31d95f907760ab4c30c5ad0b5e2e9c5d085f31761617eb6d869b078e18ec1dd83630b5a16bc65289330be632dabaec3bb0b5e18c41e7863b2bf20ab434d83c706c65d74c2e985b1cc20a346d2966105056176b6d85ad0b5e318c63385f318dd616e1c3973aaebb5b6c31883cf0c7657e41dd82ad0b5a16bc5d38ba10be66162b9dc93304222db2b6dc3c70c760eec31883cf2bf20ab41e896db0b5e395c7528e731c4e3ad4bae828b16b2239c1958e0301fe4c5c046973b142561666b18c6f04222ec2c2bd3591c0560a6c148ec4b023604470d57438b5a16bc1a997431ac1544ea89842d08563b42a89d5131dc560b6210841f1dc560a676c85cf1c9d604670485cf1c4d470e32286a9238651babc8c427085a3aeaafcc5af0b6657e2a7ac5af0b62104216ac63b2d1218c404282d50ce253d413f575d9252272410888eaae77060c6c954cba996389ab86c16502d24c5a690cd2117a95c166388bc306d2309ab6dc5af04a216b430886172ca60204220834b078e1a6434284d5061e5b6ab75c24f0bad5b6e31d82d304fd594e2d685af04a210ec30b563f86160a0aaf9c241105d571631d827eab7f08d411c8e2aaa7f0f9426a55279c6639e417b8dcaaa0b08e406b82c0a9eb011431d8283040e03a404254eb8b5e16c427a8412a9ab144c26a54cbac7e3812a52c0dd0109524616f836905f55236122882ea90f38f42db8ebca8e303fcb525419aca6395a8c0c2f505ee46029adc43d092d4cde21f85d6a617305c60485f318194c165518a910be62a62952c6b72f22532a94dc0d1028605fc0e952518a1a0fe492842d9887a0b6269fcd3f10bd49469b893072db5418e37b93709eaf129499b4f4fa9ea1be26b4c49b28e1359e0bb8173094e00b4b804d4da4ae400423892509a9712b4a434d298da212b454d4d0780de01ac2984ce38d7a4a6a657c64f2b6131a632d86cf2eb52ea60c9914f08e2455a596c4711f312ad602296ea825310cc094953e9537015402c8510939b0b0c14049cba62e1bc435b84a70d3d210e1cc884283e701640f9470581be55441ea45bb8b760e5c1ca8ab48b772d541cc8adc86a74a6469485bb195e05b454d8353165a072494c8d2928022cb42dd8caf041e1c141d18ce313962ea4a0b80af1fce0e4c63449cba53234a438285bb195e272c4e6817102de4c5cbbc4705965a35a46a68b2d1a964a6469485bb195e2a6c6838ba9285e099c60787051ace0db47a7470586ea1c1434483629a0f2cb46838d689a9735a42dd8caf070a0e7c5d48d0798d24a944218ce299373d640c290648ffb485c7ab818520c5177e11c96368b772a6c68392991a52326c9858d690bbe154c59683910b76217c93d87fd1a95341e985935a99374c14683885f0e66326a683d30b1ad2341c9f58ce2a6b72a3c1a9532da6da5c3414c485185c22142985cc69253234a498585631a0e14fc38d932d165a0e2408f933b21a94cb694c8d290ace4c2e94c94011a514a6694c871f2532359c99683a3261632ba996cd67265a32bca48880f10ae2a6ca5c9465181d4cb6a48880f10ae326e54d836b19354c2e54d836b25320e9c6348ba925562d1294ccd6925324c64982d26b1acd4a669828caf1ad2203c432929918d14c161b99305261635a437b85baa61735a49858ba9072a31a2985cd6906e631a4952942f181e332c982d2751acd4aa69a593189e9f35a42dd930b1935355697485089a6f04140ba4ca98b66089c72a4353852e0d4c54d470b8ca21c2a1a9cf4f195234dc657836b06a60e2c6344935a9aa50621a9cd37195e24d4408880f26fa215c1a983510c464d6a49ac935292234a269bcf4f18d235543938d670d8e24d46948a9b1a6e338a6aacf4f19522a6c5d48c692662217c399946f297235544ac8c0e926b152c49a4f4f8e4635a249ac93519531c9c6b349358e4635a4a46855d165a24d46578835153524d63918d69291a338c2ac855d1536151c9fc8d552f7619146838b2d1952217c3999419181e50bc634933b126a2ea26a6c39718d1352e1c18c0e9937326c37d4d458712529269fd32111fd34de327942f181e0db49544d1982fe3d3a64dc6ab181e1aa44ac8d548b77206c6344357893653ac2dd835710be189c9894b95a65a4c1c3f642979a8a0a5c5ca49958862104a4c9c6c913250a5e4ca829698ab1adc378863908a65d725ffc6cb2e752e563928d4a8c5f169c322862f25ed2a1642686fc8fd3095cc1645d78b5e16b430b42978fd2191469b895917fe16b46a29305101e0a5c5ca97890bae346214bc29719360da416f87e90c8a34dc6a28d4d2a521b0cbb88d3e8fd30a5c64d98291a9a0a5c64d95f31a9a0a5c64d87e90c4e315442d937d10b21bf23f4cd4d150a213493387e926251c2e38595050cee549aa82d3130ce61c2a542ca85052e569464d5305a60a35129bdc6c72b7d4d6e33b86f8a60b1c946a587211a9a21943e282971936315417086c7071660a4adf499784ba265a669cfd1032642d258cc37524e9264e3259304852f0a5c4c949978cbe4dea14bca8518aa26546a686c7052e2ffc1b686ab132e1bea2ebc5d70a71265e42692672f4e))))) (q (q (q (ReplayFast.packedGroup 6 0x16cc2d888e511d20b0ca6782ad050202ec1118825008200dc041841112461ab46ae8cdd152252e4426934b11fe4a7c6914923904621742e9829d2db616bc6068bdf12463a34767832707fe380c0968be8924721742d685af26151ab6318829d070a18ec156882510ba23942e996db0d5a5d0cb6d829d0ba6217435686310ce21184231948690470a741c2885d0ba6248c4e38af110462394318863b124d271e14e85d3124621741c286310c760e241c98b6d11ca249e161972b0501248e14e838513c123a6318863b00a6015c15a48e58c6218ec2d792b32d0a0ab242ec5af0b66248c11396db24d6174c14e83850c7616b4a2e8927138e0c9c1928de5138a390c0de8ba711ca2e844748bb310ba248c2d785b3044e18ec14e838528ba174c4e38325064e379402a89c5037a278a42ec2390d361a1418983cb1b7e217470481450bea50420dece430ba60a741c3839305222bc46ce81bd1ca927162e9829d05a627141c38cb2938f16bc49185b3044e5b6c722863b053a0e14a2e85d330b649ac1be89c71ce9249e34296db0d360df418c4923853a0e14b6d86310c761a6c2d7868505864f5c15682b12566549a356ce8d2c3a0c9cc2b45d59d1a0c9472b45d38ba60b4c63645d38ba616bc6338923124e16b463196db0b661ab463886a918de17cc35e8e8d1ce6360c106822725660a24ae2836507964bdc713885510a6052406b88290fba32ac2ea841f0db5360e2e98e73053a0e14318863b055a395c1458b588d5b1c9463645d38b5a16bc2e9967918e1174e2f885d30d59358e2d685af0e5218422e9c5ad18c61aa4318829d070a18ec41282ad16b216bc633864d0be20d941e592f710aa214c41487dd1ac61ca43348c5918de1af436d85d3051639a42bc8e0a9ac716bc2d686108d5b358cae2429d8b5a0a74631926b18e21aa42d78c6718de17cc35e86ad2d221844394866918b2358cae28365076a0f2c97b8e151d56214c2bc95c69ac716b4c248c628d5b16bc14e8c670b5a318c2f9926b18e23ad41da98491ac50a7614e83c90d5930262d785b30482088a4d9d70d00ae26ca4d7c9af1c1d26ce318863b07564e34b8646ad9c8e360c14e86ad2db63a3c4d98e791cc237b4719917b007a0f2c70a814901ae0df42d685af181a30244848e96aa4f4ed418e49b3853a360c1cf8e4713660d942d6837d17aa302417086450d5250e2747c6310c7616bc95983b5055926ce14e8d831d1e49ac7238c191b0618ec31893d72db61a6c2d78685276a26cc18e4e478c7618c46c193d72db616bc72383a5055a0ac495993b52a4d391e31d86311b064f5c14e8e471cba4ed602185b30b62024c07c80369c8f360c14e8e471d1f18c431d8e5d876a0ac2723c63b0c62360c9eb829d2db6391c72e80452d493976a9383593035391ea9582ef003e00ac05f807b109526ce95989b3055938c63228d589bdb18c431d82ad104a3ad26c1c6ad053a0df45a382dd06e62db49358bb30b5a2e8432286a906ca50e24d9c3b5053920962d785b3048a088a14ec6ad104a26cc74796db0d361a1414e8ded1b060c6c6e3c1b31301360e7188b47074a0efc72e8dc7019a034c6d1952b1b05371eb6d8e751c620a746f683bf1cba08e4bfb96db1cea2d1c1df8e5d04720e944c08dc7028a242448285ad0eb6391c39e8ea50832175c088807f01e24ed2723c905181217d439e429d9c625b6c73a869b0b5a16bc2d98685009a0ca409f8e470446089c153829d256608a41228da31cba0c6475280cd120a302474bc5f5281d38c6b6d85af0b660bbc7188e4704464acc03f92cf2d4538c6b6d8e7505de16b42d983291bda3a5c9da807f029e082c7184e9785de5b6c73a85ad0b5e16cc2d880f71c62589c1058ea50106173c2088e96a76b06cc09749b393661ab434d926b276a512cb24d61f18322f541b58a2aac3f587c1b683671971587e552836914a54ed65d98b4706da284a6b1ceb5077e57124d9c6ad2db61a6c34283191366278a6b0cde51c06173c6f94d5b8c6218ecc054d53954a1c9454f49e38d0a5b6c34d8319040e2714b4049c9af7219c24e3cbb316da0dac50949c585860b4c5d649b38b5e4acc318863b00a623ac16182ae935f587c70448258b5e49ac6b286ad174e209474783a50b5e18c431d82c304fe0a0c95993b4904b16bc34d944b135e24ca37fce751c1e0604b4596071b891ab637f85af0b660a2411385ad104a1ab41088e49077e0f041da8e091366329465c8813196d26ce1d0863b1c8e5b6c7228283136627140c08dbf1302581c6f28053118a064c6ce49c5adb61a145159467115a581a4d9c2ef2c9259ea356c8250dfe16bc2d98289044e5b6c31d85ad0b6227246a989c5126635944e389b313c20ed454c946f10a61eac13f82832d0207c40468207238600dc60680ff05ba0db43568ded0652391a4f0c69b29ad271e31d869b077e0f241b149b3904a16bc6b286ff12661a6ca6b85af0b5a354c31d83b52e0607c413f48258b5e16cc14482270b5a1c94ba186111cae08446b046ff8b5e1bfc4d987251ac11bfe37f825705c24d0cb7e882493670b842d785ad1aa635944d994a1141926ce2d789af86d62a6237fc5af0b660a2411396db0b5a5d0c39286ff1c8a392411e83bf0782390c70480d70292271c4d789e11ab6278c2fa9302935f17cc2fc89af1366) (ReplayFast.packedGroup 6 0x3c40078037011a278a5d3c3c302120ff4732804b1cf6051401d85ad064221ec72549e180aa278471a804528e127862fc875d000a3ae44e385f5078639ec0a2803b05ee04340048015272d271e06d80d9118e39922fcc0051d721e3c2fc87e181b6033c3f08e651b4e392c491c241105f0a7c41746ad8ce20d4a2fcc03b000a3ae42fa83c31cf605149af804f1c960f0c73d85ad0bf20c8471a82f710f117e6084869b0b5e1a14959831c8beb1064214841d0bf23aea013c15509e214c2002c3c31cf6001470c802705ea06a61e58e92804f0f0c084869b0d0a009c18e89231cf60f840d48a1487c318ec1404027800a38644918d85004e0f0c73d8a09028a00ec2d685af181a589c1908ec31c96550c0278739144617d4510402781a60f4c7324005800a032c4f04005878639ec50481450b5a16cc1f081d3174e3a9c35682ef05ee0bd471a8e93008a082c013832104fa01ec7258d85138e027c0438089262e369c07f96cd1be20a2400249c7938e1d22504c5ad0b5e08a411e82391d863994336843f0c291ab61e18e7b028a0f840e98ba71d4e064435687a514120efc31d8923050128261e181090b5a0ff47328c0d0642588c72582b905120a345044c0d8786042434d868506fa0c6a4f1c09f1b091ab61e18e7b028a1d6c08943e1878639ec3c283e11c6a271c17786ac938f0f0c73d810907fa399411c8145007616b42d785b30b62589c1058ec30106557c4e346ad878639ec3c18759028a044a1f0c7830eb2548a1e1c5af07860f8473283d11c32050c4f18c0d0f0a1ab495a8ec2981b035c0e983bb1d4e2e9e0cb89e19d7e55346d346ad87c2399411d83d11c32035c0a186ad0076278439e49c58476557a1f0c3e1138a278e1e1817f1b0a248e2318ebc87c30f843ac89231b0a0104046827904f638d474982f9079a38640a1810d01e203cc98b80551be1248e1f0874713c6248c6d38089013d248e49183e10eb2014c04983cd1c32050c08680f101e64c5c6f88073036204ba4f1c0d11389248e17796451c6a0be4491485d85425b32356c04f2bf2392a1e1c3c31cca57e4725803b009e0f843c587e1045a0f4470c81430d5a217475389e3051a369c14481b7282d278e356940e90bb08b4027828b281d0f0e4e2885d1b4e0f0c6c283e10e8e05fc0ac43c3878609e471a95f91c960f843c5964f1d252176afc8e4b07c21e2c3f0885d1c6a593c491c3c31d25217602983e1008a591413c830b05de361474981852a8604eca388df08fc33ae406d80d51cca361413d82791d26593c71a46ad8832248a1f0d5f90076392c027885d1be204ec35689e10e720f844f18eb887c31f84725885d1be204ec356803b009e278439c80f307c20a240638765087a10c475d8eb72d7e06440558a098186369a3f0ce4b10ba37c409d86ad0076013c4f0873913c61f8475c49e381b6036473289c5879a38623f0c85d13c237c472587970fc20f8421e8431087e3aec75b8ec309be0066ac385cf003210121f0ce4b10ba37c409d86ad0076013c3b289e10e721a3434d86930b5e1a144f18ebb2c660f8475b89c52aa9278e725885d1be204ec356803b009e1d944f0873902c2278c26d8ebf0b0a14c24f1c0f3027604944e2c32b1d4e0edc4e28e6493c316bc2d884191246249c7618421138f104475b492784a24cda491c5ad0b5e249a42ec9231d4e21741db8e6490bb248c753885d138b035c4e2485d9c9608b44918ea71c96013c01d85ad0b5e271c39c841910ba5b6476149c7828627161dc8e18924f5b649de49239c96248c14583cf1cc9248e72587a3079e399411689231d72036c15f49239c960f3c732822d009e00ec2d792b51d862174491873901ae23a2491c14311d30f4470c48e58a02105a356c22d0462399410c8ec28687013c1188738835337346048e4b0d3616bc342833503520ff41088e35063a0bdc51141a98352052446341a9835237c400288c6835301541a1804301ee4c5c47488e5130206cc35681a91b4e032c463c3d31c3106a604581a91b0a034470c46ad9302064402a804301ee4c5c043822f276a3a9c106804f0c6218ec6d382b50d5a231ca5348e986860ca41928df11b8e3a9a472c5ad0b5e106499584191d864ef4bc880ed0cde54ca1a1c33507fa0d0c19283bf1d4d217620c9791084217e6a758eb687fb1a6c342827706365a121a1cdcd028a08bc71a81e505ee084c3a187b3068108662d685af2d2100160028329045e013c1a0834311ca38d4b3b81e505e6084c74987430f3a1e8410c80d101ae361413d8e64843316b42d7873b0832086476185f90bfa316a10cd6eb057e3992002c329045e013c346869b0d2616bc34287b30f721d8c3a1885d0432001400a81250242136c0c98ebf1b4e553475c80d926be10641fe48e5865208bc027834106860bbcb4296271cca3b0c06b82b90f4a1e6442e8219000a17e439e43fd87fa0f8475b485d845e0ca41094823856a302415846ad8b5e16cc05896d10512089c72545d381ae282415c429d9d1a39041798ea4837b174c14e83852db61a6c2d785b329ae1ab4113882316da5cec72283271bca27140de4823853a174c356838711ca21741c2869b29ae34849358bb306d216b441192f710a61f74c0f8bb091cb1ab4c304823994a0e1c5d046ad853a0e14411885d24d618c431d85ad0b5e)) (q (ReplayFast.packedGroup 6 0x5bac734448d8512523421d84610fa2123401c8d7b051a35f23e8c5ad0b5e1f42246c48d01d60a24a46804b1c860a4472483b91c8a08e466e8e510b3e278a246c0eb00960a341498a7b091a19b47308ce107723962670c22f19ba278c7354cdd883e54f253dc5ad087616bc9dd83c11cc1101e2d685af1c3a10dc22f84611aee00e404480c9013e54d43a4874503221d3405a8289080e5234704828d1c161f4633693ba880f1d6c3e8804b1c4e108453d8e1f098a36e41fd8ddf080e383c0a2823d0e79101eafc8e2708420fe4c08840709b6573253dc42100961a6434285132a92134c70796671c0a08dcabe89811bbd2826474847b141238841fc85ad14b229ec2f88557103e298253dc5af14b618c4c088a5d181219c2504c0051412337477381a714e6039453d4cdd897a132c4e34a09800a23a41fc847b195612f466d81a714124f9266dc68d0d32141c53a8cbdac122952655c63908d5319e76d84df1bf5303612282ae94e7011c34c807f00d601e40af888f14e529ee2c781e094e71a6434283f309a6055cb73811891d323a453d8a72974f0f0438e4a7b9dce00142d7845f25d229ec5a6ced508e23b2a53dc005097a16bc97486990d1a141c53a960914f6330240fc6a9103d29ee2d78cbf0b5a32f466186a50be6207c3928cc494eb0544b7a4a7391d2388a250c05501fe128248fc45f1c4123a647480050d321a1448f845f09a638842c281a701d6278e0af81e0923f23a4002891f13c610be21794f4941318ec34d83c107960d8a4f1c1a7236a16260d3868d0d321a142c4850d09a614fc2c1856c8b1318e425e858902be11ac4f0c0e503c1247e002891f097a388248fc8e9123e271e34c86852bc5247e2d7800525d2386c70f88e91b7235dc0c28e1307e6387423884291b72051c067803b009616b42d7891f28e608a430b491f9c3a11c4067804b1c4e10a448f86d9078e383a48fc5ad0b5e338466d85f728e523a600284cb11d2247c71080f90996055c0d392cf2e2e05cc4cac3c128c9247e2658ee691d3132c773858b1c4223960ab81a727e1231e0d081e0800b001475e45f9aa421e0a002c5f900091f86346869900aa016428647bb80a6525a3cdd6b52c951e3e14896468787056c21e8530800b3afc002853f1d7900163dd8353000a16b42d783c30e4218421e1c0051d861e6c75d86d91cf60f0c39096311d7a0f441e38e191d26118c3c743c39d861e6c75d80051d721c8436c8e7b078615e4474479b8f363af23ddc72100090f0e2d685af2c8100160028125a4d61caa002cebd1d7e00146e6863909823aec3f08eb9024a15e470c8157179e5a4a092c0051b9a3af42608ebf0fc218e423481250b5a16bc1e18e7b2db201bcb03466b81ee4c5a1e1c0051b9a3af42608ebb1d7e1f8475c8429024a053410c8e6501b6121c3f887ff0a3a136c2b541259d7a00146e684c11d86049475f86311d761b6473d87e1079e19c2092c125052e3afc0028dcd0c723af42608ebb0fc23ae421485790f763864335815707a20f045e78e651cf63a9c059814d1be20f0c193891e8fc3122c2b8856b036a58ca3ddc63108f615e44638670824b4a64092479b800a13046e6478f830636123abc79b0f710f0e75c8ebf0b5e16c411c80db0eae369c3c783c300a2013475b88e51be11e3e0028dcd008600e4b3b8d852c4e022c08a93168eaf3ae406d8239000a373402583c30072581c6c243c3800a373439d92ed0f760d1441282ef1c964d64b3e41af887e125a092c0051b9a3af42608ebb078606bc70c814b024a07442bc8eb908c6361401c81831d26024473d875708260d4c0de8ebb1cf61d5c50480051b9a06a46d3804b1d7e1a3434c85af0cd219bc7618e650ae215ac6939791281e0a340da92508eaf16b42d786d91d861066334861088271c841a94125a4d616b42d78d131a2a346c3548645024a51ba0d7c0051b9a3afc31c8157179e078405981af035a369c7538df10c6218ec1e983d11cca0ac473d8291064e2d321e1d26b14f616b453986450d5216bc53a946f10aa20842dc85f314f106a602993b4824b215441085b90be60a5a086c5af0b622652002cebf021a06a40028d851c323af423184131cca035c1e18e7b083205143ab8ebb2daa37c4079812502211d5e08486990d0a53522fcc5811d7d06a60d4859b1d7906a60028d8501ca042434c8685035207842fac15f09a906a620985f5082639941e18e7b07823a9c0028d850832042434d86851c96356c1458325238a2ce2002c10d000a05fc70c8185035117d6318863b0b5e16ccb169493034a068c15882268827043400284131b0a05fc463441387a604340028e19030209ec749410d878639ec0848239046a39941fe8e34800b001475c83c31cf605142fa8df101e6104c6c28419021a1d74092878f0fc110661e18e7b05ee0bd471a827d1d25104e2fa8df101e601340028eb9078639ec0a280d5024a043417782f71c6a589c9de80a2824b03cc0268eb9078639ec0a2803b0b5e16c43ab875d0ec64d7c20c93bd083a3adc20984db024a0ca44128e4a8beb001475c83c31cf6051401d85f50bf21d744e389e11b4e012c39c878b13c638d417b9695021912862d985b1008212824f1c0051d72271c01d85f5078639ec0a289e11b4e012c39c87470bf21d7402a85b30b6201145d382ef021a) (q (ReplayFast.packedGroup 6 0x1e6e31880570092128452295132c561e6c338965b10de019a3cdc4a1148a09e43cd466b80aa19aa3cdcedb1c7a1e6c6fd4a73885212049c8851c938f001421d89c70bae01b4b034a6783b2296e3d382b894b3035c0688d7c94ab60b4763842d1d9d29160a5813d1bf12826028804f1c99281e6338ec8923f052c474c1491d051d7e01e80391af11ab606c96a0880f00ec01e8dbc855f3b8cb538ece804f0abc01383cb03460f4c31d831baa560a0a06fca310036291205ec5af2cea59346074027817a0abc0138005080e36bc25e845f1b5a36546da86310d361a141e583d307a2368c18d86711b420bd4b3f40bd804e001405e80df080f132c6d740df800a009c15780bd01be10ecb758d9f2ca636842d685f10c621a6431d868509a6155c1e08da5056252346ce828b064a2d5c40f8b5081bf12f46d740bd800a10ecb7582af0c6218e431d805301be1ab43af84bd02be11ac9b281a30116091420380bc8ebf0014157843b0ebe271cb75863b07960a0a3afc0df00a610ecb75863b02ae4d9412583cb04fd1ab615780df000a10ec2d1952e880f0f0415642af804e00146cc82af08765bacb29891f000a009c6cc8407055e10ec2eb8e0f1c1608e470e80db1b72051401d85b10876014c02386390b6609141258e091c0a582c02786ad1c3e12f4235808b006e03c4088875d0ebe4d7cb5d92dd065253ac6ef46ad809e382c06d8db9007610a4b3942af923e06a4157440789963882157ce271c3a10ac6dc82af1aee03543568407028a051c70797cb1c3d101e2038e05124638240f28e27046e00f402389231c12038402985b30b62024ca3880371bbe03c4ac9882f8656217470a46ad855e101c1f045899c2a38144918e0903ca03c404580dd1b72377c195827b2b06384c3c4964e880f388471384071c1e247c25e8e1f0db216240d483fc8b1318c435644079c4e247c70e82492c8a599c177830b1b72101c70f81471c42119401d8e13085618ec6bb828301aa0614aa18343105e3822203c053008e18e421c84bd02c25294235424f8626589a013c00511d2093c01385af000a4ba434686390d3216b42038b4d0b1213140ab84cb08d6039450481e101661784286856b0e42281a504c5af25d2163c5a645898b5e4ba45a686990d0a162426985830c761a6c504854f0ae20f2c9f283a306c5285e116828d2b8128262d792e9034e2d322c4c5af25d216245a64a078c2258c4472ced908e23b3a2c4c4bd0c72162423548c7944e285400d8a169107220c452801b110116262d792e909421622203c005080e11841e883cb0d361a1418d969e8c2b0224b234407800a16bc9748157118e001423084070e9205642c6c48d1b1d101e00284c50b5e4ba421b8461008e12342d180eb092e3b2c6c784071dbd12362c688e4880f032401c815701d6012c31d841f080e55f466e8deb2cce4b446f18de503ca12343e88280891b37943cc8e032b0e0a341498c0c880f055c0758229010a015c33482d32cb5009e2d792e90d1a1a6470d84711c3a388c21b845f08c235dc01c80c902b21d243ad87ff004e131470f841f080e377c28684df2afa050453382290a3e17ec2eb8e26880f06d44c040278d321a146dc84d307f616140138dde849f23a4203824e855f1194710424f800a16bc97485ad000a123421d85af0c2e02a4318863b049e09147338e4d055e0a34503448d885e3b3c2d685af14b629642f98a5e880f23a40028a09080e123430a83f90c6202a431d85af07823aac52a8c093052393c15a829316e9295675580a90c6218ec3388e6905620a445bb46158d321a1421b845f0c2a0564a9a87490e8a1d6c3a6913f14aa29cc2698a7b181a0f047308dcb1cf20ff4a918e3294f703ac2cf8399037a1c8424b4a738c2a05643a2874d227e54d40c880eb08be1a343188a73070a0e640de871d0b1a3382539ca5514e629ec606c3cd0772398253dce59077a39e2539c4c514aa185421b81592a6a06443a480c900720fe40238a7b272a29ca53dc04b0452337473583bd1d5d295630a81590e8a1d3489f82890e921d6ca9a81910e8e032401c804b015216bc2d9828d14aa50641108243047e08a47468e4119ba548c77184c51bb92956075845f07f21a64342842104761ce452a810909a6167c6704a73886e58cc075845f19c2163465e4a55827203ac22f936914aa1314670858d19b529562d785b31b7e36dc1108243027e3712463ca7501d61a3434c88c68c2b1184075845f07f2012c34686991b2610841e98d7d019a08ec30a815114ea29546b888c7898a141c2c688c694ab054407586990d0a0424269859f118d18562308d730c2a35c43a7c13b2f4518562308d73086e13146c5963309be2952246c43b091a0324066861508c21f446be448d887612343a4875102b2185422f80eb08c21f442d18d7d0e9e02dc0c88ce08e9f0a24146948d1af5185621d80a90e9d123621d804b015212340c895350c2a1d3e6c4846514e6221cb64824f048a3034734828d1c9d1236054848d14f61d3c0448c0d08be03ac2d18ce08e9f02a453d848d009602d43a78747013e303430ac4610cd21d6c2d6843b0b5e1854a0f8229049636046bc803d2a4633746b884c51b15338653981e0981b10ec318863b1b1211944438a73140e3034b644a7b88765baa246c43b051252342468e4f051a) (ReplayFast.packedGroup 6 0x1403184c504f2101c0ea84bd2d46044c3ae85f70ebe38f47428ee7046a58847648051083a4d7a3afc00500c611843aac4bd1da517ee210935e8bef001419dc46100c612f42fd802684ef001403184c5097a37620eac00500c612f426280272c2e09ec6ec8091800a018c25e802703023a72031c00500c610ec2d785ad2656001404880630876119407bc63b0bae092c140406381ee07540318ee3046257e4728406383aa03dc2fb81d504ee08c419d80f7000a024422f80270eaa393c2bc80628eab57e407b47398c7638acb1f964480c7018c02f95f91b7e35ec714964505de5ca213bc33b03aa018c02f80f7000a024422f80272cca377413b964505de0c2c75281810e725c9c6c9473981ee07542fbc27704f257e4b2d433b83aa03dcb338277abf238a20eac0050122132c13b800501220cec13b8027000a024422f95132d1e375c76880d901ee10bc3a2803b0e721d647718ec72abe1e142fb817f2af655e40ea8df901e20644a1045f784ee0014048845f2a26009c2d796570eaa362c2fb92ad0a02132c6fc957b2ca917de07b83350eaa1d7c13b8d8b004e0014048845f1da20364a898745000a024422f802709965a3cb2a873902fe1d1c04f800f2d1909de002809108be009c13b80270bee03dc002809108be544c217874502961fcc01d87390e8e0014048845f085e009c2bc96570aee011c346869908ca36240bf81590a7e36ac0299471037214342b647f3804e17dc002809108be132cb2a475590d60242242c7550fe612122fbc0050122117c01382770122001422f951301ee10bc3a2802702960cd42fb886b0ebe019c3f9845f0996121c6e9486d81c2552a435c465000917de048800508be544c07b842f0e8a009c0a5803b00ce1fcc39f84870bed1d7e01d803d007221ac6b84745abf228222fbc4db000a117c76284df1daa37d40a996c484ef1194b3840f7800a024413b80f70bee11946c945f7800a024413b80f70bee11946c045f784ee03dc048800506760244002845f004e1b642fb857908ca36222fbc74501210cee2328d8a84ef18ec2d785b3067608ec11e8237046239647178e4504ee597a19dc2290b5e16cc746822f0446395a07bc0f7004e0344002809108be544c19d85f709965b4c6ee45f7804e00140bf84cb1bb90cee0488027000a17dc19d817f0996371219dc09101ee0cea2fbc0f7000a02442fb875f0996375a3afc6d90e8b155414b45f781ee009c048817f06771554b2140f7804e247c002809108be544c2d796572cca03dcb2a833b1d0608f42fb8ec7255a1404abd8df88bef08f4013817f01a200e4028955f0e721d24240c7592a8255e219dc027000a024422f966501ee59540bf96570aee034401c891f2a2615e473f86d9047a14fc19d8ec500a21ce40338759100a0fec28f8df509b606d42b6433b804e00142d792ad0a0255ec6fa40f7800a132c048c0270d321a1424084d301ee36340c18e9d01220cec07b80270bee073c0e886990d0a001426985af00723b6c7768e85085a1b6411e81a91b5e012c033935f100a1ee428f834505de4ba49ac8a068bef03dc34c868509a6009c2fb803901a2060c76d8e9d029606a40488daf1d0a012c19d8eed085a19ae36c823d27250cee01380f70d321a14002886d086e134c0d48daf0112060c74e80911d0a03443e88825049e39b472995bf051a0cecb6145f78902363207bc86d01ee10662d685af083103de43684810b5e16cc07b807b01da088c5ba40f7804e1d140a5800510da10dc24085af0b6617dc52c8c0d044608a46c680f72c664ab452a9639014503de0138481000a1d143428c0d1b1a16bc959875f0b66088c114807f044e17dc52c814b0d32134c02380f70cd604bc04380bb013e29ec4374c0d8bee12045bacd8d2cb6009c2408a590e8a052c002886d086e1a6434284d3008e16bc01c8c0d2c664ab452a8a090e721d1c04f8159010e2dd407c931696eb014c6d745f78e8a12042d685af18122dd402a80590fc2225c44988891ac20abc26f85f7181e361a5bacc09000a12040238b751b1a303e60480270e8a052c002886d086e1a6434284d30b5e00e40688c0d2c664ab452a8a090e721d1c0ac81a91b5d303601380d10072052c00280470cd6021c04f87471dda394c216834290df21bc9d74b758d3216b42d982291c52223c1054a7b8b5e014402592e91b51271e11d823304723904b338e8c90df00142d792e914a91d16002886d086e1a6434284d30902009c6c589c70e8a1d3443787d11cd62dd46d680d1104a394414698010322064c53d4b758d321a140d484d294f726046fc486f8d321a1426984811b16009c06889c70e8e10bc01c8ee310de29547288a7b0685271e0ac89c694f718ecacd891f061a599c142486f8902362c2178ee31d8e009c34c868509a621bc4e3c1a91b5921be06880390b5e16cc0ac8749044608a4121891f2abd10be217800490db1204655486b9af2599c6c04481804e001423084810bf7036476944818d321a1426989c7000a118401381a90942581c02c87e1090236d415788e51295120602c84a1148a544cb1584810bf61fcc40284871da23b146fa879b89be14722fdc0490b5a1e6c2f985fb10d6019a3cdc0490b5a16bc4d0886d0bfe019a240c05909422914a89962b0f361fcc40285231da236b476384710901)))) (q (q (ReplayFast.packedGroup 6 0x2440d543439cce03346d4433b842e09de00283e50d321a142674217802a118c0ac41f98db257f20eac3d1021906ae73680cd1b5d05660ac83d30219056608680152e5a5a0c6cf80cf1cd1043600a802700ba017c063810d1c3a033c06d8d991c1602440d4827910ba1622086c015004e118c7104091808216cc2d887ba802b056400a80d30192367c0138e0b018e068ca01401582b2032401380c703f2005460483cd1bbe36644178e08802b07e40ac80c9004e005449183cd1b3100560fc81d5012206ac0ae810d004e0174030805f000a085c1e68e1f1c12604470d83d909be1014a9d87e5002a5ada10bc1f9004e0f346ef41f983aa02440d5815d021a009c60481f907a6383c2d78e1f1c4e604436c8c6483f330241e989ae82bb1a3434c815d0a1907560ea8158835705640d581d581aa009c70e80d307a639a20d5c1ab02b2034c06480c7087a07540fc8d9f0226057c34686992aca14440d681e083f30f4c0eac43d035605640698027018e1d7c70541ab82b2009c0d581d50b3e164471041d581aa009c2d08e1c8357056406a80270d1a1a640d5850d0a16044c2c78e1c8357056401381ab03aa085c0fc8ddf0b3237ea10bce1f0b323b6a0fcc57701a60324013805d00c200142d18d991c16386c048892307b2137cc0884050fbe1fec28e41d582b203540138e1d1da6160c76a41ab8b5e16c420b415d886258ca0acc1591b0e009c6bb811303a905660ac80271aee363c0ae8d6f035a07e40d585831b1907e600283e50d321a142fa41ab804e35dc06381e082bb363c0ac8d73004e35dc06780cd1b1235f40fc815d042e36320aec0911b2635c434d8685010205740af963307fa360418e8d8b035635e210bc0271aee031cb4941f99b1e009c6bb8005018e0f9434c868509be362c0af969309ad07566c480db07a635f20acc1591b12036c6be802707a635da0acc0270b1a35da013c0d10196009cb388d6f2a9a363a013c02701b20564356827b00a6248c74c8e4f03aa09e471c96072c9e374a0eac0d902b2009c13c8e390d5a248c72781e500a60104045931701e2017402f80c70f1212846fa958303aa0ca475583b71cfd075602e805f018e0cacac14159804e3024065815903aa044c6d48005004e02446da82791b3616dc6ce85cf079e36b46da85ad0b5e368436c8d5083ab032c0ac81131b52001401380911b6a16b413c8d9b0b6e010406385af087a07546cb8c091b3a173c4d081791b420ca462d41d5887a00140658159022636a41ec8027012236d413c8d9b0b6e010403080c700aa05540bc80851b4209046ce85cf03aa1f6c1f441d583ca018402f879d0f221f5410b81f90672180a0acc0270116031c16180c0822716bc2d89284812310fc3e84063aeb20482013c0d701b2296473484631cd90016002802703aa018c19d8a5880c7001403184bd012237ecb6a8ee68123001403184bd06863bb40ac80911b1a09dc013957b0842044a1a1c00500c612f40488639083211aa0acc00500c612f40ea8e6d0c72024423581590eaa249c7764159847608f411b87391cb1044e013800500c6131425e80912c2e10bc3b2863908d609dc2d78343022603cc1fd81930eba58f43a584db02b24ab46c34113800a018c21c81131d9653ac6ff4113ac425b546f9409189420014230802704ee050c01d81d500c612f4048875d1da639b46fd804d1dce5884764841d26be08ec11c8eed2ca63a12048c113004e09dc0a1803b03aa001403184bd0b5a3b4c7368dfb009a03cc1fd8ee7022202440e4962105de3b2420e848126be1da4b4d83c71d0a0bdc1948e3d0642394a240c5ad0b6608a4119820b1c7910be002806304ee009c3ac84bd09020fec21784a11bf510be0028063097a3632089c02704ee050c01d81d5000a018c25e84c50bee118452c9617022610bc3f987830f0a12046be89c51b0d1fce013800500c6131425e85f708c2585c0ea8a5904ee050c0ec4113804e001403184c5097a17dc230961703aa296413b81430fe621acb778027000a018c26284bd2c2e075452c827702861d6424081131b020bbc17b96271af121ae013800500c6131425e85f708c2585c0ea8a5904ee050c6c984812ddd1fce2fb89270fe512063a384808eab08a40028063087208e42eb8e8c8bef1d543f985f7000a018c25e863908d6009c13b81430076075476984a1085639b46fd823b090e01349c747f3800a018c25e8eec8eab17dc0138277028600ec0028063097a10e42d685af0c2e08a412292e914121d5439e87f3083a3b4a3f9c00500c612f476447558bee001403184bd0fe21d54243841d1d9117de0ea802701b2035c734434380c600141a18da92c4236c21a1c5af25d2553476541d5800a018c25e842f1d92009c0028063097a17dc6c680d1087218e423587d11dda09dc0a1803b03aa10843f98daf02b21d243a3955f068608f472995f91d091fce0028063097a10e431c85f708d61f447768d8d04ee009c0238053124651c4729960d1bf51d7e33784968bef09ec0738279000a11840ea80630872011c13b85f72f961d7c0bc4755800a1d54031475f80b2015c0248055004e1ab40a1800500c61314342869b063e12f42d78ec90ebe38e474c8dab1bea0be40c98a9711f60ffc479475f800a018c25e841d1c7a37ec729822b0e9d17de01382770286) (ReplayFast.packedGroup 6 0x2bc1cc8fe68fb715c43ed47f3a1c611c487447e5832e06547cd47db8faa014c02a88af200243bc0c98199268a458a3eac05900a635323e8c0d7032a0a2cbfb828b045a55b218ec6b706391f163e28f69083e3d8a3e2c41d08523d923ddc1b90ae51e769a485308f13051417b83408ebf118423184d08eab023429f81748e9f1bcc17195e48e970ffca8f4739a45a3f9c23892308e1700ec01c8f088d5b5bdc093467b85220a348d2462f9f963ef41458fe68c270a0c143863703e22722301c2c3299e0aac2fbd2f12a0d17d600e869727064d5a2f2c02f006605ea2ecc6b706ee0c622e8c263014a0a022cfc09302f605cc0dc94008b330604b4e4591963a2b5c1c58ae68a8700f4a7944e38cc6176430844818d6e0b9c18f4479811a5c921a1c7c526fa203c42c853b0c421bf207ac3bb29ad01de7d09105051a443a03ad1251f4211c48914073819e11c405b4071864e5a6a022c03f084650b200ec4810039010e31b8284803b0074022804306fa0c5a023c6a306a501067e791d50526463a00ec34300e60074038804500ee1c8c24b84e311b6194c020928113450106023804100e603d44e886e5003a236c03a8479127611a41b48257088a18ba271c07312b512060208045078e0f3c143434380e60d0c4eb40bf8c8211a203ac8fd00e7138c1b98481068601cc038807500ee02fc39089b089030d0c00e84810e42239a240c48101ea0d0c39089e5128a191449296e289030d0c39089068817410c79d817f22250d0e2a1835308160d0c1c0968904c21aec2a18481127623f42c1836711350d0e1a1854313a1163617b8f448b131adc945458385be54a22a1c4e306861c944ee8343008201142a192771281150e35d836509020d0ca9482df06fa240225cc54302f5120600e834311c21c9446d4479808201141308373050911ce1c78582885f09541aa4343881616241a180bf085e191423984b9071e11e424044b9803a12e223cc041008a49da217c01d0082011446b838f0b190d0e1a1861d0c8a11e4020801d008a02fc46b870f10be49ec217858da4ee24c21a1c34311de4c9c47a84738a9e5dca1a1c6ab0686512423943438d760d0a2c4c40b008a23f494089a30c8a16342c486bb06a5163600e88db072a245a2c4c6ab003a236c32896e3092a24ec1b282612d11102e205837d09c5160e12b870a89c7010402293c68817102c48b44b9919a4c9c469448192564c9c4974479817e23da239c01d29ee4c4c32788cc885f0e3ca6d440b8d6e010c02080450816006c1be928b278e24ea205c041008a0d4c1be93c687bf0b7400f43dba53a499c1c8867a876f01343a7432384ba273200ec01d008601040238322843b0ce416e82fa803b007438393bf043a1caa1a1c0f513ba011494089a70c8a01040238961264e26142a7844d08d90c8e2aa84d10b3a11ba07ac0730086010402380770d5e155c26884d708de1294aa7401d803a4efc4eb40bf808a011c35985ca803f169c9d3401d8e46011438f8343017e0edc252801d12ee25844c297bd101e215ca379281134d007638f83430d460edc25280bf008a00749408322803b1c7c1a180bf01ea011c351801d008a172c00f43cd8a2e1afc36f43b781ea00740398043008e01dc26a85312ec60eda07ac0bf0e3e0d0c00e86a10d660edcbb18323003e25dc4b089a701ea2612191c96d12f6253c4c480f58936329a00fc3b72ec6007c9df89a2803f1b942d3946f10a6213442b87f50fba4d2c39a801f1292253428b86bf09364bbca8f853509c615f436f88370bfa17cc1ed813d01ea0c8a00fc6450e42007c4bf43b78e4222da05fc01d076e02fc9df88b6876f01cc03b89390a6102fe0218047094e5e3c34084d4803f577c4b9401d8322197c038801d074e0edc133801f079202fc158401f876e0644021801f003a011ca25934f02ea1a2434e853f09ad0ede0c8801f003a05ca1a1c72113a10cee9ba862d30990ad634e84d6843b0e0410e42a982924142153c6a32bb10a9635285d0843b0974b44421780ae014c32086350569025e52d81d6812b012c7cd804f214a55d47008dff012a01f407080e3012e0a9415382a90172435c32196c127b619c4ab9819b13b20e5c45c409780963e6c04a80dd01c201ec02790a5043e44e40f58280812b012c7cd804f214a55d47008217018200bc0168095012e178cbab8410842f012c7cd804f214a55d402480511c0237fc152829f054e0aa4aab90d70c8602fc22296c107be085c338847b08625b3c20785e5043a55cc19d896910e611cca8687eb0a26167440c857b13350ceeaba833b121a21a41c5971902ca24b219dc04b00a211cc32787eb10c61c2465786c71239085eaba83df088a0124438895d06760d0c309821d2ae6246410b80368687012c027805108165d8c4dc89d90c9611e219dc87107be4f6c207821d2ae65c6448c821793b20e2c0b2893c83ab0a3415c41aba5e6533c10f41598972131c34f410da8de2922048d81f1459005601380911bbe00546fa80db07a6379a00ac01508c637ec048c10d02b2168c0ea8159021a0054020800507ca1a6434d8685042e0cec21e815f09ae024413c827b26d60c6401281188123085c08680c70676057c0f0819102b2005402e96e109b6024409187650f92044c0868061000a1a3434c8511035a55dc1a1409181e2)) (q (ReplayFast.packedGroup 6 0xa5a3bbc7772661349e252852709a9348e07c94fa8f6302bc329936d265a1ec43169802803b014c00e4d21828e052c0a6901c8e87024c04c82b080331d0c3ef80189a3310fca97415781f2055c9679465133d345637294ac99c315ec40d857c99bb1b3452041ed83da088a66dc387148132f616f8cbc99af076c0b145238852148a65ec2dd183932ae02b8245010932a695c869f289e05ea653c185030640aa54bc0e3036e030c1cf81768e2302bc38849dd93ba3c9c8968185203d277654b818113b932861ca8a0098b73d4c82e817f226116462c8839118b5319e02680f3064e5022632cc2b0716335a628cc510716350a62dcc590712327a62acc5516720e6455d4c55872a0e5c5534c27984e327c62c83871731309e6138b61072a3072613c38f07162d3a611cc0d184e0e645684b4996da2aac1cb8b48981f0e2cb6e4c0d871e0e1c1c68ae08bf317e494d4bff8d8e0cb22c6c17f0b1a3cca5e6d12121f20bdc80f431186225b9c0bd46058b6e109c3024b758c4219d429d4b658d560da464b4b2d86ce160a54bcd1920b129ee1c88ca094db0314061802d00f6087a4c4c4511311296e974976694b31a7c26783e5000929561d09464940f10d430c49e58c9a5e2a4eed01f03063c3a4ecc3390d821b7a4ebc24b04a20c724e8d81709a5273689a84cd0cc617ba186c30d26b106fe0df8980939734841c58395167527261268249050d241e13995588f37050420f879a91e70c9c0eb93a311ed0d3e1b4834e9037036436f86db098651d233cc6730cf2241a387c37111e5018e40d870d0e1e203ca764011845a55b43a880b1001e004403149c5832a0c9c09349c38d22238637888e0848f091c18c481b90ca1c34432870f0c9e1b1ca73881b185d13b6276856a90372194387872510ca193c40d8c32937f19f41a849bd8e4634f24dcc23f03cd26de0ee81db01090fd6076960107ea125a4dac44b07c526ce01a89b1925a0f8a4d7c039007e3d847a386d91eb9269e01c803d007e00ec81a8f0b08ca40ca4d1d26324510c0635583008b7b00f401f86450b79267e046817292af20ec98393ea91f31ca41a947e986d61fa2180c03d00760da41804895912a26fc39289b6912b26dc44a8721138522564ab803d007e26f4657885f0e6622548e194b9133e256447c45bd8d5216f24cdc22d06520bd4ac542d9844a089c04180350821007600e82d893330074a384997803a26ca4c6c01d2e19262e00e89ca9313007462a41f3803a07ca4c2c01d1acd25fe00e974092f700745e6488f803a223a373c01d0dcd25de00e976c92e70074536496d803a5e7235ac01d0d6925a600e937292c3007494f495d803a5c024adc01d2ea5255600e9718891f00742474493803a124a4a8c01d27bd253e00e939882f300740bc494d803a58424a4c01d28c5251600e950c928700749f14941803a4f82163c01d058d212e00e884a927b00749b5493b803a4e0a16bc01d05ad24e600e92789263007498f492f803a4c72496c01d266524ae00e92bc806f007401b4085803a0212493c6f30de205da492c01d2b4d239e32888e6923f08b411c8fb4923b0a0c131826102e52466c128395071e308a48bc69930260012488c6450d4a51bcbd2932e921f1bbcbcb4907a7ee14da480c6990d1e1a54343970e91fb188c313982f25f923ee00e843d26fd23de09f812090a30e24428470581c21c1247ac1812e911e760af879c83ab03340ea48f385c64a921abc6c506ad1de61c6877891df1a94c2548e78d8a2d92470c6b32f89236e35594908167054405948d78b5e32a246ac38717fd176617185d88b2b08ac2ca48d3874e265a466c0c93001004e1d38012918b1adca3348bd8d6e4e9218cc6b706310c7e35b831e812b013404a48b9834653f245bc5631a5122d616983732df522ce35b95e6915f1adca144873a8f63d6a438c1b92f751ba637494ae90df1adcb83486b87324cfa40cc6ab2d311f6e35394de8e931bc49574045807e5ae2009c25d2601001e0068749013e001c00980448b831adc2e0434f8e6649ec16f95a10c460d3a3eac01d07ee12ac999931d014a11b22dcc6d32eb50e0e1c187db089a16e49aa89b48b730e0c4ce88c512d620644f3806b00d20784456945903921f544574383870622ec43883831166206445f86450d521f6c226887300b2015c23383e5117a32bc43188210b7217c42f985eb11690e0e439886f116e22bc1c187d580a621aa1c1c38310e621bc3ed844d115e1bc402c80250046014c0c981950af21f546d78ffd0e7215cc2778467096e0d7c0b948b780d601a40f048b180b2014c02a8f8908e2422a457c05900a6015444dcb2d21c121ae4358fac90df21bc439487b845a21ea437c05300aa21ba439c871115e2554439881912cd21cebf194e1121d21c63fd87da90df439c7fb886b80b22ea402c805300aa21bc238886b21c121be02c805300aa439c435c19907821ce2434c02510bb008c0b9482f9286248400d89de90332b6c3ed47fb889a4d521c1c7db12a21f541c185728987052c0a486de870712b44a8864f116201ac034805900aa01b4037844d26aa262c261850d0da655ac4888297131a4a8c35285f310c62084226806b004a119c1f2811907064ff44cc44c3931e11343ea88b10de20094011805308ce0f94261800509d25e240b988d506be) (q (ReplayFast.packedGroup 6 0x8dc8df4f138baa5af2472c8e51b693c4600a9639000a4d7c0228ef90f723aa471b8e7d1be63c2e17b96b09e13406c811901d204208e40224c2586ce0db46124eff810655c277cc0051ba237140a480449deb558cac74eeb9e3a05fc8094ee1943e2a1c1b48a469db72a845278369144d19ee33d862e9db34b9c1054ed78e7a1e9415c828b05223e7276ac5a10f39172e0bf8f66850b18ec14241598d6616b426281590b953b4e13786429d9b18ec141415982b603ecaa281589d974594914818120fd3b1e7658ec720513b2eb9b818303023c4a763d7351e59391e1d781c09c0b38147234ec38dde4ae4a3d97b50ace05ca20ac43308293b0613886428dc7056ca0946e1811a5b5a339c6e10ce61b8a75fc17f1e053af609981c084d30aac15880570c82099413489b08b931acc2e44ebba16a47c41959190936326c401b4eb9ae161acc10540b181620a3414891a29d5f3abc8124eb7828a5a32757d12505ee43ea755c051009e012c7dd4ea788824d7274ec03b007e00e47884e75ae16551c73a4e219c423a726e4c0511b913a9620e842321b1391e7239007027e40721dbc239076d36ce6d990049d3f08a41128da29cd339ac7344e2181ae388274ece2101b6034c7954e99807600f401c8f0a82fb00bc0be4e099c12447274bc1611d2b09241a54e9388664fa248bc685122d3a4674891fd21a20ca48d14e919d2242ec192909e9d230c9c19591929d1f0c9c19591949d170c9c1959104856b1a2415a4e83807600fc8354e7b847208b48824dbd8b624f12045c0dd011636f4a954e5f809a397a730c04d1cc137e606b8df89cf30c948404dd99bb237e2533c0d714cd39de36895731ced38160a18e049cef4ba42884e099c1242ca6ecc0db1bb139ae11d8233047239c48bf4e3d9cd638f2734ce711cd139d62d9869e9ce357ec6d14e6b884610ac8ed4e69846a08f48bb4e65807a16dc213961a9cc30144027909c9cbf013c0258f8c9c9f01347274e559fa606547c74e518af247a23d9c7b30a19393e0258f889c9700ecb3744f5847a13d2154cd210551392611796bc9c8f05140a1813b2109390e02b80849c7b479421391d69c6b303c5ac4e33840e0d1c18b4e219c42034406c8f3c9c433c9406a91169bdf37bc7cf80c91e49387670e8e211c5703540678ef49c433cac0648fa89c3b034406c80cb1dfd006621080189c3347942fd91dc9c13064c7e64e05829204f48054e0180a603740424df9aa32545c7e34df58dda1caa6f8c3f3010937be06880cb1df137b622085309bcf4bdc354951a9bc708e46f14bcf82862f3a6f1c1452b120d126edd4c5057137660668fa89baf107492741ed83da4acc18f4dcd832a4d82291c5790a45074e0a181d29b9749642bc925c9b93012c7ca4dbf819a034c77a4dbdaeca03026d9c19321e5367e0c990149b23064c78f4bcf828e04ec84747d3827a052c8084761885a108483745fb80a217ea27ac42d2d0d0cde14582911ef90c5628081368147028c7128d9102861bc431e86f30aee3b5c06c85791dc23bac25e8ec108d2108c18a8ecd008a0f641f387d30f9e1d8c3b08177011a06440bd80f101fe559c0888e0103025a6c7518337078e3a2a18ac4f508660c5429486f10de6179420743159c0203cc04a843300b23b5c06c81430de21bbc37986ed02ee06443958bcf0a620b5c0c084db1ce23a8cb1e8769078e0c5411c8e8a9b233b5c6ed85791dc213047754bcf8a62136c3ecc82d29c60fea27ac43309ea05560aa853082a30ecc1ea40a38aee3b5c0a887d901460f4c1e88bcf086a10ec9d88ee11ce23a2c76080db047205340224bcf8dde18cc3768d9e81471f6476b83d307a20f2c7708e711d163a8c21480db0472053477580a31d9a2f3c0ed8926814701440228ec1099611946ed8d91030a028a5e7c5771dae1f64770815107a60f44745814d1ce208e406d8429179e07840d18db3081e50ec02583d71d8200fca164bcf8c7a50ec5e747d982a215dcab286ef0c661bb422087d90e5505460a881a1124d367e338872a8d2b0fcc69341519b3e0d942bb8eeb0d161a54288850b02a21bbc31f86330dda0f4c6de872b0ce22ad413f4d9f9dae367c1e58e9e9b3f1a54345850b0a22054426d83d31b7a07cc1e884bd098208a41e583c11b3e39dc74a8dcf1b9237bc72f813f084603cc02680db281136f631e84bd179d367e1e883cb1b3e39da0a8c6950d1605440af850a9b6f1bbc378856e9b5f18e42344dab8d6e0c2434f4da7809e012c7ce4da59b4a46ec119917c9b4b08d411c91749b47368c6d2823b045a465a6d2cda3230a08c48df4da3845e08f411c918e920313ec4804d9f9d220c9c6f74d9d83e61104a1e47b3836a141a120c241043d048611a83272d621ecc3da87630f165a54090407182760c9c03896f70681365e0b480369b2b1b4c2864d93a8d656c26c7c33904222ffa6c6d5f1074250fa008c28d0021362611682392131001e21180069b0b006c1a94d8394a21c945264d8187da00da3d8c21107fe1ec26beccaf148535ee0958cd69af3184421a92e92e25212632588489ae724bc23447fb8a9e1fea6b8c389148135be39089f893d327a41c68389140527a64f4838713d9359e24d941b2f79358649792d29ab709746a8c5ad0c8517d634d85f49a9b4a7493382e107164dea694c6fb0d46) (ReplayFast.packedGroup 6 0x13d2801c13f211d3cf68b291ed242646cc80190f103263cf2914c9ff07262902905c16d0ae5197632e816d0ae650028eac267073e4e2a8e1c18120f53e561a483470c093b6eb0f8a2a974b10dc21883e2974307fc18c4aa5a2ba43ac0c98ffc94a3090c7ca49a394a22a945504871a46a48c42bc913a8cbb129c16991d50ae61c94378844d23ba5e24a05887107aa3b6c4b0946104be4b24961827f1fea134432a866303e20c841f2943b0c5e2e748e1865d13462e925cecba116a22d8c00d8b9c9db7522c1f686b72592134232ec2d30e4a1974b0f8bb3183218bca30984e8cbb0b4c1ea84a70e4a5fe476d86b728c2556ca20821f0cba50ec317873916ae0e2c5b54edb866a4b2450884d30c5e1a8419095070ce217c49028edb196a0d9c60a52058d76511c36e51d58de215248eb863523aa5572508ca112ffa2daa577caef166535766b68d111aba3594676851711dd47a61d296f0a3cb1f74638c9d918e1478636286c7186d47760dd940084cb09944d4512fa44a44bc2bc9222a3af475c8b146058922122c0424237846e18128edc25f006d475e92b857924b5475648394a2a39f03e4bd8513584be44d28e2d32324dd46d63339558a35b06eca3251a3822a045c01b82d728c143e687c8c9c9ccb3ebc0cc909295df60d45774e37800a39940228e36904718ec2d785b3044e4accbc38822a32f133418e519397664e7c65c4d399a720d4a8c7d481195d422e845958f2e89462e24880ee9dd73bac8484d39949a34e451d5185814a360275fcebf1f5945fe00d8a328f4f0c84bf292b283a741f48f5921122c6074c3d39504a083541406b9040a2f734ec64a801b189d2a96c1b8aa491ab327c6018c591a8623545cc50f9a1f2353a8bbcc9d193e24cc60e8911192945d636995eea2df352464c801b18a545b600d8ad6a0772a247c0ca350036291a77bc23b046608b48b64e179c2e0a2c1488ef69c2f385c77e4337866e40ec1468f80a27f199cb91513798ae0ce4600513588d63fd633386429c233844213841b1fe9449621084272475379e64e8de71929448e6a78de71a75445e220843d0ce1179e32a860b0bcd4446888819503263f9a888d0d5032e3e62882c0d701a23d0a7a0cf412236034c7964f4181ae03447a0501fa0320a2c80f500588724012767c005084e106c7674819871a206287dc6bb0d4e538419c94b291ab0ce446a50f98036315a879d37d239d30ce6478b89168a3122427c84f0af92dd637e8b750df5213e42794b88cbb31f432e8c32a1d332745cb97c718ad438eab48670a1b3499c9a050d1a6464c9437d50bb852218523e3c7c7172d42d601697c085374f6414d444f889e0302151c2a3256d42768b190ef03264002607cc0f072a2d22845c63d08d141fe00d8b4e9f132554b654a4394c6297c521801b145d35067c4828d21011f1e6a78c9d18021f1c6a0507581fe53ea838c4ef304213a2466c2911199419e4fd89ff13de006c4f6400781aa001a152c6bd0549417eb999130a04352548104fbd82ca3ef2154c1430551379e3228de68a47052c2914c0f870e303a25cc09b0971271609e89c48f1308d43c441d5845a075282ec13b2b21208e31888229c670df471947d382861f4a715c0d91c55416622597a89333014c4cc487b809e21ea823c6d32b3922ce35e88b29e9f1aac7a749778da625da35ac6b70d69256e35b895a92e71adc4b9504387320e445a44ff1810a25444eb4fed83825c5407f80369f97443c0a2901a9e6b1b44bb44e71887a03ac24b47538d025dea15cd75119560ab205bc0cd016e1d4c15c4e699ce239a2785c4ef09ee0702756c6f329913a06379835b131a1a7a71dc327064a428a70bc28d1e6938467f884211fd9381e346868b1bf137de06580d71f95378602c8037125a0f7426b4dd58d66567a637ce3b1bee3a047568f0b1ba9246648c8de1196e0e1c6374de192322ec26ddcdbb1bc2384470b8f8d1c0d172e2e590709107220c45650418f4e075a81ad03501b2035c8f15035a23a036c8ac503381b2032c7fc502581ae032c7e65023829204f485f5021a272089c172831895532aac6078aa883d707ac13f501d81f205ea4c2d40102f5217642e8984a02b1104b8986109ecb32741b38c009bdf3d948b24db39b66459a6dfcdbf1bdd402e80597312261402e62d81830302367c7795005887a11ba7e9cfdd0326431a7e7c951063d3f1e29f8bbc9f7b05a47ddc2e9006d1ec61c987b09f53060483a4f539ea644da7cac1eb043d15b6226856c9bf309d43214dbf81ae36fa6eccdf91bb13e3617b80708cf7478433d80cd1fed3da606680109e8f480c90d82f520cd19ee7b491e08c5f19ec3178f4723a13df645e86e2933703cc4cd4f6ba2ae41d40bf8f6a9eab42440cc8fac9ea73d540bf905e9e733d4c88d4f259e4a3ce4786818320813c968888f25030a406a7bac4b326353da6873920b235a3fdc7b3c13f1e793ce60bf81811e713d9683f817f1ee93d867b0911a9ec73bfcb8f4ebf9d7e3e127b0cf4102fe411a7aec63908d936064978d8113613d6e8ab922303063daa7a9c1831e81208e31d88229e8f0a4c8c54f4592a24b8261dc6bf0d821af461d45e384de178a79ec32900213cee1da871c9b9301346e447198cbe1c64bc14f339b46398439e40b1811202c2795c427240939a67348e6b22de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa5c50b86250eda02343708f6d1baa35a48f48a971a2a353c64f8c03173234ec35182df04ae19143f34f6d878613140ad923508cd35a635b8d0713a2135c29883ed02c23d1268ac2970d76496c1698a170a2634544ac90f922f61a8c32292f710a61f7436f833507aa0e141d297949a2b496c77f8297142e491c16991dd0f8f5c7c1ea476d9d8e5eb40ad91170a61189692c925b1a0e0a5c50b836506fa57ac48b876d0dc218946ea8cff1a9e327c6018d3b0d7e1a8c16f85a70c8a1f9c68a825709362e64bc48d1c8edb245c8028fa70eda15ac9e4476d8de2059c0b5844d226a3602312c36506fa4964af5891724b60a5c37082751baa1db46b490f90d761a8c7b68d290e122134313861d0c4a4d2c3f3867d05be14ec5f5476daf124b0cbc086550f8e1db43228b8f251e325292cc2970a9e49746a78c9f06d6496292ec297248f35a400d90f9248e31126b4cc7f193a35a4645525b8e5645bc9d9837a8f071e0c68e516fa2de0a5a92cccff1a9e3474a789251893656ea923cd69186d3df63798f7c9edb217c39b87331ed943a610d9594a0ef256464a4ddb8472376a7b6d2f71a25329e7b6907702fe456262dcc5b194e3cbc0c08f149bff43a46a74337866e05fc70b48d79d1236c47378dff1a92235a91acded2049285e1e08a16a3433f8c8fc90cd239a35248d04a17adc2285a910c69f096e12d4236520b9fd248048e990d71ecf469c6a4c0cd1ecd30ee14882932319285e50b8721142e30ec0b2816902be0f4c1e58ded204a57c4ab28d07086610e44d84c3b82be37b450b956508720a5c0d3851307a60f2c392903b0ce21954a0390f922f651bc42987dd0d4630ec8bb86db06d617cc6289218942f35240d385132ae6482c0b68a16a41732640d39565086655cc69e8cfb150633441ff83cb0e3e351c1b59220a3870db45fe4d4987961cac2a88d4919f6345cbe99296942f33ec68b8cd11a7a1b241ff8d668113022450b51618fa62f3c81351098d0a1a64a9f80049b5f00141f28daea1ff44a481482f721fd36ae7668dab050d2966342869b0d322962724c2f5064a39220bec8c502fa3d1285ec00507ca3d726adcd5b04ba584a307c60f0c1a0212812c6350ce13e9ea1d92db08d910ee21d8caa98470e4c6114f65a39a3f8c14691a09dd3013c0258fbe9dcb0a2c116940e9b3f118c051958c91ef5eb4338482b8c6e19c23a4c05100963e9a178c32711ed08ee6cf8f868197027c065856b1dcd032e04f863b0c7218c43a485b10b6625842b9409fa4ca3d94065809f22c60bc411d9401221108ee07c826128023634497823b20490bc67748ee5244e41f48f69161150e2a245328a1f0d8a1aac17882f5242228d485e816d14e2126ca13882aa213489c13094650742348c8845161a44e23148f68297146a378c0b690bca2133dcca188183150542f653295cd2b4627ca84bc92d291600da812d3672a49407613094309b233cbc6c88f049ffb3fa486b819322793fde379839f0586512c1ea828729465eb46ad81e89ecb032c9138f650196027c7fb8de3052d3fde8b191ed030603e4ba38f729f2b023480e4f65a802032e065920b0ad5032e04f80cb052e3d56392916e9dc343e414b4e3583063c726f1ca871512299468ccd6914e1032e3dd97d70ae6032c473c16d0ad51e6e1ca88e68197027c2b981bb0c0606446139235227643547f392170196052c54b81d70d6e1e143ff879b245a15aca1d944096ff44447aa976e952f3b847b28ee106d60db45e4493996fe2e5c6b48b868f07006c62245918b22327c57383971839197635582df0fcd027e932809e87f705041fd45f9847a557a1fdc14d21090ede71a91191f56449c8478f67221104ce0a4813d217904c668c8ffc81fb43ac19591ae813f197404f80fd23ae04c499d8191036257dc7638f7322c641f42fc9000826303fc046817b04c2115c37981331fea0204ab740fd836a15ba04fc65d01fa3fdc8eb823b013e04c4ad9872a82634b247ca872a813f489c7b991d701f20eec1df8a9723d604c41db83a102f6021c04f818322c5027e7a0809f22c64844a159504876f249c0ba953922c6026c7fa818313f108ee07c808d1a4605ec1d081d39272535a07ec65d1fee08ec7638f7321de458c83e813d03a648e40ca80fd0f061d641fd41d39ee6458c06891d707760efc54b909d03a508ee7fb91d7244e197423080e9076e47b491c823b23ad0ede8eb922707760efc54b91ed23d6378c877916324b641f490890250a320eda7fbc65d0ad534667fb85791f5916fe8e1915c8477346483e9245012a458c92d90ef084a065411d85bf079e5f3a7d9cfb3212e064c8804131832204c484e514da2c2453211dd1eb22c6498483e90ef01ae08ec079976a9bc747ac908907d05ea378a4e4c2d3278e0a0c4e4825f041531f60408c7ca4530e5c1c88a2ca3db458c0c0907c93d327a48f6465d95b6197206fc0df14d547b6500983d245128c636286c71461120e8f6848298fb01e424b436786ce31f2612d705184a2ed41c78b38a477587c5ea836b18312ed66128bb4a4271fbc5128a9d06d2293232ec65d0e55120e0cd8483166147b60cd838b23d9459621092469b97372c8b251ed872e2baa7e4cf491e360ca479b4e359c6a035c0658fc89c6b44640668faa969338d45a451b398aa272c5e144f5829a) (ReplayFast.packedGroup 6 0x7e5e08c4d10720db435594b910a621343ee934b2f7a007c61a8678803f2f04a5c885310ae1cd4426929d0fba1eac5068c4d10720db435586e50322324435f851725de27642bd85f108f6099416f83010b56324c226854f28024fe40b3859f036a119c00f835106aa50ec24f839d04b609646e4872e99270b7c1b6979e84cb4f441324c91a972213494e81bd06da32dc16f979f06aa2ec412a89a8989b2f0441c86ab2972214c42687dd26965ef40b68d31186b145c4ec8c4c941b2a3c5e048398d5652e442987dd19d6145c4ec8c348f770e3c8798a0c84cb2f040de8577128e24cc1ff91dd2802153c3dd883902ce05ac7f9922d1b0209941698b6d0522477a5f5c5f117d52e3635389d896af2d5c6474997902a20f46704679996e0b7c33c46e9932e2daa33ccd311ada2e3424d86fb0cf21ba24a4c949196931fe33c8cca98a328441b6836b16752cb65c58b2d19211576649855d189920de6cf82828c5706441df81b703660ed41dd8fe1219647dc8e58d49233d007e41b801f0c560d546524b5396a61c2261bd053225205fc7a54c2986b24f325a9c6c516a52fae9fd972e978b608c47f4bc186ae11cc5d7c3a128ca0dcca6b868902d257c40b28baf0b02161c9a89619212d2ed637b8708975f0e84a6b81df2e2a3ef434e869b0d221a240b483732be205942aa948b1b023df46f04b8d982e1aac6b64b79901e21946574b57803631221abc4730e4e0d5a5a9c6bb0d8e30fa542c6bf09b929fe9ce919294b31a8c36d45218ffe148250bcc2919850d5e239872906ad26fe94089d304061f524cecbc1003630524cbcb5700362eba4c7c939195d25865be8b7900362d2a1abc4730e460d5a49cc85f0e6653c21abc3571a16320c6c28c3c8a9b0e2c363854c86af0d5c2394935b08233a22a6c2e106d6255a1abc54d1ad61534659854d06ae31b41c283a523ba0b8449a949d1a6124d6351836b29e20b84366836b109a263c94e855d968a2e322a6c357074a15341d283851b0a60e4362931310be4c8463c97bd23ba323a2a6cc6b18420dac36293ef16a50d5e49c89351ad632c400d82e107160d5c697855d0a9a48e249ac961196625841b582e10d9a0d4c35189351a5a53c44c7c84d2696214c372849b2e7d2586366896106a61a8c937898e92af35344ab44dd89361374bde498f926a323a4b0c2e106d635341c58957ab562a124a4cc15165a2eba49ccc6b18da0d4c351926f189224d62ae94008fcf0db41b58bc48fb70dac5da447388e61c8454182b7856e1c7c23942b788e61c8415b461d937e5d2a1d7c6f90c4214e215bc473126a0ebc0b6829719f6351c68b849b0c3a34f415b85a90dca126c62987db2fa918766a3816d1a2e263c1d785af0d9e33443e593ad0c3a2ff23e5d45d129222f2397c72f0f951be637c884d269614e429b862d0cfa1f9a2d5c5ab093a20da49ac935126e11ca49ac935052d17d62ee846888e717d43928473142d18969fd8a7e8beb2a0c239c473163217d4239862514aa300a312c4730bea353c67f86ab02da347424d8c590d9a0b7437494b88c3b203cbd045f58bea295423943ab8952522a10bc99702ca0eacbbf95f1042e24ba2fac6250e4a11cc312816d07420984a6b88b505a60dcc8f082830ad617d4be6861d10be33f46779321263117d632c93d70be91876bc091392cc224e494b861c92733d9449c82968c4b11cc58c872a8c3b346c1b68bea88e745bc392847289bb0b7c35386eb2c5112563468a5888e712542398c9d18fe1cac26e8a97074a4fb4bba82970f7631d464a94010d461914aef8c8a89bb11cc64e8c7f193e187426e8c948c3b5efc97b449588e62d8464e8c9f092a3074998885f0e6651bc83b44dd852e4fe4923449588e62d8464f8c7f0d8a32745e48c272a0253da239cee109ba11cc1d28495052d13762398c5919fe0dac3958625052e125426e8d3b0d6634a442987ab0fba1874bba8c028c3b0ce4c0f971b11b5137635186cd05c206f44ce836b0dd6169c97b88530f5e1f7441b84990936347426e8c030d6e153c132948b12c11376366833913b213746b48330892b1a8c5cc8c2704ae4fd2239c473052e47749234473892a4784239836b0e560a5c00d86a31856193caf0977519f11256239872b1992478414b849500361a8c6288c370c3a255a664d1e108e60dac395829700361a8c61b8bb905be5f7c4ab977119f1255e1b586f9109a499c9f58c648c3b18741b58cf912ae4fe465d90d119dd255e94b93f927f617c44ab8cc899f3191430e8cf927da4a5c3dd94011a2535a6106980e892b0a5c351836b092a188c9fa4495afbe125416f864917f511ce1b591e1184e35a414b801b169e11cc322895922f535a66b482df05c22ee26b4d5292fbe1aac5a04d158be21dda312cd150c4a1c845414d159a2a1c7c31245cb8b96453a68ac625075234540b6872119f6351c68b9465238635a26f1d25119f535a614b86a309361afc1b9926d05b61ba4a784d158c4a0a5c68a8721126b33ec6a38c991a2e1afc351836b093624d45fe8537101e215c97b89591a6924d624d836b05be4aac37489349a2b24dc312c6250e4a496a312c625142f0a5c6f1816d20751f1e32a86d48edb1a8caea94f08dc311547fa4625a4b63bfc50b82d30dc21c9431283a128ca1f1a370c38106e6189692d82d324b2)) (q (ReplayFast.packedGroup 6 0x4a404583c707924b3c1b9801f0ad216ac29384a50da21c7431897630dde06442f298151952104411386b30ea6184409681b11d3e05ec043808d1d7e3d8431796468117007c2b483a92e2a5d8cbe18b9f0da24b3c2d58ec7011a022c0e093b9025a05ec6c68d808253007c08583a90e4604a41e4859f025a0dcc3824837972e2d3c5c883392a1d206e25298052ecd1c1625286d10ad21c7431886ef302a05ec654808d0ba21acc2648ef50415167e25286d10ad20ea438e86312e2a1bbc28581c1097e4ae4740859e8253007c25286d10ad20ea438e863702165c54bb197c3173e206c6c6816502d20d8c6c092cf0d124ba426a812927721c14bc1481b803e1294368856907521c74318863702165d8c377881b07aa5cf4096981502f632a404686b32a49206e00f86d10ad20ea438e86372ec65f0c1e7834b049209fa403d12b02fe3d323f1c08d06c605ea39cd3590982142a33cd12720a205fc7a4464b88521cfa310c04f00963ed2152d5f13029042e00f856907520f2c0ee97632f861c8c5cf810b03420a9230fc7e717b916f614b8bf916822ee45fd881318010a9600f84a50da215a438e86470c6e070cb6585bd0a1639dc1fc816d06c6144c0f986892bda2ff41528bd9100e23fa152cbef17da0a945f9410b878206840854601819a21ea085c3cb07a60f440ee801f0ad25d8cbe1871f0e461b4438e86370d62070c0c8860102ca57c41b18119044e068c344869d0a162a6c73b85111ce210cc0f98fbd202a5c4c11483d72f5a0274085862106da0bd4b978f470c3e405a310c18d0eea2164a5c972f2436433c30fc32718d5042e72f91a106da5cbc8df9057240e3f64906803b0216108c066942c8c03007c2dec6d10ad21c7431a86b10dde1294b65850b086610446de84bf22e217922d5c4a514b6134226ed5f51f89116622b8df884bf134c22c84d4811f578c047892d04be190c884845d08b61342162c65904ba0b1441b442fa70223fa00fd26b003d0cfe92484df21cd0cf628b89d88603145c1a94265a0f645740bf8f6e803f007c1328be304ca007ca4f8265003e2f04180833d067e5ef440587f50e420d4c3a58c0a867f24dc3908bf0867b0ea4ab987210ace2fc4bde880b101e1f7442b946f06a60cfc602430184ca007c3908bd8854f4bbc153883f0c424f0a132c01f04ca51fc00f826506020cf4a5c884d269623fa19ec33d0e4233c219ec3a90ace1c84ab98d05187a52e442987dd0f560d4c0b68c830672607c46d941d0be207c42e48d0086031c846604265803e0994180833d085e1c8465887ef150a0d4a217c42f30aa2f043908d5f06a60ffc3258517054a4fe46ab442f875255cc3909482867b2f0419e97bd10161fd43ee842f0e42357c3a58352885f1c841a986a72a3e6114977433d82da6152180cbc1003e099449b94b9109a214c9a597bd0fba1aac39083530a2e27646244265803e614c00f86ab178252e442987dd0e42099217dc5f107f258ec499401f803e0bec5eb8be717d20cf400f82fb17ae2fa4327816d17c20c045f2433d978e0dac4c78be485f7007c17d8bdd067a2f4c4ce8c18867b30649f5885f26425ef40b68bf485f7007c5e082fb067a47149f5886110be1f74399946f085e05b426e836b27f22f2a26ed46f131e4fe4603442f97e62fb419fc6a32b724bba19ecbc1003e0bec4848905182e1afc351851718260cf491d8bd529e2214c42688570fba4a7439a92ef0dbe15ec2be833f085608f423f81cf168e2d14b5e433d982e1a8c35f86e507420cf497e816d29ae187c5fb82db0936509cbde433d909a4d2cbde816d17ed0bee5ef88ed11e21b145ed86a30a2e515c2bd857d103620fca2a883c803f007c17d8d111a1a0cf4620433f8af61b6c23d85f118ed0cf66628d111a1a193c0b68cf50603111c6c942fb803e0bec18094b9109a499c19e8a1718e50c065e094b9109a4a749a5836d037a322466382df11fe33dc54783552f3e09544d48b8485f752e4426926705f60c0419ec64f16a50c069b883a11296330c65f898d0d761c24660865116de5dfc13381650596565c49742fba972342c68788530f560db43558c4303a30b7419c82fb03e222d200fcbc103a2007c180893527d6218442f87dd26425ef419e86a70a2e4bbc4ec85f1067e2f049f5885f26425ef443287350d8a15ec23d8c77165a11342a791dd08ce059c2cf943b27361ce219fd3eb10c2217c99097bd067a1a9c3ee851713b231aa19ec6c5129234bc4ef894d2f120d4a180cbc103a2007c18093eb10be4c84bde833d0d4e4fac43087dd0a2e276442f93212f7a05b4625433d82da34ba180cbc10d8a33a44b289630d4e145c0b68ccf093651444cb41d1803e28346b681d124761afc6768cb909ba34cc5e08517060217c419e833f108e1cd42bd847b27a10cfe5e085170d4e31c219ed3f91ab90c0635f84dd1a660b7c35381bd25de211441f882924f620ec6b28655085e4b0a0e8cbc119da145c353816d1a665ef48f2880a803f2f04355836d003e1b1493794572972214c42687dd24ce4a749f593710e121c34313865103a20c0428b89d928ee306a180cc7b192e30c20e8c6ab2972214c3ee8855104206441a683010a2e4bbc36f89d90afa15ec19e833f0736074421587cd0fc618042de890d0e790c060b68ccc84cb0d4c28b89d9185d) (q (ReplayFast.packedGroup 6 0x493a16cc73128e61d8c238922b138a437a0f7c70b22961cc43b18bb911e6503a091c3c72212129426d819108c6119422e95e30d021a0c28681230cc637e2091cdd9011a051463b842727a20b6474f8e5f06e609f41e2817b134e03c43989303178e1d8c09190af0af2420a039c01f094a601c039801f025606c40d983d518b62f544b24073803e1294039980683af0c9c3e840b1852e236c61388d51bce37fc65e86a72fbd01ce00f83b5006a4424252812d036212c4058981502f612e417682630ba24fb40398ff508be1a0c26a4073806a01cc23486330b8619c2058c01f006a06c425891090de60d741ad91d50dc201ce01a918b003e04b41e381451af60ed4b8a9109094a136c0c881ef0d3e13f426a825f0da60fcc1fb8643010a198c11480b10f4e269c0eb8ca700e639442bc8fff1ee242ec91b41d7878e051400f83b5006a1ca439284db032216f40eb80731d5d075e6df814503ae1e043c287870e9a2332039c74900e502c60a280b1194e3aac0398e51066e15e47ff86151ee101ce6df870b22961cc4a39874d1f4a3ebc8a8911d052201ca058ceab1b7e0514058870b229614720f7c4a50d021acc26485072b1e11a4338892f156a07ba258c3b506e6259201acb6f0ff200d441d43678fce0d9c30f44af927a0f5201ac01f2b8600d21e2ce5f084e0514a8a8bbf26060f12244cda71dad0dd63178c50806b00d4045837513b110360d281a10fc6142a201c6810d0e142a1bac1df0069025e8e88fe723fe43546a491a4806b2f6401a92cf18fa00d4967801f2bd64d645b785610a5614249c28a16806b00d45ec8b6f0116007c76380e90806103404b81bb258255bc9ad87b300de12bc25883752e8d025e00f808b16de00d45ec8ec708061034074935b012d0dd67de94d6812f115c04b837507422432206c68124e61caa1bac1c112ca12841ba440388ae15842ce92e308060e841ba4403ae8e1794096848886eb5c540468d8d02ca2514a6b92d3006e06c4972840d0c06198201acbd9006a0dd41c0cc7d259d0dd604580350e560dd4c0a87010dda007c5ec838116de100cb0a90712791100e04580350e56007c3808b6f291d025e07181b1131900d61da8bd916de007c2b0859d2e2a025c9ac935301f2100c28486810da64e1401a8036812f007c5ec859d16de025ca47448fa79a06447f68ebf010e0a445024097803e022c5ec838116de0f247b083c7186e08e42ce8d7b028a0ed49e685612e2a15dc0c886810d0e142c09681b11b7e0dcc0bd85d1091e2d0489c824b1232025c6f786d922b90e061c083732e8e1794096872b091315842ce84890a1224242084b73a4ca1caa3f1c69d09621f8a07ec429083a4932008c1451bb219ec5b9857923ce21c409890eb235e03f40084b73855618bc5cb8b73170e43445cc4bd997b22dbc045872b17ba49925f0c3a107aa05845ea4bdfa5923e541d083d497bb2f6404583810e552f6e48b84e889d713cc2754bd9803e15845b785250b49071e0e390ca97af3eb488590912252352488d4bd59d2a1ef25e9d045201e3a443e8903c979f424487f9129205201c489d4bc79cbe3a0c9af876902463e5c856887b213d2dbe5b7870324e92f0e5e791610282401a4b2c1c1025a5d1a4a2c3a12e2a100c1b994d71b1a1a444a249358db25d7a213c965126a4954213923e8f7b0f1cb7d4003828a075c3c0876300062efc3de8e91024e2f0a5dfc1d70f0a2efc39e4003807600e400181231e0d2efe027804d2132429c85086d9276d2ee64a6901a91e723cc80f828b105a421a479d081105a4062058cda31d56051471081d70f021e143c3874d11e61cf45dc87c51c3202c45df48f3807600e478a451d80ce201428e915e801305140eb87810f0a1d8c0048bc70f7b10ac21487bd151e271433c40098ffe051474c873d0a3a0134004867911e6434a5e5c94d20112f1e7a98bc3138a20b48274bc3951e10b48724a8f9e4205fc80b43c5a21e3e7c88c8a8f00960f125dbc955044d23360a28e21176e016c5dc87c51ea638644668bbf91e20aa4aa48ffa977310ac214925e976f1ffc39e851d009623c25c2cb8522aa10948a14b858852108c8a24965885225925b7c08b16a715543954b41a99e4bc41554b2d91e21b647fd4a8fa2321b6488f42a99df63dfc0bf8fa0812f0cdc04b4145855234840a249098a120164369890891e72a3c479901102fe3c6a547d02721fa3e348474a85807600f48174a5b8da610421fdc14b07f500d601a80310822020408c4a17a6a61b4cc048411141b020496749d98e5626761e59274932f1b4c7c4498da5821422227c44f08d124260468908828b449c0a28149204d23c678088f11f552596211842b2485258e89c92f1261d25264a4894d207e08bc81b494d905a3c5c0bf9082929308e46c4822d105a40e249ac425085a4902382c705239124ce01d803f20d92436046817b004a2426c0a8945025a05ea482c04d00963e42478c17f1f0523b60f483d491b70a5c6018bb900362f22423cbc3176e32bc5df48459cf2421241dc08b0e55042e8f990c7238e042c7ee41e983d2535a41cc06d00d60d2a3a9cc7d2ac60d2a382d1f521923f7c6a4919c8b573f6c8628d492331167e1488fb683d307a4b7d4129822636ba085cd492335022e390801f0ad2500400f810b0ad20ea4bb197c3173e) (ReplayFast.packedGroup 6 0x15f48c7881512324362032d433227207aa02dd6270bb900f6b3689a71b9e1772000c03b007a000481690310f1e3dea001c003003e00262b294008007007c252800326b2130496792c9010200241ea83a1037617942848a5b0a15002601a800309960024967807f01f213049ac801f00b619a423483730971016e039866708aa057402d981502f63ae42e8405b8de65dda004cbdf06e63e52001c009076a06ec62d80350e4a00240db81bb07421794c0a83bb036638141da83a5003e000c2938529097a136c0c884632e8e3764012805b2866397c05380850452092c30589a70822019c0328e5f015a075c08540679bb24504981911c80b700241d09747020a06dc23180350e4a06ecc0a83b507760e940d98003097e12f400f81911cd219c431986310caa13ac1138e6100b64684032c367030241ca02dcdd91c0a452488e8f0900764c0a004c00300125b7c01a805b00120f1c115405b80120f1c00f8035000612fc5f09747020a5b7c007c463011a31dc33896610c6618c478597f48013007c01a87250e52000c2938529097e12f4252808b07aa00243318669001e02fc15c805b0da63c2c27b84f309de4a84227807b0c2e16d400f84db0322019c03289490eca1f241f5825f1cf64452033ce611c0a388474e80a100ce329c20e84232479019e74e80670f9e0fac12fcf5f02fe41b20ebc2c126061e9420e84231d4a1d9c416906881433814784914100ce1cc43e7876307d620b4844405b9b5e3ab4845400f8be20f541b285270a5212f422e800f00a606e40d880dd1c0238141b9827d04ea32ac3078e070452182c4d382ad2d960fe40508d9f001b001400a8e6f0582073c3d2805b0019073e00a800505824c0c3d284230f6e3a446e98e7f0f1238e2050c29711b6309c46a91770d764a3441b400f87aa136c0c893b91bb20dcc13e80a704ea2594ba38311134e32ac0da80f10452397c702800f0c8600140228e7d1c363aa46f98e6703ae3932007ce051b76003c7318e2d1b86396c6f482f70241003e16093030f4a1edc3b38c6f2c7a3a92004c3d5003e00d40018529097e12f4252800900e61154007809329fe0074191823f301d003e01a801f1e164ee43b58073092239a41ea85270a52136c0c880a106e66054188800f27da089a007cdc91c0a36fc03986671d3a094c138825f05525d1434b82d906ba0b04981800f0f4a1e8c70887670e8e5df4b1e8d74814300d400f8f0b27721dac03986671cd20f5425287290116136c0c88055025a3a04134981502f6089c176808704c60d7405081cf0292050c613904a814336fc7e582c10f421e8c3a380a11e463ca470b80191e610d767558dbf00e63a7412f82a924420b6498183372c8e384216ccdc302fe35fa154c0051df201140bf8d8684bf454c9818e0d1c163fd2039d02508d10026aa9846318ee19c4b3086330c623c2c34f4003806a01cc0dd800307aa0024334846304574fec4e440b18fa62f0a004c00900e606ec00183d5006a02c41fb89c8824f3ef44a140b1a94611a2004c0730376000c0dc81b5003e129423295e30d021acc28683d5066a00d439487250116007c26d81912aa223b4c0a974723d2583c07889a704fe20ac52885f104a224ac09c800900ca02c4093822b0af245cc8b58233231108ae54b8c27139e4312058d0f5220608ac87b40099cbe03c46ec83d5066a00d439487250116007c26d81910012049c0588bc7084a48740c0906a816315e40584127824648540c0906082472464339883f107a1ccc93381ef29e252e44e587da81632a5c613864b242900265c293030e7602b4881901b21ee1e44b27400380e606e40da801f006a442425283c71af6048c8c580030cd2002426a825f07e60fdc05886f30c7e60542e18280816306d40dc801f078e35ec01a918b0876397c0dd82ab07ca19a433185f11b7e05141b287290e4a022c26d81910c860d74c0a97452f6a0c442e186b90da613fc0788229134e02c4093839b0f8a05fc1548bd31ea50aa62bc841d20dd002625286810992143423484351256182c9ed4003806a01cc0dc87290e4a007c0dd81b50246462c6df83c7028a35ec1b29109094a022c26d819127f6000c23d86670916117c22a84d51d3a1a0434186a10a1a3fd4a3d805906ba05ec04280f104524fb4760800905b20aa420582c10f4a1d9cb1e8f1902fe4032154cdbf12320f142bd8519073601340258a8f0db20aa21e2c817102a1ccc93386fb03dd0e6e39893030ec658f45e542d9852e236c6138dff22f632f4205858d0c8a41047a740099b7e393c004857f102e205439992670df607bc2059133260507be9cd8a7f23264cc45b5400991b6309c5e6400380e606e400f8035037606d40918dbf078e0d9439284a50116136c0c8902518ee19c423486470caa4ba474f850d1b921ae41e280030f4e049c00482d91ea60e6c6df814500ce1cc4402876309fa12c447881ef0a3d13f64a6904489630a44a0741ef965a0aa2093c14522961cc43b193031771000e1e28dc91b7e05140f7800305b2049c7a9834d14fe246435194f1109a4d2c933929d075e1c242ae43c5807600e40008f0f1de61e3c78641279b7e05146e481ef00060b647a9812707371f140bf876120f1049e7488dc91e661cc43e687630736049c19b90ac85b337240a285790cf223c416c841d0856)))) (q (q (ReplayFast.packedGroup 6 0x1bc4000872b2bd614fc07c84952ec2199cbd843c580020e6e07c899e86bb10442b9850d07661a34bc4434b8cae15c2178d2d508210bb607297d085b336dc2b68ed2857700040bb42b9844a0aae00087ef006a066a14ac71f0ae1097e1a9819b1662006c575424383ce1372115c6bb2b7a1b7a008c2910516004210dd06502fe44f210acb4f172e2e445cc8911171d07be95c974683d706ec1b14035806a3aec86283292331074e63e811882d31a24252980525c90576116828d03aa08543cc87a48247194414a403d807a4842085c96116b5037632a81eb0a35036e28c9302817f129439c40359d760c9c192909a800300d416980350e4a000201ed00123d643bc6a491b0803f19ec01e8bd6800713bc37140018006007c00085651a95022e7478e3b217d019e8299129030247da000c0010006007c0c880bf00ce025c04583a101ba0f2c0d187fd01b641f40c28f7281bb000c00f8001017e019c9e44097878e0f44763408b811600d4033801f0006000405f8191012e0f041e581a30ffa036ca68810b2421036e8fb91cb1fc23d4411c90ba812f1794c0a801f000602fc0c88c371d8e3d847a083b504724f3424782c10362024c3d28eeb02f61d9c07882f080cf007c001800100ce025c1d0808d078e0f4441c8be103a5025e05f837302ca0e84252808d1b1a0f540d094d70d121a446f0851080cf007c01a8003000202fcba3812d01b614a4033834b07a20eecaa88243301e5e0a033c01f2e8e04b401a8003000202fc04b80db0a4e144c2f289170246019c1e5896501ba3804bc18659301e086c655841118ee5b2c345845880cf00d400180010e52022c1ea81c303464fb403392268247007c26d83c123da0ed41d2819123ee416c865862b105a44e43b291810eb2417206dc403291d02fe9ac95eb016f129428484030a16603426740978a52335a008c3371f3900060008373002100f68f381310af243ac8d78d49241d00460b481650de600d40d381bb036a000c00f8d8d07aa4b2441c8ec717c21ef4130822b12da583a000c035034e06ec0dc81b50006022c0c8803d06ca0f1c9f6800100223d8461b93cd1dd63afc11c832712320a4405b80db27350046c0a92cf01f201fc0bd821f010e07bc04b919523763f54116878e8003022c00f8561006a06e40dd803d27da0f1c1b29815034e06d400181911f2a5d1c13e82751c0a03c46d28bcf000237dc0088669017e13b48ba822703de025c8ca8f3d217e45f4904832b2d5902fe33480bf045500469f68df71c0a023c0f780111cbe025c33d91bb1faa144c258842b0245023ea19974f044d00f62f29815006a069c0dd81b9036a007c2b080030116136c0c883d5259220e476393ed011a5d1c4a080f104e2397c12f847b0cce19a4230848b08ae023c765851b007a071c6fb813d2c7a10443b48763224a057439882292e3d097e12f82a9adbe5c7c124974c84e3090c0d5415d82ba36543d99125044e1a2c3988543120e3bdc118916884bf4fb4032862f048a3754268960f173a0f94ba685f1103d09163748bb28457199c0ae9558811f023c093921683df025c3178e3b021624649cd8b4b01b7263c5ac40bf9bfa3b747588eef1d0e0c9c36c96f880e7201c82a4071894a1432001c003034200d400181db03ba02fc00f81a700e2198c1228cab1256445c2844071800600d405f81db00e2069c02b83cb003e01cc302823f278d01ce33880730caa036a093cc27045615fa05fc03500060f2c03881270cd2007c33180bf03d71b4c419975b0c1626da05fd3c72862133405f412780060f0409381a30555049e00183d10342068c0d383cb0322049c8d041e78516167a093c03500e2007c39480032e72069c0d080db00e611ec1e581c30e4a022c80e808e81b712f46aa408f952e48ec1b3808f0c9e1aec48c9502811f2a5c91d83670afe60ec40a407180060f2c1e080350346118c9f6807100cb0194415867104fe4b6432a81e680e300d400181a307824fb422e846303425f240d3809d07960f440e187290e4a022c0c880710cc6049c047818d0ede1dd4933885901b606268f885ab2381023e01a86630386022c00f8191152e019c051851311ae100c2848059011d049e379805b2df5042e48c81eb184901c600181a303420f440d383cb032201c48d040db83de53c448c4071806a118c00183cb105609fc1e88da3003e5ce40d083c103464fb40d384652f9202740e187290e4a022c26d81910216144c033816d1b1a535c75c86890d224fec036812707ae097c06d807104e21e943b381890552415c41690c2855310ac795427185820aec066828b1f6906263b387d707ce413441690b880e309a42be8817102a1dc4933818905ea01c442383252149036e72f82a923fa412c85b91fb2406036c21582708553435c7b38fe884bf368c72f8e3d23a6097c8548fc3237240fc8db80cf04e300ec09d942c84d30a5c2de836d226d097e72f893321663f3482491e3231a04fc0678e4882170f446d1803510560f040d193ed2f92069c1e581c30e521c94045801f084e042c0b694d70d221032115c815078a246493386a303dd07ae19c89ca83af0db4508410b952e0d9c774893300ce042c0eb9303019a036c7fc41d7829a051c82a410ba3c647bc8c691bd23a611fc36c832525f5028606680db1fb9019e54b923b06ce) (ReplayFast.packedGroup 6 0x2bfa0a2c19b269a2baa085c239057e4ea41a040a189e2055203ac6ad2599019e1be800a80b724b4269401f8d2e0414bda400b803e18ec34d800b01420d8c000871b077e5becb02816f0ae1007e0058b190016042c00f837304c200044f0815f29265f2402d853f0eaa50fc17581072bc61acca6b820b077a09fa02dc00b0216007c1b9826100022784035808d00b60e8c936810512761c5c96f405b8e56002c085801f06e6098400089e100d6524c04686f3116a1c842b8816f078246d4af8896d0415007e00f871f0002016c29f857080b7007c1bd800a803f002c000801f0e560e8c38b837324da041409392d2803f042c00586f30002098400f853f0696563200fc00b0de6042c13091b505a60284390808d00020e0c00f95f111da49b4082896c803f002c379810b04c246d400087210ae654ac8ea88b522720b4c050835f0776007cb6a80ff26b2240418a8503024e02f434f84672e721714033912f0b7e016c2bc8fa880b705146ec805a80cf0a5c033821504d2609a02dd14b2052442c7d6911b007621ea00fc3bb00160d7c379810b04c246d400087210ae6136ca9591d5116a44e416980a1035615142a392c300b6119c323865507ca4ba415486810d7213bc03a801f00022b5c58d8ac304e22ac458a821106da464203acda31cbe376404e88e12bc604249678139030e07248f38dcb22b60b0498187a5112a1ffc8a6851f0db217cc03a8952830f376414b81870b7a09a41b68fd5217e2ea466a4187852a1c2442f87330ee2061c7e98cd307d6121c89b87f125ee261c79942a9896e143214acd431a7617cc8914275af5a0a1ca51930d041509c656b829706722b0a129c2530d821b1c59a425395ba1aec570422198aa2b3a0aad11702a9079eb2e8d771c2606146dc41d7808a386a093c09b0a8e05d2085c12702161a6ca6b800a839f14fcaf4410b8002042c29f829503ae0284000810b039e1cac38b80010a7e50fc9e0800b04c20d8c0828d6083af042c29f81ab0015073e29f8c8083570e8caf4410b814206ac08583d300162c64000949300160f04395871729ae0a1ca51930d2a8d06ae005837b00160284763810b0e561c5c09395f1259e01ac07c8d60824f002c08583bf0e360d84948872a8217028480e800a817b198c43940ad8cce21ca050c3730015023e8908329220d002e00080a101f205cc04c82bb0de24b3c03f80810a8e42d4400800b079e0efc047935905860b4c56d872b0ac61c5c2078d51286e088415540a180160f4c00582bb011e025c37880010a8e14fc13c826f05a60f3c05085630e2e0b646a885af2d465a4405e8eca81430b4c56d872a812f14fc763408f8792002e000800b011e0bb4047800b0576000429f90b5133e0f1c1dd80970ac61c7c390952b1ec61d4c009827106ea02b490b912f03ce2e4a04bc00b07760004047899f01fe0aec29f80972a562dfc12f4097811e002c1dd83c7000242d415d853f0a8e1bc4392809708ce0f94002952b2dda09c41548375242e44bc2c840978002267c07f90b52a9a09c49f68375015a485c0f38919048a042c4c78b7f1571023e005800125924f9404b400b8576002c2b18001100202849a48a75081e049c04783c10e3e1c5438b9187035658ec000949300260ae20d5c0012692524c85a8619035617ba093c3cb0143002c05080b38e360f52050c001057614fc2a3800b0de2023c050839b133e54ac07f8e0501660ed438b827d04ea37e46a886850b5e00147368407104618441f28e6b1cbe073a059d56f08c210f426840a181420aec29f854708d502860478001216a0aec29f85470016158c378956318fa4b3cb628f61186e08e470290bd2a9a36fc009846d086e50ec6e485cb076a1c5c9e68ec11d3206acb6386191bde1084a0783370911023e390800b80160aec29f808f16e501961b6836b1579002e3928001024e267c012800b01ca278c05990b50576151429f854710024d24a4986f107965a04a9596ed00ca177432a82f106ba0884317866718a2042c90f922308e23f82032c2bb0a8e1bc400581270002267c012949307020f2cb4096ed2a56278409c80e5016614fc1e081d72e9a119c2f880a107ca1fec032862f1422207c5ce40a1800203944f180ad120a2a1405083c52606488c214922483af002c000812701ca278c1c0875e824f0aec29f854708d6002c15d85470de20004a49884b2dda22e429f81c3070211ec0478725123a0f04ae987fd024e46cc31781d6811f0f2c005c2bb070214fc005808f1d8e0ed49e680010905023e005872b057614fc000857307021bc44cf81050d5e2f6c7ab400b857614fc2a383810de2023c76383b5279a3d8461b82391d8e0d9400089172dda505c6df82c10f4a1e3423586690cce37bcbd88ec101fe3a6400585c91c0a24648d993030bfa1b5c19c8c1f16a2160c631408f870200044cf80ff004a0aec29f85470ae61bc448b83e7011e199c24592c71bf20ecc257408f870200042b9899f01fe0f9c15d853f122e0094018952b0a8e1bc41fd83b504fa4fb46fc808f0cc6094cb9180a71be10fee1c082bb0a7e151c37883d50002245cc0c405b8cc6016a005c04d0096002c7bb8f8b2b0a3e3a1f5c42b0852375a1f3c52902c504ce1fd81332006449a1e2c239046645e21c0c3c505760f9c392855307025d821f3c3c50576)) (q (ReplayFast.packedGroup 6 0x13c260814f000a00fc31d869b00160bbc0d58319044609e407386ff058657cc117804506c606d400a84f52d7a175475a4045808a06ec05040b38d360c6405941ab879e005a072c0e502f306f40278017029e06ac34d866f079e4b841fe96a3144903b60768178837b013c00b814f020e06f41e783fc837b00141f293bd03561a6c2d685af063e0f3cb518879144e288451194cb0be6009c1828ddd1c8208d474641ab8d36002c0f38279063d05e621e8178829f0f2400b41078432005a059ca252c620a72022c11309821a3434c853f037615bc0df850c802f49ac00b8045091a053a022c045009e18c408381ab016619c4ad98721039d06ae02280170c7659a20a7cdaf2c0e005a022c0170982013c00b80450d1a18c434c81070ce2044c390853f19021ecc2b54107802e1064072c00507ca18e4b038468808b019c00283e50b5a16bc30896311ce6389c39589c70e360f1c75a8e8d029201149de81131d9d01160138005007e0114701935906e206d2022c04d1b99005e93580452212005c0af8ecd01ca5a4a022c3cb002f011400b804f0c62041c059867108c63b32083c04f2212005c022863102c2041c88b95c52c8a092416a4107ac421d147678005007e18c431d85af0e561c6cae2964504923b340f6965b055a598408396311bba39cc7138eb51cae050c0138ee4820f1a6c31d8363000a00fcb6a853f27ca00542b48473020e36e47058ddf1c2a04ec2444107800a00fcb3588f51b8102861d193e4808b005c884804f0d3616b42d784410c22175cb6c89d70496002cb5185ad0b5e28a45138a211446285439089110379005e884962101423b3c0278067000a00fc2d783c72daa0ae400a82a92c72041c959965b285a011400b8e7d1d6e3742083d639055200547678005007e085471b8f111c4d028602791090882175c2d685af2db2184405082a9002a092c1149621000a106419b82b9061e075a059c0b30e55013e2cb85930b360ac41a0804f0b0244249ac82ef029e0b3c2bb800507ca16b42d785b11d9a0a14b4896670446266470e8ea1020e3bc4b1894d105ae57cc2219663045e105c26d81aa820f088c002803f07ca039c37f92eb1b32389c025866a809f160488482b106821a64346850b020e00541678577000a00fc31d85ad0b5e16cc2d88ecd050a5a44b33965f009e08bc39e8785082e582471181d91de2039c49a86fe856315dc2d685af0b020d0488482b1061a4d6418981a91c3a0d2cb4895f709b60d746048e2886bb088c167835d03560dd600285ad009636b46d085051b3506ae1678005007e06aa1aec005007e3b8c6da804b0e7d0d2e18983e0856344242c082cf0aee001401f868d0c621a6431d85af0b6616c400a81070a160f1c1da8d6307921ca40d482b1082e3a7c11396392c12388c5df90c11b6624d4a8896508683581c884422f845e08f41188e44845f3a341178e56846b08d47254337800a106c2118ec4862b001401f8e231cde0c14b1b430f860a001401f96d51e210c160a18304861700141f2868d0d321a4c2d6868506fa39d2182c1491b890146028892314110b6600283e50d1a1a6434985ad0d0a09241858e748467009c70580d31aed085610a95bf046638ba083ca45020d088e11188e91c3d0146028804b1b510b3e0028423084a3b4215fc24b0631039e0738e1e83d707ac9e0426987964b820f7c6990d1a128428596592c1254ac0f78cba844705340a58e0e842b56fc72c41ef969a36c20d5c73f1dbd041e70f81411bbd013e027804d1bc9039e6c581831d3502f607f899e801f1c8400740ad861e0f52008caf9042a2b4a007c00b001e46b400586b7001e1bcc17180110ae613a40568d230a8a03e43aa943508c20e0c05e80e7059e223a05ec011001e02b403380bd25765bea05ec00b0022003c05686b70ae6019c07c87550de60b8c274943508c20e0c1ea836107da1b9a056c0670016027e462809785c603d2007c01100ce002c0d580970a7e3e54ba3848104f200440d5808d00ce002c04b853f1f2a1794ba380251e8a041c17381bb0d6e0d24af1856b001e149c0538ff0812f0b4c05e8f950aca0adc2a386f100160234b6b81b90376019c35b872507aa0c1434f80ad0d721b54a2181ef013e51044388057301e025c31788d111b2233c48c85f111c623ac9f58645115d07be2628466817b0b4c033800b011a5b5c35b84d708c2134c0dc81bb07aa058405e8e930c6618fc34586970de219c4158831f302a50cc4e640bd811a5b5c00586b709a6274405e81610d2214c42b281ee83570044046806700161adc49393e502ee05cc400839b0a8a00941738f45017b134c4e8816104d100461698010812f032c02c85eb0daa12ea008c01100ce025c1ea881d278d02b6333866901f2019c00586b703565ed4a208565097650ec06586d500ae17aa04bc067002203e40dd8927017a02b447b401f810a20cc111401185a6019c0058f251d8e025c392901d1c664f1ca68943112b25eb49f291390c7e007c0dd81b92f6a4b844ee8011004a0d243908245173a181430940a18c62028215cc1bb1f8d0aae037806d0bad0aa61548e0f027e377a154c13d029237aa0dac1b527c90a5628184fb117909c6a71905c84d313a4298421595c6006c57e4145828a52640cd41ab89d20f0a0c3c6370c7e473a0aac3530a2e) (q (ReplayFast.packedGroup 6 0x3052269d30926ee13445f984d31596136499a44d38002289a268c8f9144e12ee005940089734cf456544b7a28e3fbc0c990dc896310c4ab7414f829e02ca257d343303e288a250c80d10c64a2224ac3971469040e08184f72935123e3928a8283a3074458e8721162d074658b829703a245b457341d1852e27cc0e8895915861a9c3928b1b06da1bec42a884d1052499c250849483a32c4c56b848f03a2610c55841d193e607441b684ae83a30a5c35292f710a61eaca1781d1158512bea178ac2892b125455844a186261964133839f23aa0b2c9ee82ad18ee510c10685f10fda2c5224ad33115ad123e3928b1a891b11cc4f9414d8852053439d4307860e08ea244c0010401121e0008a9e8297052c404447f85de000223ac2872f5a528c6ad446b847a17ea232c0ff034251f222fc2b92e8d03463f98f9a819303440648fae88bb0e2c363940c88b70d64b9043018602351a22cc11f0815040e08193aa84e309c44164457a8960b0c1cf87431a6d115602a93d4889f15a4239444388ea1fac3fb44418ad2158422084430aca15842b4844f1512316468e92691a9d113e00d85611856006c2b28561069a32bc62b8c451f020dac39b44438ac215a41a686a321f215842b48441869a3d5221dc39f010654ac30144278aaa16921edc3bf2239090e1c8836907b60d3c426885f24fd0806aee8a13040228020acd40b02b23752100ca030036283a0c4c2e5040100d602b8189006a23220c4c24307a20622212ca3119ba29ba211c26323b501ee03d80c2883b1a8caeb44198f5e102a20bc40f1426336c529440f843628b41c78a0281672d2460680b315e104a6094839115d22bb2206c2d927ba4fb2100c2010631102e36094e8880f024ca7f4405894a5d9a14ac3990e2100160028294880700143324187800a061a1fec0050dc1003e002800e858b001416243fb800a13aa001c00500050f9e00287ca87c300142fa43c5800a367a1dec00513510e060028ff486f70014bd84375800a3b0a1aec0051ac10d2e00297b4868300144834337800a116a18ac005121d0c4e002977e861f0014bc4430d800a51ea185c005258d0c1600297788607001496142d9800a5bb216bc0052dfd0b5600293e6859f001445e42b9800a4ae2158c00506050abe00294e48207001408142ab800a5632154c0052ab103ee00280fa853b001427c429b800a13a2142c00525a509de00292de849f0014321423b800a1a7a08bc12b022e0d2466b423785c2290211acab32662066a119c353195e2bda118c22d2c6d08be1b586f884531ca469c4223a2fe29e210dc38b1941086635d86c7147908561b581ee837f06fc1a941efa9e221349a583ae83db15dc2b08bc083d70dc446240178cfa005a0f3c197216d075eaf88d96839f1aec6564163822e058a0dfcb571a5906f652a8000836b23fc67341ab815e33b205fc6890d2202fc9e741a9847640aa070d2b7000a038414d417989ea43b48af414f8e0e410a04fc371013d04a6576838b15b904866068ad08227086c7ac41079ae2294a080c3690cb903de32887ba808b0b740224029827a00a2013c02f004d039e2aa897a81cb040443740b38322308a041c3731fed0036040800c80a30dcc80e404985c6262a022c3951b1d00a60ca8120804f00a44d940178d92139a00ac7170e3100360418d9c800b00340228027002e245c68384db055601647678055002a015c0248005007e0f942d685af1bf6394c7648eed04620f642e789a1080a521c3ef96670e6204fc742404f9f020a5a022c00d000a0f9448b96071eb9009e00b800d0b0e3b9a00bc277001b155c0068017004e0aac02c80550d1a1a642d685af1536341cb04897912de25c42f98ef0804f009c00685ad0b5e229c4528893112e0114351946f0d7a17cc28995d4804f005c006806b00d201b4037863b0d36019c29f81eb004d01163f082ab00b201542d685af1112229444988970be60aba013c53f0621005e2cb800d00a601642c086990d1a2a6c15580550b5a16bc2c9960912f225bc4b8894b0be62392006d26b001a005c0278026801b003402880452f920df47664051808a18ec1418051001a02cc189830b00fe4b3a059c00d00a2005c26083c70446011411981a9000a00fc7788e3f1d123b7c1ba86d9046d0146022863b05060114006863b049e0a02022d607001b00341e9926b008a18ec028828281430f041b14051801a005c027868d0c62118c0288671174e1caa028c00d008a18ec34d83d125c2589c13f4045879600360278017001a49ac013c2d30d1a18c4a42872a801b18ec0138283001a009c022926b009e18c423186710e560f541d483a30a9e05da022c00d002e013c346863124d6118c338872b07761c72013c04f002e1c0c318800d004e19c42318045061608fc16c822902523b3c5048314808b1c0c318800d009e005c013867108c60f82013c68d0c623cec395400d801a18ec1418419002e013c34686990b5a16bc013824b0c2e110421a96590a0e11cc0f74027ab8a00360069109088203da006c27d078e0ed410a8419002e001401f84a11c0a20940064017802e0f4c022801701ca05e40a7810703561304089805101425a1417782231d9e001401f866f077e58c41618e271d1a3ad4af98027045e3c4a050c66f0165011608380e502263b3c00b805102f2) (ReplayFast.packedGroup 6 0x1b1c384864f13e10de61cf942f0586180ca958474858b16042cb859b0b26109a155c72513f101164fc89f113f635bc4ff983303a2140ca3789f50d461aec65788610f5e1f74a7884fd06ca35bc4ff82c506f208044f5836913de1bcc1308051055627b432a804513ed140e4fc85031ade1ca42b845038a0653c44fd45038a0a5dc44fb8d6f13fe4dc443087af0a1a27ac2818659040227b402289fa8a1b0d94282850d0c6e5fa2286c44d1ade0a148334505a8de27d2281c36905ae27ba27fc1710042008a153c6a3054d137612b81008047008c26e433380460cca27ec023137d13ee011870e8847008c21141d78046075a076c02301d9007e011801e80b7008c02d44f9804626da1f3c02307cd05f6011817c89eb008c8d144f380464612065c023019513b6011860489d7008cb8844e980463d1226fc0231f9d125e01189b08927008c6c0435d80460d7222ac0230fa9110e01188fa8093008c02443e5804626221e2c02312fd039e01180e68763008c447439980461b9a1c1c02312e50dfe011896c86f3008c35a433f804625a2188c0232f310b1e011895c8533008c4ad41f58046124a0f6c02312a10786011894e837b008c0fa417b80462492093c02326c903460118942813f008c4a0408f80460b1a042c023127901be011893a80db008c498406b804624ba034c023125900de011803680b3008c0424057878a0aa48eb405580aa3a2c0474055908a421a029d2370af248ca01ac023099604546b940258dde1b44157402380461c7c0f040238046049c01a8299117625d44ea895f004a276c36291c527d6260c42f891b02da1ccc49f95a505c20dac1c595aa804b014c02c833f004a00d44af805501a2049c45d802300ae31a41cc89bb123646ac1958211245e0ec446e4025837a01ac03480250046239a035c069006a01ac4ed80351b0a246a035c035127d01a614c81bd00021c6c034806b00da159c03794650621009614c81ed0379008e09380351176008c2b084428047009401181e1116e05ec0f0809f00a601540de85691c8d078601a812711760d4c4ed895f123632bc00d885f127e4c840b688ff1305027e035806903c2069c01a809f06f222dc3954379813e0a64035806903c2000435b803500da01bc0d2831106e24b9c287872a813f115414c806b00d20784000837f0aa201ac14c806903c20004036806f06220de4260809e867f0f940938035053222ec0f68035024e22ec1f2833f0b465c5219fc03500d201bc24b85770532009401181bd074205ecae18356837b049c01a88ba824f00d4034806f037a125c1c184f30e360cfc13083830de601ac0348191037a0784279802528ca049c274811909f2119c38b8336870706440de84df070613a627981910a7e4f0226fc1bd07cb00d4034806f092d0cfe0c88868837b1c9c2798587004a064401184f30b0206f419f817300d600d4036806f288a186c26f811905c6162c093846707ca13ec36282d701ea176432381f10e12218c41089d5134a1cb435486a31355137e275803500b2015cab593510bda0dcc16b944b0cc10cfe27d84f309b613ac0c88574837b13ac279858b0b0213ec27a805900a601544b581bd09da0cfc26f889a837b13ac279896b0b1613ec27a81bd09d113e60c88025004613e40b944fb832213cc9e080350ab225d227cc29900a60154763835916fd13ae279855b09d50e6601a89750732257a27ac58f09e50cfe02c8055067e494a279d40109d706449e040358e5200d20dec11f125100d627983cb09e60f4427983c1037a1c8427a829900d601a427981e10002064402b805300aa13ac01a836b05a651944a388cb12160e54905403580d601a402a81e10322014c1e9803489eb01ac03484f3034e0782279c4f30532008c01284f502ea01a4035806d00de0c441d0800f2e2913ce14c84f5004600940ba857709e513d6a008729001e0a62279c1ed08862f02278c36521a106f639284f1053206f4278892100a64754471872113ce259c45f928309ea270427989de89eb0094011865505ae05d2279c8610f5e218c41496f3008a26b44ac890289e31c94390882f13cd13be35d97de89bf016402984df03263fca276c05300aa2a92275c05700a65eba274c055116242321ccc3ff13750a6644f82990e4a229a14cc89f05320e6444b84e9115a13ac0b69063111513ae274888285330a64a0093c08887149422a42998e520a6443a84e9115a0e6444b9371110e229435188610fba1ebc43188290d8601ac034806d00de220c44084430aca222c868932706ca191410b889312b20804022887688872294448806b00b2015403788890a62145c1ff89930dbe0ca486f439989d222b432a8883114a16e4351888924de05b4445429989d222b402c80570e52224414c88970bd619542f888a50b721a8c440888929c2542497742998e5213a4456937110c61fac3cf864903220094011805302e64f0409389270a7e0e0c23d8887062608040578399088611dc316866907020a641b085cf1fd513a6390889e89cf1b2c4f244dd820a3eec0b944d98d821db226bc0011475134e94a86fa86671adc4a8823a82370e1c3268b4506661f0c08d879f2f0a0702268d5a1284a2e32221c64f015e110a118c0af0ca652c41188298897313445f984d317a24cd451380010972217c99093191632))))) (q (q (q (ReplayFast.packedGroup 6 0x11488882f108d6404a178cd2308760b5a00cd091003203c40e34019a122011484e911102ee03c4809814306160062078c0f90736247200cc177089a200486590b11f32428c1168089051a07545338f1d04021e943d08577133e0e6c12e8305257e0c3c3ad857301e2404c13f82f10b32136c01d90e1217e180420d80190492436c93890f0861717dc185871b0765123614690a288774bc4851828d08760802235c109038e432c23583bb217d11ae084833505ea108446292e11002113e17382fe82af5f2407c8157011a069ca32898488973bf478c81931e4d056625386f11386056219dcaa329e24aac426934b06750eae1c582e10d8e255a02dc6b707561adca30844b04c6108c08a805a8897518413f8283040e0294053806907611086225841f883e080450c8421143a534c5158b1914522894189806f09e2512a20fc421143a2864a698a2b163228a451284a1264e20a43228a21097232bc43093fb2ee21f742f8841e8843108451487251449108650c84211436002422594d3145612e4657885f0e6613fc470946f1441112ea6988c71455108621086a30971108626d84210c8a4fe45104421a9a628acae48a18883f12bc50a441d8e46013a1ffc5ef2dd217a21efd1a723a60a347f443af98523b1a1bdc92706f50876353821c873b1a94671414f8322053a08bc529022d04460a381108733112cad742ab883e0aaa1c3c6f30a3d01f60d88a4a801b01f400642ff88460e620f4c37303d10b2e1b583ae84b334ac658877919c902ce60780b28117022c12c42ad99364862032c06500890aa635d838f127253da137c37d0001096e63b872a815b0b0c056927c84b3469404590d5065247fa10dc26f0551043e087847f0221085e23981d083b307dca9b958682d301ac2344167864a5a5c3ab859482571bbc6fa411b89ee0aba081cffd2a563d6205cc04f017202ec08d84a50da205dc98d82cf001655cc08e898102050476252850b0a22149c20841038da212940bb82cf001655cc37780ff02ea023408e8689020605a208ec6d1094a05dc167800b0e3a18d431b957326360d8c18a83cb279212fc2648405250a11a208dc3a3017205dc05dc563280102e602797630e422e4cbb18b9f00021bbc368871f0ad20abc9888c8d0e420ea46a389bd18a63264365821104ae0dac1c3811b07964662027ca832f6e02e424a8297009e291c05d8a1f023a4d0452b411d82ce1a8c05c88610f561ebc3ee88b5146a07c416e83390816607c5c682ff023a047cb5540bb852e013c5238167285e080405d874f14ca34640b387070a9e076205dc12b1469013e1a6804e8173096453881d1091a02e452b844f1512136c0b386e5052e1aec2208caf148e218442f87af0fba1ccc51a80bb143e607c5c685f1085a189497b83df06ca128c10b89cf043653a205dc297088246b452340b9946a1c8454480b90402086c05d812b9502084414b8b950be217cc31240bb891a096c51a8721151202e410d84a50d8e1b4c3a78a1f017621843d787dd052e53a4ae58b8c817728d43908a8904361b1cbff8a568173096c0e883a1091a19648ea826702ca0b2c05d80b9055a0e744199599132e43a40958e42873b4acc45a425b852e1c8481d4259af6e07440b6804e83b328d4363888d052e013c3518371285e1d3c100821b14ca123432893312156047c430886503861fd43ee877d0196130c0cf8513015608ac27286db03b211ac3c3408f811e0974141827f014e081c02c40178f62047c1ff8016846f2d945174167891e2a1a080c6a3020208dc97785f102ce107211bc6a3107e4c84399823714fa513429a4237808a05b4529883d02021a8c37286bf09b64fe454885a7046e1d02080c0450d461bd428b86bf09b615dc24c849b14fa05b408086df107e1ccc9fc854f23ba113454885e114c64bdc47783651db62a7c54c80cb05a6195488b975507a90406022849b14fa126428b86bf09b60cd40808a59107e1ccc9fc854f23ba113454885e125ee0d94bd58a9e820317c408081678c8a4fec5484101866a126c53e849d093e19f40b3804502da294c35186f5115622a45158edb067213740809439073a096412d872e82cf17c4022849b14fa05b452981670de225f41be8a9105322a7c52082d926c6080220ec6a325fa1afc28b88530fea138435192fd0d7e145c20e88530fba1b7c11e88570e6a1fd445588a90842145c35f857d0a7a52a42bd44dd82da137452940df81be29bc3908a6883af05940eb454382e20122295c34d0a6606440bb445786e6115a28fc4ab05d608ea28ec00114ed146e29385290109143e28f8b690a1e2d7435f851b109a499c5b3872116da60e4384451b8a3651bc4ac8b628a37143c5ae8b690a3a2d8428b8b3b0402000455581c90a36213c5b5451b8a3614745b0850f16ba2da459d86a70a2e1afc100800115560724a2f851f96d61c945b3451d8e522d9a28dc71f16d9143e5b3850f0e4a2daa287cb670a1e1c845b6450f8a362cec28f885f0e66143a28dc51b16be25645b186450a39146e5b486bb0d4612b428f886110be1f74399854f13a6146a28fcb69195e2d6a28ed32716b5146ea378b628a1f52e4100450d814a05ea282c2b9133d140e3d7877a89fb03fc01b4427a20a44740698f2e855710a4216924a808b27b415589fd1ade27fc022884d24ce) (ReplayFast.packedGroup 6 0x109c161871305a9054e2138f2f01aa19bc8ac40ed86560c948498153225503a602e80c701d23ebc066911d01da04762aa916281db19b40d740e980ba033e067842708c6458a067c2c3080e017602e9159206a033c06a8f2f01da0a2414f82a1221a44f413c827b220244c4074912b05e6059a076d15901aa3cbcb3080cfa06645640678fae81d30f3c81a40dd8d6e0c1a060d11d03063d0a03ad40102ed007e57580af18f100360d3807503be00341e083cb03b60774060899d0e565bc4c07927d0406007a060c1dd03b60f4c0ef81a107960f041e8800d00ea000410081ab032203740608417004e5abc0eb40c1a34e486490090d72416474c4cd80c12c6a419206ed13901ba486490082f32305037620b80e903ae57c40b2872b005e089c10f8bb70da6179a045c08b147501d61e081a100ea15a41e580b787a6010203ac6d10ad255cc03a400d8782068400685692ae61b446468075823a24dc2f2400d933a069c1e580ed07820a940ef872b07a2068400686910da64b840ab80f900d601d426080350a12001c2f2928480eb02dc262846c801b03b425282cf0bca068428581df0e560bbc1e883c10796136c1e98191023a03740068317098201d208dc2e5174103b625683d1079606840b580ed09f2046c97084e90d2211449e5850a8237077c39580ed09f20f2c1e983c10342076c0ee81570a4e1424495843111ed03b60d084ad01da0f942858549098238ca076c3cb07a2081cad6401f847e007a03ad0ef247248448f58327027e01d2074c71f1632105a071c50f20fe2e62006c23f22724acc27c800d2ff5036606c80ed18c1036608d8c6318be1aec35180d928b6311a06ccc5d02c20364071816d183d038e51b836b18ba317c154830f16a1036656c80d9183e046c6318835146d036656c8c5d01b2311c08d8c630dee53645a8865908ad036656c80e918ba05840718c4f01b230e42568a3703920db45dd82cf285e30b435c884316a105863908c6281d3036461c854f2f3630b4631898f18bd03660768c6101d2046c6318a370d8a244c48a8c5f0d46145c0de94570af6517c3ee8c870986036436d86df15b210ac11e800105de5af208dc72118b903b63928c5c81d3313c071c72918b90346331824e812f06040d4401da7ba038c18980c2800f26543948721003a001c37980cb012e56cc1b083fc80db0d241a38058803b1c84171826125ce007400386f3285e0e849b486670cd21ca41dd8381063244e4b9c96cf0a120cfcaf4402798763efc1458fcc803b0d2417183190cce1bcc1a08050800f10f4171800725c2058418f824900b203a407697f2800f007421e82e30d6e1bcc0ad8027098201b402c81f501d603a41e184c50536046caf2942f20423dcc91391630306001a036c2e302b61adc379806d0c8209b413580d103fd091e12882be83ff0454262849681a310f41fd954e80db0b8c07c801d0de60d1c18c838103fe026c0368174804f091c221401d85c61adc379971d07424b9c0eb864104da00740ad84c5004e53fc1fd843d0a625b842c28ebc803b0e8421e82e30d6e4b8418f8161049201640fa801d01d614c478580d0848f09341234107a452041a109c4b90002084c599836d21a22be2109c533163205da0fed1f903063d320f1c5f1054d07862f982a6838f0b3c40083328387002c02241bd90a62184a2941ab8002108209cc27108fe1f62050c1ab17650226052837e80f72b1c5538acf0eee2aea020c0412fe6098413f807b00fe081c0fe97c9011227841d0926d0d121a74af14089afe6023413081df01124c6c01180a0811304e49e9407bafe6098413f808d078257c4a32926d2a8e1a2434e82eb00de4c3401b83ef20b25c2c2ed8663140d010613080410772519474b827e8083098413f97f3037a057c28981c3011a5cb41e095f128ca49b40ab8b4112c61a74175806f0b420d7401b89e10112191c9e58001097a5594027841f0402501c4da8955008201ec39093050afa0864943404180823d1c14582911f8106f612581bc81130b8c17482eb04c20d7cb96827f13c20d7430192f1038d001e8d891eb1ee60224116900127e6001a0e3c62f0911057609983b70e0a060c7e48f3f1e363c047b48f36800f43bc7b9924522c6495c09e8006827305c40f08541096501eeb17835280a75e349364049806e03e4274402180a644f200cc01904ea05b400c936f02da37f400c952b00f500660b8816f003257c401b802124d900661df8019009242c4178901306be3e6486581c708420be40f19094803301247cc90b1019a0d840b683c1259e424409c844d04fe500400c815d042615dc0054049809242c47cc88c50b120e7c1dc91392122428c0e3828d0401012685883c1212205c40b780490d1e25641778f99019a0e7c18580a705ae614417f92f1103a081c85190bf20460a342718ddb21e21b6487584c502b607cc4da430ba19642c478e82870306022489c90a285e30f04848427582da05c41cf80c480f75194af8847500f609d20f1d44b040244e4246415d903a42fc96795eb010201fc875940b04160c840f190a302ba0a342e68ddb0db2185c8784213903a42fc11c8dfd05de4b3caf5807f21d6502c105832103c6428c0ae828d03aa17343d287990ffe084ca96833921e2148cb01840321cd006600c826105065bec8488f992162)) (q (ReplayFast.packedGroup 6 0x15dc19f83ad068d0cfe19f885f06860d0216dcb0105b6213493394d906cf104c68742db849e0b6ca5c84b886bf0c94a664347864a5334033970900150d0ea17824f09720db453543418e664c8412792f716ea340c9fc8cf2867f2c0419f8d0e8387093c68781c3190a0dac1d58c3e83870004127834110be1ccc0e143419a1e576ca178b82867f538461f42db849e070ea3789591a050556390872305b61b3cab981c305b655cc36783530e4607440cd81e515d60b8419f95d102aa4fe458f864509a22b2435b8374867f0d4c1a08044845f08bc02242db86a61c8c377833f0da2574438e81c3008a002c15782db068307945858aeb0d460dac95583550c4608ba0e1c3e703850cfe39181d1067e0c941f381c30e390cfe1a981e50d461b9419f819b15ee2c2c5938aff15d60b840b0433f95fe2bdc28b8b2711de056458f42ab86d60112063c3eb018e0aac92a401783b2066c0f28195035e005c949432b87260652192c691063f0e8ca6b420fa34a083c8d341378d6604da00bc2110c9a005a17dc49b275a202c3fa82a72a3e1d2c17d4319995e31e2080cd5302022a8a18bc3c109825b84262815708dd0c4e78f81991e090c2e0c182e1039d0c1ea378d0081d349ac074425ba4d6096a180d26b16a50966935825885ff49ac18042f9a4d6268a179d26b307d0bc6935964885ab49ac62842bfa4d60d9a122d26b04890aa6935972e854749ac5f542a1a4d637fa14fd26b21f10a4e9358aee851749ac909427ba4d62a5a13cd26b306109d6935958084e349ac581426da4d62bea135d26b156d09969358ade84a349ac550424fa4d63432126d26b166509269358d46847f49ac51f421fa4d6298210dd26b1539084e9358c10840f49ac60041ffa4d62cda0fdd26b193907de9358b2883cf49ac5cb41e5a4d62cba0ecd26b1a11073e9358c6a838b49ac6ab41afa4d633920cad26b1755064e9358d6a830749ac658417da4d634aa0bcd26b1599051e9358b2281fb141476340c7885610b48b240b5aa560a8cbd640b1a7ca155429f931b124e15c438b830d0046535a055c99f18b50286297852d0109021e0bc96b281072b24025c959163d00162ac85610abe0014025808324d6012c2b080050abe111c0d7853903ca2de459b4083961a0764588404ba4d615842ac800515e606bc57d4005809615842ac80050512162c2c785870aaa15dc041850120ea03fc4c08f6b02ea53e471580fd010e051c24280b4810715842ac8177000a162c2c785870aaa020c1cf8b7e810705dc26d952b2a9653e443680c701f23d8405883af1ed63b1c7758265078e06542148c3720521c2c11c8c6680bf552c5bf404b8ab215842aa858f0b16012c0bb8005073e2dfca9580828097140483a80ff1302172c7b594f908e202aa002d26b0ab215842aa858f282e051c02f858b0abe05dc0258501130241d400285cb1ed63b1c238836516e22dec5be8c7f1679012e2ac856102ee15542c79417028e017c2af8b7f08b60e145de804b075e02340a0817d01420db45a38bc5167d028693580a1171634fc9a0417da4d62dec1b68b3c82830eec0be404ba4d615842ac81770b1e1554a0b8b7f06be2ef422d8147124e017c2c585870abe136c2bb8d2301f238747ad8175010e060c8ae90910852050402586b7053a2ea45b88b7b16fa02d40e785210ea1012e2b085591a46163c2aa9417028e05dc5bf845b03063cb401c858722ba42440a0858b177a3d6c70e804b09b615dc9649129077e192c11c8f388307064c71a405f8b1e15542b08559282e017c0a3cfad02ee02ac5bf845b0302060c7c28d231e0502ae4c081e680bf02ac057858b0b1e161c2aa85610ab2136c2bb8147038a065c0c9805f14e6439c91881771b8e41d41d7405f8aaa15842c785870ab243ac02f8176828f455c8ae8a73028e05048148981212107d643081930831079e83a8ebe83cb49ac2b08b3283b349ac587898f195e0db442f8ac10e6625640ded46f160d06be2af85610dee06bc98c880f10ae52e4a3781bd12b22afc6578212837b158457a8caf164106be57e84470a72203c42b94b928de2b3c0d0c959164905662a7815882cf0034a4940fb81f65b9411d416189361afc2d4867f0e95018603090851f42066489041538016072489841378fba1eacc0f971b043904d61b68044823b50041df858700b503b61cf83730c0500c609a813700fe00cc018821f07fd03a6c1f8d6a81c31bec37e86750cee188c1a18354819f0b841c480ce81ab0d3c3d6840a819f126c314853509364c52066c6451515009e01383de8193135c0cd40619caa064c0f3405fa676260407f8479075d017602e80c901c2389407696611f5e033488e8279220209ec067910d0c6a03a48b3806100be11848a385b701aa07ec3c987cf07d20f5c1ec91510862178c20840d5a2620bcc1e7912a819f047407480c9019e3ebc066911d04f244040f29167018e054c89e829301aa10c421b915103b2451a0a9c0cf1f5e03341ed411d819e3ebc066911d023a0a4c1df913c823b033c7d780cd223a032413c80e922ce44042ca87970f1604740fb9146823b118406440ed819e3ebc06682c3223903860678faf019a44740648e250435035619280ed2256093402c40c9823a054c0928f2f019203548ac84271c4a03840b09765080d058679780c91c4a) (q (ReplayFast.packedGroup 6 0x64c0d7864f005e07940cd92a310ca1df400b95c304920e5c10d81c9033a02a40764053802e570c1248085032600bc0cd86c7035e07940298842810b02140c1802f0336005cae182490da2158ca3c819503ca06bc3df821a810b00bc0f280170da2158ca3c819503360e4c1d194c7035d00be10d8001005e064c0b6803185e60d4a017c6f1002e12b435b856502da1b44bb1831503060c2c15c819504ea05ac17292d70f8620a4017865b12ed00be0ca81cf002e4a4c988821109ce469c1fc97ec802f073c00b802f0325005e0ec809f02fa005c3cd8194802f00c400b81e5285e021204fc031002e05b40f240858002086a018c02f01d20d4a017c01703ca07641d48723049200bcab9856706a60bfc0be81af0d9a5ef46b3880b07f21f74b1d8b8d0be2084c97786a512b20712017c01703ca1c8c49b81d905fe4a4c0d7817d09360a8c42440178322005c0c1808506a5005e04f81930e46005c05a835e802f064400b81950726027c0c981d9023e196c0ca8325032206bc01880af016e3e6c0628a6d005e0ffa05bc1910e36505c7c9409f872e07641a9809f042611643d7886104dd027e04f8353285e0bca04fc1d9032a1b34a6e88650efa0e5c08f809f033d02d6a17800b043502160cd81e5069a07640748085032a095c428809f815e06ba042c389023e004c46980a9041a067c2818d4480a7072410d401f8336007c1c9941700a5007e3918b93003e2dda029c7232ae6014c0cd8085003e2ddc99c8cde810b33445c98fb91a79014e95889b92a6209fa00fd573003e1c7402986d1010a180c46982c32a565f62042c19b06a6051400b8eb30d46531c1a98ba30a1e2e04170940102c22e2200fc6370cbe02d400f92e7010a48647f480af032a2d0c1b68200810b007c31b92e70192197c391839303622d0c100836d016e054a00fc0b50cbe0214287801f028a3fa2042c0b50cbe051490c8fe9015e06541b58200808744c47f18197243100b6368871d0c6e55cc39186ef005a010c20284b125d2021405c92e706c602fc8eb40858dde1b4438e86370086129428580ff011a05cc49b97468087129428d852907aa09fc1588e94805b1b4438e95732f5a010c042802f005a0b3436886ef094a146cbb392e9082210d475c86b7055e0c2440d40858da21c74bd682cd0086197c31b86ef025a021404f84a50a1603fc0b995f11db1027e368871d0a365eb2042c6d10e3a5eb40218635040604bc294809f059a0b4404281f3279613f4288412f813e1b44ab9850b2ece03fc974803708124b2ca03412daf5a5f0c04284a50a4e1ecc204833300020052050c5670249005616983bf07a6022c39180a12be2075c0b2802f025a01ac24984a907da0b4418f835d025e1a2432d958f082a0054afb95e2825b0efc05081d7011615a4bb197c3062e0212050c08b01860f4c2b483bf2ec65cf40968f352f861ac43688937094a021429383f3062e141c94297472b1d022e1698d3905a60494050830105860f3c1df95f129ae2954120935126b2022a18bc4a508120e620e3d05f2d660bd40d441b98372505a0d8c32b039d04be5d295fe8243003406140b39006071a04ac0b302420dd203cc1b1012a0c5c09780792afd0c5e07f8094836306c404a42b583224f945bf426fa9de0d4a136c26f0435000e263800283c307441368aff16162c9c0f08b1e84d30f4c0d38040827f04fc06185a12aca1e741d083cb0866075c0b295f1005e124a09fc3170b420f4c1e88ed50002559421c8433027e12d41cc83cb089e4b8209fc2b504d104ee09f813b20a90dd60a78aa883ff069ca00414184da07fa028c05114aa51940468d2302810d9e32097da868f0b3c3e382d684db1c840f24229894e0b3c25d41e3885e5f72008caf704da1c8457e8011008905562a6804482030e9c32f815480232be457b870715a600440808aad23aa54ac02841018d461aec998839510be530c399864529722bd44ac8abe81cb1ccca5c804481c34c84399981d2759037e98c80d5a5f20382067cbc10187037c024c2290e52013c0f180c30202064455182d31aa61a8c26d842501221bac5208107023e033c06a8a7d08421bc41be946101ca0eec1d982d908a6114402440e581ca15cc86b4137826e29021a1c28328c2029402441e3845202440f18201071e1b14328931310be030c17c834f08420df41698733054e0d06a3780d900362a32153c97d28da0824ad4860d07e2098c27a84de83c7030c17c809103c6030c52191c5024a0c3c111422983c6030c09241e38452030e96281e3008a024437580c3054e1b34390835314ee1a8c06742a783c65fba061c0c3060a0802061c41d01861c8452e40c383c602441538045015e15dc1c6828909b61c841a9851728021c6c1a082b30186153c7f343418512505c7f242a783c601140488721113222749538a7683c71c8452e8723009e4b141538a9306a6145c4778a8b126e4fec0f18a76854f0ea4391804f258a55cc2b3835314ee1afc28b82a7308a359a19fc01b1475043697b94250739024652680910e42294a048ca4f1afa0434210885f0e6621843ee833f0121043642f87331b062564086409194924fec2f88090867f51bc6c142db814e0162127d7eb1545070e535824f0826070a127c353049e1ca414b424f9602093c16d8c85106a0d9a16dc2db1706) (ReplayFast.packedGroup 6 0x12e00292a90011011e02380048033006457f805f008a2bac002800906d6012a02fc0050012006457f805f166249bc35586a90105017e00c8045001214cca3483a306a6002cab9802503c1012e06a9624805f00946514019824a11cc01780c306a6012c00286a3001200640f7404b801200140258c8280330d4c004800506d60064025c2fb18f100be0929469001214cc0008025005d0066000800506d629546414013804a3562004c06b0032012c10b8085002600640258009280251a4005804e8013012c0348019000a0d4c351806b0012025c64c404b80d200141a986a300d60024025808100be320c04bc2e10712611c061405f8096002408f83530a2e004c2a7808500d6064499d940100321c6c87582b3027e017a042c0190249020602581910026500400c806b0ae6004c025819109fe0c7a025c01328020064040816d008a002c114832500950206040800500d2004c1a986a315d624dc659944906310206035834d01860024170834d002601a400c800506a61a8c1b58125287224dc080814480d301a40128013280200143228353001205b42b38ca3003638c2034c019024a01ac0028645004a34040048b1f023e004c99d9401060a06e466c8b9b072602bc38d8f9280270064092806b19e20d4c00c8d170a2e0014351800900d20214429884d0fba4a7419e8bf128d230cc1d380132ae63494086808080270d4c00280191a2e1a8c0358cf1001201a404288530fba213494e833d17e251a461983a7191e0f3419a87af06fa0b0c00988d307aa08340d68d45161501a600280a1191e0c941d183e700d10066002801900121c8c696809716165384012885f2fc2347a04bc0190aee01ac05240198152025c391816d0a96001400c8b310466217c01284ff0e662c7c97b836506da535c08e8ac88033002403580970e4602d4685811f02da152c99d8373003102d6004800500d6538442f8733016a009418340b58012025c1cb811f02da152c035933b21aa01ac04b816d2676152c1ac80188153025c391816d06a601ac004804514d2297408f8a9f072e538443088650f5e1df4205841f285e0804057819e812f15dc03580cf00121c8c12f848306a60014054801b29c2217c01280968153002400283530d4601ac65982e10186611c0128e30814b2f0453b409f8f5a1ebc93d886110b6189c505406b80d60294585809f001202a453b80b50da21c8c1d1800b287e55cca3c8d25044e52ac5c440b580120d4c360800500d602a45f88a7706da02945858d2d072e530404240a980d60294585809f094a00141b882cf0e9e0b8ca1786b90da234945c48d2d06a6537445989591a3d029604f806b14aa147200bc3a9001a005a04fc06b191e027c050c00506d629da04fc06b010a213494e8a7700d6323c002836b013e002461994bd2ec62c2a04fc06b037d025ebf08ca280d7570c05d8124801301ac6248009033501ae0358c48810b001497b8081804a347a038c025163d01be0028645004a34d2035c19b02da030c035857706ad01ae26b837d000a05b40618c2106d6153c050922680d32fc41b68a7680a7025c82f404b96620014a17823510be1ccca37804a80630dcc1bc402f800a033420f8a6914ba1aac53b95df000900b629c9625088e3302012c6b325020fdc0128959005e080c037854f0aaa00b425584a900d201ac21180a508d20fd4141837300a500b69fd83f7005e1acc26a806f0aaa4a047538031005e01bc2aa93fb07ee1acc26a92811d4e080c040802d00e1020631e82b900d501c6017806f0aaa4fec0128ded18fa0fdc940812b07c101be940820308aa3752029c2bb018500be4ac8a0d2502080c9fd824b07ee1acc017855508aa133c0ad82db01cd00be9fd928104961864101802512b20fdc07c806b005e176c08c835d18fa0a2c061816907c2002c13e8ea280631b3c092402fa502080c1fb84f303a605a2016c65b0249009694093fb04960fdc3598025005a08143a786191d4e35e421f951d092602340b4402d804a129494093fb04960fdc359802d09aa00bc3698a0d0c3100be1fb84a50d6600b426a93590de64feca0a8387047601c404082e92e26176c1ae402d8de6129494093fb04960fdc35985270a523a9c02c86d3047601bcadb80a706b65fca012d405024a4fec94086b307ee00940168ea70a260a2c1a985f1000a2e7c26c819a805b1294a1a84d506021bbc36880fa804b00b4a02928127f6092c1fb86b30c32349c1848025024900b6a028159024a2e7c0bb40178ad200b2002c21b0062014c0c981cf002e06bc04281e5005e1b4400283890726060c0ca835f09f6002a017c02f02fa001447f88110efe09240e4819d015202bc0098194810b005c0d786d1005e05f40009763039e13ec0ca818304ea095c0f14053800a1c1c0924031805e05f40e7803107420ea40c1845d032500c610d81cf000a09240f281c90062060c1cf83a3032a064c3638843035d00c610d8005049207940e4802f02fa073c1a6845d03260e9c12c8194800b1c8c0c9835305e61c8c0c98005006207941cb81ce806300141c2821b0e46064c1368001039e5c241ca8194800b086c0e78723032609bc43087dd0f5e218c4148017000a0d4ca0284a50a4a07140188213285e1d3c0ca96f3252500c6c0f840b2fe20aa2017c085032600c40298195010a)))) (q (q (ReplayFast.packedGroup 6 0x2b3c00e86ab00a24bf442987ab004a2b840258acf003a2cd409a821c80a3007432281591649011e0258025159e2b8400e8365008a52e442987ab008e07c410e8b34808f00740258025159e2b841b98af106ca1aac2698ab9013e0094570801d06e62bc41b2804b159e1aac2698ab904ba0f2472e802515c200741b98af106ca012c56786ab09a62ae4a9583228023009400e8b1100220dcc0238af0802300940258ae1166a094c0128acf027e2c4400e86ab03a200442b88069107e607c2f893fb164a17cc595833d012e2c14040847b00a101a60128acf01ca0072028c13f03a200740128acf0d56230446185f127f62c9432285f30bfe17f4070806f165620fc26180970da602ecb1b8081064247ac23180be809701c4012801d00962bc459a82530d4602dc42987dd00a20094038804b15e201a41718ae100f6535a05bc01d28de068203dc1eb06e205c4012942f15722cd400e811506c2256414c8277164a025c4098b2a80d30094038804b15e200161b8800480a30dc4003813f066a0eec36e805128b9012e00e802500e22cd4351825315c20b8409f804506d653c4269884d15724d2c94e804b162218741aa838504aa02e41be831a809700740228025166a0daca78884d253a0d34378804b04b60d441c2813880971bc404f81d1003a009459a94f110a61f7435185f10eda1b749778513066a2c141bd8105022a5474af29196808f01140258010804b009402384a7008a1134a00854f001e524c062806593c60ec2031c0b712f9011e0328047004a0074034801d15ca2b54a178aaf2662217c39992f700c5019600e806502aa2b52032c04701be0072023c01d05560d94012801d008e2b9456a8b0d285e001c09f8aaf2662217c3998065161203740de4065803a50bc557933105c622cc031c959160d011e3838253008e4c8c0084047a8b60072012c01d004a1aac03186fb109a499c0238011131e04a49a04063803a04d4012404780c600940238ad50022007409a90d080c7018c133811e80c700740128045297221349338011268232bc2dd4047803a009402294b9109a499c0924025803a0094553804715822aec998885f0e6651bc0ac8ac4808f00943838221003a1c1c031885f0e6651bc56293fb0be202dc03d4025804a00740188064804b12e400e898f00210076023813f069a09940a0801d02f209e401280d5028e03749fd8d1503ed035600e8179004a0d3413c826502a621843ee88631052093409f86a52de607dc04b874f010209c404285f125de074200ec26502a621843ee87af049a04fc0a082dd0d4e0ce4c0f85f127f602140a381d10be60cf40fb8271012e0354040820d003a2ffc076839504d5054e0a081258d8e5e9c00840518be20492002c051000905261a38004828b0a9c0024025804a0012003c007000903460688004803b0074002413f85a6001209cc40d0009003e0078004825f23dc002412da04a0012095d0e3000904964158004823f0ef4002411da712001208cc38100090436a188004821313b40024101a27e001207dd117000903a645a800481cf411c00240dda886001206ad7390009033ec078004819b0c3c00240c985b20012062d5b5000902fe9e380048177209c00240b9a7da001205bc607000902d63058004815b182400240a98cd20012052c667000902863318004813f196400240978caa001204ac4910009021639480048107122c00240818ce2001203cc6a30d5612e2038c721000901be0709346802708f4009406b8716027a018c6f30061017e0a78094808f0a4c0a0402f86e609a2016c191027100961b88006803f01e477440198292177a00bc37d0159004e21681f8801303746d54005800a006400f8013109a4d2c0da8008800b002400f800506a653c4426934b11fe297400f8005004a0d4ca7888570ee61cd4426934b07461c8c19280170012011c29b81c9270e12640c5818d0afa11ec1678109013a144c00595730e3a00b440d958f099255a2012c009005e0092023c0050012007c03780b91bc61bf200fc01f005f00242958016803f007c0178a4d06ca0e8caf886ef002e0644004853300620c7c10082eb008e05d4549809b0cb60a12023c0170322066c1c985cd0422089c107402f803e006454f401f805e00141b683650de6006400b81910062011c60987230746002c00f404784c2005c00481910a66519498d83bf07760d0a017c009004b00bc426934b297d006600b819103361b1c1cb80090892001200bc047002e000452a8018802f005c52e40198032005c63c40198032002400283530d46085469c4017802e0014391805f06a62ebc5988caf10be0094399946f163d017e00b8009000a017c5758025163e1914354822e80bf017c002800906a632bc42f873326421a8c01782cb067d00be017800480bf1c8c659806b00e2004c9bc805e80e352ec002406b8e4615dc1ab8a9e80bf1c8c162852518da2d145d682c300be0df402d405f8e46121a009c00525ee004a00cc723002f0064023812500be5d8c00b837d0911017e02381250032001400b836506e60df41a980010d4602442698a3a805f51bc017404b888e0dac06a8538808f012c023805e80d34344008405f800a002437d884d269623fc008404b80be21340258b31000a01a41558aea80d30014a3481351591017e002946f00e1) (q (ReplayFast.packedGroup 6 0x10c7fe4003827e00140018001006600c4042800b00825fcca9580e92272001ca008d22800f002c00f80010022001c7d7902b00ba4474886803b051a08b40ea91630f52118c8ac801328465584895814d22bd004e0218ffd21260eecb5981c706522ce2003c01100a6500483a4003810a001c0388033000a0984379813f01d2043400183c10082524ca6b95f10ae202c4226816f2a8e0464044400384c200142108071000e00c410080e922721bcc019810d2a56008c09f89e90022013c013802f00323ebc7cf8fa31f3a15c42b982f509b63de49ac80031a823eac19480131f62028416b40198402001421081cb00320ce412888a1049e2a8c4518a5f00f2218c10c879f11fa2104118821108fa2a5414a8097088a0a1200cc1cb039a08fc517887f10fa28f452080790ca60864a6c886310c21e7c3f587dd003223f40914019aa0a00643d2851908fa1b6c2fc8476805f0014210804f00e2001c008803304c200c44f48201027e03a489c810d2a56008c013834d0c423f0c7d08fd71f6a3f4448f81cd039615c42b9828f05821e8c3ca836f00f200bc43e8a3d14824c0c28c822a805f001403c828f08420984108802f152a025c16b402f839a0b043d281cb005e00fc54c8097060500fe36081cd21f648142f8814b01ce2252017c88514c64c0c28c90fa804f02bc5178a6314be0ce4a6c81f500ed008e003803101d244e41dd803304c20434a95813f00620804a6b95f1004e07a404682eb004602c41f7810106b9001e0388033074200bc04581d702ca535caf883d50d1207a41f785c701420d72002c00502de150c347817114aa0044130837725ce0efc038942f05c61adc17786f301ea0f0446285d903120a644c09139006e05240428007021a0344a958da31cbe376401f853f001e0a7414d8201009e031c099813123ce4c0c0578884807f00447ba8db30982021c284803f07ba12da022c08d04c209cc1cd80151002137a019c37d0065010e3f28e6480670dcc00a4029804a07740ed813f002a0df471992e109f21a741738029294604bc0bd8435024e0f8a014c01506fa009400a92e10d221adc0ff845e804b00541be802500520bb497082e7133d00a6012801506fa4d240868263005203ac036880109d100a600a837d027e5eb408680bf0412098c012949326925184040807107a20f0402f861709d20ab401989770ae5009600a813f06fa03c2004c63f0011007600a837d027e0a0c04e818f031a050c47a810f01ae0af43ae4015804a0f0401283cb004a0074022802507a600544938043005222e4b9684748087009400a8801216a05dc4938a7501fe02f4256842306220b1c02382c502cd00a6014801d057e00a400e80150022010c7f480af0091010e014801d004a0f441e997c9002a010c8598f9b0522012605c82d4808700440cc813b1f0e3f347eb818505ea03cc193900106264b3416289e10f6a057c3ac81111ffd00a601280150022461c0149219219a06647f1402988ca009600e8049002a012c04f941700e20094014801d0022010c17882bf10d60b52025c01d009200940148015124e00740088043027e0c3407882c9010a09ec0e4913d18b654ac73240438022010cc0d952b01f2316a023d7ad008e0a1a012c025003a0126042800a804b0efc0148015003a0044024839b017a54ac82f8e09035200ec0c083bb213a393cb5981c71c0a0b142318239004a37648ac82bf08fa4c0a024c3bf005200740248c5a804b009410340498052005407840479aa2082a016c177124e1a1c347854101f900a60148015216a007409f8085001600b496780f9030e01fc1bd885d0502082c05084cb280d00b600a802d282e00541da813f005242d44938323013e033c09c80810b820c8406e9328805b012400e808500160ed40148015002202e402381a9039205fc016802503ce0e342254049803a02140058071076a04fc00a8801002203fc03e837b084604740529561029e008401282a0808f39940894029802a09f4a9580bd0736027400883c7076a018415a8011020606a47d982f71cca065c0148f9a808b163c005402d83f600960388015003a0094355802d05be164497a402d8022327ca8094e1183900960088bc9106a300a00ec0150022024421082df005a01c401286ab06d20074121833a803b29e400e8a7c805b01c40488421002a0094008802d10320802016c421002a00440488025048604fc55186ab0de2024416f8011020e29041a786c106721eb441f832d0dba032410685f108a60d9c200812c803b0e442774015800200540d5836500e2007410083a50122012406782f9148608340228853109a1eac3d79267005a29046578a3c805b1aac16f8c9715461b0419c8331005a0bf2022d4b705f1007617c80910512105c418937d10ce21643e0824f25ee5ecc09b8a90802b011400080150039011600081ab01220da4012c07105f10076038801d004a500200ec001012200740d54025800202440d580c30ad2159400ec01d14c608dc10f401d8242024416f8191003a354c01283d5066a03dc11f838b0d8e01ac1978bff225a470409e822d0ba500961d2823f04021b1c2c1401d803a29f42239489296d00768688b65146500460428071004a2b840258acf008e004400e86ab004a01141b680e915e2134c93e8ab88023012c012801103e2) (ReplayFast.packedGroup 5 0x14a9580151002024c0f686b705de02147028073063a04fc00d81c9223a08e401b8289004e01740858389072e0154ae78c89296a4aca013c13f00224474002952b0e16040c899908701a60134013403780420044002952b0006017c08940218006558403e82c90136026401b8003124e021409f811d0036046402f8020806f0ed400180ff0155009604280151c6618fc32080c904c600cc01284f907a200a497084e90d3a2e9201ac50f176215345aa400980120a0a018c3bb09d100be0198282804705746d18133004607f403b40239b7e397c1a287b92d5246a486e91d91a923fba00ec03509d5002e00a82ef0022006c09f800f03920f540058927100242d41cd80f93036260401b8d911c9e36fc84e809b00721304068802e803701c414b829f0036327c00e8c8b002a04fc63a90d1264e0d94322814522f5007600a84a7089a50042a7800f018a07fca49806480370a5c14f836b004611cc220940129e221349a5929d003618743c1401b852e0a7c1b58473088253c442b8773109a4a749a59401184e0a24632803100360b8468e8355088e095429d84a3003900c647f8c4480470a5c14f836b0022249c0bb844d02b2008ca50917a805f021c6d94027827e009ca07910f078e3c92013d6bd281e444c193908280470a5c14f87e90192038a00fc011002602cc0468093201500661e884e8802f0f1c62d401380e2004c00182f88027004c00c801f004e005404886b714f600440068117005e0e9401183ab06ca023c00b86948047009c00c82190e0e008cbd38a428047008c00a402f8032024400a813f040260ac42f8033028a1ccc1a04027803e006410c8027084250bc10086511769009e00f80190432332a00fc003003e006404882230aca0054048813f003200cca3083c5005e00c40a2803b0036009c51c403b80322a544c88a8c80630334207402f895a1bc435b80970da652d41f282e702d603244bb40278122006400d801513225f9c06c401f8032004400f8003002a48a410c870d0047217c399895928de036200fc01f0006024200fc019003629e400c80cd2f8e080200cc0710006005400f8a9900c62a44a37884d2696006453e88ff14c5007e09f8033000600540a28003012217345489305309200cc93e82012742290200cc54f0026352c00995c3027e159400c844d018a00cc00189e300b6005200cc54700261594378813f003e0064bb084670066011413f8337012e133200fc0130aca04fc04180950066000c066801500da054200cc0130aca04fc09584672e2e00cc001839b014e0fcc1f6801500da13a2009c0030185002e1b08186800f02d40568058800b))) (q (ReplayFast.packedGroup 4 0x50040008c5b00e2002400281b3036e00042f28015011a00c2000c0091f2a0002004c00b001201d2005c1a3034e077c00a800d056e06940ed80b90016055c719810901460f44014400b806604fc01797ad0c7e009407c81ff06950026004808500cd00260d38801027e0054004802b0a1900260d38801002a05cc07c8018800f003c391800480030214007800503820eec042800f027e000400380c12399000607c8005027e00042f2817a800f03e40028085001e07041d2813f0002064400384ad0012130497f83c507ca046c369822500790026042800f000a070400097930706542c28495ad027e0014042800f03820e94000902100123a7c09f80050322057472f8133010a003c0e083a51b7e006c00082ef02f60f740088023006a0912004c247086a1334a368616800f0014042800f027e000400580cb0a82005c05480ef00121b540b18006802f021409f800f0016032c099800503820e946df801b00020bbc0c884cb017e44e472f815d1b4600440e180230a2a237ca074011935e036a005c4c102b60f0c6f6812d27fd00160428003002e00141da83bb00150016001801701f2606c4c08011010a003c0024017810a003c0018017004200544938027005a0eec00f4027876a005e013801100420014a958016804f000c0bb80110042) (q (ReplayFast.packedGroup 2 0x3e4240827318b5001600385e500020a940048015027e0214007801b2ab60f541a48109014601c4002800b011a3fb4b308e01013e03ec02b400b8012005409f8001010a556c1ea83490212001c152800b01f20072005c00f18b5001e0048085001e5002000c009000206ec0034001801201c400281b70366) (ReplayFast.packedGroup 1 0x980030066002400a813f00020f54aad8349010a042400d800f0146001c00286370696)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35076 : (runProg 6 (evenMask 217) (s35076,get4 s35076 0) p35076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5964 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6591 := (m.poolC false [30, 46] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 46] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h56 h64 h77 h78 h86 h91 h96 h102 h103 h106 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u117 (R u102 (R u86 Z2789 86) 102) 117)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35076 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3729,(R (R Z7031 u46 46) u47 47),(R u1 Z4 1)⟩,⟨(R u86 Z895 86),(R Z4768 u78 78),(R Z7702 u47 47),(R u86 Z895 86)⟩,⟨Z1787,Z5401,Z1787,Z1787⟩,⟨(R Z2689 u56 56),(R Z6224 u47 47),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z3992 u78 78) u91 91),Z7189,(R u68 Z172 68)⟩,⟨(R (R u86 Z1125 86) u118 118),(R Z4884 u78 78),(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨(R Z2052 u38 38),Z5554,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2930 121),Z6512,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4306,(R Z7408 u47 47),(R u65 Z427 65)⟩,⟨Z1313,(R Z5026 u124 124),Z1313,Z1313⟩,⟨Z2233,(R Z5803 u56 56),Z2233,Z2233⟩,⟨(R u128 Z3197 128),Z6726,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z664,(R Z4635 u56 56),(R Z7527 u46 46),Z664⟩,⟨(R u96 (R u86 Z1541 86) 96),(R Z5281 u56 56),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R u128 Z2483 128),Z5986,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3469,Z6892,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3780,Z7074,(R u65 Z23 65)⟩,⟨Z966,(R Z4793 u78 78),(R Z7751 u47 47),Z966⟩,⟨(R u4 Z1828 4),(R (R Z5427 u56 56) u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2724 53),(R Z6334 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z251 u22 22) u38 38),(R (R Z4037 u78 78) u124 124),Z7222,(R (R Z251 u22 22) u38 38)⟩,⟨Z1163,(R (R Z4901 u78 78) u124 124),Z1163,Z1163⟩,⟨(R u57 Z2100 57),Z5572,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2946,(R Z6558 u47 47),Z2946,Z2946⟩⟩,⟨⟨Z514,(R Z4364 u91 91),Z7435,Z514⟩,⟨Z1340,(R Z5044 u124 124),Z1340,Z1340⟩,⟨Z2267,Z5826,Z2267,Z2267⟩,⟨(R u128 (R u96 Z3299 96) 128),Z6762,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u77 Z732 77),Z4676,(R Z7594 u47 47),(R u77 Z732 77)⟩,⟨(R u96 Z1582 96),Z5302,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u128 Z2499 128),Z6058,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3545,Z6935,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3860,Z7108,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4812 u78 78) u91 91),Z7806,(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),(R Z5479 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),Z6394,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z330 u103 103),Z4117,(R Z7245 u47 47),(R Z330 u103 103)⟩,⟨(R (R (R Z1208 u22 22) u32 32) u56 56),Z4944,(R (R (R Z1208 u22 22) u32 32) u56 56),(R (R (R Z1208 u22 22) u32 32) u56 56)⟩,⟨(R u106 Z2175 106),(R (R Z5721 u56 56) u103 103),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3003 57),(R Z6620 u47 47),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4414,Z7461,(R u4 Z555 4)⟩,⟨(R Z1415 u32 32),Z5201,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u77 Z2328 77),Z5845,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3357,(R Z6825 u46 46),Z3357,Z3357⟩⟩,⟨⟨Z756,Z4704,Z7643,Z756⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5325 u91 91),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2601,Z6122,Z2601,Z2601⟩,⟨Z3593,Z6969,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3883,Z7140,(R u4 Z154 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z4857 u78 78) u103 103),(R (R Z7849 u46 46) u47 47),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u102 Z1963 102),(R Z5497 u91 91),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2857 u103 103),Z6458,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u68 Z366 68),Z4246,(R Z7274 u46 46),(R u68 Z366 68)⟩,⟨(R u57 Z1248 57),(R Z4965 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2210 u47 47),(R (R Z5744 u103 103) u124 124),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3077 u64 64),(R Z6680 u47 47),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4542 u103 103) u124 124),Z7481,(R u68 Z592 68)⟩,⟨(R u77 Z1487 77),Z5228,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2434,(R Z5865 u56 56),Z2434,Z2434⟩,⟨Z3420,Z6861,Z3420,Z3420⟩⟩,⟨⟨(R Z806 u78 78),(R Z4725 u124 124),(R Z7674 u46 46),(R Z806 u78 78)⟩,⟨(R u65 Z1700 65),Z5382,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z6176,Z2649,Z2649⟩,⟨Z3644,(R Z6997 u46 46),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3735,Z7041,(R u1 Z9 1)⟩,⟨(R u86 Z908 86),(R Z4777 u78 78),(R Z7714 u46 46),(R u86 Z908 86)⟩,⟨Z1793,Z5407,Z1793,Z1793⟩,⟨Z2698,Z6298,Z2698,Z2698⟩⟩,⟨⟨(R u1 Z176 1),(R Z4016 u78 78),Z7194,(R u1 Z176 1)⟩,⟨Z1129,(R Z4888 u78 78),Z1129,Z1129⟩,⟨(R u102 Z2067 102),Z5558,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z2934 121),(R Z6522 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z440,Z4311,Z7418,Z440⟩,⟨Z1322,Z5031,Z1322,Z1322⟩,⟨Z2237,(R Z5812 u56 56),Z2237,Z2237⟩,⟨(R (R Z3232 u47 47) u64 64),Z6733,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z674 u13 13) u46 46),Z4650,Z7572,(R (R Z674 u13 13) u46 46)⟩,⟨Z1565,(R Z5288 u56 56),Z1565,Z1565⟩,⟨Z2487,Z6006,Z2487,Z2487⟩,⟨Z3488,Z6902,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3789,(R Z7078 u46 46),(R u65 Z27 65)⟩,⟨Z970,(R Z4797 u78 78),(R Z7764 u46 46),Z970⟩,⟨(R u4 Z1836 4),(R (R Z5455 u91 91) u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2731 53),Z6350,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z281,(R Z4045 u78 78),Z7227,Z281⟩,⟨Z1174,(R Z4922 u91 91),Z1174,Z1174⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5578 u124 124),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2951 57),Z6574,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z523,(R Z4368 u91 91),(R Z7440 u46 46),Z523⟩,⟨Z1349,Z5049,Z1349,Z1349⟩,⟨(R u106 Z2272 106),(R (R Z5832 u56 56) u124 124),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z6786,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨Z736,(R Z4683 u124 124),(R Z7609 u47 47),Z736⟩,⟨(R u96 Z1589 96),(R (R Z5307 u56 56) u124 124),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6074,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3550,Z6940,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z88,Z3866,(R Z7115 u47 47),Z88⟩,⟨(R u68 Z1010 68),(R Z4820 u78 78),(R Z7819 u46 46),(R u68 Z1010 68)⟩,⟨(R u53 Z1891 53),(R (R Z5484 u56 56) u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2817 53),Z6414,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4196 u91 91),Z7252,(R u4 Z335 4)⟩,⟨(R u96 Z1216 96),(R Z4948 u56 56),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2179 106),(R Z5725 u103 103),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z3013 57),(R Z6638 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4518 u103 103),Z7466,(R u4 Z563 4)⟩,⟨(R u96 Z1432 96),(R Z5208 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2342,(R Z5849 u56 56),Z2342,Z2342⟩,⟨Z3375,Z6834,Z3375,Z3375⟩⟩,⟨⟨Z762,Z4708,Z7647,Z762⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5333,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R Z2608 u118 118),Z6132,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3599,Z6977,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3931 u103 103),Z7145,(R u68 Z160 68)⟩,⟨(R u117 Z1065 117),(R (R Z4872 u56 56) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R u102 Z1973 102) u118 118),(R (R (R Z5503 u56 56) u91 91) u124 124),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u128 Z2902 128),Z6470,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u68 Z373 68),Z4251,(R Z7280 u47 47),(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),Z4974,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2216,(R (R Z5750 u103 103) u124 124),Z2216,Z2216⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6691 u46 46) u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u77 Z639 77),(R Z4551 u103 103),Z7489,(R u77 Z639 77)⟩,⟨Z1507,(R Z5232 u124 124),Z1507,Z1507⟩,⟨Z2446,(R (R Z5870 u56 56) u124 124),Z2446,Z2446⟩,⟨Z3427,Z6869,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z845 65),(R Z4734 u78 78),(R Z7679 u47 47),(R u65 Z845 65)⟩,⟨(R Z1736 u42 42),Z5389,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2661,Z6188,Z2661,Z2661⟩,⟨Z3683,(R Z7006 u47 47),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,Z7048,(R u1 Z13 1)⟩,⟨Z935,(R Z4782 u78 78),(R (R Z7727 u46 46) u47 47),Z935⟩,⟨(R Z1814 u103 103),(R Z5413 u56 56),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2713 u124 124),Z6308,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4024 u78 78),(R Z7198 u46 46),(R u65 Z208 65)⟩,⟨Z1137,(R Z4893 u78 78),Z1137,Z1137⟩,⟨(R u102 Z2072 102),Z5564,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z2938 121),Z6536,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4344 u91 91),Z7424,(R Z464 u42 42)⟩,⟨Z1329,Z5035,Z1329,Z1329⟩,⟨Z2241,Z5816,Z2241,Z2241⟩,⟨(R Z3237 u47 47),Z6740,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z705,(R Z4661 u124 124),Z7578,Z705⟩,⟨Z1569,Z5293,Z1569,Z1569⟩,⟨Z2491,(R Z6020 u47 47),Z2491,Z2491⟩,⟨Z3495,Z6907,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,Z7086,(R u65 Z31 65)⟩,⟨(R u4 Z980 4),(R (R Z4804 u78 78) u91 91),(R Z7783 u46 46),(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),(R (R (R Z5461 u91 91) u103 103) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2742 117),Z6362,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z302,Z4096,(R Z7234 u46 46),Z302⟩,⟨Z1179,Z4930,Z1179,Z1179⟩,⟨(R u121 Z2125 121),(R Z5582 u56 56),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2979 121),(R Z6588 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z541,Z4398,(R Z7450 u47 47),Z541⟩,⟨Z1365,(R Z5053 u56 56),Z1365,Z1365⟩,⟨(R Z2293 u124 124),(R Z5836 u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3327,Z6791,Z3327,Z3327⟩⟩,⟨⟨(R u77 Z742 77),Z4690,(R (R Z7627 u46 46) u47 47),(R u77 Z742 77)⟩,⟨Z1599,(R Z5311 u124 124),Z1599,Z1599⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6090 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3577,Z6944,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3875,Z7123,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4824 u78 78),(R (R Z7827 u46 46) u47 47),(R u68 Z1016 68)⟩,⟨(R u117 Z1914 117),(R Z5489 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2821 53),Z6430,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4220,Z7259,(R u4 Z345 4)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z4952 u91 91),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R u106 Z2184 106),(R (R Z5734 u56 56) u103 103),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z3037 121),Z6654,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4528 u103 103),(R Z7471 u47 47),(R u68 Z577 68)⟩,⟨(R Z1470 u13 13),(R Z5216 u91 91),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u106 Z2380 106),(R Z5854 u124 124),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3385,(R Z6844 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z773,(R Z4714 u56 56),(R Z7656 u46 46),Z773⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5337 u124 124),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2634,Z6142,Z2634,Z2634⟩,⟨Z3620,Z6982,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3959 u56 56),(R Z7154 u46 46),(R u68 Z164 68)⟩,⟨(R u86 Z1107 86),(R Z4876 u78 78),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1984,(R Z5508 u91 91),Z1984,Z1984⟩,⟨(R Z2908 u118 118),(R Z6484 u47 47),(R Z2908 u118 118),(R Z2908 u118 118)⟩⟩,⟨⟨Z387,(R Z4271 u103 103),(R Z7288 u46 46),Z387⟩,⟨Z1294,Z4978,Z1294,Z1294⟩,⟨Z2222,(R Z5792 u56 56),Z2222,Z2222⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6702 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u77 Z645 77),Z4604,Z7502,(R u77 Z645 77)⟩,⟨(R u96 Z1527 96),(R Z5260 u103 103),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2451 u103 103),Z5958,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3452,(R Z6875 u47 47),Z3452,Z3452⟩⟩,⟨⟨Z864,(R (R Z4740 u78 78) u103 103),Z7688,Z864⟩,⟨(R u106 Z1746 106),(R Z5393 u56 56),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2666,Z6202,Z2666,Z2666⟩,⟨Z3691,Z7014,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3761,Z7069,(R u1 Z17 1)⟩,⟨Z942,(R (R Z4788 u78 78) u103 103),(R Z7738 u47 47),Z942⟩,⟨Z1818,Z5417,Z1818,Z1818⟩,⟨(R Z2717 u124 124),Z6318,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R (R Z4033 u56 56) u78 78),Z7216,(R u77 (R u65 Z218 65) 77)⟩,⟨Z1155,(R Z4897 u78 78),Z1155,Z1155⟩,⟨Z2083,(R Z5568 u56 56),Z2083,Z2083⟩,⟨(R u121 Z2942 121),Z6546,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4355 u56 56) u91 91),Z7429,(R Z487 u78 78)⟩,⟨Z1336,(R Z5039 u124 124),Z1336,Z1336⟩,⟨Z2259,(R Z5820 u124 124),Z2259,Z2259⟩,⟨(R u128 Z3246 128),Z6755,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z722,Z4668,Z7588,Z722⟩,⟨Z1573,Z5297,Z1573,Z1573⟩,⟨Z2495,Z6042,Z2495,Z2495⟩,⟨Z3501,(R Z6913 u46 46),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3840,Z7096,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4808 u78 78) u91 91),(R (R Z7791 u46 46) u47 47),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),(R Z5475 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),Z6378,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z315,(R Z4107 u56 56),Z7240,Z315⟩,⟨(R (R Z1203 u22 22) u32 32),Z4936,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u106 Z2166 106),Z5586,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2999,Z6606,Z2999,Z2999⟩⟩,⟨⟨Z546,Z4404,Z7456,Z546⟩,⟨Z1398,(R Z5193 u91 91),Z1398,Z1398⟩,⟨(R (R (R Z2319 u13 13) u46 46) u47 47),Z5841,(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R (R Z2319 u13 13) u46 46) u47 47)⟩,⟨Z3351,Z6819,Z3351,Z3351⟩⟩,⟨⟨(R u77 Z746 77),(R Z4695 u56 56),Z7637,(R u77 Z746 77)⟩,⟨(R u96 Z1638 96),(R Z5320 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2581,Z6110,Z2581,Z2581⟩,⟨Z3585,Z6962,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3879,Z7128,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z4853 u78 78) u103 103),(R Z7838 u46 46),(R u53 Z1041 53)⟩,⟨(R u102 Z1955 102),(R Z5493 u91 91),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u117 Z2836 117),Z6450,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4232,Z7265,(R u4 Z352 4)⟩,⟨(R u96 Z1228 96),(R Z4960 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2188 106),(R (R Z5739 u56 56) u103 103),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3072,Z6666,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4537 u56 56) u103 103),(R Z7476 u47 47),(R u68 Z586 68)⟩,⟨(R u77 Z1476 77),(R Z5221 u91 91),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2428,(R Z5859 u56 56),Z2428,Z2428⟩,⟨Z3413,(R Z6853 u47 47),Z3413,Z3413⟩⟩,⟨⟨(R Z784 u32 32),(R Z4719 u56 56),(R Z7664 u47 47),(R Z784 u32 32)⟩,⟨(R u1 Z1663 1),(R (R Z5369 u56 56) u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2644,(R Z6154 u46 46),Z2644,Z2644⟩,⟨Z3637,Z6990,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3987 u78 78),Z7161,(R u68 Z168 68)⟩,⟨(R u86 Z1114 86),(R (R Z4880 u78 78) u124 124),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z2003 u47 47),(R (R Z5538 u56 56) u103 103),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2921 57),Z6498,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4293,Z7402,(R u77 (R u65 Z418 65) 77)⟩,⟨Z1305,(R (R Z5009 u103 103) u124 124),Z1305,Z1305⟩,⟨Z2226,Z5796,Z2226,Z2226⟩,⟨(R Z3180 u64 64),Z6719,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R Z4612 u124 124),Z7512,(R (R u77 Z649 77) u78 78)⟩,⟨Z1533,(R (R Z5265 u103 103) u124 124),Z1533,Z1533⟩,⟨Z2472,Z5974,Z2472,Z2472⟩,⟨Z3462,Z6886,Z3462,Z3462⟩⟩,⟨⟨Z888,(R (R Z4747 u56 56) u78 78),(R Z7694 u47 47),Z888⟩,⟨Z1765,Z5397,Z1765,Z1765⟩,⟨Z2674,Z6214,Z2674,Z2674⟩,⟨Z3722,(R Z7024 u47 47),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3730,(R Z7032 u46 46),(R u1 Z5 1)⟩,⟨(R u86 Z897 86),(R (R Z4769 u78 78) u91 91),Z7703,(R u86 Z897 86)⟩,⟨Z1788,Z5402,Z1788,Z1788⟩,⟨Z2690,Z6226,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z173 68),(R Z3996 u78 78),Z7190,(R u68 Z173 68)⟩,⟨(R (R u86 Z1126 86) u118 118),(R (R Z4885 u56 56) u78 78),(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5555 u56 56),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z2931 121),Z6514,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4308,Z7411,(R u65 Z428 65)⟩,⟨Z1316,Z5027,Z1316,Z1316⟩,⟨Z2234,(R Z5804 u124 124),Z2234,Z2234⟩,⟨(R u128 Z3200 128),(R Z6727 u46 46),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z666,(R Z4636 u56 56),(R Z7536 u47 47),Z666⟩,⟨(R u86 Z1544 86),(R Z5282 u124 124),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2484,Z5990,Z2484,Z2484⟩,⟨Z3470,Z6896,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3784,Z7075,(R u65 Z24 65)⟩,⟨(R Z967 u91 91),(R Z4794 u78 78),(R Z7755 u46 46),(R Z967 u91 91)⟩,⟨(R u4 Z1831 4),(R (R Z5428 u91 91) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2725 53),(R Z6338 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R Z254 u22 22) u38 38),(R (R Z4039 u78 78) u124 124),(R Z7223 u46 46),(R (R Z254 u22 22) u38 38)⟩,⟨Z1165,(R (R Z4902 u78 78) u124 124),Z1165,Z1165⟩,⟨(R u57 Z2102 57),(R Z5573 u56 56),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2947 57),(R Z6560 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z515,(R Z4365 u91 91),Z7437,Z515⟩,⟨Z1344,Z5045,Z1344,Z1344⟩,⟨(R Z2268 u42 42),Z5827,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z6780,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u77 Z733 77),(R Z4678 u56 56),Z7599,(R u77 Z733 77)⟩,⟨(R u96 Z1583 96),(R Z5303 u56 56),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u128 Z2500 128),Z6062,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3546,Z6936,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3861,Z7109,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4815 u78 78) u103 103),Z7810,(R u68 Z1004 68)⟩,⟨Z1865,(R Z5480 u91 91),Z1865,Z1865⟩,⟨(R (R u117 Z2752 117) u118 118),Z6402,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨(R Z332 u103 103),Z4119,Z7246,(R Z332 u103 103)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z4945,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u106 Z2176 106),(R (R Z5722 u103 103) u124 124),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3010 57),Z6622,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4416,Z7462,(R u4 Z557 4)⟩,⟨(R Z1419 u32 32),(R Z5204 u56 56),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u77 Z2330 77),Z5846,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3359,(R Z6826 u47 47),Z3359,Z3359⟩⟩,⟨⟨Z758,Z4705,Z7644,Z758⟩,⟨(R u96 Z1643 96),(R Z5326 u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2602,Z6124,Z2602,Z2602⟩,⟨Z3594,Z6971,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3884,(R Z7141 u46 46),(R u4 Z155 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4858 u78 78) u103 103),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u102 Z1965 102),(R Z5498 u91 91),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u128 Z2890 128),Z6460,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u68 Z367 68),Z4248,(R Z7275 u47 47),(R u68 Z367 68)⟩,⟨(R u121 Z1268 121),(R Z4968 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2212 u47 47),(R (R (R Z5747 u56 56) u103 103) u124 124),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3078 u64 64),Z6682,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z595,(R Z4545 u103 103),(R (R Z7483 u46 46) u47 47),Z595⟩,⟨Z1495,Z5229,Z1495,Z1495⟩,⟨Z2439,(R Z5867 u124 124),Z2439,Z2439⟩,⟨Z3422,Z6863,Z3422,Z3422⟩⟩,⟨⟨Z811,(R Z4727 u124 124),(R Z7675 u47 47),Z811⟩,⟨Z1706,(R Z5386 u56 56),Z1706,Z1706⟩,⟨Z2658,Z6178,Z2658,Z2658⟩,⟨Z3645,(R Z6998 u47 47),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3737,Z7042,(R u1 Z10 1)⟩,⟨Z914,(R Z4778 u78 78),(R Z7719 u46 46),Z914⟩,⟨Z1799,(R Z5408 u56 56),Z1799,Z1799⟩,⟨Z2699,Z6302,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z202 65),(R Z4020 u78 78),Z7195,(R u65 Z202 65)⟩,⟨Z1134,(R (R Z4890 u56 56) u78 78),Z1134,Z1134⟩,⟨(R u102 Z2068 102),Z5559,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u121 Z2935 121),(R Z6524 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z452,(R Z4316 u91 91),(R Z7419 u46 46),Z452⟩,⟨Z1325,(R Z5032 u56 56),Z1325,Z1325⟩,⟨Z2238,(R Z5813 u56 56),Z2238,Z2238⟩,⟨(R Z3233 u64 64),Z6734,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z675 u13 13) u46 46),Z4652,(R Z7574 u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨Z1566,Z5290,Z1566,Z1566⟩,⟨(R u128 Z2488 128),Z6010,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3489,Z6903,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3795,(R Z7079 u47 47),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R Z4798 u78 78),Z7777,(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),(R (R Z5457 u91 91) u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2732 53),Z6354,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z289,(R Z4047 u78 78),Z7228,Z289⟩,⟨Z1176,Z4923,Z1176,Z1176⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5579,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2953 57),Z6578,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z526,(R Z4378 u103 103),(R Z7441 u47 47),Z526⟩,⟨Z1358,Z5050,Z1358,Z1358⟩,⟨Z2275,(R Z5833 u56 56),Z2275,Z2275⟩,⟨(R u128 (R Z3311 u124 124) 128),Z6787,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨Z738,(R Z4684 u124 124),(R Z7615 u47 47),Z738⟩,⟨Z1593,(R Z5308 u56 56),Z1593,Z1593⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6078,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3566,Z6941,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3868,Z7119,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4821 u78 78),Z7821,(R u68 Z1012 68)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5486 u91 91),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2818 53),Z6418,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4200,(R Z7253 u46 46),(R u4 Z339 4)⟩,⟨(R u96 Z1217 96),(R Z4949 u124 124),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2180 106),(R (R Z5728 u56 56) u103 103),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3014 57),(R Z6642 u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4520 u103 103),Z7468,(R u4 Z564 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5211 u91 91) u103 103),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u106 Z2375 106),(R Z5850 u124 124),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3376,(R Z6835 u46 46),Z3376,Z3376⟩⟩,⟨⟨Z765,(R (R Z4710 u56 56) u124 124),(R Z7648 u46 46),Z765⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5334,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R Z2611 u118 118),Z6134,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3608,(R Z6978 u46 46),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3950,Z7146,(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R (R Z4873 u78 78) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R u102 Z1974 102) u118 118),(R (R Z5504 u56 56) u91 91),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u128 Z2903 128),Z6474,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z378 68),Z4252,(R Z7283 u46 46),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),(R Z4975 u56 56),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2217,(R (R Z5751 u103 103) u124 124),Z2217,Z2217⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6692 u46 46) u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u77 Z640 77),(R Z4552 u103 103),Z7495,(R u77 Z640 77)⟩,⟨Z1510,Z5233,Z1510,Z1510⟩,⟨(R Z2448 u103 103),(R Z5871 u56 56),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3428,(R Z6870 u46 46),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z849 65),(R Z4735 u78 78),(R (R Z7682 u46 46) u47 47),(R u65 Z849 65)⟩,⟨(R (R Z1738 u38 38) u42 42),Z5390,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2662,Z6190,Z2662,Z2662⟩,⟨Z3684,Z7007,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R Z7049 u46 46),(R u1 Z14 1)⟩,⟨Z938,(R Z4783 u78 78),(R Z7728 u46 46),Z938⟩,⟨Z1815,(R Z5414 u56 56),Z1815,Z1815⟩,⟨(R Z2714 u124 124),Z6310,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R Z4028 u78 78),(R Z7199 u47 47),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1146,(R (R Z4894 u56 56) u78 78),Z1146,Z1146⟩,⟨Z2073,Z5565,Z2073,Z2073⟩,⟨(R u121 Z2939 121),Z6538,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4345 u91 91),Z7425,(R Z466 u42 42)⟩,⟨Z1331,Z5036,Z1331,Z1331⟩,⟨Z2242,Z5817,Z2242,Z2242⟩,⟨(R u128 Z3242 128),(R Z6744 u46 46),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z710,(R Z4662 u124 124),Z7582,Z710⟩,⟨Z1570,(R Z5294 u56 56),Z1570,Z1570⟩,⟨(R u128 Z2492 128),Z6022,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3496,Z6908,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,Z7087,(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R (R Z4805 u78 78) u91 91),(R Z7784 u47 47),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),(R (R Z5462 u91 91) u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2743 117),Z6366,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z303,Z4100,(R Z7235 u47 47),Z303⟩,⟨Z1180,(R Z4933 u56 56),Z1180,Z1180⟩,⟨(R u121 Z2126 121),(R Z5583 u56 56),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6591 u47 47),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4401,Z7453,(R Z543 u91 91)⟩,⟨Z1367,(R Z5054 u124 124),Z1367,Z1367⟩,⟨Z2295,Z5837,Z2295,Z2295⟩,⟨Z3331,Z6797,Z3331,Z3331⟩⟩,⟨⟨(R u77 Z743 77),Z4691,(R Z7628 u46 46),(R u77 Z743 77)⟩,⟨(R Z1605 u91 91),Z5312,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6092 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3581,(R Z6956 u47 47),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3876,(R Z7124 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1018,(R Z4825 u78 78),(R Z7833 u46 46),Z1018⟩,⟨(R u117 Z1917 117),(R (R Z5490 u56 56) u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2822 53),(R Z6434 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4222,Z7260,(R u4 Z346 4)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R Z4955 u91 91) u103 103),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R u106 Z2185 106),(R (R Z5735 u103 103) u124 124),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z3039 121),(R Z6658 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4529 u103 103),Z7472,(R u68 Z580 68)⟩,⟨(R Z1471 u13 13),(R (R Z5218 u56 56) u91 91),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u102 Z2382 102),Z5856,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3388,(R Z6845 u47 47),Z3388,Z3388⟩⟩,⟨⟨(R Z779 u32 32),(R Z4715 u56 56),(R Z7657 u47 47),(R Z779 u32 32)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5338,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2635,Z6146,Z2635,Z2635⟩,⟨Z3632,Z6983,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3971,(R Z7155 u47 47),(R u68 Z165 68)⟩,⟨(R u86 Z1108 86),(R Z4877 u78 78),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z1999 u47 47),(R Z5533 u103 103),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u57 Z2914 57),Z6486,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4272 u103 103),(R Z7290 u47 47),(R u1 Z389 1)⟩,⟨Z1299,(R Z5004 u103 103),Z1299,Z1299⟩,⟨Z2223,(R Z5793 u124 124),Z2223,Z2223⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6713,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R Z4606 u56 56),Z7506,(R (R u77 Z646 77) u78 78)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z5261 u103 103),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R Z2452 u103 103),Z5962,(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3456,(R (R Z6878 u46 46) u47 47),Z3456,Z3456⟩⟩,⟨⟨Z879,(R Z4744 u78 78),Z7691,Z879⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5394 u124 124),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2668,Z6206,Z2668,Z2668⟩,⟨Z3696,(R Z7018 u46 46),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,Z7070,(R u1 Z18 1)⟩,⟨Z950,(R Z4790 u78 78),Z7739,Z950⟩,⟨(R u4 Z1822 4),(R (R Z5420 u91 91) u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2718 u124 124),Z6322,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R (R Z4034 u56 56) u78 78),Z7217,(R u77 (R u65 Z219 65) 77)⟩,⟨Z1158,(R (R (R Z4898 u56 56) u78 78) u124 124),Z1158,Z1158⟩,⟨(R u57 Z2095 57),(R Z5569 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2943 121),Z6550,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z493,(R (R Z4356 u56 56) u91 91),(R Z7430 u46 46),Z493⟩,⟨Z1337,Z5040,Z1337,Z1337⟩,⟨Z2261,Z5821,Z2261,Z2261⟩,⟨(R u128 Z3247 128),Z6759,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R (R Z728 u13 13) u47 47),Z4671,Z7591,(R (R Z728 u13 13) u47 47)⟩,⟨(R Z1574 u32 32),(R Z5299 u56 56),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u128 Z2496 128),Z6046,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3503,(R Z6914 u47 47),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3854,Z7098,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R (R (R Z4809 u56 56) u78 78) u91 91),(R Z7799 u46 46),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),(R Z5476 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),Z6380,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z321,(R Z4108 u56 56),Z7242,Z321⟩,⟨(R (R (R Z1204 u22 22) u32 32) u56 56),(R Z4937 u91 91),(R (R (R Z1204 u22 22) u32 32) u56 56),(R (R (R Z1204 u22 22) u32 32) u56 56)⟩,⟨(R u106 Z2171 106),(R Z5718 u103 103),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z3000 57),Z6610,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4406 u56 56),(R Z7457 u46 46),(R u4 Z548 4)⟩,⟨Z1403,Z5194,Z1403,Z1403⟩,⟨(R (R Z2320 u13 13) u46 46),Z5842,(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3352,Z6820,Z3352,Z3352⟩⟩,⟨⟨(R u77 Z747 77),(R Z4696 u56 56),(R Z7639 u46 46),(R u77 Z747 77)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5321 u91 91),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2582,Z6112,Z2582,Z2582⟩,⟨Z3586,Z6964,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3880,(R Z7133 u46 46),(R u4 Z147 4)⟩,⟨(R u53 Z1043 53),(R (R Z4854 u78 78) u103 103),(R (R Z7843 u46 46) u47 47),(R u53 Z1043 53)⟩,⟨(R u102 Z1957 102),(R Z5494 u91 91),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 Z2843 117),Z6452,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4238 u56 56),(R Z7268 u46 46),(R u4 Z353 4)⟩,⟨Z1235,(R (R Z4962 u56 56) u91 91),Z1235,Z1235⟩,⟨Z2189,(R (R Z5740 u103 103) u124 124),Z2189,Z2189⟩,⟨(R Z3073 u64 64),(R Z6674 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4538 u56 56) u103 103),Z7477,(R u68 Z587 68)⟩,⟨(R u77 Z1479 77),(R Z5224 u103 103),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2430,(R Z5861 u124 124),Z2430,Z2430⟩,⟨Z3415,Z6854,Z3415,Z3415⟩⟩,⟨⟨(R u96 Z790 96),(R Z4720 u56 56),Z7665,(R u96 Z790 96)⟩,⟨(R u1 Z1672 1),(R (R Z5370 u103 103) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2645,(R Z6160 u47 47),Z2645,Z2645⟩,⟨Z3639,Z6992,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3988 u78 78),(R Z7163 u46 46),(R u68 Z169 68)⟩,⟨(R u86 Z1116 86),(R Z4881 u78 78),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2030,(R (R Z5539 u103 103) u124 124),Z2030,Z2030⟩,⟨(R u57 Z2922 57),Z6502,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4296,Z7405,(R u65 Z421 65)⟩,⟨Z1310,(R Z5010 u103 103),Z1310,Z1310⟩,⟨Z2228,(R Z5798 u56 56),Z2228,Z2228⟩,⟨(R (R Z3181 u46 46) u64 64),Z6720,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),Z4622,Z7513,(R (R u77 Z650 77) u78 78)⟩,⟨(R u86 Z1535 86),(R Z5266 u103 103),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5978,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3463,Z6887,Z3463,Z3463⟩⟩,⟨⟨(R Z890 u22 22),(R (R Z4748 u78 78) u124 124),Z7697,(R Z890 u22 22)⟩,⟨Z1770,Z5398,Z1770,Z1770⟩,⟨Z2675,(R Z6218 u46 46),Z2675,Z2675⟩,⟨Z3725,Z7025,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3732,(R Z7034 u47 47),(R u1 Z6 1)⟩,⟨Z899,(R Z4770 u78 78),Z7706,Z899⟩,⟨Z1789,(R Z5404 u56 56),Z1789,Z1789⟩,⟨(R Z2692 u56 56),Z6294,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4005 u78 78) u103 103),Z7191,(R u68 Z174 68)⟩,⟨(R (R u86 Z1127 86) u118 118),(R (R Z4886 u78 78) u124 124),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R Z2055 u56 56),(R Z5556 u124 124),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2932 121),(R Z6518 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4309,Z7412,(R u77 (R u65 Z430 65) 77)⟩,⟨Z1317,Z5028,Z1317,Z1317⟩,⟨Z2235,(R Z5807 u56 56),Z2235,Z2235⟩,⟨(R Z3209 u118 118),(R Z6728 u47 47),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z669,(R Z4638 u124 124),Z7567,Z669⟩,⟨Z1553,Z5284,Z1553,Z1553⟩,⟨Z2485,Z5998,Z2485,Z2485⟩,⟨Z3471,(R Z6897 u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3786,Z7076,(R u65 Z25 65)⟩,⟨(R Z968 u91 91),(R (R Z4795 u56 56) u78 78),(R Z7759 u46 46),(R Z968 u91 91)⟩,⟨(R u4 Z1833 4),(R Z5429 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2728 53),(R Z6340 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u102 (R u86 Z264 86) 102),(R (R Z4040 u78 78) u124 124),(R Z7224 u47 47),(R u102 (R u86 Z264 86) 102)⟩,⟨Z1167,(R Z4903 u78 78),Z1167,Z1167⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5576,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2948 57),Z6562,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z517,(R Z4366 u91 91),Z7438,Z517⟩,⟨Z1346,Z5046,Z1346,Z1346⟩,⟨(R u106 Z2269 106),(R Z5828 u56 56),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u128 (R u96 Z3305 96) 128),Z6781,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u77 Z734 77),(R Z4680 u56 56),(R Z7601 u46 46),(R u77 Z734 77)⟩,⟨(R u96 Z1587 96),Z5305,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2502,Z6066,Z2502,Z2502⟩,⟨Z3547,Z6937,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3862,Z7112,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4817 u78 78),(R (R Z7812 u46 46) u47 47),(R u68 Z1006 68)⟩,⟨Z1871,(R Z5481 u91 91),Z1871,Z1871⟩,⟨(R u53 Z2758 53),Z6406,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z333 u103 103),Z4120,Z7248,(R Z333 u103 103)⟩,⟨(R u86 Z1212 86),Z4946,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u106 Z2177 106),(R Z5723 u103 103),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3011 57),Z6630,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4418,Z7463,(R u4 Z560 4)⟩,⟨(R Z1420 u32 32),Z5206,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u77 Z2334 77),(R (R Z5847 u56 56) u124 124),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3372,Z6830,Z3372,Z3372⟩⟩,⟨⟨Z759,Z4706,Z7645,Z759⟩,⟨(R u96 Z1644 96),(R Z5329 u103 103),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2606,Z6126,Z2606,Z2606⟩,⟨Z3595,Z6972,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3885,(R Z7142 u47 47),(R u4 Z157 4)⟩,⟨(R u117 Z1062 117),(R Z4869 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u102 Z1968 102),(R (R Z5500 u91 91) u124 124),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2891,Z6462,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z371 68),Z4249,Z7278,(R u68 Z371 68)⟩,⟨(R u121 Z1270 121),Z4971,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2214 u47 47),(R (R Z5748 u56 56) u103 103),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6689 u46 46) u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u77 Z637 77),(R Z4547 u103 103),(R Z7484 u46 46),(R u77 Z637 77)⟩,⟨Z1500,Z5230,Z1500,Z1500⟩,⟨Z2440,Z5868,Z2440,Z2440⟩,⟨Z3424,Z6864,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z814 1),Z4730,Z7676,(R u1 Z814 1)⟩,⟨Z1712,(R Z5387 u124 124),Z1712,Z1712⟩,⟨Z2659,Z6182,Z2659,Z2659⟩,⟨Z3649,Z7004,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3738,Z7044,(R u1 Z11 1)⟩,⟨Z917,(R (R Z4780 u56 56) u78 78),Z7721,Z917⟩,⟨Z1805,Z5411,Z1805,Z1805⟩,⟨Z2704,Z6304,Z2704,Z2704⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),(R Z4021 u78 78),Z7196,(R u77 (R u65 Z206 65) 77)⟩,⟨Z1135,(R (R Z4891 u78 78) u124 124),Z1135,Z1135⟩,⟨(R u102 Z2070 102),Z5561,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z2936 121),Z6526,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z461,(R (R Z4327 u91 91) u103 103),(R Z7420 u47 47),Z461⟩,⟨Z1326,(R Z5033 u124 124),Z1326,Z1326⟩,⟨Z2239,(R Z5814 u124 124),Z2239,Z2239⟩,⟨(R (R Z3234 u47 47) u64 64),Z6736,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),Z4656,(R Z7575 u47 47),(R (R Z676 u13 13) u46 46)⟩,⟨Z1567,Z5291,Z1567,Z1567⟩,⟨Z2489,(R Z6014 u46 46),Z2489,Z2489⟩,⟨Z3491,Z6904,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,Z7083,(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R (R Z4799 u78 78) u91 91),(R Z7778 u46 46),(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),(R (R Z5458 u91 91) u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2735 53),Z6356,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z290,(R Z4048 u78 78),Z7232,Z290⟩,⟨Z1177,(R Z4926 u103 103),Z1177,Z1177⟩,⟨(R u121 Z2121 121),Z5580,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2955 57),Z6580,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z532,(R Z4379 u103 103),Z7444,Z532⟩,⟨Z1363,(R (R Z5051 u56 56) u124 124),Z1363,Z1363⟩,⟨(R u106 Z2279 106),(R Z5834 u56 56),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3317,(R Z6789 u46 46),Z3317,Z3317⟩⟩,⟨⟨Z740,Z4688,(R Z7619 u46 46),Z740⟩,⟨Z1594,(R Z5309 u56 56),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6082,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3574,(R Z6942 u46 46),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3873,Z7120,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4822 u56 56) u78 78),(R Z7823 u46 46),(R u68 Z1013 68)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z5487 u91 91),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u53 Z2819 53),Z6422,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4210 u103 103),(R Z7254 u47 47),(R u4 Z340 4)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z4950,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R u106 Z2182 106),(R (R Z5729 u103 103) u124 124),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3015 57),(R Z6644 u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4522 u103 103),Z7469,(R u4 Z566 4)⟩,⟨Z1447,(R Z5214 u91 91),Z1447,Z1447⟩,⟨(R u102 Z2376 102),(R Z5851 u124 124),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3382,(R Z6836 u47 47),Z3382,Z3382⟩⟩,⟨⟨Z767,(R (R Z4712 u56 56) u124 124),(R Z7649 u47 47),Z767⟩,⟨(R u96 Z1649 96),Z5335,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2613,Z6138,Z2613,Z2613⟩,⟨Z3609,(R Z6979 u47 47),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3954,(R Z7149 u47 47),(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),(R Z4874 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z5505 u56 56) u91 91),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z2904,(R Z6478 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z379 68),(R Z4269 u103 103),(R Z7284 u47 47),(R u68 Z379 68)⟩,⟨(R Z1282 u91 91),(R Z4976 u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2220,(R Z5752 u103 103),Z2220,Z2220⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6694 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u77 Z641 77),Z4594,Z7499,(R u77 Z641 77)⟩,⟨Z1519,Z5234,Z1519,Z1519⟩,⟨(R Z2449 u103 103),(R Z5872 u124 124),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3430,(R Z6871 u47 47),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4736 u78 78) u91 91),(R Z7683 u46 46),(R u65 Z851 65)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5391,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2663,Z6194,Z2663,Z2663⟩,⟨Z3686,Z7009,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R Z7050 u47 47),(R u1 Z15 1)⟩,⟨Z940,(R (R Z4784 u78 78) u91 91),Z7736,Z940⟩,⟨(R Z1816 u103 103),(R Z5415 u124 124),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2715,Z6314,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z213 65),(R Z4029 u78 78),(R Z7211 u46 46),(R u65 Z213 65)⟩,⟨Z1153,(R (R Z4895 u78 78) u124 124),Z1153,Z1153⟩,⟨Z2076,Z5566,Z2076,Z2076⟩,⟨(R u121 Z2940 121),Z6540,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4347 u91 91),Z7426,(R u106 Z476 106)⟩,⟨Z1334,Z5037,Z1334,Z1334⟩,⟨Z2247,Z5818,Z2247,Z2247⟩,⟨(R u128 Z3243 128),(R Z6745 u47 47),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z711,(R Z4663 u124 124),(R Z7584 u46 46),Z711⟩,⟨Z1571,(R Z5295 u124 124),Z1571,Z1571⟩,⟨Z2493,Z6030,Z2493,Z2493⟩,⟨Z3498,Z6910,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R Z7091 u46 46),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),(R (R Z4806 u78 78) u91 91),(R Z7787 u46 46),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),(R (R Z5463 u91 91) u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),Z6370,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z304,Z4104,Z7238,Z304⟩,⟨Z1181,(R Z4934 u124 124),Z1181,Z1181⟩,⟨(R u106 Z2163 106),(R Z5584 u124 124),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2981 121),Z6594,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4402,Z7454,(R Z544 u91 91)⟩,⟨Z1394,(R Z5055 u124 124),Z1394,Z1394⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z5839 u56 56),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3337,Z6809,Z3337,Z3337⟩⟩,⟨⟨(R u77 Z744 77),Z4692,Z7633,(R u77 Z744 77)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5313 u91 91),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2560,Z6094,Z2560,Z2560⟩,⟨Z3582,Z6960,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3877,(R Z7125 u47 47),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,(R (R Z4850 u78 78) u103 103),Z7835,Z1023⟩,⟨(R u102 Z1952 102),(R (R Z5491 u91 91) u124 124),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u117 Z2833 117),(R Z6438 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4228,(R Z7261 u46 46),(R u4 Z347 4)⟩,⟨(R u86 Z1224 86),(R Z4958 u91 91),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u106 Z2186 106),(R Z5736 u103 103),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6662 u47 47),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4532 u103 103),Z7474,(R u68 Z581 68)⟩,⟨(R Z1472 u13 13),(R (R Z5219 u91 91) u124 124),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u106 (R u102 Z2385 102) 106),(R (R Z5857 u56 56) u124 124),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3390,Z6850,Z3390,Z3390⟩⟩,⟨⟨Z780,(R Z4716 u56 56),Z7658,Z780⟩,⟨(R u96 Z1653 96),Z5339,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2637,Z6148,Z2637,Z2637⟩,⟨Z3633,(R Z6988 u46 46),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3976 u78 78),(R Z7159 u46 46),(R u68 Z166 68)⟩,⟨(R u86 Z1110 86),(R Z4878 u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2001 u47 47),(R Z5535 u103 103),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2917 57),Z6494,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4282,Z7398,(R u1 Z401 1)⟩,⟨Z1300,(R Z5006 u103 103),Z1300,Z1300⟩,⟨Z2224,Z5794,Z2224,Z2224⟩,⟨Z3158,Z6716,Z3158,Z3158⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R Z4608 u56 56),(R Z7508 u46 46),(R (R u77 Z647 77) u78 78)⟩,⟨(R u96 Z1530 96),(R Z5263 u103 103),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2453 u103 103),Z5964,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3458,(R Z6879 u46 46),Z3458,Z3458⟩⟩,⟨⟨(R Z885 u22 22),(R Z4745 u78 78),Z7692,(R Z885 u22 22)⟩,⟨(R u102 Z1750 102),Z5395,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2669,Z6210,Z2669,Z2669⟩,⟨Z3719,Z7020,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,Z7071,(R u65 Z20 65)⟩,⟨Z956,(R Z4791 u78 78),Z7742,Z956⟩,⟨(R u4 Z1825 4),(R Z5424 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),Z6326,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z228,(R (R Z4035 u56 56) u78 78),Z7220,Z228⟩,⟨Z1160,(R (R Z4899 u56 56) u78 78),Z1160,Z1160⟩,⟨(R u57 Z2097 57),Z5570,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2944 121),(R Z6554 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z505,(R (R Z4359 u91 91) u124 124),(R Z7431 u47 47),Z505⟩,⟨Z1338,Z5041,Z1338,Z1338⟩,⟨(R Z2264 u42 42),Z5822,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3263,(R Z6760 u46 46),Z3263,Z3263⟩⟩,⟨⟨(R (R Z729 u13 13) u47 47),Z4672,Z7592,(R (R Z729 u13 13) u47 47)⟩,⟨(R Z1578 u32 32),(R Z5300 u124 124),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u128 Z2497 128),Z6050,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3505,Z6933,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3858,Z7101,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),(R (R (R Z4810 u78 78) u91 91) u124 124),(R Z7800 u47 47),(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),(R (R Z5477 u56 56) u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2749 117),(R Z6386 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z328,(R Z4112 u124 124),Z7243,Z328⟩,⟨(R (R (R Z1206 u22 22) u32 32) u56 56),Z4938,(R (R (R Z1206 u22 22) u32 32) u56 56),(R (R (R Z1206 u22 22) u32 32) u56 56)⟩,⟨(R u106 Z2173 106),(R Z5719 u103 103),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z3001 57),(R Z6614 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4407 u56 56),(R Z7458 u47 47),(R u4 Z551 4)⟩,⟨Z1409,(R Z5197 u103 103),Z1409,Z1409⟩,⟨(R (R Z2321 u13 13) u47 47),(R Z5843 u56 56),(R (R Z2321 u13 13) u47 47),(R (R Z2321 u13 13) u47 47)⟩,⟨Z3353,Z6823,Z3353,Z3353⟩⟩,⟨⟨Z749,(R Z4697 u124 124),(R Z7640 u47 47),Z749⟩,⟨(R u96 Z1640 96),(R (R Z5323 u56 56) u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2585,Z6114,Z2585,Z2585⟩,⟨Z3589,(R Z6967 u46 46),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3881,(R Z7134 u47 47),(R u4 Z152 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R (R Z4855 u56 56) u78 78) u103 103),(R Z7844 u46 46),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u102 Z1959 102),(R (R Z5495 u56 56) u91 91),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u117 Z2845 117),Z6454,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4240 u56 56),(R Z7269 u47 47),(R u68 Z361 68)⟩,⟨(R u57 Z1239 57),(R (R Z4963 u91 91) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2193,(R Z5742 u103 103),Z2193,Z2193⟩,⟨(R Z3074 u64 64),(R Z6676 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4539 u56 56) u103 103),(R Z7479 u46 46),(R u68 Z589 68)⟩,⟨(R u77 Z1481 77),Z5226,(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2431,Z5862,Z2431,Z2431⟩,⟨Z3417,Z6858,Z3417,Z3417⟩⟩,⟨⟨(R u96 Z792 96),(R Z4722 u124 124),Z7667,(R u96 Z792 96)⟩,⟨(R u65 Z1689 65),(R Z5371 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2647,Z6162,Z2647,Z2647⟩,⟨Z3641,Z6995,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z3989 u78 78) u91 91),(R (R Z7167 u46 46) u47 47),(R u68 Z170 68)⟩,⟨(R u86 Z1119 86),(R Z4882 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2035,(R Z5540 u103 103),Z2035,Z2035⟩,⟨(R u57 Z2928 57),Z6506,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4298 u56 56),Z7406,(R u65 Z422 65)⟩,⟨Z1311,(R Z5011 u103 103),Z1311,Z1311⟩,⟨Z2230,Z5800,Z2230,Z2230⟩,⟨(R (R Z3182 u46 46) u64 64),Z6722,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u77 Z651 77),(R Z4633 u56 56),(R Z7518 u46 46),(R u77 Z651 77)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z5267 u103 103),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5982,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3465,Z6888,Z3465,Z3465⟩⟩,⟨⟨(R u86 Z891 86),(R Z4749 u78 78),Z7699,(R u86 Z891 86)⟩,⟨Z1773,(R Z5399 u56 56),Z1773,Z1773⟩,⟨Z2680,(R Z6220 u46 46),Z2680,Z2680⟩,⟨Z3726,(R Z7027 u46 46),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3733,Z7038,(R u1 Z8 1)⟩,⟨(R u86 Z901 86),(R (R Z4773 u78 78) u103 103),Z7710,(R u86 Z901 86)⟩,⟨Z1790,(R Z5405 u124 124),Z1790,Z1790⟩,⟨Z2693,Z6296,Z2693,Z2693⟩⟩,⟨⟨Z175,(R (R Z4008 u78 78) u103 103),Z7193,Z175⟩,⟨(R (R u86 Z1128 86) u118 118),(R Z4887 u78 78),(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨(R (R Z2056 u38 38) u56 56),Z5557,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u121 Z2933 121),(R Z6520 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4310,Z7414,(R u77 (R u65 Z431 65) 77)⟩,⟨Z1320,Z5030,Z1320,Z1320⟩,⟨Z2236,(R (R Z5811 u56 56) u124 124),Z2236,Z2236⟩,⟨Z3211,Z6731,Z3211,Z3211⟩⟩,⟨⟨(R Z673 u13 13),Z4649,Z7568,(R Z673 u13 13)⟩,⟨Z1564,Z5285,Z1564,Z1564⟩,⟨(R u128 Z2486 128),Z6002,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3472,(R Z6898 u47 47),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3787,Z7077,(R u65 Z26 65)⟩,⟨(R Z969 u91 91),(R (R Z4796 u78 78) u124 124),(R (R Z7763 u46 46) u47 47),(R Z969 u91 91)⟩,⟨(R u4 Z1834 4),(R Z5430 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),Z6342,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u102 (R u86 Z270 86) 102),(R Z4044 u78 78),Z7225,(R u102 (R u86 Z270 86) 102)⟩,⟨Z1172,Z4921,Z1172,Z1172⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5577 u56 56),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2950 57),Z6570,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z518,(R Z4367 u91 91),Z7439,Z518⟩,⟨Z1347,(R Z5047 u56 56),Z1347,Z1347⟩,⟨(R u106 Z2270 106),(R Z5829 u124 124),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z6784,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u77 Z735 77),(R Z4682 u124 124),(R Z7602 u47 47),(R u77 Z735 77)⟩,⟨(R u96 Z1588 96),Z5306,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6070,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3548,Z6939,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3863,(R Z7114 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4819 u78 78),Z7818,(R u68 Z1008 68)⟩,⟨(R u53 Z1885 53),(R Z5482 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2806,Z6410,Z2806,Z2806⟩⟩,⟨⟨Z334,(R Z4193 u91 91),Z7251,Z334⟩,⟨(R u96 Z1213 96),Z4947,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2178 106),(R Z5724 u103 103),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3012 57),Z6634,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4420,(R Z7465 u47 47),(R u4 Z561 4)⟩,⟨(R u96 Z1431 96),Z5207,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u77 Z2336 77),(R Z5848 u56 56),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3373,Z6831,Z3373,Z3373⟩⟩,⟨⟨Z760,Z4707,Z7646,Z760⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5331,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R Z2607 u118 118),Z6130,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3596,Z6976,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3886,Z7143,(R u4 Z158 4)⟩,⟨(R u117 Z1064 117),(R Z4871 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z5502 u91 91),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u128 Z2893 128),Z6466,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z372 68),Z4250,(R Z7279 u46 46),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),Z4972,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2215 u47 47),(R (R Z5749 u56 56) u103 103),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6690 u46 46) u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u77 Z638 77),(R Z4548 u103 103),(R Z7486 u47 47),(R u77 Z638 77)⟩,⟨Z1506,(R Z5231 u56 56),Z1506,Z1506⟩,⟨Z2443,(R (R Z5869 u56 56) u124 124),Z2443,Z2443⟩,⟨Z3425,(R Z6865 u46 46),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z840 65),Z4732,(R Z7678 u46 46),(R u65 Z840 65)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5388,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2660,Z6186,Z2660,Z2660⟩,⟨Z3651,(R Z7005 u46 46),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,Z7047,(R u1 Z12 1)⟩,⟨Z922,(R (R Z4781 u78 78) u124 124),(R Z7723 u46 46),Z922⟩,⟨(R Z1813 u103 103),(R (R Z5412 u56 56) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2705,Z6306,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z207 65),(R Z4023 u78 78),Z7197,(R u65 Z207 65)⟩,⟨Z1136,(R Z4892 u78 78),Z1136,Z1136⟩,⟨(R u102 Z2071 102),(R Z5562 u56 56),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z2937 121),Z6534,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4328 u91 91) u103 103),Z7423,(R Z462 u42 42)⟩,⟨Z1328,Z5034,Z1328,Z1328⟩,⟨Z2240,(R Z5815 u124 124),Z2240,Z2240⟩,⟨(R (R Z3235 u47 47) u64 64),Z6739,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R Z4660 u56 56),Z7576,(R (R Z677 u13 13) u46 46)⟩,⟨Z1568,Z5292,Z1568,Z1568⟩,⟨(R u128 Z2490 128),(R Z6018 u47 47),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3493,Z6906,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,Z7085,(R u65 Z30 65)⟩,⟨(R u4 Z978 4),(R (R (R Z4802 u78 78) u91 91) u103 103),(R Z7779 u47 47),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),(R (R (R Z5460 u56 56) u91 91) u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2736 53),Z6358,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z301,(R Z4080 u103 103),Z7233,Z301⟩,⟨Z1178,Z4929,Z1178,Z1178⟩,⟨(R u121 Z2123 121),(R (R Z5581 u56 56) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6582,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4390,(R Z7449 u46 46),(R Z540 u91 91)⟩,⟨Z1364,(R Z5052 u56 56),Z1364,Z1364⟩,⟨(R u106 Z2281 106),(R Z5835 u124 124),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3319,(R Z6790 u47 47),Z3319,Z3319⟩⟩,⟨⟨Z741,Z4689,(R Z7623 u46 46),Z741⟩,⟨Z1595,(R Z5310 u124 124),Z1595,Z1595⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6086 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3575,(R Z6943 u47 47),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3874,Z7122,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4823 u78 78) u124 124),Z7825,(R u68 Z1015 68)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z5488 u91 91),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u53 Z2820 53),Z6426,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4212 u103 103),Z7255,(R u4 Z341 4)⟩,⟨(R u86 Z1221 86),Z4951,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u106 Z2183 106),(R Z5730 u103 103),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z3036 121),Z6646,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4526 u103 103),(R Z7470 u46 46),(R u68 Z574 68)⟩,⟨Z1469,(R Z5215 u91 91),Z1469,Z1469⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5852,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3384,Z6839,Z3384,Z3384⟩⟩,⟨⟨Z771,(R Z4713 u56 56),Z7650,Z771⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5336 u56 56),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2623,Z6140,Z2623,Z2623⟩,⟨Z3613,Z6980,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3958 u56 56),Z7153,(R u68 Z163 68)⟩,⟨(R u86 Z1105 86),(R Z4875 u78 78),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R (R u102 Z1976 102) u118 118),(R (R Z5507 u91 91) u124 124),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u128 Z2905 128),(R Z6482 u47 47),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z384,(R Z4270 u103 103),(R (R Z7287 u46 46) u47 47),Z384⟩,⟨Z1288,Z4977,Z1288,Z1288⟩,⟨Z2221,Z5789,Z2221,Z2221⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6696 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u77 Z644 77),Z4600,Z7501,(R u77 Z644 77)⟩,⟨(R (R Z1524 u22 22) u32 32),(R Z5259 u103 103),(R (R Z1524 u22 22) u32 32),(R (R Z1524 u22 22) u32 32)⟩,⟨Z2450,Z5954,Z2450,Z2450⟩,⟨Z3451,(R Z6874 u46 46),Z3451,Z3451⟩⟩,⟨⟨Z859,(R Z4737 u78 78),(R Z7685 u47 47),Z859⟩,⟨(R u102 Z1744 102),Z5392,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2665,Z6196,Z2665,Z2665⟩,⟨Z3690,(R Z7013 u47 47),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,Z7051,(R u1 Z16 1)⟩,⟨Z941,(R Z4785 u78 78),(R Z7737 u46 46),Z941⟩,⟨(R Z1817 u103 103),(R Z5416 u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2716 u124 124),Z6316,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4032 u78 78),(R Z7212 u47 47),(R u65 Z214 65)⟩,⟨Z1154,(R Z4896 u78 78),Z1154,Z1154⟩,⟨(R Z2081 u103 103),Z5567,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2941 121),Z6542,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4354 u56 56) u91 91),Z7428,(R u106 Z482 106)⟩,⟨Z1335,(R Z5038 u56 56),Z1335,Z1335⟩,⟨Z2248,(R Z5819 u56 56),Z2248,Z2248⟩,⟨(R u128 Z3245 128),Z6752,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z713,(R Z4664 u124 124),Z7586,Z713⟩,⟨Z1572,Z5296,Z1572,Z1572⟩,⟨(R u128 Z2494 128),Z6034,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3500,Z6911,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,Z7095,(R u65 Z34 65)⟩,⟨(R u4 Z986 4),(R (R Z4807 u78 78) u91 91),(R Z7788 u47 47),(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),(R Z5474 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),Z6374,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z306,(R Z4106 u56 56),Z7239,Z306⟩,⟨Z1182,Z4935,Z1182,Z1182⟩,⟨(R u106 Z2164 106),(R Z5585 u124 124),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6602,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z545 u91 91),Z4403,Z7455,(R Z545 u91 91)⟩,⟨Z1396,Z5056,Z1396,Z1396⟩,⟨(R (R (R Z2318 u13 13) u46 46) u47 47),(R Z5840 u124 124),(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R (R Z2318 u13 13) u46 46) u47 47)⟩,⟨Z3341,Z6813,Z3341,Z3341⟩⟩,⟨⟨(R u77 Z745 77),(R Z4693 u56 56),Z7635,(R u77 Z745 77)⟩,⟨(R u96 Z1637 96),(R (R Z5316 u91 91) u103 103),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2576,Z6102,Z2576,Z2576⟩,⟨Z3583,Z6961,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3878,Z7126,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4852 u78 78) u103 103),(R (R Z7837 u46 46) u47 47),(R u53 Z1038 53)⟩,⟨(R u102 Z1954 102),(R Z5492 u91 91),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2834 117),Z6442,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4230,(R Z7262 u47 47),(R u4 Z351 4)⟩,⟨(R u96 Z1226 96),(R Z4959 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2187 106),(R Z5737 u103 103),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3061,(R Z6664 u47 47),Z3061,Z3061⟩⟩,⟨⟨(R u68 Z583 68),(R Z4533 u103 103),(R Z7475 u46 46),(R u68 Z583 68)⟩,⟨(R Z1473 u13 13),(R Z5220 u91 91),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z5858 u56 56),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3412,(R Z6852 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R Z783 u32 32),(R Z4718 u56 56),Z7661,(R Z783 u32 32)⟩,⟨Z1659,(R Z5364 u103 103),Z1659,Z1659⟩,⟨Z2639,Z6150,Z2639,Z2639⟩,⟨Z3635,(R Z6989 u47 47),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3986 u78 78),(R Z7160 u47 47),(R u68 Z167 68)⟩,⟨(R u86 Z1113 86),(R (R Z4879 u56 56) u78 78),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z2002 u47 47),(R Z5537 u103 103),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z2918 57),Z6496,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4290,Z7399,(R u65 Z415 65)⟩,⟨Z1302,(R (R Z5008 u56 56) u103 103),Z1302,Z1302⟩,⟨Z2225,Z5795,Z2225,Z2225⟩,⟨(R (R Z3179 u46 46) u64 64),Z6718,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R Z4610 u124 124),Z7510,(R (R u77 Z648 77) u78 78)⟩,⟨(R u86 Z1531 86),(R (R Z5264 u56 56) u103 103),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2454,Z5970,Z2454,Z2454⟩,⟨Z3460,Z6884,Z3460,Z3460⟩⟩,⟨⟨(R Z887 u22 22),(R Z4746 u78 78),(R Z7693 u46 46),(R Z887 u22 22)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5396,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2670,Z6212,Z2670,Z2670⟩,⟨Z3721,(R Z7023 u46 46),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,Z7073,(R u65 Z21 65)⟩,⟨(R Z964 u91 91),(R Z4792 u78 78),(R Z7750 u46 46),(R Z964 u91 91)⟩,⟨(R u4 Z1827 4),(R Z5425 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2722 53),Z6330,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z250 u38 38),(R (R Z4036 u56 56) u78 78),Z7221,(R Z250 u38 38)⟩,⟨Z1161,(R (R Z4900 u56 56) u78 78),Z1161,Z1161⟩,⟨(R u57 Z2099 57),Z5571,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2945 121),(R Z6556 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z512,(R (R Z4360 u91 91) u124 124),Z7432,Z512⟩,⟨Z1339,(R Z5043 u56 56),Z1339,Z1339⟩,⟨(R Z2266 u42 42),(R Z5824 u56 56),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z6761 u47 47),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R (R Z731 u13 13) u47 47),Z4673,(R Z7593 u46 46),(R (R Z731 u13 13) u47 47)⟩,⟨(R u96 Z1581 96),Z5301,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2498,Z6054,Z2498,Z2498⟩,⟨Z3540,Z6934,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3859,Z7107,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4811 u78 78) u91 91),Z7803,(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),(R (R Z5478 u91 91) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2750 117),(R Z6390 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z329 u103 103),Z4116,(R Z7244 u46 46),(R Z329 u103 103)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z4941 u103 103),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u106 Z2174 106),(R Z5720 u103 103),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z3002 57),(R Z6618 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4408 u56 56),Z7459,(R u4 Z554 4)⟩,⟨Z1410,Z5200,Z1410,Z1410⟩,⟨(R u77 Z2325 77),(R Z5844 u124 124),(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨Z3355,Z6824,Z3355,Z3355⟩⟩,⟨⟨Z750,Z4701,Z7641,Z750⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5324 u91 91) u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2600,Z6118,Z2600,Z2600⟩,⟨Z3591,(R Z6968 u47 47),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3882,Z7139,(R u4 Z153 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R (R Z4856 u78 78) u103 103) u124 124),(R Z7846 u47 47),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u102 Z1961 102),(R (R Z5496 u91 91) u124 124),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u117 Z2847 117),Z6456,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4241 u124 124),Z7273,(R u68 Z365 68)⟩,⟨(R u57 Z1242 57),(R Z4964 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R (R Z5743 u56 56) u103 103),Z2198,Z2198⟩,⟨(R Z3075 u64 64),(R Z6678 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4540 u56 56) u103 103),(R Z7480 u47 47),(R u68 Z590 68)⟩,⟨(R u77 Z1485 77),Z5227,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2433,(R Z5864 u56 56),Z2433,Z2433⟩,⟨Z3418,(R Z6860 u47 47),Z3418,Z3418⟩⟩,⟨⟨(R u96 Z794 96),(R Z4724 u124 124),(R Z7669 u46 46),(R u96 Z794 96)⟩,⟨(R u65 Z1698 65),(R Z5372 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,Z6174,Z2648,Z2648⟩,⟨Z3642,Z6996,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z3991 u78 78) u91 91),(R Z7168 u46 46),(R u68 Z171 68)⟩,⟨(R (R u86 Z1124 86) u118 118),(R Z4883 u78 78),(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨Z2039,Z5552,Z2039,Z2039⟩,⟨(R u57 Z2929 57),Z6510,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4300 u56 56),(R Z7407 u46 46),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1312,(R Z5025 u56 56),Z1312,Z1312⟩,⟨Z2232,Z5801,Z2232,Z2232⟩,⟨(R Z3183 u46 46),Z6725,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z663,(R Z4634 u56 56),Z7520,Z663⟩,⟨(R u96 Z1539 96),Z5278,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5984,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3467,Z6890,Z3467,Z3467⟩⟩,⟨⟨Z892,(R Z4750 u78 78),(R Z7701 u46 46),Z892⟩,⟨Z1782,(R Z5400 u124 124),Z1782,Z1782⟩,⟨Z2681,(R Z6222 u47 47),Z2681,Z2681⟩,⟨Z3727,(R Z7028 u47 47),Z3727,Z3727⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35076 ok35076)
