import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s32400 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309861) (lf 855768597904474138) (lf 90117)) (node (lf 105014031999119) (lf 125353251864652) (lf 105014031999119) (lf 105014031999119)) (node (lf 14161633475) (lf 9371783754641110941742) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394278) (lf 846758103201513484) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1646761) (lf 3490133) (lf 8560081975002093977638) (lf 1646761)) (node (lf 12416589993) (lf 963857187447488540) (lf 12416589993) (lf 12416589993)) (node (lf 44535388872717) (lf 117660227125306) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484325) (lf 990868890144440332) (lf 16980484325) (lf 16980484325))) (node (node (lf 1204243) (lf 95666437472263) (lf 990910677894529112) (lf 1204243)) (node (lf 132503030849681) (lf 1080977167783411740) (lf 132503030849681) (lf 132503030849681)) (node (lf 51133264076821) (lf 139654083887216) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389566565) (lf 5903633724897170210836) (lf 8389566565) (lf 8389566565))) (node (node (lf 7969822190145161576596) (lf 138547391594540) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105016045559987) (lf 116558836432926) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777877) (lf 1130507970812559392) (lf 1777877) (lf 1777877)) (node (lf 14093884496544902398014) (lf 8117261029244364079126) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1138823) (lf 3424565) (lf 846773497706709024) (lf 1138823)) (node (lf 2617548835) (lf 14227767303) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 8855473078959908634670) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 7674539165976971395084) (lf 15638257865) (lf 15638257865))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 120957419880486) (lf 7453250302387237781643)) (node (lf 12550758539) (lf 126450682658844) (lf 12550758539) (lf 12550758539)) (node (lf 52232104501263) (lf 1144040757645852748) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175194287) (lf 82472901722126) (lf 16175194287) (lf 16175194287))) (node (node (lf 46732801187861) (lf 117653515763719) (lf 990896377935134782) (lf 46732801187861)) (node (lf 12550824083) (lf 15435874332) (lf 12550824083) (lf 12550824083)) (node (lf 121510599237781) (lf 15234859020) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023543) (lf 6125039689778361270292) (lf 2023543) (lf 2023543))) (node (node (lf 102264984453258) (lf 1135002772535476270) (lf 102264984453258) (lf 102264984453258)) (node (lf 16912982196) (lf 9372080983420424912926) (lf 16912982196) (lf 16912982196)) (node (lf 69825364353055) (lf 15235072038) (lf 69825364353055) (lf 69825364353055)) (node (lf 3383707) (lf 855787293360242710) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1220741) (lf 3522875) (lf 104464342564896) (lf 1220741)) (node (lf 1026913085091496068) (lf 15301910628) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1646665) (lf 131953475846196) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 738667311011233804) (lf 909355) (lf 909355))) (node (node (lf 113810124972175) (lf 3457387) (lf 108863462883376) (lf 113810124972175)) (node (lf 91277957943850287122169870) (lf 1035926877187244060) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071970524325265550) (lf 9298185947122674466894) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132506789224625) (lf 747675609777618958) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 84023517438318590189256710) (lf 810734803271188510) (lf 8560226107782356140102) (lf 84023517438318590189256710)) (node (lf 101716973625493) (lf 1134993975837818910) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641470487) (lf 1022421578950361108) (lf 52232641470487) (lf 52232641470487)) (node (lf 16443580633) (lf 91269397528596) (lf 16443580633) (lf 16443580633))) (node (node (lf 10478164982626875768844) (lf 1135006071070359604) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 69823216705583) (lf 622636) (lf 69823216705583) (lf 69823216705583)) (node (lf 843875) (lf 127558584074344) (lf 843875) (lf 843875)) (node (lf 3260687) (lf 120956346138646) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598057) (lf 3440973) (lf 7010555471708161441828) (lf 598057)) (node (lf 3288670247) (lf 1135032459349426276) (lf 3288670247) (lf 3288670247)) (node (lf 14564270277) (lf 14362001462) (lf 14564270277) (lf 14564270277)) (node (lf 2056363) (lf 972880883000999948) (lf 2056363) (lf 2056363))) (node (node (lf 3288473613) (lf 3187075) (lf 127555697705016) (lf 3288473613)) (node (lf 8781505959783715651726) (lf 963872580610506780) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1080978823360086160) (lf 9372081013107238862932) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 679987) (lf 7305793436785970806798) (lf 679987) (lf 679987))) (node (node (lf 2214797333) (lf 95660598984711) (lf 14764720220) (lf 2214797333)) (node (lf 93696104730988573316399126) (lf 102265185058846) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076770979996205891734) (lf 124804636852246) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072701) (lf 104463537258516) (lf 2072701) (lf 2072701))) (node (node (lf 52228882915343) (lf 139647037456438) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228325409) (lf 1144046255204073516) (lf 4228325409) (lf 4228325409)) (node (lf 9003074085041039229092) (lf 1022438075651555408) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244315) (lf 6789194537325686030362) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 155655) (lf 3375405) (lf 114359544709146) (lf 155655)) (node (lf 855771900802154638) (lf 954876379626373198) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 55531042054213) (lf 7896134300734210031662) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 7969660049559096819724) (lf 1908841) (lf 1908841))) (node (node (lf 1812045835) (lf 3211609) (lf 101166210285606) (lf 1812045835)) (node (lf 1400875) (lf 1080950779503951900) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 138550948364346) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523751535) (lf 5903624714399380570126) (lf 8523751535) (lf 8523751535))) (node (node (lf 3422773267) (lf 95666437472284) (lf 14765490268) (lf 3422773267)) (node (lf 131953275027600) (lf 14227767324) (lf 131953275027600) (lf 131953275027600)) (node (lf 102762974726248130400632900) (lf 9372081021903331885156) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852564533) (lf 7969669061156398088212) (lf 7852564533) (lf 7852564533))) (node (node (lf 32437539397643) (lf 95666437537838) (lf 32437539397643) (lf 32437539397643)) (node (lf 103916399583387) (lf 8855401012569777553438) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810525) (lf 1044959918857977888) (lf 1810525) (lf 1810525)) (node (lf 1148555360443678910) (lf 846764700942467094) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1335435) (lf 3359031) (lf 8117360113933724549152) (lf 1335435)) (node (lf 11476983971) (lf 1035944471454072916) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 9372026949020989390894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789388457) (lf 84671790792716) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 81000833945388945089052676) (lf 3457381) (lf 990895283926433840) (lf 81000833945388945089052676)) (node (lf 11068262641749675245580) (lf 95661135872028) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912858300615) (lf 8412670173988967317582) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718415) (lf 8117261024846317568014) (lf 17114718415) (lf 17114718415))) (node (node (lf 83418980840616371656237060) (lf 1105948) (lf 7674737355146901635140) (lf 83418980840616371656237060)) (node (lf 11363716797751741530148) (lf 1035953265466703900) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 134705007206549) (lf 1022405085873045518) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986798679) (lf 7010483405318030360596) (lf 7986798679) (lf 7986798679))) (node (node (lf 51129505521691) (lf 837768495663366196) (lf 51129505521691) (lf 51129505521691)) (node (lf 4228341791) (lf 927837185984806956) (lf 4228341791) (lf 4228341791)) (node (lf 12913288357382309134366) (lf 1022431476434206768) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3260681) (lf 103364160110614) (lf 3260681) (lf 3260681)))) (node (node (node (lf 188423) (lf 3440961) (lf 107762877497376) (lf 188423)) (node (lf 56628540203047) (lf 16107044869) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028807) (lf 9372080995515052818484) (lf 7047028807) (lf 7047028807)) (node (lf 109412288176133264657432618) (lf 91268860657676) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 113811198828687) (lf 3457393) (lf 8117540266714912718896) (lf 113811198828687)) (node (lf 105015240155307) (lf 102258474139676) (lf 105015240155307) (lf 105015240155307)) (node (lf 62127843434513) (lf 9372026966613175435342) (lf 62127843434513) (lf 62127843434513)) (node (lf 1085498367919390896) (lf 7674638246268285353998) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 118208171548823) (lf 954849991347306526) (lf 990900775981645894) (lf 118208171548823)) (node (lf 6936804533563976614036) (lf 7600842271570151194654) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 124804502634516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135256306680024) (lf 7674638249566820237332) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 34636831121435) (lf 8926101558) (lf 34636831121435) (lf 34636831121435)) (node (lf 69823216672799) (lf 963886874261880876) (lf 69823216672799) (lf 69823216672799)) (node (lf 1859747) (lf 2056380) (lf 1859747) (lf 1859747)) (node (lf 3227925) (lf 6125039693076896153626) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1253511) (lf 3359055) (lf 101166076067876) (lf 1253511)) (node (lf 3825541157) (lf 1135033558861054054) (lf 3825541157) (lf 3825541157)) (node (lf 15638143177) (lf 15435874358) (lf 15638143177) (lf 15638143177)) (node (lf 7584194661) (lf 7305766414088694906892) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436219409) (lf 3416479) (lf 104466221875262) (lf 5436219409)) (node (lf 3288719405) (lf 1135009369000722460) (lf 3288719405) (lf 3288719405)) (node (lf 14430150867) (lf 138552827412566) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 7969885230639977381902) (lf 2007251) (lf 2007251))) (node (node (lf 5972959257) (lf 102263507337260) (lf 5972959257) (lf 5972959257)) (node (lf 3825655849) (lf 1026907583170576414) (lf 3825655849) (lf 3825655849)) (node (lf 48934106603545) (lf 1022418280818081818) (lf 48934106603545) (lf 48934106603545)) (node (lf 1711436586065690716) (lf 8117504222524730900500) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 52231030431767) (lf 12483338298) (lf 52231030431767) (lf 52231030431767)) (node (lf 175926021652528) (lf 98967723868206) (lf 175926021652528) (lf 175926021652528)) (node (lf 1892455) (lf 124809334472796) (lf 1892455) (lf 1892455)) (node (lf 3473693) (lf 8117360110635189665818) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 548875) (lf 3506477) (lf 10335535130) (lf 548875)) (node (lf 2214846489) (lf 1080977169192976462) (lf 2214846489) (lf 2214846489)) (node (lf 97926681115941660810297348) (lf 9371900848231422787630) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454227529) (lf 5903633720499123699724) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403029131) (lf 3178845) (lf 7231979452087373643814) (lf 10403029131)) (node (lf 3020251147) (lf 98959536521244) (lf 3020251147) (lf 3020251147)) (node (lf 100344827939107644646129676) (lf 14227767372) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927759) (lf 81373390077966) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 8925921308) (lf 882809986878046270) (lf 14161191059)) (node (lf 3691421747) (lf 1135023662652096540) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726246480931749908) (lf 1022405085738827788) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007253) (lf 846761402273316884) (lf 2007253) (lf 2007253))) (node (node (lf 10404224882845128286218) (lf 954858787440328750) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 9224227824150619963546) (lf 131951999451166) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718491165) (lf 1022418281489170468) (lf 68725718491165) (lf 68725718491165)) (node (lf 3162371) (lf 720658410059857942) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597603) (lf 3522871) (lf 855787294031331360) (lf 1597603)) (node (lf 55528894341157) (lf 1144030862645379156) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486189767) (lf 12080218164) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175145129) (lf 846764700271378444) (lf 16175145129) (lf 16175145129))) (node (node (lf 9463480452) (lf 3408231) (lf 8117423173124600873008) (lf 9463480452)) (node (lf 11068532859376786243596) (lf 98959670804508) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 131405666967695) (lf 117661569302606) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129454063665) (lf 7010483402019495477262) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7822230218758660702340) (lf 126450682527751) (lf 936856480941473860) (lf 7822230218758660702340)) (node (lf 11363716797751741415444) (lf 1135033558256893980) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9003002018649834406036) (lf 1022431474152505358) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023655) (lf 720657310548230164) (lf 2023655) (lf 2023655))) (node (node (lf 18143888187405) (lf 954862082686615559) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523341879) (lf 12080021548) (lf 8523341879) (lf 8523341879)) (node (lf 14564335777) (lf 15235153968) (lf 14564335777) (lf 14564335777)) (node (lf 3195149) (lf 104463671476246) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1237127) (lf 3227973) (lf 114359947362336) (lf 1237127)) (node (lf 127005338427555) (lf 16912523388) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973352521) (lf 1144016568389681206) (lf 5973352521) (lf 5973352521)) (node (lf 1941675) (lf 7231916387398939181068) (lf 1941675) (lf 1941675))) (node (node (lf 7600842271574581174406) (lf 3359091) (lf 11811930160) (lf 7600842271574581174406)) (node (lf 105015240155279) (lf 117653515976732) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396716465226405969936) (lf 125358553464916) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 958563) (lf 101164599672846) (lf 958563) (lf 958563))) (node (node (lf 963853893275631750) (lf 10604306462) (lf 118761215164496) (lf 963853893275631750)) (node (lf 9002857884217955877012) (lf 810734799445983262) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 1022405086409916438) (lf 135804250415303) (lf 135804250415303)) (node (lf 135255501242552) (lf 855787293226024980) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 52229017165847) (lf 1089590) (lf 52229017165847) (lf 52229017165847)) (node (lf 140200551866527) (lf 1080981565829988396) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076773038304280644) (lf 16845881406) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162391) (lf 7231844337501482516506) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253509) (lf 3178833) (lf 104464611000356) (lf 1253509)) (node (lf 7046897705) (lf 1144046255673950320) (lf 7046897705) (lf 7046897705)) (node (lf 13893198019) (lf 1144039658134208566) (lf 13893198019) (lf 13893198019)) (node (lf 8389501029) (lf 104463000387596) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940559) (lf 3539325) (lf 107764756758596) (lf 14026940559)) (node (lf 7583703087) (lf 125351037075484) (lf 7583703087) (lf 7583703087)) (node (lf 14430134419) (lf 9298239994716249522262) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 8117504219226196017166) (lf 2023603) (lf 2023603))) (node (node (lf 12416393367) (lf 117656670355500) (lf 12416393367) (lf 12416393367)) (node (lf 12416622745) (lf 7822347315643144585246) (lf 12416622745) (lf 12416622745)) (node (lf 1549287205720621080) (lf 124804905287706) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 1139548161054703836) (lf 990873288190951444) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88521357615247) (lf 1080966174076698682) (lf 88521357615247) (lf 88521357615247)) (node (lf 175925618933792) (lf 927837185984872494) (lf 175925618933792) (lf 175925618933792)) (node (lf 108203214782563297027211302) (lf 15571116136) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178785) (lf 855787293628678170) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1138821) (lf 3440943) (lf 90170691190816) (lf 1138821)) (node (lf 10805829785) (lf 963886877416013908) (lf 10805829785) (lf 10805829785)) (node (lf 1026930679425286276) (lf 131953073193006) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404901) (lf 5903651734897633214476) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11476787339) (lf 3244383) (lf 891803991993270310) (lf 11476787339)) (node (lf 3959775243) (lf 113254932512796) (lf 3959775243) (lf 3959775243)) (node (lf 52232238784583) (lf 15435874380) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449731119) (lf 846759202847375374) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013756563) (lf 113258623778844) (lf 936853182406590526) (lf 12013756563)) (node (lf 12550840499) (lf 1080981565829988380) (lf 12550840499) (lf 12550840499)) (node (lf 121510330785989) (lf 124807187365900) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980549813) (lf 8117261028144852451348) (lf 16980549813) (lf 16980549813))) (node (node (lf 837756402512576650) (lf 11678048302) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12685099188) (lf 8855473070163815612446) (lf 12685099188) (lf 12685099188)) (node (lf 16913244372) (lf 124807187578918) (lf 16913244372) (lf 16913244372)) (node (lf 3416479) (lf 846773497035620374) (lf 3416479) (lf 3416479)))) (node (node (node (lf 172037) (lf 3391803) (lf 103364831199264) (lf 172037)) (node (lf 125905424130211) (lf 1026938371710943318) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486430125394151096454) (lf 116560312827956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893003) (lf 720652912501719052) (lf 893003) (lf 893003))) (node (node (lf 81604190059559036492267526) (lf 3260777) (lf 107763951239216) (lf 81604190059559036492267526)) (node (lf 34637904994319) (lf 954862082686615580) (lf 34637904994319) (lf 34637904994319)) (node (lf 936862535504150670) (lf 131955220676686) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507192074449) (lf 87970459942926) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 47832447000599) (lf 139646903238684) (lf 13154107460) (lf 47832447000599)) (node (lf 103915996995749) (lf 783713199668428830) (lf 103915996995749) (lf 103915996995749)) (node (lf 1761367) (lf 1022401787740766228) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 8117306064141126238228) (lf 16577781975) (lf 16577781975))) (node (node (lf 10477894764999764770828) (lf 1026919680013271092) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 34638576148527) (lf 139646432886828) (lf 34638576148527) (lf 34638576148527)) (node (lf 14765654176) (lf 1044959920468590648) (lf 14765654176) (lf 14765654176)) (node (lf 3326221) (lf 936831192174034966) (lf 3326221) (lf 3326221)))) (node (node (node (lf 598023) (lf 3227975) (lf 127554087092256) (lf 598023)) (node (lf 1035923583082487942) (lf 17046757502) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027399367) (lf 13825065014) (lf 14027399367) (lf 14027399367)) (node (lf 1958059) (lf 828739303558807564) (lf 1958059) (lf 1958059))) (node (node (lf 2214731791) (lf 3506547) (lf 104465953177656) (lf 2214731791)) (node (lf 131404458745999) (lf 131948911968284) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448465) (lf 139652204838996) (lf 14027448465) (lf 14027448465)) (node (lf 974931) (lf 12617629710) (lf 974931) (lf 974931))) (node (node (lf 1677910037) (lf 1080950781048127518) (lf 990910671586295896) (lf 1677910037)) (node (lf 31339772698647) (lf 86866519310366) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 1130507970141470742) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007675) (lf 103364025892884) (lf 1007675) (lf 1007675))) (node (node (lf 17044242358287) (lf 126452763508790) (lf 17044242358287) (lf 17044242358287)) (node (lf 139650796044446) (lf 16107044908) (lf 139650796044446) (lf 139650796044446)) (node (lf 130307766132933) (lf 1022438074980466758) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293463) (lf 720660609083113498) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1384593) (lf 3342673) (lf 120957285662756) (lf 1384593)) (node (lf 15637749927) (lf 810734797835190300) (lf 15637749927) (lf 15637749927)) (node (lf 44535388921869) (lf 1144016568389828666) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389500973) (lf 108861046964236) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879587985) (lf 3441023) (lf 108864268386374) (lf 11879587985)) (node (lf 7583703081) (lf 954876376337989660) (lf 7583703081) (lf 7583703081)) (node (lf 48933972369429) (lf 131956831289446) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859763) (lf 990869989656068110) (lf 1859763) (lf 1859763))) (node (node (lf 14563877013) (lf 1105964) (lf 14563877013) (lf 14563877013)) (node (lf 11585104751532957909018) (lf 8486430102297896402974) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1777879) (lf 1022408385615937568) (lf 1777879) (lf 1777879)) (node (lf 9335178535360133824700) (lf 5903651740395191353366) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 105014166282383) (lf 622597) (lf 105014166282383) (lf 105014166282383)) (node (lf 13624713411) (lf 1144009971319881774) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 8117206980551277395980) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326241) (lf 7231979445490303877146) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 155653) (lf 3227943) (lf 104463939911706) (lf 155653)) (node (lf 720663361889681550) (lf 131950321729612) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8338874188302428700867) (lf 11677564974) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8781695141208057757862) (lf 7010429357724455305228) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7379454317793767374980) (lf 3424599) (lf 96768163708966) (lf 7379454317793767374980)) (node (lf 15637815465) (lf 10603446300) (lf 15637815465) (lf 15637815465)) (node (lf 51132727140365) (lf 125356808634426) (lf 51132727140365) (lf 51132727140365)) (node (lf 138554573168868) (lf 120955675049996) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1543675923) (lf 86870344319004) (lf 118759873036376) (lf 1543675923)) (node (lf 97318457376912) (lf 1135020364117164060) (lf 97318457376912) (lf 97318457376912)) (node (lf 48933972254741) (lf 139654889193596) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566549) (lf 6789077440436839301140) (lf 8389566549) (lf 8389566549))) (node (node (lf 1269787) (lf 139646903238700) (lf 1269787) (lf 1269787)) (node (lf 105016045559979) (lf 9371900839435329765406) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564368585) (lf 1022438072430329888) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544365527102) (lf 84672461881366) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1204359) (lf 3473717) (lf 7010555469509138186272) (lf 1204359)) (node (lf 11208532131) (lf 14228185172) (lf 11208532131) (lf 11208532131)) (node (lf 47834057990211) (lf 9298194936729743179822) (lf 47834057990211) (lf 47834057990211)) (node (lf 15638257833) (lf 7969687071156861091852) (lf 15638257833) (lf 15638257833))) (node (node (lf 1155085) (lf 3375461) (lf 8117396151526836600880) (lf 1155085)) (node (lf 24741897609229) (lf 131948911886364) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465414) (lf 1144052852273938508) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718439) (lf 5903651735997144842254) (lf 17114718439) (lf 17114718439))) (node (node (lf 83417800140907063963435012) (lf 117656804573212) (lf 120959030493246) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 16107044892) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 1022399588314824718) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800679) (lf 6493974571253223391252) (lf 8523800679) (lf 8523800679))) (node (node (lf 837756402512576650) (lf 1144009971790233646) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1564735) (lf 95661135872044) (lf 1564735) (lf 1564735)) (node (lf 1576312102153994270) (lf 1022418282294476848) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3178761) (lf 891816090379272214) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1351813) (lf 3350935) (lf 7305793446681575456800) (lf 1351813)) (node (lf 8412526037914533249156) (lf 15435874309) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4899528773) (lf 138550545711156) (lf 4899528773) (lf 4899528773)) (node (lf 811051) (lf 90169349013516) (lf 811051) (lf 811051))) (node (node (lf 96217938911371) (lf 3285391) (lf 8117504237917893689392) (lf 96217938911371)) (node (lf 91277957943850287122137102) (lf 1080962874132037660) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712209) (lf 9371972923417646891086) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587536) (lf 91268994875406) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 84023517546404981246148614) (lf 86870344515614) (lf 114362497499206) (lf 84023517546404981246148614)) (node (lf 134702591025317) (lf 1144001175226777630) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641372183) (lf 1022424877485293588) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443580601) (lf 6789194534027151147028) (lf 16443580601) (lf 16443580601))) (node (node (lf 1302559) (lf 1144013270325116980) (lf 1302559) (lf 1302559)) (node (lf 69823216705567) (lf 963883575726948396) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876195) (lf 1540195) (lf 1876195) (lf 1876195)) (node (lf 3326223) (lf 10067099670) (lf 3326223) (lf 3326223)))) (node (node (node (lf 79791760605869320014184452) (lf 3457357) (lf 96768029491236) (lf 79791760605869320014184452)) (node (lf 3825541159) (lf 1144039658604183652) (lf 3825541159) (lf 3825541159)) (node (lf 15638012101) (lf 1035945568885194806) (lf 15638012101) (lf 15638012101)) (node (lf 1663147) (lf 990895281510514700) (lf 1663147) (lf 1663147))) (node (node (lf 5435957261) (lf 3219847) (lf 882809993186279486) (lf 5435957261)) (node (lf 8781505959783715618958) (lf 12482723868) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 125358687682646) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 7674728318260832927758) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825410069) (lf 95666571690028) (lf 127558113624156) (lf 3825410069)) (node (lf 1515577) (lf 9371783745845017919518) (lf 1515577) (lf 1515577)) (node (lf 1108004270018969750) (lf 1022405086678351898) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 14020088513050675347548) (lf 882786897133862932) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 52231030431771) (lf 102263507484730) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228259873) (lf 1144052852273938476) (lf 4228259873) (lf 4228259873)) (node (lf 8707908163813707907236) (lf 15235416144) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277083) (lf 846773497304055834) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548871) (lf 3391789) (lf 118757591285786) (lf 548871)) (node (lf 855771350710796430) (lf 13825064965) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 55531042086981) (lf 113261375242286) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 8117234002149041668108) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812062219) (lf 3227993) (lf 855787294433984550) (lf 1812062219)) (node (lf 3154485291) (lf 1134993975837704220) (lf 3154485291) (lf 3154485291)) (node (lf 100344237589254090412032012) (lf 139650460008506) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584211023) (lf 6493920524759159963662) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 95666571690012) (lf 127555966140510) (lf 10134659219)) (node (lf 1080961229026295952) (lf 1026937269984591900) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 102762089264516544363790356) (lf 9298240003512342544486) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852433461) (lf 8117243013746342936596) (lf 7852433461) (lf 7852433461))) (node (node (lf 85231410240267290920763402) (lf 837765197128482862) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 9371909846634584522782) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725718556749) (lf 15235022880) (lf 68725718556749) (lf 68725718556749)) (node (lf 140204511772862) (lf 7305631311597431685142) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 1597579) (lf 3408183) (lf 792721501656055840) (lf 1597579)) (node (lf 12013854883) (lf 1080980467727859796) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 9372080992216517935150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241481) (lf 6051252709085342334988) (lf 15638241481) (lf 15638241481))) (node (node (lf 81000834017446539126980612) (lf 3506533) (lf 103365904941104) (lf 81000834017446539126980612)) (node (lf 11068532859376786292772) (lf 11677319196) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912858300559) (lf 8486457150283939741774) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718383) (lf 693632414249074702) (lf 17114718383) (lf 17114718383))) (node (node (lf 117110136316053) (lf 125351036682245) (lf 891820484667686980) (lf 117110136316053)) (node (lf 11363716797751741530132) (lf 1135032458745249820) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 134704470204565) (lf 1022413881966198798) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986798647) (lf 7231844334202947633172) (lf 7986798647) (lf 7986798647))) (node (node (lf 15944730714125) (lf 98964972601396) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341883) (lf 11677319212) (lf 8523341883) (lf 8523341883)) (node (lf 14832836817) (lf 96763667791920) (lf 14832836817) (lf 14832836817)) (node (lf 3293449) (lf 12617695254) (lf 3293449) (lf 3293449)))) (node (node (node (lf 319495) (lf 3522881) (lf 7674737335355692335136) (lf 319495)) (node (lf 88858040197222780681601030) (lf 16107217008) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416069) (lf 954865381221548086) (lf 5436416069) (lf 5436416069)) (node (lf 1958125) (lf 6789194529629104635916) (lf 1958125) (lf 1958125))) (node (node (lf 6420178585566483398790) (lf 3482023) (lf 118759067680816) (lf 6420178585566483398790)) (node (lf 97318524510351) (lf 5100716060) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396576851988690042896) (lf 117661971955796) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1085498367650955440) (lf 8117360104038119899150) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 118208171532435) (lf 963857190736281630) (lf 120959567364166) (lf 118208171532435)) (node (lf 9002857885867424759972) (lf 95668115193886) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 15234924564) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135256306679992) (lf 8117360107336654782484) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 52229017165851) (lf 113254932594695) (lf 52229017165851) (lf 52229017165851)) (node (lf 69823216607263) (lf 14227767340) (lf 69823216607263) (lf 69823216607263)) (node (lf 1876069) (lf 138001460740158) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 6493974574551758274586) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1384583) (lf 3440975) (lf 990895283121127460) (lf 1384583)) (node (lf 7046766629) (lf 1144040758115811430) (lf 7046766629) (lf 7046766629)) (node (lf 8560262142083443769540) (lf 16107044918) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389533805) (lf 7969849200743446724620) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731956877) (lf 3441021) (lf 12752224318) (lf 9731956877)) (node (lf 62125695688749) (lf 1144016568389681180) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295916739) (lf 139652339056726) (lf 14295916739) (lf 14295916739)) (node (lf 2007219) (lf 8117459183229922230286) (lf 2007219) (lf 2007219))) (node (node (lf 5973155865) (lf 8926101548) (lf 5973155865) (lf 5973155865)) (node (lf 3825655833) (lf 1080950779504328734) (lf 3825655833) (lf 3825655833)) (node (lf 12691760790363645214744) (lf 124807187480602) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14020088513050675347548) (lf 936830092662407188) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 52231030431759) (lf 1026922976333217797) (lf 52231030431759) (lf 52231030431759)) (node (lf 175926021652512) (lf 9371756733043346669614) (lf 175926021652512) (lf 175926021652512)) (node (lf 57731273252903) (lf 15235514460) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490077) (lf 96767358402586) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286739) (lf 3522861) (lf 127553684439066) (lf 286739)) (node (lf 2214846481) (lf 1135020364721520718) (lf 2214846481) (lf 2214846481)) (node (lf 125908377182403) (lf 117659421818926) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454227497) (lf 7010438364923710062604) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11476770955) (lf 3244381) (lf 8117423167627042734118) (lf 11476770955)) (node (lf 3154468899) (lf 3624239132) (lf 3154468899) (lf 3154468899)) (node (lf 100344827939109294114897932) (lf 1144030862041055308) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449927727) (lf 5903633721598635327502) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403111059) (lf 3624108039) (lf 107764890763326) (lf 10403111059)) (node (lf 3959857203) (lf 1144030862041055260) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726248130400518164) (lf 792710506875322380) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007221) (lf 7010456383720266088468) (lf 2007221) (lf 2007221))) (node (node (lf 10404224882845061103626) (lf 963865986695086126) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9224218816401005428890) (lf 138549069316126) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1567303803253391388) (lf 124807187562532) (lf 1567303803253391388) (lf 1567303803253391388)) (node (lf 3195139) (lf 87970996813846) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 882808891795603488) (lf 7158066364012550996100)) (node (lf 88253503491431971867082756) (lf 14362001413) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118211393151171) (lf 1080962874132234292) (lf 118211393151171) (lf 118211393151171)) (node (lf 8855486620552901755048) (lf 7010483400919983849484) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9664831620) (lf 3424615) (lf 104465416306736) (lf 9664831620)) (node (lf 1433647) (lf 837768490630152220) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 8486466157483194499150) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510992464) (lf 7674566188674247294990) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 954862087049461892) (lf 126452897726492) (lf 8560226106682844512324) (lf 954862087049461892)) (node (lf 103916265447603) (lf 1144040757645852700) (lf 103916265447603) (lf 103916265447603)) (node (lf 9002984002601856041108) (lf 1022438071222370318) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023639) (lf 87970862596116) (lf 2023639) (lf 2023639))) (node (node (lf 51129505521685) (lf 963869285229969460) (lf 51129505521685) (lf 51129505521685)) (node (lf 4228243487) (lf 1144013269854748716) (lf 4228243487) (lf 4228243487)) (node (lf 14765719760) (lf 11812167728) (lf 14765719760) (lf 14765719760)) (node (lf 3244301) (lf 107762206408726) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1368199) (lf 3260741) (lf 990879885260718112) (lf 1368199)) (node (lf 783718705347707014) (lf 17046683653) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047094345) (lf 622646) (lf 7047094345) (lf 7047094345)) (node (lf 1958115) (lf 7674638245168773726220) (lf 1958115) (lf 1958115))) (node (node (lf 7600842271574514024582) (lf 3391859) (lf 127555160834096) (lf 7600842271574514024582)) (node (lf 131404458762415) (lf 442396) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027448521) (lf 126458065109076) (lf 14027448521) (lf 14027448521)) (node (lf 958547) (lf 855787292823371790) (lf 958547) (lf 958547))) (node (node (lf 963857191877664902) (lf 1026907585385365534) (lf 990906273539784784) (lf 963857191877664902)) (node (lf 9002857885867424645268) (lf 98966650126366) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 1022408384944848918) (lf 119311441649815) (lf 119311441649815)) (node (lf 134155989614776) (lf 882808890990297108) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 34636831121423) (lf 442375) (lf 34636831121423) (lf 34636831121423)) (node (lf 140200551768223) (lf 1144031961552699436) (lf 140200551768223) (lf 140200551768223)) (node (lf 107598678076773038304280612) (lf 124807723860036) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211543) (lf 7674566195271317061658) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384581) (lf 3211601) (lf 107763145932836) (lf 1384581)) (node (lf 11342766245) (lf 1144052852743716988) (lf 11342766245) (lf 11342766245)) (node (lf 13893197963) (lf 954865381221695546) (lf 13893197963) (lf 13893197963)) (node (lf 7315693645) (lf 8117450174931155845132) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715085) (lf 3359103) (lf 13154877508) (lf 10805715085)) (node (lf 3288703017) (lf 126450682920988) (lf 3288703017) (lf 3288703017)) (node (lf 963886882651390098) (lf 126459138850916) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2056419) (lf 114358739402766) (lf 2056419) (lf 2056419))) (node (node (lf 14563877015) (lf 360453) (lf 14563877015) (lf 14563877015)) (node (lf 101716906541208) (lf 7896134291938117009438) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564384981) (lf 137999044821018) (lf 14564384981) (lf 14564384981)) (node (lf 1139548161054703804) (lf 120956211920916) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 105014166282395) (lf 1135009369605242938) (lf 105014166282395) (lf 105014166282395)) (node (lf 1597507) (lf 11677384750) (lf 1597507) (lf 1597507)) (node (lf 131407277777095) (lf 5460875833932270125068) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211553) (lf 990895282450038810) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 6494001599448057430048) (lf 1204357)) (node (lf 10805829777) (lf 963886877550231636) (lf 10805829777) (lf 10805829777)) (node (lf 8412670170696942895236) (lf 138550143057966) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257893) (lf 6493947545257412608012) (lf 15638257893) (lf 15638257893))) (node (node (lf 13624270987) (lf 3277151) (lf 108862791794726) (lf 13624270987)) (node (lf 12550791339) (lf 116553870049308) (lf 12550791339) (lf 12550791339)) (node (lf 44535523106831) (lf 16107044940) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194343) (lf 7305586271203111387150) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 113258757996572) (lf 114361960628286) (lf 14161240211)) (node (lf 12148170915) (lf 1135024762163740700) (lf 12148170915) (lf 12148170915)) (node (lf 121510330785941) (lf 1022421578413490188) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443547861) (lf 693635712783958036) (lf 16443547861) (lf 16443547861))) (node (node (lf 86871821664394) (lf 1026916381478387758) (lf 86871821664394) (lf 86871821664394)) (node (lf 138551150198964) (lf 9371981904228622581790) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364418639) (lf 1022424878693253158) (lf 69825364418639) (lf 69825364418639)) (node (lf 3449251) (lf 8117360108436166410262) (lf 3449251) (lf 3449251)))) (node (node (node (lf 303109) (lf 3440955) (lf 12617777184) (lf 303109)) (node (lf 125906229436579) (lf 1135024762768031830) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466154191170060422) (lf 9371900851529957670964) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 892971) (lf 87970325725196) (lf 892971) (lf 892971))) (node (node (lf 81605370651179753903570950) (lf 3309929) (lf 7674737344151785357360) (lf 81605370651179753903570950)) (node (lf 34637770711055) (lf 963869282075574300) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781587041621250719886) (lf 138552290541646) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192074417) (lf 90169483231246) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 30238650327059) (lf 86870344433694) (lf 7969930297422576746566) (lf 30238650327059)) (node (lf 103915996995733) (lf 86866519228446) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232775721031) (lf 1022405086275698708) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577798361) (lf 90169885884436) (lf 16577798361) (lf 16577798361))) (node (node (lf 10478164982626875818004) (lf 1026919677798285319) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 34638576148511) (lf 12482723884) (lf 34638576148511) (lf 34638576148511)) (node (lf 14497218720) (lf 15235219512) (lf 14497218720) (lf 14497218720)) (node (lf 3162383) (lf 114359276273686) (lf 3162383) (lf 3162383)))) (node (node (node (lf 204817) (lf 3260743) (lf 6789149506826970382372) (lf 204817)) (node (lf 1035923583015338118) (lf 1035953267547095140) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270279) (lf 1035941170838618166) (lf 14564270279) (lf 14564270279)) (node (lf 1859787) (lf 101164465455116) (lf 1859787) (lf 1859787))) (node (node (lf 3288473615) (lf 3539315) (lf 107764488110136) (lf 3288473615)) (node (lf 7010555477762724118670) (lf 138546787041308) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178595473) (lf 9371972926716181774420) (lf 132505178595473) (lf 132505178595473)) (node (lf 974899) (lf 8117423154432903200782) (lf 974899) (lf 974899))) (node (node (lf 2214797335) (lf 1134993976442454046) (lf 120960775323736) (lf 2214797335)) (node (lf 34638307581975) (lf 10603642910) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270019068102) (lf 1022425977131155478) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2072827) (lf 12617678868) (lf 2072827) (lf 2072827))) (node (node (lf 34636696870935) (lf 131950321729590) (lf 34636696870935) (lf 34636696870935)) (node (lf 1144019321196232862) (lf 16912449580) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 128108474179749) (lf 124807858077766) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326231) (lf 87971265249306) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646737) (lf 3375445) (lf 11006623780) (lf 1646737)) (node (lf 11879653541) (lf 86865042718748) (lf 11879653541) (lf 11879653541)) (node (lf 42336231399437) (lf 113262180548666) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 936825694615896076) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027071633) (lf 3473791) (lf 13289095238) (lf 14027071633)) (node (lf 7583703057) (lf 963883575726948380) (lf 7583703057) (lf 7583703057)) (node (lf 51132995624981) (lf 138553901154406) (lf 51132995624981) (lf 51132995624981)) (node (lf 1728691) (lf 120955809267726) (lf 1728691) (lf 1728691))) (node (node (lf 12416458905) (lf 125353251864620) (lf 12416458905) (lf 12416458905)) (node (lf 11585104751532957843482) (lf 9298086841542593069086) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14564384921) (lf 1022413883174158368) (lf 14564384921) (lf 14564384921)) (node (lf 2089087) (lf 846761402407534614) (lf 2089087) (lf 2089087))) (node (node (lf 87421577519247) (lf 1089612) (lf 87421577519247) (lf 87421577519247)) (node (lf 14161584323) (lf 837765193303277614) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 5682263784414951669772) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195173) (lf 7305766421785276301338) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 548869) (lf 3260711) (lf 891797394923503642) (lf 548869)) (node (lf 855771900802187414) (lf 138547391594572) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1613893) (lf 1144009971320061998) (lf 1613893) (lf 1613893)) (node (lf 9076843046387410583718) (lf 7231790286609372577804) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1138699) (lf 3473751) (lf 7231952430489609371686) (lf 1138699)) (node (lf 15637881001) (lf 1026907583170199580) (lf 15637881001) (lf 15637881001)) (node (lf 59928820162573) (lf 126456320278586) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 9396011020) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 86870478536732) (lf 14497054808) (lf 1812111379)) (node (lf 131953275027624) (lf 1144027563506122780) (lf 131953275027624) (lf 131953275027624)) (node (lf 64327403610133) (lf 9371981942711529554020) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389566517) (lf 7010438369321756573716) (lf 8389566517) (lf 8389566517))) (node (node (lf 32437673631771) (lf 139647037456428) (lf 32437673631771) (lf 32437673631771)) (node (lf 105016045559963) (lf 117658348077086) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777865) (lf 124805307940896) (lf 1777865) (lf 1777865)) (node (lf 115457101795695841518534718) (lf 6493974572352735019030) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335431) (lf 3506485) (lf 7305703374689027883040) (lf 1335431)) (node (lf 11476967587) (lf 1026937272199315540) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 9371981913024715604014) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175145189) (lf 8117261023746805940236) (lf 16175145189) (lf 16175145189))) (node (node (lf 42334217805837) (lf 3391845) (lf 8560118009296671146032) (lf 42334217805837)) (node (lf 26941055082509) (lf 138546786959388) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 7896161339924160348238) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 6493947546356924235790) (lf 16040911055) (lf 16040911055))) (node (node (lf 83418980732527781374738436) (lf 229381) (lf 12751454270) (lf 83418980732527781374738436)) (node (lf 29140480991253) (lf 16912449564) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771093) (lf 1022401787338113038) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523800663) (lf 6789122476433113088020) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888236565) (lf 1144009971924451374) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228341815) (lf 837765192095219756) (lf 4228341815) (lf 4228341815)) (node (lf 1576329145188270110) (lf 124807187660848) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 3211529) (lf 972880883672088598) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1613957) (lf 3375425) (lf 7674728328156437577760) (lf 1613957)) (node (lf 1026919682362613892) (lf 15436128358) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5436416071) (lf 139650057355316) (lf 5436416071) (lf 5436416071)) (node (lf 1007659) (lf 6494001588452941152268) (lf 1007659) (lf 1007659))) (node (node (lf 113810124955787) (lf 3375473) (lf 936845485825196080) (lf 113810124955787)) (node (lf 91277957943849737030778894) (lf 1135006070465789980) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434573) (lf 9371981930616901648462) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367919587504) (lf 7010555459613533536270) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 84023517546408279848181766) (lf 86870478913566) (lf 972886377472131142) (lf 84023517546408279848181766)) (node (lf 134702591025301) (lf 6641611579735509680158) (lf 134702591025301) (lf 134702591025301)) (node (lf 65427317907479) (lf 1022435872601735188) (lf 65427317907479) (lf 65427317907479)) (node (lf 16443449529) (lf 846773496901402644) (lf 16443449529) (lf 16443449529))) (node (node (lf 18144022454295) (lf 1144013270459334708) (lf 18144022454295) (lf 18144022454295)) (node (lf 34638307647519) (lf 13825065004) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892579) (lf 1859772) (lf 1892579) (lf 1892579)) (node (lf 3178773) (lf 127553416003606) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1106053) (lf 3490125) (lf 7231952429390097743908) (lf 1106053)) (node (lf 7046766631) (lf 1144039658738401380) (lf 7046766631) (lf 7046766631)) (node (lf 14564335817) (lf 1144031961552699446) (lf 14564335817) (lf 14564335817)) (node (lf 9224444023323630321834) (lf 103363489021964) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288604689) (lf 3375485) (lf 936853188714823742) (lf 3288604689)) (node (lf 8781505959233624260750) (lf 1026922976333217820) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 126458199326806) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 882783598598979598) (lf 2023669) (lf 2023669))) (node (node (lf 5972893717) (lf 98964972404780) (lf 15570108510) (lf 5972893717)) (node (lf 3825655861) (lf 927828389892030494) (lf 3825655861) (lf 3825655861)) (node (lf 1108003719927611542) (lf 1130491477735243802) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1711436586065756268) (lf 107762072190996) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 34636696838159) (lf 954865384510095418) (lf 34636696838159) (lf 34636696838159)) (node (lf 3825606689) (lf 810743594062610478) (lf 3825606689) (lf 3825606689)) (node (lf 9003056068993060733092) (lf 124809066037336) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391773) (lf 7010555466210603302938) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155659) (lf 3440941) (lf 990876586725834778) (lf 155659)) (node (lf 1318945) (lf 13825515598) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 8486430111093989425198) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243913) (lf 666609716973174796) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2885902347) (lf 3277145) (lf 103365233852454) (lf 2885902347)) (node (lf 3020251171) (lf 1144001175226662940) (lf 3020251171) (lf 3020251171)) (node (lf 100344827885064449117683724) (lf 13825065036) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584210991) (lf 8117234003248553295886) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 98964972404764) (lf 1540190) (lf 10403094675)) (node (lf 131953274978448) (lf 1035944469373550620) (lf 131953274978448) (lf 131953274978448)) (node (lf 102762974726248130400632852) (lf 1022398488668962828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2072821) (lf 82473304375316) (lf 2072821) (lf 2072821))) (node (node (lf 10404098780955983101962) (lf 95666437718062) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9224227824150620029098) (lf 125354929586206) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51132995575837) (lf 16845635616) (lf 51132995575837) (lf 51132995575837)) (node (lf 140204511707326) (lf 7969714098252183502870) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1335443) (lf 3424567) (lf 96767761055776) (lf 1335443)) (node (lf 8338730055520019054755) (lf 1135023663256404052) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768226848774) (lf 12080037940) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638241449) (lf 6125039685380314759180) (lf 15638241449) (lf 15638241449))) (node (node (lf 81000834017453136398098436) (lf 3539301) (lf 12617908272) (lf 81000834017453136398098436)) (node (lf 11068532859376786292748) (lf 1035923578652311580) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 131405666967751) (lf 9298113889528636407886) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040714415) (lf 84671925010446) (lf 16040714415) (lf 16040714415))) (node (node (lf 810731505810817156) (lf 125353251864604) (lf 8560181070686570725444) (lf 810731505810817156)) (node (lf 93091568007182266614972436) (lf 1144039658134208540) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9003002018649834406084) (lf 124807187382286) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986667575) (lf 7674566191972782178324) (lf 7986667575) (lf 7986667575))) (node (node (lf 51129237069845) (lf 927840488210939956) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228309039) (lf 1144009971319816236) (lf 4228309039) (lf 4228309039)) (node (lf 14832836769) (lf 1044959919931719728) (lf 14832836769) (lf 14832836769)) (node (lf 3326217) (lf 8117423158830949711894) (lf 3326217) (lf 3326217)))) (node (node (node (lf 581639) (lf 3547567) (lf 8117504229121800667168) (lf 581639)) (node (lf 127004935774371) (lf 16107233392) (lf 127004935774371) (lf 127004935774371)) (node (lf 5973286981) (lf 12482723894) (lf 5973286981) (lf 5973286981)) (node (lf 1941731) (lf 846773496364531724) (lf 1941731) (lf 1941731))) (node (node (lf 7600770206283894702214) (lf 3506545) (lf 990888681353740336) (lf 7600770206283894702214)) (node (lf 105015240155303) (lf 113254932594716) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901283135817486237712) (lf 8412679184486756958292) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1085497268139327664) (lf 792711606051405838) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 711652314142883974) (lf 10603446277) (lf 13288325190) (lf 711652314142883974)) (node (lf 9002857885867424759956) (lf 8855220868584682405918) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 1022401787874983958) (lf 119311441748167) (lf 119311441748167)) (node (lf 135256306548920) (lf 96766955749396) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 18144022421519) (lf 116557158711350) (lf 18144022421519) (lf 18144022421519)) (node (lf 105015911243935) (lf 1144030862041055276) (lf 105015911243935) (lf 105015911243935)) (node (lf 64328477483045) (lf 1044959920871243838) (lf 64328477483045) (lf 64328477483045)) (node (lf 3293461) (lf 846764701210902554) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1646727) (lf 3457359) (lf 103365099634724) (lf 1646727)) (node (lf 3825606697) (lf 1144040758250029158) (lf 3825606697) (lf 3825606697)) (node (lf 1663051) (lf 16912449590) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 8117423153333391573004) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715087) (lf 3473789) (lf 972885284268736580) (lf 10805715087)) (node (lf 3288719401) (lf 117653516156956) (lf 3288719401) (lf 3288719401)) (node (lf 14295916691) (lf 9371972927815693402198) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 891790797853736974) (lf 2023651) (lf 2023651))) (node (node (lf 10268893333) (lf 113258623778860) (lf 10268893333) (lf 10268893333)) (node (lf 11511025036863824265240) (lf 1134993975838081054) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691760790363645214744) (lf 1130507970409906202) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 139104664395965) (lf 114359142055956) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 86441664369572614550765582) (lf 1026922978548154426) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 175926021586976) (lf 837765192095285294) (lf 175926021586976) (lf 175926021586976)) (node (lf 108203214782563847118798918) (lf 16846127196) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522845) (lf 828747000140202010) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548883) (lf 3359023) (lf 6493992592248802672672) (lf 548883)) (node (lf 2214830105) (lf 1135020364855738446) (lf 2214830105) (lf 2214830105)) (node (lf 125908377215173) (lf 8855401021365870575662) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282128667113555558440) (lf 8117243009348296425484) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624254603) (lf 3342685) (lf 104464745218086) (lf 13624254603)) (node (lf 3959808043) (lf 102258474057756) (lf 3959808043) (lf 3959808043)) (node (lf 1695823) (lf 14362001484) (lf 1695823) (lf 1695823)) (node (lf 8523735119) (lf 6124994650483552600078) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013723795) (lf 8926101532) (lf 891817186132803646) (lf 12013723795)) (node (lf 3959873587) (lf 14362001436) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530437) (lf 792710508485935116) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980549861) (lf 7674539170375017906196) (lf 16980549861) (lf 16980549861))) (node (node (lf 102815008776339) (lf 11677319173) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224227823600260169882) (lf 139648580960286) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1567320846287667228) (lf 15235055652) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 3260675) (lf 90170020102166) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3309881) (lf 972880884343177248) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 14362386518) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023109831) (lf 113261777895476) (lf 127008023109831) (lf 127008023109831)) (node (lf 909421) (lf 7674566187574735667212) (lf 909421) (lf 909421))) (node (node (lf 1171471) (lf 3457383) (lf 7674728336952530599984) (lf 1171471)) (node (lf 34637904994343) (lf 98961147199516) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405532684431) (lf 125358150811726) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488510992432) (lf 8117288046444081840142) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 954862087250813060) (lf 131948911755269) (lf 114362363281476) (lf 954862087250813060)) (node (lf 101716973740197) (lf 1144046255204073500) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 15234875406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783975) (lf 6789140490831622602772) (lf 17114783975) (lf 17114783975))) (node (node (lf 51129505521677) (lf 12080021509) (lf 51129505521677) (lf 51129505521677)) (node (lf 8523341871) (lf 102258474139692) (lf 8523341871) (lf 8523341871)) (node (lf 120960776274080) (lf 16845766704) (lf 120960776274080) (lf 120960776274080)) (node (lf 3260685) (lf 7674737329858134196246) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1630343) (lf 3342661) (lf 120957017227296) (lf 1630343)) (node (lf 8486285992611741450374) (lf 17046741118) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047159881) (lf 139646433067062) (lf 7047159881) (lf 7047159881)) (node (lf 2056431) (lf 8117360102938608271372) (lf 2056431) (lf 2056431))) (node (node (lf 1187857) (lf 3424627) (lf 855787295641944120) (lf 1187857)) (node (lf 105015105904783) (lf 125351036895260) (lf 105015105904783) (lf 105015105904783)) (node (lf 132505178595529) (lf 131955623329876) (lf 132505178595529) (lf 132505178595529)) (node (lf 958515) (lf 990895281644732430) (lf 958515) (lf 958515))) (node (node (lf 963857191810515078) (lf 1035914784640122910) (lf 120960238452816) (lf 963857191810515078)) (node (lf 34638441930791) (lf 9371756724247253647390) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415255) (lf 1022413882503069718) (lf 135804250415255) (lf 135804250415255)) (node (lf 1024123) (lf 972880883537870868) (lf 1024123) (lf 1024123))) (node (node (lf 52229017165839) (lf 1105974) (lf 52229017165839) (lf 52229017165839)) (node (lf 105015844126878) (lf 15301640236) (lf 105015844126878) (lf 105015844126878)) (node (lf 107598382910851810972958756) (lf 15235317828) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3227927) (lf 7969714100451206758426) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1646725) (lf 3244369) (lf 108862657576996) (lf 1646725)) (node (lf 11879653543) (lf 1144052852877934716) (lf 11879653543) (lf 11879653543)) (node (lf 113263322349706) (lf 963872580610654266) (lf 113263322349706) (lf 113263322349706)) (node (lf 7315693613) (lf 882782499087351820) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456909) (lf 3383707) (lf 972886383780364358) (lf 11879456909)) (node (lf 3288702993) (lf 131948912148508) (lf 3288702993) (lf 3288702993)) (node (lf 1744981) (lf 131956697071716) (lf 1744981) (lf 1744981)) (node (lf 2056403) (lf 972855591146553358) (lf 2056403) (lf 2056403))) (node (node (lf 10805780629) (lf 1089580) (lf 10805780629) (lf 10805780629)) (node (lf 1531963) (lf 113260301500446) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 15234973722) (lf 14564384981) (lf 14564384981)) (node (lf 1139548161054572732) (lf 9932881940) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88521357582479) (lf 1144016568860000314) (lf 88521357582479) (lf 88521357582479)) (node (lf 4765294659) (lf 1035923578652377134) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288199) (lf 5903597691702104670220) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244321) (lf 103364428546074) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1335429) (lf 3309873) (lf 846768000148488224) (lf 1335429)) (node (lf 88521290481808) (lf 14227767301) (lf 88521290481808) (lf 88521290481808)) (node (lf 1026937276495052932) (lf 139649654702126) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108608659625) (lf 846761401736445964) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 11476885643) (lf 3318163) (lf 936839988267057190) (lf 11476885643)) (node (lf 11745452171) (lf 117653515894812) (lf 11745452171) (lf 11745452171)) (node (lf 52232238784527) (lf 16912449612) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114734831) (lf 8117243010447808053262) (lf 17114734831) (lf 17114734831))) (node (node (lf 7748434236364146507923) (lf 116557158711324) (lf 972881979425620030) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 1144031961552699420) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 1022438071088152588) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547829) (lf 84672327663636) (lf 16443547829) (lf 16443547829))) (node (node (lf 102265185853586) (lf 1035923580733145134) (lf 102265185853586) (lf 102265185853586)) (node (lf 138551150198964) (lf 9298239963929923944478) (lf 138551150198964) (lf 138551150198964)) (node (lf 52232641437727) (lf 1022425978204897318) (lf 52232641437727) (lf 52232641437727)) (node (lf 3514795) (lf 96767089967126) (lf 3514795) (lf 3514795)))) (node (node (node (lf 565253) (lf 3473723) (lf 8117423164328507850784) (lf 565253)) (node (lf 125906229469349) (lf 1144031962157006934) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489772093574) (lf 117659824472116) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909411) (lf 846766899294666764) (lf 909411) (lf 909411))) (node (node (lf 81605370723245044590043142) (lf 3359083) (lf 8117459201921619902512) (lf 81605370723245044590043142)) (node (lf 91276186993368266130636814) (lf 12080021532) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1071971074416656526) (lf 139651802185806) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507057856721) (lf 7305658328797149446158) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 47832447049751) (lf 86870478651422) (lf 8117504250012521594950) (lf 47832447049751)) (node (lf 103916265447589) (lf 10603560990) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775720983) (lf 1022408384810631188) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577798329) (lf 6494001592850987663380) (lf 16577798329) (lf 16577798329))) (node (node (lf 10478164982626875817996) (lf 1035926879268028468) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 69823216705591) (lf 1144016568389681196) (lf 69823216705591) (lf 69823216705591)) (node (lf 120960776274080) (lf 124807321976894) (lf 120960776274080) (lf 120960776274080)) (node (lf 3211535) (lf 118757322850326) (lf 3211535) (lf 3211535)))) (node (node (node (lf 598033) (lf 3342663) (lf 7010510435711887654948) (lf 598033)) (node (lf 1384489) (lf 1080989262411497477) (lf 1384489) (lf 1384489)) (node (lf 15638012103) (lf 14227767350) (lf 15638012103) (lf 15638012103)) (node (lf 1859755) (lf 855787292689154060) (lf 1859755) (lf 1859755))) (node (node (lf 5435957263) (lf 3252619) (lf 114361557975096) (lf 5435957263)) (node (lf 8781505959783715651750) (lf 139646432886812) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948553) (lf 9371981933915436531796) (lf 16174948553) (lf 16174948553)) (node (lf 811091) (lf 855762000834707470) (lf 811091) (lf 811091))) (node (node (lf 3825410071) (lf 1134993976576671774) (lf 14496284760) (lf 3825410071)) (node (lf 93696104730989123407855654) (lf 1144001175226859550) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 972895731106496662) (lf 1022435872735952918) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2089211) (lf 8117423157731438084116) (lf 2089211) (lf 2089211))) (node (node (lf 52228882915351) (lf 138547391594550) (lf 52228882915351) (lf 52228882915351)) (node (lf 139650795946142) (lf 17046683692) (lf 139650795946142) (lf 139650795946142)) (node (lf 130307497435301) (lf 15235334214) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162395) (lf 738675007592628250) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1384601) (lf 3424597) (lf 6789194543922755797030) (lf 1384601)) (node (lf 12416524453) (lf 837756396002066460) (lf 12416524453) (lf 12416524453)) (node (lf 51132458688525) (lf 116560715481146) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175177957) (lf 114358605185036) (lf 16175177957) (lf 16175177957))) (node (node (lf 14027202705) (lf 3506559) (lf 114361826525264) (lf 14027202705)) (node (lf 91882494582086001678942224) (lf 13825064988) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 46734814781461) (lf 139653412798566) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056518695862450) (lf 9530228750) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563942553) (lf 126452763508780) (lf 14563942553) (lf 14563942553)) (node (lf 11585104749883086422042) (lf 9371873817837565493278) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14564384921) (lf 124807187529760) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544902529118) (lf 7010456384819777716246) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 105014032031895) (lf 622599) (lf 105014032031895) (lf 105014032031895)) (node (lf 13624729795) (lf 7896044228741662457902) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 5903624713299868942348) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227941) (lf 7674701303260138422298) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 8117504225823265783834) (lf 90119)) (node (lf 855771900802187406) (lf 139647037456460) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 46734412128323) (lf 7822347324439237607470) (lf 46734412128323) (lf 46734412128323)) (node (lf 9076870067985174806694) (lf 7674512144379207122956) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1006739467) (lf 3178841) (lf 8560118003799113007142) (lf 1006739467)) (node (lf 8560118009301034123428) (lf 1035914782559158300) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 51132458639373) (lf 131953878499386) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211047) (lf 127552744914956) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812127763) (lf 8925839388) (lf 120958896291932) (lf 1812127763)) (node (lf 1080961229026295952) (lf 963886874261880860) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 51132995510293) (lf 9372026978707803340900) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852564565) (lf 7305586274501646270484) (lf 7852564565) (lf 7852564565))) (node (node (lf 32437539397651) (lf 810743599364210734) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916399648923) (lf 8412679154799943008286) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777817) (lf 137999447474208) (lf 1777817) (lf 1777817)) (node (lf 140204511772910) (lf 6789122477532624715798) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 1204363) (lf 3522869) (lf 7674638256163890004000) (lf 1204363)) (node (lf 12013838499) (lf 1026937269984591879) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 9298239972726016966702) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789388489) (lf 693631314737446924) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 80999653353768227677749252) (lf 3424613) (lf 101166881374256) (lf 80999653353768227677749252)) (node (lf 59926403915789) (lf 139646432804892) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644899552838074382) (lf 116562057658446) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911023) (lf 7010456380421731205134) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980840614172431630340) (lf 1089564) (lf 127556100358206) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 17046683676) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 1130488178395004942) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800631) (lf 846764700808249364) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143888236557) (lf 98964972421172) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341807) (lf 95662612267052) (lf 4228341807) (lf 4228341807)) (node (lf 1576329145188204574) (lf 1022421580829409328) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3227913) (lf 990895282181603350) (lf 3227913) (lf 3227913)))) (node (node (node (lf 122887) (lf 3408193) (lf 882793494203629600) (lf 122887)) (node (lf 1368103) (lf 15436144742) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 9371972909123995729972) (lf 5973286983) (lf 5973286983)) (node (lf 614443) (lf 846767998806310924) (lf 614443) (lf 614443))) (node (node (lf 113811198697611) (lf 3408241) (lf 114361021104176) (lf 113811198697611)) (node (lf 97318524510375) (lf 1144013269854748700) (lf 97318524510375) (lf 97318524510375)) (node (lf 62127843434569) (lf 9298239990318203011150) (lf 62127843434569) (lf 62127843434569)) (node (lf 8892402629997261095088) (lf 7305703364793423233038) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 118207768879251) (lf 927828393717252126) (lf 118760544075846) (lf 118207768879251)) (node (lf 103915996881045) (lf 783713201681711134) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151174) (lf 1022438071625023508) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 15638143161) (lf 7010555462912068419604) (lf 15638143161) (lf 15638143161))) (node (node (lf 18144022454287) (lf 102263507337270) (lf 18144022454287) (lf 18144022454287)) (node (lf 69823216672815) (lf 1135020364117164076) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859779) (lf 1540219) (lf 1859779) (lf 1859779)) (node (lf 3195157) (lf 6051252716781923729434) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1187975) (lf 3539277) (lf 7305739405685070168100) (lf 1187975)) (node (lf 3288670245) (lf 1080990363332509798) (lf 3288670245) (lf 3288670245)) (node (lf 15638077641) (lf 15301640246) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 12617613324) (lf 1941613) (lf 1941613))) (node (node (lf 5436088337) (lf 3391869) (lf 990896384243367998) (lf 5436088337)) (node (lf 1450033) (lf 1080966172666970140) (lf 1450033) (lf 1450033)) (node (lf 5704933395) (lf 131955757547606) (lf 5704933395) (lf 5704933395)) (node (lf 2007267) (lf 107761669537806) (lf 2007267) (lf 2007267))) (node (node (lf 3825475609) (lf 8925921324) (lf 3825475609) (lf 3825475609)) (node (lf 31339772813353) (lf 10603823134) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 1022413882771505178) (lf 1777753) (lf 1777753)) (node (lf 1711436586065756252) (lf 891794096388620308) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 52228882882575) (lf 12482723845) (lf 52228882882575) (lf 52228882882575)) (node (lf 1441185969377509408) (lf 810743595539005486) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 9003074083391570215076) (lf 15235481688) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440925) (lf 7674638252865355120666) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 286731) (lf 3457325) (lf 120956614574106) (lf 286731)) (node (lf 2214846493) (lf 1026933973664432206) (lf 2214846493) (lf 2214846493)) (node (lf 97926681079912863791333380) (lf 116559910174766) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243881) (lf 81373255860236) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9597722763) (lf 3342681) (lf 12617826342) (lf 9597722763)) (node (lf 3959791659) (lf 95660598984732) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939109294114947084) (lf 1144027563506122828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735143) (lf 666610816484802574) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 98965106622492) (lf 15570796648) (lf 12013707411)) (node (lf 1466419) (lf 1080980466318344220) (lf 1466419) (lf 1466419)) (node (lf 102762974708232082422267924) (lf 1022401787203895308) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007269) (lf 6493947549655459119124) (lf 2007269) (lf 2007269))) (node (node (lf 10404224882845128286226) (lf 927837189676056622) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9224227824150620029082) (lf 126454441230366) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556701) (lf 1022408385884373028) (lf 68725718556701) (lf 68725718556701)) (node (lf 1148555360443678910) (lf 8117288050842128351254) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1597587) (lf 3473719) (lf 101165807632416) (lf 1597587)) (node (lf 1351717) (lf 1144030862511161428) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 9371783757939645825076) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175145161) (lf 6493974566855176880140) (lf 16175145161) (lf 16175145161))) (node (node (lf 79174300680324) (lf 3359079) (lf 7231979457584931782704) (lf 79174300680324)) (node (lf 11068532857727317475340) (lf 1080959575597105180) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912858267791) (lf 9371900865823608832078) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 6493974567954688507918) (lf 1974385) (lf 1974385))) (node (node (lf 954846693886673028) (lf 126452763508764) (lf 108864805060676) (lf 954846693886673028)) (node (lf 11363716796102272647188) (lf 1080990361923141660) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8117540287063797563540) (lf 1130507969604599822) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2089207) (lf 7969714097152671875092) (lf 2089207) (lf 2089207))) (node (node (lf 51129237069837) (lf 954862085975212084) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228309023) (lf 98961147199532) (lf 4228309023) (lf 4228309023)) (node (lf 14832771233) (lf 11811971120) (lf 14832771233) (lf 14832771233)) (node (lf 3178765) (lf 855766398881218582) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1171591) (lf 3195205) (lf 936836689732173856) (lf 1171591)) (node (lf 127005338443943) (lf 16912449541) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047028805) (lf 1135009369000722486) (lf 7047028805) (lf 7047028805)) (node (lf 1941707) (lf 7010555458514021908492) (lf 1941707) (lf 1941707))) (node (node (lf 7600842263877932630150) (lf 3539313) (lf 120958090969136) (lf 7600842263877932630150)) (node (lf 97318524477583) (lf 116553870131228) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396716465226540187664) (lf 9371909876321398472788) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974965) (lf 96766553096206) (lf 974965) (lf 974965))) (node (node (lf 7895918115861830975622) (lf 10604290078) (lf 972891875030270032) (lf 7895918115861830975622)) (node (lf 9002839869819446395028) (lf 810734797969588254) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 1130488178931875862) (lf 119311441748119) (lf 119311441748119)) (node (lf 1108019664322756792) (lf 101165002326036) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 34636831121431) (lf 442373) (lf 34636831121431) (lf 34636831121431)) (node (lf 140200551866543) (lf 14362001452) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731139018789) (lf 15235268670) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326229) (lf 7010483408616565243930) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1187973) (lf 3490127) (lf 12617809956) (lf 1187973)) (node (lf 7046832169) (lf 1135039056419192944) (lf 7046832169) (lf 7046832169)) (node (lf 5302231115) (lf 17046683702) (lf 5302231115) (lf 5302231115)) (node (lf 7584194605) (lf 855760901323079692) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456911) (lf 3506557) (lf 990899682778251332) (lf 11879456911)) (node (lf 3288719377) (lf 622620) (lf 3288719377) (lf 3288719377)) (node (lf 14430134467) (lf 9371981935014948159574) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 108861181181966) (lf 2023635) (lf 2023635))) (node (node (lf 10805780631) (lf 116557158711340) (lf 10805780631) (lf 10805780631)) (node (lf 12416622761) (lf 1144001175227039774) (lf 12416622761) (lf 12416622761)) (node (lf 1549287205854838808) (lf 1022438072027676698) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 139104127525053) (lf 118757188632596) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88521357615255) (lf 1035930177802911802) (lf 88521357615255) (lf 88521357615255)) (node (lf 1441185969377509408) (lf 95662612332590) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 108203214782563847118798886) (lf 1859678) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473695) (lf 101165404979226) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408175) (lf 7010501426313609642016) (lf 77978150488493595035746308)) (node (lf 10625473221738958618640) (lf 1144027564110495822) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 954873085387358340) (lf 126455514972206) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13282160193960214593576) (lf 82472767504396) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10403045515) (lf 3162463) (lf 107763280150566) (lf 10403045515)) (node (lf 3959775267) (lf 5100634140) (lf 3959775267) (lf 3959775267)) (node (lf 44535523139599) (lf 15301640268) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523735087) (lf 6493929531958414721038) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161207443) (lf 9060319260) (lf 108864402407486) (lf 14161207443)) (node (lf 3959840787) (lf 1026938369496236060) (lf 3959840787) (lf 3959840787)) (node (lf 119311307530389) (lf 1022418279878557708) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980549845) (lf 7969687075554907602964) (lf 16980549845) (lf 16980549845))) (node (node (lf 102815008776331) (lf 11678031918) (lf 102815008776331) (lf 102815008776331)) (node (lf 139100906021045) (lf 9371972897029367824414) (lf 139100906021045) (lf 139100906021045)) (node (lf 16980353237) (lf 1022413883576811558) (lf 16980353237) (lf 16980353237)) (node (lf 3293443) (lf 91269531746326) (lf 3293443) (lf 3293443)))) (node (node (node (lf 106501) (lf 3359035) (lf 990895282852692000) (lf 106501)) (node (lf 88255274414891845003001860) (lf 14362402902) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7896134315035445444742) (lf 7896161325630509187124) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893027) (lf 7969714092754625363980) (lf 893027) (lf 893027))) (node (node (lf 43433863667727) (lf 3539303) (lf 8117450194722365145136) (lf 43433863667727)) (node (lf 26941189316623) (lf 927840484519739420) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071971074416656582) (lf 126457662455886) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13577312605488510795824) (lf 720654012013346830) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1237015) (lf 138547391594524) (lf 120959433146436) (lf 1237015)) (node (lf 101716973740181) (lf 1144052852273938460) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834291348) (lf 16845488142) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114783959) (lf 7010501419716539875348) (lf 17114783959) (lf 17114783959))) (node (node (lf 51129237020685) (lf 12080685108) (lf 51129237020685) (lf 51129237020685)) (node (lf 8523341855) (lf 442412) (lf 8523341855) (lf 8523341855)) (node (lf 14765719712) (lf 124807187726392) (lf 14765719712) (lf 14765719712)) (node (lf 3293453) (lf 891795195900248086) (lf 3293453) (lf 3293453)))) (node (node (node (lf 204807) (lf 3162439) (lf 10738188320) (lf 204807)) (node (lf 1035920284480454790) (lf 17046683655) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13490512069) (lf 954876376337989686) (lf 13490512069) (lf 13490512069)) (node (lf 1958091) (lf 96766418878476) (lf 1958091) (lf 1958091))) (node (node (lf 1140973581) (lf 3473779) (lf 12617973816) (lf 1140973581)) (node (lf 105015105872015) (lf 126450682740764) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948559) (lf 138552693194836) (lf 16174948559) (lf 16174948559)) (node (lf 974947) (lf 103363623239694) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 1035914784774340638) (lf 13959413840) (lf 1253401)) (node (lf 34638441930775) (lf 837756396002263070) (lf 34638441930775) (lf 34638441930775)) (node (lf 118211661586583) (lf 124807187447830) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040507) (lf 990895282047385620) (lf 1040507) (lf 1040507))) (node (node (lf 52231030448159) (lf 125353251864630) (lf 52231030448159) (lf 52231030448159)) (node (lf 139650796044462) (lf 15435874348) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076771388835266596) (lf 1022435875957178438) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277079) (lf 8117288053041151606810) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1253521) (lf 3260753) (lf 990882084283973668) (lf 1253521)) (node (lf 12416524455) (lf 783713199668314140) (lf 12416524455) (lf 12416524455)) (node (lf 44535388921925) (lf 12482871354) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389501005) (lf 107761535320076) (lf 8389501005) (lf 8389501005))) (node (node (lf 14026940557) (lf 3408255) (lf 990900782289879110) (lf 14026940557)) (node (lf 7583703085) (lf 139646433067036) (lf 7583703085) (lf 7583703085)) (node (lf 48933972369477) (lf 139653278580836) (lf 48933972369477) (lf 48933972369477)) (node (lf 1859795) (lf 118756785979406) (lf 1859795) (lf 1859795))) (node (node (lf 12416393365) (lf 360455) (lf 12416393365) (lf 12416393365)) (node (lf 11585104751532957909034) (lf 8412643126002923978782) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14564384969) (lf 1022407286104293408) (lf 14564384969) (lf 14564384969)) (node (lf 1139548160517701820) (lf 127553281785876) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 105014166282391) (lf 116557158711372) (lf 105014166282391) (lf 105014166282391)) (node (lf 13356277955) (lf 1080959575597170734) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288167) (lf 6493893502061884063756) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277089) (lf 12617728026) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 91270202834976) (lf 1597573)) (node (lf 1335331) (lf 14228168788) (lf 1335331) (lf 1335331)) (node (lf 1026937276696404100) (lf 9371972905825460846638) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16175145191) (lf 7010456379322219577356) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624369291) (lf 3342687) (lf 990883183795601446) (lf 13624369291)) (node (lf 12550758563) (lf 360476) (lf 12550758563) (lf 12550758563)) (node (lf 52232104534087) (lf 17046683724) (lf 52232104534087) (lf 52232104534087)) (node (lf 16175194319) (lf 675618015739559950) (lf 16175194319) (lf 16175194319))) (node (node (lf 1220629) (lf 117653515763717) (lf 118760007204926) (lf 1220629)) (node (lf 12550824099) (lf 15301640220) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237829) (lf 124803965763596) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443416757) (lf 6051252713483388846100) (lf 16443416757) (lf 16443416757))) (node (node (lf 102265185853578) (lf 1080959577006932014) (lf 102265185853578) (lf 102265185853578)) (node (lf 16912982202) (lf 9372026940224896368670) (lf 16912982202) (lf 16912982202)) (node (lf 69825364418591) (lf 1022435873809694758) (lf 69825364418591) (lf 69825364418591)) (node (lf 3547567) (lf 101165136543766) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155205) (lf 3506491) (lf 855771896439357472) (lf 1155205)) (node (lf 810740302977712260) (lf 15301640197) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8486466157489704943750) (lf 126455917625396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909387) (lf 7010501415318493364236) (lf 909387) (lf 909387))) (node (node (lf 96216999387275) (lf 3391851) (lf 891809489551409200) (lf 96216999387275)) (node (lf 91277957943850287122169894) (lf 1026919677798285340) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071971074416623758) (lf 8486529207877977800782) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507057856689) (lf 8117315068041846112270) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 84022336846697872777953286) (lf 783713205506916382) (lf 936857580453101638) (lf 84022336846697872777953286)) (node (lf 103916265447573) (lf 1080950779504066590) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 124807187431444) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577667257) (lf 846767999343181844) (lf 16577667257) (lf 16577667257))) (node (node (lf 10478164980977407000588) (lf 1080962875541815348) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 34638576082975) (lf 113254932774956) (lf 34638576082975) (lf 34638576082975)) (node (lf 827491) (lf 124809335242844) (lf 827491) (lf 827491)) (node (lf 3244303) (lf 990874387702579222) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598041) (lf 3375437) (lf 91270471270436) (lf 598041)) (node (lf 2751782949) (lf 1080989263820882020) (lf 2751782949) (lf 2751782949)) (node (lf 14027399365) (lf 1144030862041055286) (lf 14027399365) (lf 14027399365)) (node (lf 2056395) (lf 882808890453426188) (lf 2056395) (lf 2056395))) (node (node (lf 2214731789) (lf 3449251) (lf 12348801080) (lf 2214731789)) (node (lf 8781442908838841073806) (lf 927843783054671900) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948497) (lf 9372026969911710318676) (lf 16174948497) (lf 16174948497)) (node (lf 811059) (lf 104463134605326) (lf 811059) (lf 811059))) (node (node (lf 5972893719) (lf 95666437472300) (lf 1044956066809102428) (lf 5972893719)) (node (lf 93696104730989123407855638) (lf 7600896314765679738910) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108004270019068054) (lf 1022438071759241238) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2056379) (lf 855765299369590804) (lf 2056379) (lf 2056379))) (node (node (lf 34636696870927) (lf 139646903238710) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228325425) (lf 1144039658134208556) (lf 4228325425) (lf 4228325425)) (node (lf 9003074085041039229124) (lf 1022435876628267088) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195163) (lf 91269800181786) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1646745) (lf 3473749) (lf 8117360117232259432486) (lf 1646745)) (node (lf 15637749925) (lf 927828389891653660) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140421) (lf 9371900854828492554298) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980517101) (lf 118756651761676) (lf 16980517101) (lf 16980517101))) (node (node (lf 7674638256168252850316) (lf 3539327) (lf 13960183888) (lf 7674638256168252850316)) (node (lf 132503030849705) (lf 1035941170838618140) (lf 132503030849705) (lf 132503030849705)) (node (lf 51133264076869) (lf 138554572243056) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007157) (lf 127552879132686) (lf 2007157) (lf 2007157))) (node (node (lf 14564139161) (lf 131950321729580) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124557991190806554) (lf 7896161313535881281566) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564368585) (lf 1022421579755667488) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544902529086) (lf 7305604289999667413014) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 105014032031887) (lf 125351037075461) (lf 105014032031887) (lf 105014032031887)) (node (lf 14161600707) (lf 102266258800686) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394310) (lf 6493920523659648335884) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260709) (lf 7969849208440028119066) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p32400 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15d42ad52e7919622a2972c5810a654b8e3ae875f05a20f6a970c68f0bd91e9e46e87a700c51fe643c821710861fe2952c4cf254a018a3fdc0630ff608ca96fc7010ce216fc1a7822f0ba61d9496ec8a711be23aa96dc17101054b661668254a57b4af42b752d7a55e4ab43a652d5910e1f4647087d0a5a7161c04152ad82f64ab2469c8e911a61b8a95dc21725761f52968d2cd024a4b3e44487c791c61f1a966c44d0ae14b2e95887a4a593040c0a051c38eba470a3d8c173029906460c887b0a58f137c04152c586be23e4961c8df10594b0646f88d50dc5222e46e888aa57f1fc43ddc8e10f754af644592bb91ba1fd295ccce90b3632ea627c3ab0762313a95bc28f23ed4ad6946883ca56721cc958c8e30f614abe0be92ad81f2020a955c4650e914aa607d8082a5474a8c6e447fb8ff61e9220fc045083d4a9695287a6a54f222c952c8dd10e91ea603187a9118622342b852a38ebe0e7a950c04f05c94a7e0238037010e035c05c82370f7e1ff646e87fc94cb298c5328082a53b45c41f4419f82fe020a0cec19f004e067294dc6a105c114de0ae816b0a9114be29786e90a6d4a661ff83f70a594a5e33c8768a45b1d74355922ca4f31cb493c51f38eb647ca94ac8df11054a4e0bf828101fa020a948c84d10814a3e417928d919622d28fcc64923f220f28fbc759077a47da945c2e905814a2621a85fea50f23cc41b92858eae1dfc36d8376a507439447252818eb20e948fb527f884a377293ec75f0ee61bac1c6527b8cde4832434c8e511ea21a28fec5c123f949e609e8360a4ef10942f65275814a102c248527391ea2112938c2e907d949be2318082a3371d7c3ba87770dd6466a936c7f10fbb23843ee51e5a3ca018a41ac89d106949562b992548f431e84404526b8d421b22934c8c10c91499e34e8786a4cb1a8416e52638e6e1e1a0f6c20f027a02dc0f652618eaa1c943c047998f32239a92fc4c50d6d4976380925b8f4223943b252598536199292bc0c9097948e691c8882a4ab13a42af52538ebe0a6c1e786ab071a1bc43c747838eae1e0a928c6950f05464e3af9192a49f1a743c6524d87da492e47388e9108d49263938780a48f044c0aa52458e2e14c2921c4eb09da00ca920c75f07a21e3a91fd1ef102948f6060830286130a0c1814305861201e418245638cee1d8a2aec5630dde157291dc6970eae1c9c1e3877ea473237c47c523788e611c401947638eae1d8c91ad20524671d5c391868f0efd48c62e085f0a45f171435284350e72181a916c3cf0f1148ae13c82730bc148a62e285c904a922f63d088bd0c91489e32488e511ea22f2408c86511422042912c5c30dd645dc8dd82790bc1488e017819aa4430bdc35a521fa40623e290ec5c70b9200ca90dc7250b361df2431c8cb10c5486633784c508de02942475217898612f290ac8e711d2231a909d16f11894846344920f8eae1dfa906c2f70d6d482e2e187150d021782904d0411ec206c4738520781920a6c1e682e0a40b47bc479520391be22ca900c295057d47fe14582eb057d22fe45f8648a3fb10942f851fb916a232c44251f9919623028fbc31506ed0dfe14a831506fd47d627285468efb1d5c3be51f38b2e1c5c3b851f191e623d442f51ef91ea239240dc8cb103547b640d88cb11f547ae12986a704ad47a602982530d4e46ea8f3c0631066479646187a8a3c70fdc21c4353808609cc111824286930d243758352a3c31f1c0c8c8e30fe5063e0c8800d031d477e088810f0df9477618c838ca3b7010438887130269476637886fb0ab5475e0208177010547562fc845d2391474e2e285fb0cc9412e1118240a08b1c4c1a65043a08611142219044a087412c22590428003004400085070819472602991c8a3a3014c13b8082a39f043409651cd87aa1aac1ec51cb821a05dc09651c984ae00c421d51c782f608728e2c05508ba020a82cd0590d6241428e1c75f07b1470619e8372a37f04341a0812ca37b03cc10e40af807e02ba3fdc8e30ff546e602991b8a37709cc029822304ad46e612b801d010546de00880070002018c21387a310af238442b51b584621e6a8d9c75b0d021c543b951b18eae1c9c1e48784a35f119c04151ada35a1dac47287a1106e23441bb86430dc546b631b863b0dc60ddc8d5c8d511be20ea8d4c5810b6d469e0858132a34b1d5c1e1918f23121e123cdc58d08161c1c05285bf0bae229c3cd91a3901a21848c186470921468635684c0a1cb23d441b50e3a1c6397424090e4a33f0e7c87551838cf6460a8bfc5bf0e1219d48bf519d86ca0faa8cdc6510719466618c8350a32f08141688202a32b170c2ef5193871e0e4437586510ef146463ea88dd0f7d463e3ab83c3030a4636147837a909723fc1f6879f8f3e212a8c5c4610e9146163b4863b06ed45f638286790ec920e63ab91850f4223948be88390f3223dc3c087830d9e18d43b2517d86f21b548be518991ee461e4748838a30b1d5c41b88f306f21b6c3c05183814a0aba8c0c31306ed45fe11885d6a2fb0dec31d8764a2f71eec4708870a2f31d5c34b828b0efe192447b88bf91d222fa1bec31506f945de18f8256a2eb0fdc22b870f0e22106a8b9c2e90d2e0ed41f4877f22e321148b7c8f511e51e763ce88fca2db0294718516b814a06f28b4c3fd087d459e03b807d0619) (ReplayFast.packedGroup 6 0x391479e81b12035421624f804525da019400e807304a646e48429287a50e083497f53018d3e135c25f52ff8e0a4bfc3828755076a1a5c947872706ca1dfc8b8d17107d54a1e038832300e60dcc0328073003a094c382928725ff266c4c4899d0ce24b461d88818a50f1c14020803f076a4a3c1b2902f1e9e396c84481b1250d4a3e4eb89d90ce22062842c06500e6007412991b9008a4bb495192eb116f01c4191807306e6019400e825313be268c531883194d60eb418883650b7e1a4c3958249210a0d7430488310bde213445b5287849224ba91ac29525011d9e3aa8766a3030a548c051ef841e010401f90e0a373187c39890daa1c33ccc71d81ab1fb5405e34f84d70d913f1e30f869b0d893cde3b291ef250d38ae89385cf222521a643484a290db232c4364d7f876a0eac4c54d459a8a38c40d58fcc9a8b06940d88e1c9a83496c41b48d591e21e7c1f448198eaa48d43b245f18a064b42271c24705b9127e24f86ed0ca61bdc37c86e70be2187c5348609008a4bb4530807100de0104021807300ea4a8c40c898113ba46e439593011a3627041a787470a6628b427b89f31a8224dc79b84e289ef1c1c33a85bf0eb24bf418a8837107623d446f88a311aa174437184fd09ee35126a0c9dd0dda1bdc038801b00ca38fc1e6893712b605341078d510abe04f451d4d1b84624c223c4c23121c1138e020803f1a82346c0d88d7e893f01149768a6110321a8424f85f10c3e01c4037804300e601d495187891f8e270438984e313ba46e479b8e2a9f8f2604304930913b91e2640c89810d42127c2f8861f14d201149768a6100e201bc020804300e601d4951823113821c4c4ee91b909c63cdc4f983a525fa210442688ff1f8e0d3c37887889f8f26044ee89f325fa20dc47a8845074a083401f836307ce0a941cf8e5c9e6f01bc020804305360c64172834f072a07c48e344e39032127c02080431c7e3f1c40c89810e26277424f8e3f13e64bf441d88df11aa20dc47a88a3062a1d642f8861f14d21cac02292ed14c219d435086090b7e010495187470e7a138c9828a2d0d9216bc2974e3f80e201bc1e6821c918323fc9194649a51e4be224fc04525da298440c89810d4217c430480432546127c4ee93032612270432488c11c5727cc1d290709183010401f804306320d3c39e893726023cdc80b81b11c7d192602292ed14c217c430488191302127c4ee930913824c0c037807300e2187c03a91b90cea1a842df804100864a8c71586c90c9227cc97e883711ea228c2e98707145a23047e3c39f069123063a388c09c5701149768a610be2182440c8981093e277498489c1260619d4350861f14d216fc95192ff12b638ac9828f1f8e5e0f62715c041007e010c18c8351070a24dc1078e2b1e3e06ac7e353098cea16fc384831106ca174c983c329115322a44658822a60719d42df86ff0e26174c4e088a906220d944658823065120b61d0838c893f20644c086a10be2187c534804525da2984038806f0082010c0398075254608c44e0871313ba46e424f86c9105a0d3c3788319260227cc97e8841109a23fc98347898f124c0a983d267260748cc539482d930208c44e0871313ba1cac30485bf06c61d1c39e930126060b743c4829b14e627cc3ab868f062a4bf441e883b1082232c46f884d116a20b447f92e106be1e1421081370a86157451d53038e56260411889c10cea010432489f30eb20c5497e8837107623d446f88a311aa138c4608a2c89c716fc38385d10dc6138c27e84f70dfa0ccc7aa48c18082010c02285330df60e7c1a8464980de0064032829b079a0b7c33284ab0199127e2f8861f14d201149768a611032260411889c10e26277439586750d4218242df804100864a8c3609303069e1bc418c930113e61d6414792fd107a2104465884d116a230447f93050f1229cc347878525c21924210846d093e12dc50953059302277435092ff24ce0f62981c7470b754c061d183b10f1229ca97fc2c9079a0f4c33289f314e611b43ac828f25fa1a3c8fc52fd851e4a02870c7090b7e19d4174828b0ba60aac459c8a711be203240cc5f10c3e29a44d086930c1201149768a610b7e4a8c87089dd0e5609242f788b311be20644c0888385d2220a97dc06f00e60c0a97cc31106ca0d7297bc6590d914bd616092f3903620f28d5d1ab0dc543861da90e10e5e29ca978c8f5102917c62f880431b2a17c402292ed14c237542e78df0a5974b2c03142cb85960b441ca50e187460ed453990698d3a1e222f8c9dd0be20114976906914c14216021804520b6421c2e79084a1b71a6c30050698e2627040388043008a01cc1b2837321c241a42e790da8be34a8c2f88a7325d71cbc9335097a1ca21122f8c5f11426417e34f84d70d8523f62df8043008a417c2f785cf212d220e14582be8be317c42cd8a3b10d71ccc2bc87488be31a543ab804525da29842df886b0d361a8453489a10e460ed43c288fb11f2232c46f88b5110617c43a4857925e24bda2f8d2f513ba09242f8486b8d2a1d5c36184c3140a11bc97984a310d621bc46f88a1110623f497b87490e424bac3c252f78ace15e42c08a3b145a1c948fa52f388424bd43a485ff0af24bca97ac7310e664bce53492f1884a28ea976c5c325d94bbe45988df10d54bb638786250bbd4bae1d889dca5d3)) (q (ReplayFast.packedGroup 6 0x1dda3b9c75b0ee51dc63ad8770a60b013c98252e58eaa4b92976c67d25d945d602291748f231e4400b53178eba1cbc3c3409b8196026404d8664a62b018c09187c70f494c4e21d85c707fe1bf2988ce111e0206ac7bc530f8cba0a8414f86fd261b13bc2788032a0cf197483345f182ca00f42f850678cb6028490e505ba076435c1f290ac90df100423a802709e51e761b28d1b0462419c2f5905a8bdf1a3c2f744a58eae1a5425287850f3a21ba982c0f109564c12254c4a926170ff421c53098dce1bb43a4530581360332981c04f00a60b7a97fc70f0c4a1d22975c67504620aaa972c7571a054a26399869f0b8a187c9444f5d9eba4b4e02a855ca5a3437c1f29056a51f07e42dd518b9dbe0adc84a45df8e1e462c2ef5273a4e60f94943cfeb034e395a939cf4f034a3fba92ec7330abe1ba43a6525b8e661c442ba874ca45305242be922898471a5c3478c229ebb1ccc2ae8f5d0abd48a6399855d0abe11647aec3ff08711d4e38892e48ea31d4437287529cdb39b47ae81b1207947be23980c50141474e2c292d292ab255464e4e25834a06c471251b982e605c43a651198afa1582842c7490e9605fc1b950698b0e16ea28cc7110a321bf282ec57d0ab93ca679481b3036a3832794cf7103623a02719ce331e5206dc81e4e8f9ed63a3c24d8f669e6f3b7488c849b222938fe7518df503563a22715cfd71f1e076475a4d418042008c0cd4955964a163466b45838e22160c3a4492f8d3e136c36448c18d3e18bc26a86c290830ef48fb8841109a2302479d16f114522be2e086930e5622ba473c9110b1e273245bc295106f0f0441b48af849217ba41bc697105b1d5479b481593c6162c4f247a180820114457477f8f4220da3b2c6e90a9e1d3224fc7010ce20f9e3aa8764859b17148dc42c787ce1a8424f8755008a4bb49518815105a0b344f6897b051e0eac4eb872723ee210442688ff24661dfc52d86950b8a187c39886011f8e283c36185ff058e12a48e942cd893e20b41f38815008a4bb43388701059a22dc1d883ab138d22de3aa86710e021d9447288f5106e010c022881920e222dc30f8e2a859b1d543b288e511ea20dc02292ed0746206445b85c50e620b3245bd05d12fa4bf44f7482d893e0f9c40a92a3105a1cbc83483d3129e01c40378041007e006c00c81a3073e08744938d45041e3c9a416c755008a4bb44fa8a631306277c33887011a824bf240ac3e7093e011497680410086392452a882d0e260c641a78363116e20543aa8041007e010c4eb897b125a0ec48388f611ce20a940db83e924964a5a40ac8150762274240ac7550e0219c43b288e711d2211c01f8043008a41c4738881907d238ac1528814916f010c18c871300820d3c1b19091008a4bb41d183cd1c7e0e1445b895323de24b245bc7550ce21c043b2881911ce23a442383eb07d20b9c7e38955041e24ba416c49f07ce22dc7248a55008a4bb44dc86710e0220b439889bd25a2269a416c49f25460f9c45b8e4914aa0a6c3aa804525da26e438086710eca239447a88f3210a20b403880730dd6269c1b983b10e9648cc30f89bca10b0e8c91989bd0b8a0b32724c72f245935fe1db88189047208c407c8cb101d22de038832300e60dcc1d088b692730ec44b342cd8d42187c30082cd1f8d22de0208043116b41bc7ad832721ad22be2c0852e902b187c4be43e7808a4bb4951881507ce1bb42e288b520d222bc6bf8dce916b1bb493383d687cf205437685c5093e01149768041007e4a8c45b88b507ce41a41e88e491272261c49f9091070a24241078d3b1a223cf60d58d629273171445a83e707a224e2724c07100de087249cc06500e648a42e2806f1e7a36841248955060625f449782e9041e35ea1f3c939041a0f9a45bc8150b8a127c02292ed25464a1c37685c5008a4bb493388b6902b127c02292ed2546421440a925b0ef6019400e80731afe094c1eb91b9212a392434b875520ba1c9c124877f14b623cc338925ca4b7205402292ed00ca00740398253237222d645a83b1076a262245ac06500e6007412988b51c93266c4ce88fd8ce21c0440c48b58eaa010402188b5137a276438983190e4e0d3c1b1917312f922d634b804100861c8c91988f311f623d44658845116a23f43898319069e0d8c724820d07d523f64dc89a7049223f2848c04100863d0638991989c9348cc47d88cb116a1c8c34b8041007e41741248f411c9223f480f81b1125941764eb8701251d205640a806500e6007412991b9008a4bb497588af80ca01cc00e8253008601144ef89a314c629ac1eb89f5075a16fc349872b0492424482e82950b9e4a0495a85ee902b0194039801d04a646e4457820d25d60f9e020804313be268c4e18a6b075a1c4c18c869304920d3c1b1898305160ba415f83e724e62052457c06500e6007412991b912721cbc834804100860f444578987127e1c4c18c8351070a47bc48448af80ca0f4434e8073003a094c8dc804525da01bc79e83030d8a182492d8249115e24b44a9820f203d496e4aa897d125e0ba4107902c915f1c0433885bf0eaa1a4c39582490bde496c4574f3d80de010401f804300e6269c4a1871306320d441c2830312ce2444174820f1c8b3f2c79181ab1c5d24e60328073003a094c0378041007e277c4d18a6b04920c0c4c1893905d2) (ReplayFast.packedGroup 6 0x1cbc3c54c218d2e30829e0c7050ed54efe09e84250a954ef60b6814ca777092415f53b98b821cac96053b786320e3a2c1c0750b0547fe34c91fea76b0a841c853b38c1218029d8c7050ecd4ebe05b869905814eb63d387bea7570c541bc53a982e6054a413c8270dc54e9e13b8258a74b19641c653a385d20fa29d0c4e90a614e7e18c834ca73b0e140ce53898b424e229cdc16f02994e663568664a72f13942845395870a0f629c9c3190df94e4614d83dca65f4cbc47b538f8ce21c043b540998132034a9c6c29f0542490a9c5c17b010548ae398922a837b1fac0de5389876e49429c3c3fb082d4e1639a86a30f0d4e0e33c83e6a70346243c05239a47215229bbc609084217fa915c61b0c0b17fc302864b0d4e48ac9bb8252a6ff48141f3537d8d4e17fa113c227047d4dee09085110ed64de644088eea6ef088c2f0537587ee10da9b9c3e725060de29b8c86310fd4dbe274852ca6db07147d840bf853a02fc170536b883214b29b4c27904a54d9e8ef833702594d962818f74a6c7103442a8062a6c31a0438a8770a6b3116c22e87488bbf18ac2ef45838e661614040807f00f613a42c191c508c615849ac8752a6bf0a6c17253358d024cd29aec09701954d6e38692df08d21d329acc10b02994d5e05b8eeca6ab044c9a9c17102994d4626c85baa69f4a5c9a6c02f08714d2e1428632a693459c9a3c28106e54d162cb8530a68705dc096534185360e3299fc09701a54cf68ef812ca5a34b4486852698ce649a299dc6790ed54ce62059136a66f1e4c3de53358e2a4652999c09701994cc63559316a65f1e643b5532d8b021d42995c72911f623e4946929511d2151c30493298ace1d42993c6ab24c54c96355878ca64719dc3b553218d0247ca98fd28306f54c7607880d0a6371aa493153199d72073c75052e184f6091296fc70d0e954b661418632a59300bc0a652ad8226053294bc55d0ab613c40a652778af21d32934c40b0ba149263548786a4531aa498b522581de03428ffc28b117512e632b84b8a3830fdc21d51bf8eaa4b7a0f6c3af03d946b63aa91aca30b1d548c2409b809e026a8c6c069245145ce3ab91728bbf170c2ef51818e5249da3cdc67b0f3517be2e085ee8ecb1bbc3b24e2583663892165c75f059544663ac918091eb012496448e98b824b82471c05325b1238614092ac91bf1ccc88c48dd8eb2463246dc755252d2366029922491af05c41b948cb8d1a47fa1bfc3b906fd23263ab9248918705dc8df48b984fa4702452c0f506190dee3ac837a8ba316fc2e841238072048a2f6c5c10bd908d601d8234846f00ec11b4233807608ca207c03d081d103601e840c882300f420840ab806e02aa053c037014d02a601b80a8815b00dc05641438092050a0a0c049028105160248144827f012409f41278072049a05cc047017102ee02380ba817b011c05e424b8096092a094c0390251049601c812486fb1d641be4429809a10a2215c04d0855109e0268426885b013421647818eae1e02405c8e910151f9647487e4914323a445247ab91ea1eaa414c8f51051005e461801690a7230c4294805918620123ffc8c30ffd1ed646187b490ef230c45c47c191861f0242dc8c310ed2166461885a90a32374428480391ba200a3eac8dd0fa91f2646e87c8909b237442c4827909a209a409c84d10251fb642687ec910322844404865914221923f5c8a10fd522ee4659268914f232c464482191be208243ec8df10f9227e46f88a69087210c44f48959086225242ac84310a9223e421888e90f3210c43c485d9086217244ec89d1175207644e881c900f22744034801913a20023c9c8e30f25213e471884e8fbf238c3ef479191c21e4244bc8e1112d1b8e46d86e291a3236437147ad91ae1b8a3d5c8d10dc5018e3d680628f4b1eac03147a38f4a018a3cac7a300c5005e3ca80168f2f1e5c00b47938f26005a928c75724a10dde3ac837686f31d641bc476b8eaa1daa3b4c7550ed11e163ab87848ba716fc2e945d58b7e17522ebc5bf0bad46d633d91b4a617015498544a980aa12a23d8c0510f61436e2e290daa5471d6c951524f8eba493a933c75d24cd498e3ae9262a3d309cc8f451eb80a647aa915c5c32455478e02a91e2a40f1ab4903524780a2491a90dc695243547763af91dca09709cc82551cb8082472a8eac27923a9473e02091ce84a7014c129425580a6095212bc05304ad096e029825a8877015421d443f80aa10fa21cc055087110de02a8436887b015421e516980aa45a23c5c75d0f151e363ae878c8f0f1d743c3478f8eba1e3a12cc05304b109060218240a2ef014c8bb43958ebe0e523bac75b0ee902c601f80b0845b172411644038b8e100a099c041026504be020812e825b010409640cf809e033a069c04f01a5181e2e28606a34f01048d3414f80a2053a0a8c05102a10556028815482a701440a940d1809e0342065c04f0195033602780cc816700fc0594131808204c20a6c051029904d602081348bc3170c2f045e58b861792302c5c50c09180e2e286028c03171430045ff8b8a17fa11fc043047d091602182448487010c1214419808a106220bc045082d1076022841c8837011420d438d8ebe0e321c7c75f071d0e463af839087271d7c1c9517d8eaa45f22f1c5c30bc5179e2e185e68ef31d6c3bc47778eb6))) (q (q (ReplayFast.packedGroup 6 0x1c4c8ba870f2a563b9c75d85030b9e289a4ddc04d1dde012c76191d51dfe0ffc0b9815102161c4c8ba87450e1e3a447738ed106a63aec19385cf13750ffe0258ec3009a3bbc69b8d3507fe05cc2a9845b02a200bca5585fd08750ffe1ff8eb900963b0c0268eef2a62012c761804d1dde34dc69a9537005e00b408a82570ab2020421d553782de012c761804d1dde34dc69a8151029a15640fb822b1dbe095c13a82771d9e0f7c76843ff80963b0c0268eef1a6e34d4a9e85592a6e17f4a5583ff0df915662ab85590df954f60258ec32a7a0134777822b2a62095aa9ec27504ee3b3c1f28ed0aa771fcc3e38122aa6f012c761804d2a6e3bba8e4c07f00fa4722a9bd1d52a6e54e60b88750aa6f05448ea802d0ea254d613b8256aa67042c0b68150aa6317e42fe8748aa5f088c11f552d81ea02baa95c24306a609fc3005529863e0a7c1c653698c0e4da42ff55278bce09fc8ca552582f2473aa91c0ed26b95486028804f0415547e3979266aa3b1c9c90754f3859a3f1ca8d827529e5546e34d861f0d8554662e2873927c1545e3e087e2aa2b19fc9eac39727a94f8627493e0aa270f4492746cd8462209a365c6cd0c961b2a8c0c5c1230154460b7814ea4831aa4920550f914e4882a86d383242a4882a85c3110e5a1eaaa84c7370f15541e0b88152aa0b10d439c855aaa0718243595501a6fe1df2a7fc79907cd53f60488390a6cb44e49b2915ca9f74a4447f920ea9f30ec490754f78c161a1c91054f5860a0bdc85654f381fa0c0aa78d20f0c820ddaa77c2f7055548863379220a9db186434d86c28af708642bd85baa9d71a74931447d88fa0ab2a74c8bd1011539e45d87aca6a3086c9a84827a8820c4441354e5a70e105c1fb855aa9c7118c20f54e18a5a14bc37784ed26861d32a6fc6ef09d61d24a6ec4630831536e296852f0dde0cfc3a654d98c361d3aa6bc4252436166c47d886d0945535633e86250bc20d043a854d3a12e0fa2a68c8651199533e17b83e8a99b0a3c54754cb87622aa2a64c6f1069552ee304920f05ee52ec47d54c7841e0edc425920ea98b53042c88c02a9870c648cc834b02ee04baa60c66b0ed1228645088c6a97f45bc90754bd87ae42ca2e8c60b0ba152ee45386b4a973484c3be54b78bd6458aa5ac1f70f6152ce31882c7010551a608a8117285b1d04a344147805a009c0a3942ca963477ca4c54af82e21d1439f94ad82a252ae08b81150df952a600a800d093602ec21394a790ba1f0aa52c02d03ea4e6aa51c0ed03e20872a50c5212931527e2818103024d1fe607387f90995527618f829f0725526e22183f5024a5204206549982ea04baa4bc0070151525601b80e30f2917d62fa85510875524e0168029034152460bd80ed24dd1ae635e86b90cc9523e2319472a91b16ac364481d8e3a179a3d2c85d0fb512fe28183f5081912e625c84be85fb1e9440e82fc90ab0ed41d383ad18a11ee620688550f71522e2338465010201fc1b987130e914fd603e93f4802704fc009824aa9130c2c14082830ea1521e22e843ca90b1b943778530a9071aac1e9878ca90321543e7547fa1ca21141f551658d624592a3ec1130f6151eea10812f0e26477aa3cc081061551de335870507cd51d625780cea8e7176420c411982321bf2a38c10302491f36092940f11e91ede291812e8467017c02e8061046620043e687b728df048c00680a6a8db154c0a8546b8e1e1782a34c73b0df9519e086812ea8cb15e40a85463a7ee0492a30c7c11135517e04880aea8bb20043e6545b87ee470430d841aa8b3021c05d80a928af4ac43de54558246503c0a054538a4204ba3f0c107031a05043ea87e08f5f06343ee87aea8a3023c07580cca50b45bc8729284a89f1d64a2688bb107a23ec942544d8dae1b7ca25d20f289346241bb544781ee02baa22c27b0485510e13e8240a8830c441b28328a87f07340ad9437020e1efc3ea8140a4df0114937543d8bb6107aa1dd2dd0ba150e606d80d9204d50de04580baa86b039c06e8eaea5c71404092489d81de0b44971809a8c2f1e9444e8616a867139466c54318cf21c0c1f3542f90861f6aa16d30d0abd4dee382937aa85704740195429852a0b028e0c4572381509e1108232a84b0b440778302a8470c649c8c39327220e3aa10c1790269507e9028768a83b02940e0541b86420e4aa0cd2050ecd4f76472916f27b9505e07980b2a82b05bc0a9541381da0342a08c123281f1f1c3e9540d8122066aa05c829103d502604b819aa80f03ac059540590420caaa01c719072e0c643b986510725500638583650622048419553ef875e4fba9ffc395064205529fec26b23c94fee62091b517b148b61e7829b245a1bc41ca53f98e064cea9e5c67327954fde3da87caa7eb01dc18543ff87fe13ca9f9c1210a214fb68f293eca7e3046c279802b03354fbe09e872d27c94fb6446856ca7d71c343a452b38e1a1dca055d2b301554fa633b8768a7cf044c0a753e586ca0c441af53af87660a2c9d753e38cb20e529f0c71f0df94f7e03b812ea7bb4f6463553db8d4a1ce421a85fe8ba708c438485d2a7b30f2446453d78db61e129eac7190ee54f4e386874ca7a308c419453cf8e5e4f362c08748a797102c2eb53c9870e1bf29d2c78b0f1a1bc49d253c78e3a4652915c70f24554f16382933aa787) (ReplayFast.packedGroup 6 0x51628d7c0f1019d027e14191ae813b027c04e86648be7027c23a44ad8be612b421c431b863600cab19c5dd083158c60188240aad30fdcab452a982de4aa2429c85308194e4e3af93928f1f1aac1e9878eac5f0c6c18e9236a72f162c9cb562d88de1222b15c2f72706485690a86b6ac530bc435a56278dd21bbc3a647658aba1ccc3b2855aac4b171c2e286f70dda156cb11c459087158865ca8ceb0b3a32f2b0fc1750439587633f91f2a3235624083919085c71eec3e880bb001a04fa16dc2e30cb20b6ab0dc68d058158663868774ac2f19443bc4ef58b3a02dc74f8ef50a7e3bb2b0ac5c70b86106a2e8c6690ba1584e0769332a29f03cca2f51459dea453c24d9144ac2306343ee87c4ab63112c1fa84992b7151c60ac9470ab5356a424c95b0ac1f575c25c560d882e575c1fc84b6ac1719f42f05609886e565421d411982360462b03c483036e581604380d70151580e1fa95d0ac031264ae855ff80fa01e410e55fd8442092aafdc03d089647920c8c191015157e622d8082ab1b022cac655f788b212bc21b55f5a3ca22342b755f38e6217faaf8c1c3043957be0a087db111e15baaf6d1e52bd71fdc10b55e7834a579aaf4c1ab0112038c96595d4abcf071410b55e58e7a1bf28c8d191027d578e0be84cc90a7214c2b555e18bf2095aa9dd53b042d577e231841aabbb117421d55db81e602baaecc02f07e6053c29c8426abaf0fdc22b8416a8c3037424e80bb28c2169aaeac0e3090202a2ae9c089015156c643a8873109a4ac4ad895d1888a109a95dc15b038a4aec0a055cf850a020aae6c27706e5572e32784c0ab93035c240849d28b1571e0f793e6ab8b021c06b80baab87189433e86c4ab83116c21b55bf82260542adec48103622bbaaddc1fb2b0156e62a18426ab6f09fc8e255b5899621d443888510f76103400880baab671aa43c655b1802202a2ad7c10d28a556b600d8023010556ae00c802101055676ace812e8687477c097433586860cd437e55a9888a1264265546fa56251baad3c4870151569603b807906660dcaad1c3f90831568600680a8ab3f04b4aced1db23bd147e28f8416ab371ccc398843a826304c419b83450df956660e89542ab2f0fdc8e084372b2b1a943005593867e472aac8c093012a1992ac7c5db083154be24e81d5017509ce139952eab1b126c05d558b83b20adc05c558983b250daab0c03902ca1144ab0558783fe4d723dbc10d0f6d56162cb95838e2e1dd2ac0c17327cd133601f80f3010502ae22580dd0902021c05584cc895712ac2588664a2330e9c88c528587560a3c942557f8e4e0ec41b2929d241d55f61fd841caaf719f482f495592aa55ec2c7858b15dd55ee5848591192112d625984b50cc9526e08281ad0a0e526a158c53f02810aa6154863b05614ff601d815f009211549fe557982b6041c0e292bb027d55de08281ad2aeb0594280952baa560492a29c17928a508de12f8221046d55ce142827d0bc155c627485750e2214ca3e6c159020607740d687ccaadf503c092400590b2479400284268d7b1af4270556d8366478610b91e1024946be07e91aeaad700f422691e4aad3117c2938416aacf022c05c543f81b250faab2c5212abd02b624080e30159558e0ac8103027d55868f287cb024934666b581a71a3136966db83e51b4951162e185c9288934c607480db1a61557e0b6810b025d1fee11087faaab7556c3d1555d8f4e1e8c3d9946f8f8e51baaadc7c70251350e01c803d1a8534fe68c81b11a7d55660108067015d555e04780ceaaab1f5c0a055538d824d2a652c53b1949374e6e985031a9155462d78770aa9f05bc0fb821c86f305d409a41bb86f206ec3f5883eaa9b057c29e92d582824b542b5554b821a04caaa4c6ed0dce1d2aaa3c0d723c901660b680588323064410b42438b8617241215545804e02baaa1c15b0281550637686f70abd54fe06084bcaa7b37542818de6aa73170c2e2934b25b23582324c72b075a22bc1248648921f24344878082921724244858082aa6f117c20c546d82ee04d29acc8f7230e0de2955c5c30b8a01b40358632a393472468e81b11a8d47260d981b51a19425e513874e9b5b36e41f28dac9d771bb437384672555376e37686e726b1090e13e82429ac3362c6dd83e51b6134de6ed8de50a7e358269ac28506e5289e2e185c5136301fc03e86328e3f0e9497e909707d9002602480091d4117f6325865105c115b62b683ff90b22232004cd371a6a01340258eef1d860ffc2fc85fd00121d243a58553295d0ffe0258ec3009a3bbc69b8d3507fe095c016822b001215648e4815080131c4400445fb82e651b21ffc04d1dde020403e83ff1dee154c21d8411805e05421ffc04b1d8609dc13c932880b3042c09640578e3e156419b925a80130ffc0268eef001245d47734009944e3a440268eef0bf6154c77b853907fe012c7618503001226c420885cb06a63aec2e783271dfe1d0c76840098a0614e4004805700b20c8c093952b8f9e223c2b54a2787fe1c4c8d349bb87ee106a208c00b00ae01642b5841110a7214c44645fb87fe012c761804d1dde475477f89bb1dee289c03f808102a200b408585fb04ad289e4dd8ef7009a3bbc0258ec323aa3bfc513953902a1289e1ff804d1dde00bc016810b087617ee748804d1dde012c76185fb0dca)) (q (ReplayFast.packedGroup 6 0x1adab96c0450086179a11dc23b0bc15cae39b855aaa770694a9d56dd8cf24e0c174828b2dba23b29d1c3ad27455ca635083dcae4f1f2443a572585160ba4b685723ab2202c2b82c3150e065c12b90c1852dd15c7e32186df06ed5c162729704ae3b06145934391872a0e4418c83a0ae370eb4555571988a657b2a32c58728c95c5e63783ad18395c56387968eae27102cb165711889a57d2b87c3192d0d5c36025804705855c2e37586f10e9d5c262c78b26ae0f4a0c9c151e7a3ce0db2b79d43702ce5bcab82c72d23595c0e14782f711ba59d6b3a9692900b014c02a86068497092c40287d6ae030bc434696eb2852071c1f656ff875e596259fcb3f05d22d32b7ecbd905d23062b7dc58f16455be638e93929197092446554cfa706492ca6741918112037c0d3819087e308341f856f7820a048aa08d411027d54ee08281612a755bd617b90a8ade7114c9d656f18d161ad2b6dc5c12db55bbe03b9544900f477c0994797900e1e5ab76c4c52c595bae1d3829506f55ba61d293aa91a3220446856e78b821a4445d5033a06606c47a956e5804e04bab71c1f304395b8635684b6adbf04640d056dd901e0ab29d9c68d1036229c46593b324415b6e39492c0adb3206c45382bf0d6a4ece12393b2a9a70a5417894d306ed20064008796adaf1a8c39a8600adab118420b547f841e51fc9d556d388f21ada2f0c81d2da617820d1c02b03450fee1fd96d388c6105a0d1c02f03455b46052867b05595b3e03e807706055b362378490ad973d5c73181b1206d5b2633d88baad8f0a0418156c5836e40dab61ceb51f1e079c82956c1ad823ea40ea8e98ad8307440e68ed6ad7f0d6480d56bd82ee519a92fc68b24bd5a66399855eac2f03d405943f987f2107220dc461083538ceb0b8392985330a4b4c81b31c655aee34686b4ad73186cb5bc7310c0108ee11d8032ad2b5a3cb4a8416a44700ac91156b587f2105ab59c3cd2cfd21e6031887909955ac6387861b2456575c2f256af80f639b603f821c9c675a640d68fca9c0739b471981b3036a380ab4ccf0f03523c8a614d0291e9606947f44be198525a645f054f784f65a42450c6690c1653dc45085d2ad5b0b7416d86ad26655aae0b9814ead53459cb53c0f904395a96141830c98530bdc1748c28ad4704640cd569bad361bf2b50c58d193d5a7e028804f04115a7607e830cad371004279569985e22eb2b4bc31f29fa0e52b4ad68f0102118c11f85e0ad2719bc15655a9890656a2b48c0ef06195a3e2f39527047d5a369469230ad170edc2cf9260a4af1ab492b568987625472b43c29b079a0e52b42c0910161510e18c9685021a4664a21834cad0b0c64a61824100fa09f4097834cad070d7415f94c9903620ba63fc6e52991312e62583ab074a317a625cc7f0762312ab40c6090d6959fe14d91dcacfb030425c4ed19da2541c750567b8216053ab3cc1c71db14a06393916f21ca483c3209280acef0b9c3655675834e0fb2af3c68d2bcd5276a7e949cace71a2417b957eace30ba414592eaacdf0a5424f9283250159b61f388e521ca0eac39392810c824dfab2dc8e50c82596ab35c3e7240a4f62a7ec029005a066a71ec0a51c79024e058809329f959a640988f0accf1d442d886caa6ff4dfc90752c789ba4b1aa59c62f29650c76335831cacbf19acb2f556d82c255b2429c44d10a547860b091e0ab53038cad4413182ee04c2002c04d0009537e28a94deac7f116420b54af8b8a52baa6dc71329b54c3e3af930ea627015498941ed8b3a07b2a7dc72729f558d6223963eac57035cb1a53978e064e5ab14c66b2c55579e3359628a32307648c852bb820e4aeaa30c08b28c1562e045958aa9af056caf354a981ba52a2a6ac71329a9051e0388146a77b042c9de544d8d2a535a31ec63d28995476344951cac7b1154b1e52a980a24aa2ac6c0dd2b1954be06e952eab2f115cacb42b182be0ac235ec4670d79516606b9458a9230a14a4844bf888e12faa4fc15f293d516e231945aaca303d4b28564f82e6593aa39c46728e512b622e84acac67117cb1947b782f21edaac7c4632b1d578613c95e08a3f118428f542784be509a8c0c691230152d608a94b48beb11a42fa54ed8cfa53b29fcc58f27f1599613d8240a8730374a1c543581d250d22f7c7230bdd23d60ac88f491d31c8c47448e384ea238a1bfc75906fd230e02088c2acc70a04452564b81d6592ab30c17528cd002602380089377115c4dd555781d6555a9bac45726e912a622c84a8a3d3088c8f451e388ae478a825c043209553ee1de94fb23ed44661789118a65f0bc446a9476863b4cbca8e431b863a0c6ab2fd37f2a395976178957eaa570594a955119874e534c88c565ba1ca0ddab2cc20f07d517feaeb85feacaf189436156558c6a18eca254ca5894232920cfc281033d180e3538602aca7106401580aeaca309ec186564f8aaa05421a2c177026a0d141a1564d81ee02ca295c71b0bc9147628e852b0df9592e04794510d5a032a2b6c53b0ada14ec24c8426a78f08fc9e38240ac93020403d83030d420c32b23c49d03ce02f2b22c69f0d8e590e32784bcac8315e42ae543d88c650f2971c10502ca06b4971563f8a7615bab1ec16b0ae1002e01e88510f4e002c206563b81ea517ab1cd17b099555b6283956cac6f03dca2f5635890e) (q (ReplayFast.packedGroup 6 0xbdc59c50ed9eaa141c876582f8b1e2c523fdc04b0ff53b4605b813d1da1492e9c1924b24e160b622e8438af1f1d64bc7523fb05a49a2308c68d0c22011c91f5747a172173c831561381de0b3cba3503383e2584a5f7c3c917dd397e8198e5ea72f135c646537988165df49bc9396b05b4b74bbe4e738b3239cabb8c3b12ee160ae1e3831cb0532e042cf8ccab04f1a7c25b42ef85de4792c12c0a51d05608e1d88b5a97eb0f245fa479188461e42a87d50f11f560861d888c8b03f48143c1544b8b164fe4a2588ecb03b16642d942a38c8e0a8ac0dc28b117d39ce0528e72a8531c94bb353d7ad9e054a9b9c7570d2a11bc45d883d11f64f5c1bb4885910a152a8d5c757062a46ac8fb46db830a4dfc36d9372a47f0a54178849f247e0b029d6c60b2265480607e84e08ed7162c3b592688c230bc434687550cd216fc1d38295093e23b447288f11036229c45d90e50f3e4804a14972f2d765bac1f483ed04ca037424b8611286e059c9d6575d8e4e5d72c0cc6bf0cc9605e22592a4b02b01340259782b0270f443c5581191da229caf3580f8b021c443a6580d80fe01f43198750a5271c3c949580b8c4a1b2a151c2a309214a4e34e872f2525602625b980788b610eaa0fd41f2d15570e399874ea52719f431295c325fe177c36192930e95601607c830ca7ef4fdca3854c78d120bdca6352518b424942c01c6770b221da2ae7c4672b9d600677e81cd1f855ffe90997fca673163499c57fd85ee497abfdc0c924ae4684269843a91a70c4438588d2aff315e42dd57f78e4e53e2bfac7990ed15fce21784b8afe30d9499757ef90da129a401c3b715d51fee12f87fa80271f544018012afdb021c05c57eb82a6053439994aaafd31c343b857e7a1963d3428190b8afcb05d48e757e387c64362614c0b101665a14b0b9417004e01dc0968c28aeab0a6cbaa57e1805600a4b4a51a3814a19ec8d142a181625a1415083928fc7009c03b812c8adb111c2b64017802e1f8c0c5539985364e62b72d6e52a59000e96a800327d913ae29784eb08315c1eb8392fc8c03482c1398600a4b31d7c92c54f18e0653c2b62c1b12d895a5e14f9696ac8f0374b23546183c25182ac5c0db2b1552a622294a8828f01a40a346c78cfa1b1abd6c7252f595be62e196f8a7971c1c9e557838e465e0abbec7032ef949a638392688ba719d42e95491809e52429e7c711279d5f7e8e28083009e12e2983c6750ba608c49835753aea603bc1044f299e52414c79881b71c715e4e18a979324695f765b38b8d236a2cf22ffc7350bfd5f6e8c39234a99b0a54a6657d99862163455e57d78f0e47343c557cd80fe5f32beac6812e595f4e0528e66afa313fc7b257cf81924682be6c07709c15f1604597c4af9710143049334a8ab040ca2a57c9a30e5de614a8376a4bf19b492f5599aef256623b5d2dd0ed55f1e1fb8418af8b07643f057c38d121aca363c69b0d8d2bc633b867115e14b560af92d4af83132425148018076200411b4361809601241b047758eb21a5c14a88ba8e331c643ba57bf8eb20a3c33788baaf7b06145c857bb89ae16e2bdcc05102924b1abdbc5730b655ec635697b0af6b167c67457b38e72478a299d1e30a655ec606482deaf5f19fc80b57ad8d2a166c3c2575d862a0ef4bae41bd837a20fabd5c77f2da15ea633082e0af4f02dc2d08edcaf4b0a2c17596d0a63f53c40c2931eaf4719f411dc71d04755e86b2a937eaf3f04540aa528386ee4a0c3b5579d8b160c72bcdc6892cbd5e66335876aaf2f0a048eb54c386320d4408694c28c0b4654aeb8604af2b0a3ca7d5793849220ec961835ca6ef11bc3599377094517fe33f87150bfd5a36a558154910b5a344425323a646481490d52b58b1e0c721bfc37f256a22bab82c58f2e095e460b88150863b1a2418e578f852a5e22bc6c39723ba19449ea56c98eb20a3c23796c8acef02740d0544b814a102c33a92e710c6203c93484932da218242619676a7030f0434b82952895463e1e1918f0b3e4e02bc5c18507864d6490754e78eae170434794e6af131a6423788bcaf0f19f48ca5785aaae081abc1c68f246120de1478679106d5e06b968082aeff03b4066577d8b164c8abbdd64d2c2e1b22bbcd42f0b455dde1ec820f20815dd6b428e82aee74a1440457718d2a5d3211dd72d04750ce619c86fcaedf117c25b53bb85160ba49dd576d8dc21442bb5d16f10115da634a846f289d59ee33c966c82db05b4b3d5369886a1ce43529368aecf0ed4bad57658d2e4dfa9d7c2e9275d17fe34d86190bfe4652bb1c0c905b55d867b9915b0a0644dabafd1892dd1190e3ab8642aebb5954b36547f874a0614a3f575b8d2e483abacc6890cd64dfababd4bf11c953c62c787668dc7048479946438c7a1b8c960929111f253c231ec6430c795d5606180a0aea708241028097019d5d4676c81d52075506634b83b52832483a92cc6a124b15d3e88290f30a063d6aba6c67926fd5d2e22e855cae93157c2ae84ef08715d1e13a8302ae8b1d743559258a8f301eca3c5743a0aa3dcc0d88e82ae83083c0c28fdaae7f443476c81e71f555cf61c486648d8f1864363573b87520dea81ecedb1f5a073481e573988be107ab9bc1851f995046081815928215cd604e96dead770bc4b5d573388c2107ab98c7150d02179ab97c2f10d1a) (ReplayFast.packedGroup 6 0x366405c87bf0ffa2ecc6238c49185e51143808d932e0e509a5d9c6f90b8617243739665069517365e682431b6e1be42e185c50b921b9c1ac8d9904ae46ec13c834b1b2637045d98c47189230bc2e69706979b090c1b28db6947b01440298a3c94db4ef451e4a6b94d617141248cfc94d717142e482b304b6368251ecd5706b23662176cda130ee373a121c2ed048628f42c09308810301fc0408372947b36b49844a1782ee6132362c5c50b9254d227bc53f2be9090e176864d0486194c36298690d8603f414086ed2916170c984817f09ee299225dc2ef2d0d090e25d8243067a371246fc2812d3915c619f946c89ef37c46ea85cf1b2912ee25d85c50b920a0412b82ed0dda1be437985c30dce4c242c28579262637c46ea8d951b4237742f585cf1a0912ee17685c31be237546ca8db10b9e341c17b8bde85df06540cb921c85db371414282ed144e0dcc2e185c52696119c955986d24de1d1c37b833f0ea60bbcb318d7685df0bb4955986d050a289c9378373067e0cf419185c30b8a4d2c23384410e8e172412b8d9505de378c6d88d4301d2379c6d08d4b02ca0bdc3fd42ef85da4aacc368285144e49bc3a386f70ea635ec66f42ed8e8e0bb4aa982ef0dda194c32d86f70b8a0144027805514da12ec2b08a1724fe28f2177c5c50b920a1412b8da105de15c42e185c911be1714142825730f218bc3a385c709ee577c6bd8609145e2f3466d8c5f2b96346c1b88c3a934b1dcc2cc48df8ae218bc3a385c30b8e13dcaef98328ae30bb4aa9862f0e8e0a1437686e700824b5c2dd42ef85da554c3a382ef01f216ea27bc6f70b86171c2b842ef8b8a18bc14286f70b86171c8eb82ef09ee15c620c875289ef33741248c5e85df1d1c2e185c709ea577c6bd42ed8c5e1d1c2e285c9050a095c32986f70b8619342e386c9202e137c20c961509ee237c8eb875305da0bbc2b882492a7915c62e185c70c5e194c20c86f7050a193436484df0b8a172412b8747202e585427b88df23ae1d4c6bd8cdc85df170c2e3862f0ca6106437b82850c9a1b2426f85c50b92095c3a390172c2a13dc46f91d70ea660ca176cd431b3e365c6cd8d9d1a7a113402681650a0630442b882ed05de223246fc5c500a2278453689a52a82092451e8d9f1aa614fc6ce44f78b86171c317865308321bdc142864d0d92137c32e930323ae1d4c3a386090b8a237c9638373296629944ef8a6b130628bca8a872b09ee27d246fc5c30b8e18bc32984190dee0a1432686c909be197498191d70ea617142e4825705ba0b7c80b96150e8e1bb437c86e700e20dc48dc88df1ba637941ec81ff018650aa6f2c65d0df20f3499983929ba7197432982dd07320f34b108cd91ba63792c3cc6530cba193418082df01e21b22aa9c5c30b8a119caa95877856a36c279ec2850dda170c2e286e726964b5c79e58339af63042a9ecd7b18bd26164c189852b95368e6d18d398362069c69c4f3d8ca619343644d779bc634846ea8d771af754f46a5476b8cea1daa6bbc481192535a66888d7b054a35da6b3cd671ad20f946b14d4d87ca60cc6bb4d259a9a34940e68d629b473cf469d4d9183ee5a9a68bcda31b220a9468b587590ae109ac39c16f0439235646a849eacd34e0cb349670b0e31a1c3458cc4b0df501c16f586d8b861714c16c07b00f218cab0ac5c50b8e60b26d6c4612c2936266d68d88b0d71ac46d84da59b4a35f2c34c5c30b925992c33c4690c6561962748573268b1c5c9a258638af24faac30d8611fb606bc71d5861835206d4714585bb0b63ccc0da8e0eb0b706ccc2d585f81f25b1ac2ed07b21a20a94742585b836e38eac2cc80b102d615e1da82f1216561568aa9163219e41e489b8e831df6458424e86b1054a02aab21c3a1071d406632596429c87010401f80431e76390c0d89018936f010402189751482287c4db98538462048479d476b8e061daac28c2e905ee267ac27c5750e91613619f8372ab9718bc3188082a2a7192cae55149a2a63be424d9148b0973bcc2509142b093455c8a6849b1df95136237944cb08f39f480481ab1ed91cd63518735100948f692b923cb08b187caf9581b8cf2606aadbc0432b6d10de22d85fb0aa600bc21b528b85164a2ac21c72707624be2925c679076a5d6c174828b249623ec47b880f0f320ab40da87688ac728ac3818a030ac6299ac20c703283160fe29d853f1f855f6e2419459893a5162afcc15f0fc10f8e1f190eaa9930154afc50ef849246b4bed88b0837b02940de88dc858b49e4a6482c4858743bc7ab850322010af6161864105794bce34992f2b07b0f04c1dc697105960e61e18185107160de0d88e5c9dbb071c76e57938d9e483a913c7250b3e1e128fec6d507cd46b639491fc8c87139439286428dbf1c8c3c246dd8e565e4a062c473018a130236bc83d25f918e62df8671244e127a249c6dd0da21b5c36f91ac8917124c31c848aacdb1c04b365449875620b641698370daa5122c1bd20f0d9e20b2c1ac3bd2a3952fe33583e6a5e70ee491a824925e60afa938c27f04810a7e18f829f072938660528e18a4971a5c938924b108a1b3ca5f5833854a34428fec69123f9506e099954b28354f062c8867727814cbe1d6932eaf431a5c1da8784acb70eacb2a97a12cb60f9ac18c713008601041a743518e260d2c1a283509673))))) (q (q (q (ReplayFast.packedGroup 6 0x1da2295d1310a565a2447b879911b6287e2c487a08a5719bc344872700860114530852b076252ea4a7c04512f64bb44bf4949859e44c40218045139a2894976870f14561794304896f123b1a2491092132d110fc62c8891c859f0b3c1f88a1e8f031cc430f874887e31e842c48597271e2942167c3f106c6010402282cf0b02589c3a942cf91ca45bc89889cd0e4e53e489886850d121a543478a2b141228a4166861f09ae1b0c365864f059e12f21f8c8e522de44c40388041003601144a4957102a225d44e8872707e2373c3be869514190fc6898872711ca45bc3c0913111e21e7c47290e5129e032495b89e9079a481c10482e707e1253e4a7859f14691e061d88780a43b1cc430f90918e224f32516c97f059a25f24a4c9cd12de23944a487090e0242445164949a2621c9c478879f11ca439493f9091145a4adc4f2891d07625bfcba688d512921a5417392071411424687292fd135e279490e9090a4ff23ac410823106220ca22f1c67d0bc549be39391aaa43b26bc1cb89e49fab010c022871b0cfa179a7c8c6772fe938de7978e3703563f5275bc1e103b23e42749ceb703ba3a4a8f1c041008a1c4cc1886fb0a6944c652a86ab00e201bc00d8019124e1e349939483079e053c51a819b043a253c4f489d1027a083c0c28f78a257140c71b4df186661dca6f5c0a5081639da6f2c397212137767008f27034e3c426ebc9ed1b7627ca6eac9d71b76277261dc6791875374e532859b141d373e51a859b1419373626293ac9b83102c8bf4dbd8cd61d8a6ddc7152fa936e6029804f0cc636de32b82e49b5b1c4c186867d0c4e5e026d0c0f11b4136a613c845d0bf218ca6d3c4572f8d36960ca83212d0d368622c84af09c1367e01b80472a8d367692493850879366e3ad875f0739149628b85250df936666cc9131093644aa6ccc4a1093a44a26cbc9551bd534c669b84051af534ae6988d2b01ba36a26bcc05b00ba35e26c9d45f040536262e285c72c4534f62338d3c9af335e40a0424b87ea109a09fc24b027d35e63eb8859084d35de22291e49ad711248f24a3181de28c23d1c7a32562356e0d395d28d8b1b146ad4d69850a49ba57ccb07161a109457c4d679ade06946a34d5d88a2132c953856a9ab701340258d9c9aaf0edc47e4d55b05e33a26a9c10725a9354625791e29a0f067c3a54bed9a0e2fb26a6c15928a91ed63da80a69a87150c3f04d3d8b86171436092d89a77149cb30451189ca144269bcdd51a6e2fb65f693089a6f341c6ea4d299be261ac6f14d2382be14fc9f64d17991a164465d4d078b0236b2682cd37188f311c29d853d1ab5311e6eb85431ab930be0b795c6985734ec6c181b71a212fb62e185c729b92faea2b80a697bf545c0c64bcd82be57ba5d9c4510add2d8e37686f714eb014402a856094db15c43b94a6b836a056c10b4a3d811203840534a3185a2561a503c17b2dc5278607691c6930b0ef464248e381ce085a3b5c103262919761d889888b9b0ec45f6434d9a2e07140e38d2285db013c02982e485bb0ebc1d28b628487090c1a68bcd06aa0f7c6d08a6d1b61090e1218bb9069a0e8c329865d14da1dac5fc82e515ba501c69080a518a9090e1a683a30b8a1724121825b05da2fe2121c243069a0e8c37686530cba1b9c16e85cd0e951dae4ef89e1069a0e8c32e86f910aa0ecc1ca82ef16b90d3663788e3069a28f45368a6b04861bb42e186e70e961d34141862f0b0e1dac60f987914c91dae37686e704861d2c304980f0ed630ac602923f18211dae12186ed0dce1d342c3874b0506182432682c7301e29b4c3c91d3130a29d4518876b140d29b62e285c904ea095a25dc4bb00a6194c32e83cd254212ea1a6c2430ca619745ef8d43188e0d341ec8d0717d60b7a1a6c34d17be350c62383851a0a090c37c8d3d188a197432993030976090c2e185c917ba29b46dc85cd24e22eca536c2430df2170c2e486e714da36242e692711a520d3c9de8c2e94db090c37686e714da1d342e68d2902fa15e40a98c2e9a530f9432e86530b9a0b7ca0382430df21b9c2e185c924e20d3c98182f71a9a34a407681752b962e7a617cc2f1b2d12ee37c84ba9a8718245364d3db062270a694c347277a34a4a038d691a5b03b4b0f4d298ca619742e285c905be095c03c807d043a359c68bcd5103b234a2683c5cd14d934161a688e306460e8266fc38507393126b8e8b94988f194c32e82dd0b9a373261dc28f250530be1ac8d5497bf29ac60e48e3869a238c1cb8bdf185e0f5c5f083051b4d30be5ef834d11c60e5c12186ed147a30bc2e692de985f090c329865d05ba0b7c1ec8beb83f235825efc34d11c60e5c12186ed0df2170c32685c90dce1dc43a5935b0e9a18c493885cd069e05e4a2995ad30f20f5c6e748e391c62f361218dba976761bc68b4a3d947a29b61219548947b61b4b5248e39b9e238c4e2c64d0dce1dc2471ca6b11c60d9412186ed0dce27145f589c3158e0f349ad92df0e9a2d542e6820f0b5a1bb4373874d1ac254e46bc83012b960d640b98d5091c70e641a645cd8b8a172413c8256869b1b9c3268a6b1b7a1dcc1218db70b9a0d941218c450df219741c98db7147a1714373983106960d3417791bb14d917365e685cd1aae090c2e185c50b920f640e181fd03ee08046b58da51afa34b404588e301b2) (ReplayFast.packedGroup 6 0x16ac3a443f187e236ec483852b136d0fc61798697072e25a414a94fb12cd0c7638192b4842b20541da865d0c2a085418e831930620d8c1f88703139a23244b743f1842a1a24b2f94cf12cd0c7641b8615063a162c1f8431d906e22dc3828615042a19ac02197990ec60c7447289d9139a45bcb58921113ae1b64205937b122120de30a821513ee272438192b51229205610a82cf131a18544c8977d11ca45bcb4489888cbb185410a82cf102a26344c8898b2efa23948b7865c902b185410a883713ca20544e38703305520de10a866b106d22de30a8215134e26bc381979c906f0f044a4465db06a262230ac615042a19ac50f463f8b121da230ac8e505eb45bc179923b13a10bce1678996842b292c02292ed042a249c16782f3130e257c4cd8231059e257c3b0803f008624241d08e3c85e70bcc4bd849f11ca45bc91d896685e7085430a82f311ce45f4472916f2476275a179c28b0d2e249c3ab807100de01cc03a849f0c7223b497382f3014a11ec8bf890e85e7127c472916f247623b44078927051619dc1578231134d08561678065042a0bcc49c895e85e7249c03282150cee1a5c179897b13da0a2c4a942f3924e019410a86770e020bcc45b896885e71c0441b849f11ca45bc91d89c680cb019400d8019003e3f54bd14215863260c41b189270c2a0b3c01a89711202257c4c8899b1212264c32e849f11e21e7c47688630b22029438086772e9a23541f5863f0d2a0bd41798215091e605c2484971863260c41b1892712e225ec4969173014a1b3cb6e4971876a1a5c18c983106c61d7c49386770c2a1c0447e88d526fe0ba4392896f12fa54644b84993859e010402287252ae2264a34dc69b3089249e493896a92930a54c1d49278c2a249c50189f71faa0b3c4a4831930620d8c4c68a0105d20ed446a494993c619e4147983d1291254e1e0882c92930b3c4c649399336262c4c487012cf5249e30a82cf1406249c4c889af0d2e0ba4abf89cc924f26ac7ea82cf0e0a249c4cd9383046223ac41094411311249e3828fd52cd22802473c9af1faa26e230ac9270c2a1c0c27a82cf13120ed4039801d04a6011497682cd13ae276433888e70ec5249e30a89da904f0924c214819808a4bb41668a5a8c2b0ec403982cf003a094c39387030c2a1d9c472916f2ece48cc4cf82cd133918562c789268ac7102c2c5895289cf1c3c2f244e3b02a1852167c97509c60b3c89884e70e0e1c0c6ea85631bae379418c8a3530621ad61b188c88ac744c46ea83b12f2a4a0434486950d1e231451a856314a2283c52f8a5b0c3e417a273c97509ce138c18c86b522622064413979513d120668988689061e138c18c8819127244c43478a449273292c37887130cfe187c6f892de90331ad4167913113ba27cc62797950c861a2434a868f147629bc509928914d1139e49389750d6a139c40c48c987620bdc94e9688903325d4271871300e201bc032803f008601140398a05129202945308a350bca36b417b8e5689cf44c416784e330620d8c35a882709ce36ec6f289ed1032278a273c3b10e4e0a3c31e979525fa0c54940947f23561a5441d92910c86211427392c311fe0fac1af95991191209e1678dd51222272440cc03f008a37aa35ac67909c61c4c16784f52262006c00f89d10e4e0ec4b83979b2e9a20644f48a4b0d2a29143af8319141a171439886fd251213ca271c4e312e916fe34486b489fb19fcbf444e389c624e44138231059e1c1c2df807100e60dcc27e8910904f0b3c020804330a513f616791310eae010402180450e4e0d944138f3509fa41924a7d16f103d24e6271806f00e624e418689bf05ee26ac1678045081642e249cc93913821c3433f97e909c60b3c898807100e60dcc4d383b1129e26f491988fb25ce26cc3049269135526ce35086c30b561d424a7c7310c3e421249cc4e30cea0b3c383913100e201cc49c89bf06e6269c39383b126fe23f434a89bd135a187c9ed89ab13664ca49bc4939859e1c1c9c188e522de44c4b4489a689c70b3c8988043008a138c4dc8dbb25da1c3c2f289c1137e18244b287030d125432271c4e312f60b3c3859131008601146dd870f0bca186c4a7896b12fa26042c589391b79138e89884e31b9e36ec51a967313b9373e1678a01125a010401f8121014a383a528c6670cfe2804898806f007e0114039830d14be1a2417b86b70bdf42e42408e568ac744c402180451b761c3c2f28a350c1228e2271c043008a45f4476928d114e158c2f7870f09c6179a2f7c5632262297cb3989d689c71d8416791310086011434184e30e1e17942c586091472280a2b1c04525da373c4eb44e38ca2192c3b082cf09ea44c40378043008a01cc18686830e1e179430d86091472158c53383a309c617ba51cc6892441254e9e292dd22fd25261678a050816260427a803f008a24dc2c68e728f4319ec93a42cf92922744167852b8b2e1e82167c949059e14ac4a78a3514a2297c5008dcf137244c41d88045008255c451c895313da5e54347921d14b5373e89883b10cf245f438288eb10324b0c52d9843048e0b324a9d1310ef601c4037807300ea0c64c18892d06c6164446d88e511e245bc3cf968b24c20fa44a98dd305ce481a528c04525da292a51ac04514c24bb4537452b8a562604898866b2d1223dc3cc8a1f943e)) (q (ReplayFast.packedGroup 6 0x250c1d685ef1bfe393c1c288148bdf06c40d38f47070a3c3a273c0710036053400f806f0e2601040219199043a006416780cb25f601cc03a890b1222240c48c83ad016e3b147578e97070a0714752447b83361972179c72f302500d61798129059e00fc53989a1140a11ec01a8981126e19ec14582e9014a5c946898d1510125e2450984e70e5e4902273c2f3140a260449b80a5059e2684174847b00e201bc01f895b043a083c717403589ce0bcc4f989dd00e60b3c00e8253134204a453987fd14d25b5c30d82cd006a29ba273c2f3059e2684174898088f70b3c97d42c785165b443bf9234806b0bcc16789a105e21abc167806f00e60c2c179812914e62984357807300ea00d431986a305e604a498b8a72806b0bcc4ee8073059e007412989a1025229ccb6b8a690c160924840401f803e182423d8043008a00d42738a00806b11ec1638a03059e2634178801f00de01cc1858034803f0b1c23d8a030bde11ec00f82f3140a1846c0894768bdf0b3c23d898c8bc727bc30589ec88f70b1c167806f007e0114039861108f60c2c2f7447b88f6178c1638a11059e263c175896c8c2311ec2f182c714220b3c4c782f100de0b1c1678073061611ec163806f00ea138486345e38bc60b3c163899f0d16007c17989a10e0a1314b14895e8bc7178c1638a4a8bc701bc03a82c708f6138426282c7059e01bc039830b05e2431a23dd22902520b1c53882f314e60b3c4d1801f28ee23b445395e70c1201bc039830b0086011423d84e714c511ee09482cf13460bcc539947711da229caf382f1006b010c0229746803f0b3c4c3847b0252270c00f89a7075a01cc00e82530d52070c16389bf05e20bcc4e080350e5e49044d486110ffa26e4b5c89bc803f26b400c806f059e033c16389bf130e0bc4039830b0252270c00f80751d9e4e1486884a10872430223dc2c7137e0b3c4c382f100de01cc18580190196250423d89ad016e3b3a23dc129138611ec924456384923b0a23dc1290e5e270a163c5e305e6158c4e08755059e261c02292ed0c3e26e416389bd0e021afc34989ab12ca0a2c17496dd0c7211ec85c45e38ac6178c167898725f6259417490d28bc7158c16789870086011430485e313724bec4b282e92e8d178e02180450bc5158e17982cf008a4bb42b189a114c21c244c0967104622034410944113b9158e324804525da29043c482cf0f3a26442b1895e8f3b25d438296710462158c4068821288227323c4c705008a4bb4167896b131a2804b388231101a2084a2089c88c93011402095710e224bb409482cf00e201bc00e801f00e601d41298373059a10ec3ce864913be20c4532464980e61cbc842860900e60b3c00e8253008a4bb435788b70f12206432489d6916f01cc167801d04a6259c3248a2c8f3b01cc167801d04a60b3402292ed0086266c4c4899d0f3a257a36ec3a50db9220e167895f12ce1ff44be4837859e6144178895e902b06c40d28e1a8ffb0a54979465d808200fc722452b8e124f42179c12905e6295217acd991dc63b9424c8ee085e7547c179852b1b7604a4037801f00e601d417a8a2f13ee28ac3979249270a28242708a29087218cc262860b30c645042128a1885eb04a452a872f249228340398dbb00ea1cbc9c2863300de492427082f3008a27ec5258a4508163732179cdbb148108567a38e4f0362408a094c81506ea0bcc3fe82f1076a0b3c037807302520c2c32e8dbb0d2e08543bd8043008a0f5c83090af05ea231441b897b2f2a375241bc6690b9e5aea40ac2f30ffa0bc41da82cf00de01cc094830b0cba1a5c10a877b0086011440a8de51bae25a41eb89c720c242bc91d85cf2a1d205640a82f30ffa0bc434b89652afe259a40ac7fd05e60bc4167806f00e604a418590ad05e61ff417882cf00de01cc094830b0cba36ec10a8041007e220c40a8dd7106e24b2441c2f30ffa0bc4167806f00e604a41858041007e26a448688379e9a395cc2b81ab070a3faa40ac7fd05e60bc4167806f00e604a41858043008a5d1c3c447fd859e01bc0398129061619746dd82f30086011452f87fd13e237944df897f0f126144ba347fd82520bcc34b897f2f2a276a32ec65d02520b3c037804300e61ff418590628ffb08540948a6f05e20bca32ec215025229bc17982f1042a1ff44e0865d13011ff601f82cf00de01cc094830b1cae01047a682f3042a29bcc2b877b00861c4c1eb9199070a24dc333c1ab1fd5197610a812914de0bcc34b8757059e01bc01f804500e60a2c3378231060e298485c8e571b5e1c3c20488c7140a11ec45f440980860114b9685e50cce5a021f8d2bd042d0a9e24190b482530bcc32e83b507e20a2c34b82e9102a5d9c47d881b057e5c3494588ff0f3e0b3c97d8041007e00d4021804520c63d3485c8e571b5e45cc1f68269054e035c0438163036245e423d80a90f661f243fe87a70252102411b4815842a1c9c4ee87230e4e0b3c33f94f313b119761f882f305d20ed434b82150cba1c8c40a867f1b760b3c97d804329e6418c1188a5a902b1abc5348a35059a59c4123880925e2220a32ec2f307e20b3c97d82e9076a1abc10a91732ece23ec47f880f0f3e59c41f68a351b76197449643f187e208544c086d98cfe4aca1f8c21507e2260232ec041041a0f9472183271e99185630f87312a36) (ReplayFast.packedGroup 6 0x19a42ea49f58ea25b1c36549f387625eb2196c03b00720d94188870b0659123601b803d08de19b4262848c93e3086410d808293df460490f921a93cb167c09e923913c927b6312957a93d30d8c3a849a1878e26824f2c59f2361175601d803d0c1617524f1c7e511ed2776338849f25ba27724efc037007a5b324eec03b007a1c042eb49db86b25042094c17103ee04a225dc0e104c24b2c51e4019803212ea177c01905dd276600c8f3c93af0064ae549d1803253224e6c0192fbd272600c97b8938f006496349c380324aa24e0c0192c5d0c6e00c831a833f00640cf409f8032027a4dfc019271926f600c930e9373006483349b78032474a4d9c01925ad26be00c92ae91c3006447049ad803248da4d5c019248526a600c91d0934f00648e24033803200ca041c01901051b1e2cd9620871707cc1c5961f02ea5a9c03c80ed01f61b2c4ce861f0d921944a7e825705be547c1ee42a78d8e0a9c8618481216d0a9e24382a68d8f3954729847f1ca10e2e0f9939d134e03e407d80ed03e626744d483dd07b20e2c7a082df20961b1c8dd49a9803207cc4d380f901f6019c94986cb033a53f49388f40934f547c0f989a707b2281c4b649a78e2607cc8e38385043a161c78f874c93471bc43a649a18492266a3fdc2a50ff5267e73382a520dd267634e9728933746b490f97ac932f09649d382790ea1264e2bc85b293231bdc37786f50dd25a324c7c21920d12636c0f94be93174c640f281d31f25262624e81e7099645ecae249878e064c7a487c04d121d260e0bc947a9303037c53547fb80761fea4bfc6732e250a8e31d82a29003012c400497dae12340a28bc6f50a2d178e26285e292f71d7c9cc49758ce259b216ec3b105b924de0cb975488e724dcabe401b82b2006a066c0f10199092e221824a80eb11cc03a401f88b6007a4b8c25f2bf925be06b97ec92db1c4c9cf496b8e264e4a1a5c713069525a60248fc292cf07c4a91496582ee05e43a843bf877e5c024afc71328852006110880092b71c8ca7349538e2646fa4a4c68b2f81250e384930692831c4ca61493f87965e9a49dc725231d1c7633794ee8bc31c742f0493987624a0249bc6e929bd24b61fb963e924f19b4b764919803211a414192ae922b54bc95f8830922307bc9de401b8206048a003c48100161ecc05480070022006a487c0e71aed18e62408638921b079c0ac81030a86220caaa490ba0760f8486b49098e664f82483c7252cb5240e7e081d91df524060e38e9c91cf13a402a80510aea1ccc2b048d59f6e126c7dc434f8e260d3a294c7130a52469a45fc08f2bb522de00c95ce915f150c95d452582f21494a3d47a3806e1e8a441c7c110b202ec0088426906f040c158483183aa085a066c4af019920661f984168f3b057c9f6478989d21ccc97445ed8bda4bbc25146a980321bbc3a49627050a4e2a32ec019013e181e36091668acb032435683cd26bd031600c86ad0e7210d430397cf018a094491b930d02961592324c59b0b422e1231fc7110a6118e606f8d5a8bf7112c229912c8a2f05e428b947a8bdf1a2c453886d098a4dda2f1c46f0d16128a289c0fb2c3d142e15c82b72125139e7658ebf056a3b6a23ec7330e22613a23dcf5b0362399a204c02b005e06821fec2cf20820f7c81742cf87ca5f8a14ec0f128e909ce0b8812991ae1c4cbf540cb83fa4d52063c15f028101d614e80c7014101ce86796171d0501c628986d30a1501be00c8083033e0a0c3a54065803203f404f8d06808b1a9cb5c82732d61010e33e862528d501061fe95dc806b006402892da803f154c2fd802f087500760b985530bf610dc25781530226081a00dc03d0902112c9b14019859e265c022801d008200649c289690036220a00ec019003a0e9c1d689c6803b010c16780350082006400e8073003e27b43808253008a27c4346950d0c125b5c2f14045aa3e010200fc04305160ba401a82cf003a01cc022801f093e297c12989d70ffa206200fc01f11ca23c4872879f06ee0fa418783633061011614580350cf2007c02294cf07ce0d8c472983121ca0c3c1bb4045808600d433c801f0daa1c0c380977929a62894948836311e218fc8f1404380860e9c03240438086011400f87130bca182440e867d05160ba401a867900321d544f889e30d1a1024a8688c70da21e64405981b08fa1da2032c043008a007c40e867d006a0194037970713b501be0218045003e1c4c2f28609103a19f436a9779107a186c94689db115e299a032c043008a007c38985e50c120ba403780348083006401a801f0e2604a41678043008a268c4fa83a713060ba40208a6300ca1794538860900df1a34204950d118e1b54be44041806a006409489f5059e268cb3789de803304a400c8a54807f203c4768768803311ec00c83d1249e006e1679851106e25fa00cc47b059e01c4037807300ea006448582e9120d006600f87130082010c8cc847b09ce01c400d814d00de087400c82cf019600fc10785ef12be61449278385262238fc4c681d91c3117be23d801f0e260104021919909ce083c0378071043a01cc167801d04a600fc17882e9145a25fc4b38249249e38b4790838503563f22273c2cf127e0ba449d447b85e648a40378071043a0b3c97d801b0032139c23d801f059e1c4c020804323324bec01f820f127e))) (q (q (ReplayFast.packedGroup 6 0x471c3b9807b2b4a60b437e93871172179a45dc72f0e1a22ec3b84aa195422ca4741847f1ced2ca62408483226d2a8689a8e7d090e455254ccecf0936430254ad849093a12647774a8f8f1e2a7454c8aa115262a548778a8e800f112c003499f933e42b2333c6671cad2bae5948af324d22c3254cd24915312aa618c8ae2858b09242ce8425058929f618c8aa915925c6c18c8aa9159229f437883b10f1e2baa554ca7d0de237543c783a5074e2aa26eac3a51ba937961fb91d89baf1bc4375874b0c5618b40414dd587562b726e9c72515a129f653e83a9074a29ea53ec31914fa0ebc5644dcfa0aa06b47994dcd851e19e48fe83769b7b23ec244c66d114e218c24497cb0d6536ee38593f280cb1cc40324dad8b6e16cc6ccc17b01f622da449c28f10590ce63898338905f0434a0642c5816e1a6493c82c5105e191cbf7456f82be15ba439c0d71219000623f844b01c6132c43a887310a24ac400095a69123164c449889110a21f742068011031935de22295b89ab7041c2288bcc9a2b00e4aae45db8bb658c4ac74d1381fa1b0423384e09a0f176c8254ca5a9565442483c3130e0a241a29bc53707d6056c0b4854898c7071c75b48cb8d26170440d88cb2f7e2b2c2378acc916708c497588b3279529a6a108a68989f1c942cf91a49853139439693be98431c1c3858abe91471c3430d86012456465435293748917102c451880910be49a424582a30d625a4a51ec12104623ce251dca3b147908ae1158256981b04dc71581c5039a3aa25f6cfed1e360c9c7ee4be5a3124ada5dfc7270e461c946314bb59ff23ff42408e1e974f1c342cb858129c12e961dc83c118a928f651e8bbc939b59f44e64b4f81de020a5a2ce0d1cb20c9c7204a7394e63a0470681ad1c4d29ce539900d036e3c6a539c1ab035e3dc2029c05304f2020a538c7310e9929be6d3976f083d234627288d10a2129ae0b897ea94c3298492e4a69900e51b409a87313019299e346868b0d0e3032532c4d909a6020a531c64f0c96013c02a84c094c31ccc2ae8a470e9210d49a54a2d9506168457e477f945a40c21bec77f06f9297e7328f59036240e252ecb2715c6296e1de8ad2915314ac454917e94ab3db489a914322a2455c7798503194929463999254949f14f45e64a4b9fd640243589012949307a47c14a478e665d2c3a442ed8ca2192c1764a45948a2f941e58b4e948b0f1c1e48b44947b2e941e38bb4947728ec51e46018e62186c30049e98c1227a24ead5ab2b5a06824ccc99913aa1b745234a438d2a1e14bd686df0e4e318a520c5cf089e185a16ac2d5260a199251ecbb907722eb251dc3c1077a2e8a51ac677283d28ce3898319072e38ca517c79929e128b6c1b8f509457165c8d44a2989ae16ea1bdc29507820dea512d75f2d11287e37e8bed0a59160ebab94f08ac31c342bc873309d261942cb93210b064ef429697c70ac1286603b837294270c840ca838e942308bc1b1834a84ef094c13b82790e95283e344828f05ee0eac9428971289e2314b694a0d87621c9c18a89392caa23943b44a0b8e160c4c3214a09851e5122502c27f050a0d3a501c67b241927fe90288da93f71864bc349f78d1e1a2461049eb867a08fa2b7c53f0add279e1d8917130411ee6aea84810f71277e08381d9031927765d38bbf016e2cea4e7c5c30e1e1bf209fc6af29e9004e13080130f7e02e4006800f027d26d61e893a4932b1cc430d870f0e950196386861f1f8e546c40292df0e9211940bf80648f2f1cc430f8fc70f2e421236fc68f0dbd25c6147868905ee5dccb49494da3e622ee32587868c2b19fc386861509f9136e26d953e8f2f0a0c13a90da8bef012c3cb8970892717dc8dd403f8cee164401f9182877f124c14a87550cd61a34178876911da2394478881b114e22ec872879f2c360afcb9796bb2dd60efc1f683e901ba125c13296f2926b02c4059802727bd24ae399857925fd24963888581115b1cbc3a6432d86de475a038c07114862494196858913f219dc4568a4913ba1da451f88ed13da218c4ef8a0a915b19dc01b803d00721da447688e511de218c8b787eb091a124424581c1141611b4261820f24522534529872324ae5d9c4ca432d93f224942c88761007600e47b99109065a41e2455c7eb0381220607b84e08ceb385c73f853f1cf1175e22f84e08bab09f41b9450f86c6589a197c3ab241e23dc8c387990ece1b548c2432d868e0e82157c3a729a501c65218a4f12e601c41578a49006e00ec17b82a9101a227c2ea8a3e855f0abc34091f314390abe03889f900760abc8d98a3f0f362492157c03700760abc19693cb0f3622b440982a905ee24d2196c32d26c200dc52e89eb05ee0e5c495858d18523a0a196c03b007a00e42c4892513ce468c1cb887d104226d4385976d065d0abe33d803700760a3c157880921ca4bf44e7407180e2587450e89f90db213f42c4803b007a24943cd91a3147e208402186250ea2273c19e832d136901c62c08a1d0af2159c01d803d007201c438386750bae22ac440850f09ca28ca038c58113ee5ccc2b3803b007a00e44ff89fb09fa1624038892b140321f48d149fb807a297417b90b9006e00ec01e90732ca239da4fbc567006e00ec01e803926c216242d5807110fe203c15482e730160bdc524466985ee00dc01d82a88bab) (ReplayFast.packedGroup 6 0x277674590508bf72a844cf89dd1db111262fd95ed08923a8a7c6d02f1f260d6480f4f699c9a06b47e64f0f94963a34a9d8f349b9f3e346e78f7303523c72785c1a51fed391640a8e449a4b3da4869450b9d1a292c28581a51e1d1a8e81683e1214d15be73c8f0b0d4615bc40a849b20490d361a68d249c6703947194f8d9b9e06940d9900e9b9f373c7ed4f878356399a7bcc1b11c513dde7e28f9d0d623eea7b4d0830bd6430272cc6b1224d260672c8980827f04fc5474f5986b60d6486c43559f623e5c1aa8f9e9e9301bc035830a9e8f2d9c2c88b929d973b2c7cd81d91fd1240e481900e9df70b4491247fb8ff63bea7a1cd39206d3cf607a806e8d073a3452581c50d063acc3588fc49e733ce47ed8f9303b64102743ce571d0e1ac473e4f399e72400c0e78f829e7307249b64f359e9a3ddc3588f6c9e4b5fa44aa48019f0a3f2c71790152036041c04488009def455486786b122c524368678f4d0a0e42e23fdc90d1dee3cb20e3c7fb038e3ab40e68f829e434ea44804f1fae8e434a78cd26d0319394e35785c50b86619c694490d9ca63bea0e3c1c712193c46077806e981b616c6d1456f9c82303440a856f2d7e4c42787cf4d0d623dda759ceb31fd53bee8038f69034a4132729c1b303523c52715d0511eda06948044c0d902a1a8c7c291911f9524067298c0d120238aa6d1cda320a9142e5258e8d034a3db2273c50b09ce3bec858439187220e7a785cfe71e9206948134f099e9a06947f54e8da0b240b2731d00d038a3efa726c1b303523c42075d4fd1a82066c4d680ea9c433e3c0f28eb482bb40847108f44802705740094e21836239324edc1fd2b01089e7a589db1f35068e23097332daa4e1ca3589cf03465be41134e1d806213ca6ffc319054134e670e8e63034e3fca115d1bb04560d3a40acd39102a069c6ff4a798742494c55593a914f20bc4855902103a23e626fcc1a503623882509cdf91d192796a948a1313c93bfe3ae94ac9df70aec83f4ef7835a3f4a4edd0a313b641fa009c35900253bce0bc94669c7b012471e44498bf61124af64e53981a3e02712c461270d382e72981b11e91368e7128f19034e382a69cc8151e1d2a165428a769a1b368c6888d391a1a06946874e1d836a06a470e4e1585062d3a53dce1503623c2a53cca8b14f25fc453d4a8595162a1c53c8a850c161842285c50b09cd3bbe13a822a8a4b1494acf4ee782320e14b3b4ee5812204340d04e019dca5b2c0d981b51c013b9671896c51e4d3a5e1e882089c83390474b4ee38eba05cca564ee188b610f271ac1ab1c6937e60d881b31bf13b26adf820896bb0a0cb484b5785ba2d5c1d58b5c889f1a24c384449889e11248944ec582e656fa75ec04d0096011c75e4e958d025a3a702c039007a00dc7024e799d2a39e2751d141088644ca71ec04d1c793a5e7518f0102ba3c92005c48700153a560728e969cf33a5c07480e11c6903ae04b84bc819f039c024815b2bf657aa047c0eb011e033ca284b3980923a52487c2f116711fd625e843b897211c421d45fb81ce085c3fa87f70f4e243c2fd4e5981ca39624c0c9811cb139060b08e78930303a472047b383a22602005c00b1d8a00f43d387b3090e569c00893629d8b1ecca4b4e958096011c74a4ebf88ae08f46d34eb7a05a3b3c0e68f9c9d6740b40e28f9c9d530ccc37e498b93163b7c82081cd1f613a9601c955a9d47058c0b081591f0d2d3e0278b4e8c733fac72b86392171350e0ee8d429d2f3a5c06f80e71ca53a5e71780e3204d3a4e4d691a09bef37dc75780d71c5d3a2e77981cd1f7539e60b3815b1e0539ce02780eb01053966a1c94351d91394613d8281069d37de06f80d91bed392e17b82f1175510e623183f71b4e186c21c4e43893e1c04a1d4ba985ee0bc45d44683a01241440e28fba87cb43741f290508bb317643414df182c237c2720c0db1d65115e02a8457010538fe08381dd2a9938f60238e9a9c67036c0708df497d72facae24e2d8206050a067c78f019d348e0248d229c3f05c4adf4e199f8a073477f4df182ca05647c64deb82b605a4784496385ee0bc44b14d6b809a35aa6eec1e1011606326eac70f232936f647a940f28e135161de83c117e5318e23f949a97df112caf4452586761492125c49b2b1a529c1254b5983ee470c0944b2996522d641378261210d2d66594907d04ca4292594c26304e209b484049e5a76a00ca1e5c72513c90f1e1e58b59078e2d1a1e5c3cb17dd29562628dbc856f35146ee4013856e004a4a6c1a7034a383a486c1c503963a7a45dc4a1121921ce1cb91cc8ff71fec6318e928ff73a8c7bc81e71fb11ee615c835b00251e2e0fc9412801b17c4281800d002a1ee2351cdf71d1606ac7524633888a1264486456f9c963d0c0d58fe088834fdc05343fb8dfa14641fd43ff8e5e1c343ad922911761e3c3c392670436086432586530d461e2c4a687710ee65544a5881f903ee16b43a68749132e522445c82851a6a269c19183330aba505c37e83fb14aa2a542f38633088215bc1ff912f1dce39dc7b28fb310e644e22b7ce7f1dee3dbc7de914710e645721ffc3ff1f3a3c347ca8e171f2e03a40b287fa87ff057c594853f0ade0ffc1254b29a18239e483a909b01d21fea45dc72f0e1a1d6c45d85970b5a499c98b93850e9a1d24325865302f6)) (q (ReplayFast.packedGroup 6 0x42b2400c72f0eba1c34b514683814248a41a485ab270a3b84397808f08f517ee91480a10e5e023c27981c7270a3b8499883e50bf62a1c5408a7f14ee10941788ec7217e127485d45fba4520284397808f09e64e14770933107ca071c2fd8b4905e21846784902c8bf72a547154349814213cc2dc86af0b0a48a41a484e089e70284079817d07ca087223dca953096612220dd1091eb606cc81d440381ba03a476743e58142501c1f283d50b0202843ae8e9704060244a2f963700f203d43978e530b321c34b6f43e58142501c05083d50692364a1ead41701410d2607b85b88673616cba143359f26415c0f38eb88617164463642f985aa026a175c38520b50a1e07080e3218d090623d903a844f3864746413fa1c225347bc8f1c81ff00bc20c40d387a2604c3c686f127c5028639780a10e264c5c329875d01a6089c07f97d70cb20c641c981191e8225ac1b787470c9616041438e1d278d03fe9e183d101a61cbc9c2933105d603fc2d58e01027d03fe3ae872f262e192c32985810142089c14382eb0e8e37543579331060a070c9e1922901a60dbc1918e791d1a3a1c79a8e1902c254ec525841b01fe26dc10b80250fe609044cf946e85d74c5c32585810142089c3579331060a1d1c38980d30ee62692143c74708c24e1cb99833528d5089e2c080d3262e192c05087130ee60d24397874b04fe4f0c4b6933107aa0c8c3298ee323d2089c357830520b5089e0e186af060a07cc10d85ad136e25544b18e07044d096670b81b11e19034e99886af060a034a08ec4991aed034e05087130b024c5c329864b27860e8c99892290e5e4e143ae830b0b0a161c1cf83ff2fd216ac77f80d3273a10240c1841b02325b5407f84f303421bf419c8029004256ac1998dd704b60a1c304811d15562a3c55488dd107a4b9c4658aea823b4e149148ee1266204741f28a951751047673c8e0b023a42e472b95bd1e990476821840281a71cbc98b865301421c4c2c38eff0616192c1cf83ff2fd216ac73c8323023a1844069411d8b0a02843898581262e194c397875d270e3aa408e40d387fe4e1403893311c820964555871324524e149988a6727860e8c39783d501a602d4547828b05d60b0440b918710161c74117834f061e5de455442599bf2391417882f724e60be44b08f331fb638ec5f79048823b1cbc05087130e9648a498b864b06164e141cf97e907fe161c19185810ca64cc453393c307461d7443996d52e6604741fd943d01a60fcc2e5862d061e096405a85fb15522aac54794cd2ef20bac97a45fb8bf60bc417b92731f1a2e8a2fdc81510010c2e050858124524cc49e18385072e0f449d485fb061518463a386831e1d17ee2c093c307a24ea491493310f1616b44aa8e0715562a0c54f82eb1d9515be3359215297d106e0ff933e854f38cc6fb411d8e5e1d740b98151005e045c08a841a81430284068c6af26620c12050d3c301424c5c325811d0e820a9c08e874701a202849e18cdf20b5100e81590251d5e3c8c45d8f84823b028498b864b2786047438682a78ee6068e1c28398823b03449e180a107464cc466f811d0b563a3470c81a314f20f520d1c2f30add04769e180a119be034491486af0b0a161c2dc84e100f20dcc82d40d18b0203442d680a124520ffc9e189db2662182481985b103e6337c91196d52e7e243c1538b6d16a218445a340d1a45216c4050903307fe05f49e181f30b024c5c32593310e5e1d7410e8cdf0b5a01e40d18dd5048a17ea050c58124521abc068870d014204742c292010b3216e2185c59912aa368c2dc8a83263a240208ec11d24521604068870d01421c3c9c293310b3225546d185b9150a4c74790411d8b02034438680a10e5e4e14179859912aa0e746d18eb681434c5c32b938524523b8406886e90b021c3cb9984030e1a1d04375865927864cc4357817d0f1602844d280f9061601ac13d8275045a00cc6c8811c9de3128477849a58b6216b4481c9551ded03462c093170c96240c06889a48adf4cc43979385027d034648185ad0b0e4cc439786af01a215bc78a80ef01a64ea476ac1c7150538d67c181d1202115be99880d11556240c2d6856f275238d4541456f85e60e62068d3310d5e0c1406840d3a62e194c397875d295a080a068c9030b5616b49c285870b0a4c5c329864b24523b8499893c30a161d1c1cc850b0e5e1d74357838107a252b41fd80d301a2014c0e3890f0add034e07f982d01a600a4b8a4eb38b02166271ac2f11d65240e2c28581262e192c9c292291dc24cc435797e912aa38d448185b909c203f40788ed5220e43dc85484a11751240e914933127861e2c98b864b2fd216044aa8f2d2752240a796ce35262e192cbf4858112aa4cc439793850d5e0bcc10d8e071d6e3c562c385851e913adeb7a8a8e9c6b4c5c32597e90b0225542c385850ca648a49e1872f0d5e38d46d185b909c203c41ce875d07a252b44808a829c6b4c5c32597e90b0225542c3865324524cc49e1872f0eba1e2c1ce83d1295a240e70389031505381e8078f7303563a0a6fcce071e2a37e47e94e079c6a37e40d38e069c6b38d47964e0b9c16409a751d6c1207514960bc85249c333a1c0d88f3493bb3a3470c8eb70d622772745c7412d45106e4e7841a944f1b9c513874a87c30f8485943c58362395a162c3c50589) (q (ReplayFast.packedGroup 6 0x432429d90bc9f2b1a4c744413982721ea27c8c365265d3e3e2c783bf874e0efa7c6c6a52d6d3e2ebfe94d124313c3e31280431e1e1d427c4c68f2afd3e161b291729f030374b1c94369ef344147d5853d22193a26b9298592775233e4078e889017231c467918710161e7cb814e899d12460a2f7c66d0bdd3dde1cc96188df31bb437c4f738e621c3ca6c430385360c0a6b3cd671b053c2e7ad8f0b20753daea0194209ed34a1c8164f578b1253023c1c3ab26b21e0a7a9d7a12ed65c92761ce671d8644227a4d29111e253026a4cd851a9206c468f48d791ae080a73dce7b1ed606c4827437baeb646241bd4f358e8e4b42797c3c520593b267fb903b1e1606a47ad8521221126fe76482068df71bec4df4f2d8a8643ea009c0db002502fe8f580be8caf193c32b86c29d0f17f49354a7994f242ca525cf3514963a1a793cfcd03ba3e22791c53d0a763e2a790d51f2662522278ac89d0cfe0c12788cb491be23cba4dfc9bf072913ae27592448df31b9c37c86f7143d3c3e13e823e96bb0a0c3a746298d7e2d72313c6290c4e020a784c45f2d693c0e4d496089da33c0c76896449e071a7c25e96450c3e10ea77fc46300a53bc60af816502d63c0a76ec0cd005657da755ceab03923b72755d00103a63aaa75cc7432bc9048e0b2812283bf3f6c75c81df20810f8e1f190ac9dc72604a8b9588839f44940e78fc297d7021c5f54ed188ba12e25dec10325a90b0e5de82c29d634afca1b4e219d624402482c9051c4240f2765c6210e6210c49be4ec79c6206bc7e64ec3836a40ea75ec13d1eed2ef687684ff0a023d4a441c53f11052c3e377852c95731c9c56843bb96862ee41dd8bbc8ce319e43384a9b95362b3c55c9673161d3adebb38bfe9d6b32545078bce941319ac3448a089d6343dc29f8fa693ff27fcb454eaf8cf22822754d3710a2137d61b88df49d1b1ba437787489d17275c3a4432d865a4d0a520c26b14813a2611780429cf3501447c4e638c9e195c3644e59a0023d7c0d58e6e812b501c058964d012a12f2726cf751d0a06c482b4a7b94f63e3a721d0111d0a06ac7ba4a1394263ad2720c3b522e25d9a686cd0d1e6238e40d58fd89c4f30145d28c789a1b343478d81a71c1934360d881a51c4d241648281cf039a3b6a482cfad03a63a721a6c0230042013c028819b1a1a0d344824e35809e015425c4301a29652dc85042ff85fe0c040414e3387a25422716c19d2e8138ae1748bd89c4b163cc204e1d971e608c91943db8d420f6a70ccf9111ed382e1d8923b2466305a6fcc209070a080a6fbc3b1189937d61b780829bd70d944f346e3841e1b8a6ebd23b1831368e2c793f9271e2f52338c67117a93646a0b8e8292b70a3c4ad4d87990e0ef4635425984b23e4a6c0c221253d0b4e0278f1085930b2416986649aef16c41044a7fad8629fc7df81cd1df13596335921529812fbe0f08eb0856b462c15a82b91d8524560f481eb1d41199e3338f4c88873b7c7d881d9200510ae045891487c30fd4221842a859f0b3c1f043c5878a3d325d4c9ad2dc10f861f090a6949706ac525488391ea220c3eb46139cee06c47b2440f8c26103a5d1c7f10fe61f4495895a102812a165428d871aca078c6c0433585e21ff2048c33501226002418c0d91061001e0718006922b039c48a498d8d122632363c4950d8d1e862c687a0944f1bb451345158a2a38925b6c6711c85136e34f84da80cb19fc0324a0f8cda283a068c0f301a12d7e0ac8e2c969305846f545db84fe176a5a3c45f082d27ae13e89ea8a2f1bbc28b4b298e66618a346c68d2db12bae0e18ed08f3b01243ce400382be000a54ac70728951b6e1e186da8bdb1a442f647a381be1e8a547d0b31fd6078c8684a85950a072c0eb8d6c950b372c0e48d7294ff07440ea8e9c94f3396488d4a778352069c68e4a6793b60672502c08306362812401c3a91005277e25c85530415277632c84bc92c31184b0646a39eea258486f43fd87fa1a8c85949db8ebe4f224d5ce11036e3c024d2cdf5036e3a224c0c08b13bd2586193907a929b455c8b290d09197232c77b4903a6c25cca480d12521be0f7c86848cb9e6a06dc74348739eea06dc742453580aa00cc4d583f70a69205e5938afd0b362c5240acda70c3a4702400c05904091a0e2e385c50cb6194cc0445fb82c20492285c50b1e4e39347ab450b9ed240dc0d28ff289e752e435b44498892398c0e581d11f0111267eb8f8f03ba414a1eac3d51fb63e4c0ee905687cb03c49ae43d59c6a07140e58fc28693618482a8e83034e403a068d54529310286778913c811f4c5c04786530e5e1d742c08982811f48a404793a90142023c0b98151004e54b404783e50142555c9c28ee102e60f541a48151005a096c75e81c30e5e4c5c3298ee30e8a1d74a3480d1005e147c4ed85ab1e6a2604746850b165200e40b0844887cb520c9d44349a64a4ea4762978481a3028406880f5011e05ccaa2815081a3023c0b980a10eba1abc3979229262e054432586532fd251a4a5587110b0a2204481408f81a2023a048c1d503a23a82047d22901421cbc04793170ca613cc1f2875d069216ac2fd809113ba1a0a048c0911d151a0e05083e50e5e4f0c98b8653069248a42d585fb0122162404793851dc238f41d1933100e220043418b7b16920efc1788b5f070a) (ReplayFast.packedGroup 6 0x47d413280dd08a615a430b45d791ee461c5e092b718a51296665859b1796324466a83ab051e19ec350806526e6170466942fb99721a840328ca719622f146468cb718b20a3c95b8673107a233c65a40b987820acc0e183ab05f63ad4bd680b911f623dc47f880f230e1e7c449448d8b1a486218bc58d10225b4214cc3990db10a5e2058ea912fd061e398861b0c0902e633683ab2ed20a5c14c84c508de1a24392859b2436129447d804710c6123405c8187062e1e0a28ec1390bc656142cb89c52642587438b875b0b02536c239853106760cfc28e87510e6260b42eb85b28bc704e4211c3992b090bee6468a0f178902e690d88fb114e21b42cd8725098a178c92f84a508460bec99b80b887830f0460e8c1318160eac34a97ad11f623dc8c3971f18065b245d543c1878232f464f882d17b90f0649c83c1192a2f3c416d7250cf620b440443c187820a54bd688f7230e47dcb8f83c12f5a23ec34b8c532d922eda49ccc8d178a0ba41638c5891635e94408c8112431224eb818bc0865f0a541e0944e831312e422e865682730624644813924520cba3fec1af1fe10ee681d8e67034e3fda197c18902720ee4197424f8d5a1cc4402824e8eeb1c4c458424f8d5a3b2c12789f08c4339c489181b71ec10cbe09c8189065d17be25c801f04050cbe19789550b32306c1d383d7224510c635284310c4257ca126c7310c460934aca43f9af9e4a64bfd432f87720cba127c24f0c465ada1dcc9071a06327467f8a0f17b50cbe4688c1b052a0cbc6818c6d184653ea197c6a50e620a541d38d0319fe33a439292110eea0bc434688fa831304e491483f919160fe409c832f11a20ee44838188877331946678315074a1c0c2c78c3b17a506261eb84d70d3e16640c485b3073e0254637896121c60ee42f743f982720cbc449890711a2135c34f89ed0ffa0e7c04a83d70b06438c1fc8a6e91a3241c468489382720cbc449890789ae032480c8e35131e3b4446082fe91a3135c71a898f0b024d444eb89f491270eac1eb919e865f0cbc645832f112522c66fa874c8bdf17bc608489398de327c2c893e911ca439497e8bdc9073130c25c437d851e0df4b68479582e252b20c4c18918090cbe1978c8718d617363ca8c9a8b070ed42e6432f865e32042c1860d8e4a37dc908432f8d1219ac197860d11ca24e4630460d8cd618343b4432f8e4a0eac449832e8dbb1b74bb38bfc8dbb1c9475b41398272547c09c86dd1a0633a465d8c8907565eb447b918718da4adc5ed46dd8dba322c6408c7b189a27cc47b8799300631da36ec83925ca33ac65e8c6f0bde336438885810f0233f42e08691193e19dc23786dd17b920e641c88b118c2183450648b187565eb447b8799230e1c9434a8dcd065f0cbc41dc591178120e662c8d17141919ce2e0858d09ca0c5439287590ce61c1c205926f27722344323883b10c25ba40d5849090170ed489247fd98ea1c945fd8e2518e51e4691f8cec8dbb0a3c8fc92fc831306246494335a47e330a0c4cba52e0a315209cc1390312322467f9483270a33ec63683351835113e3048dd4831304e40c48c8129064e146738ce518260bc43fe8c60831304e40c49483190e4e14642808f132e31ec2128bff189a0bc41249083213651e421e4189831204e2157d0ef18d50626a419385031232e467c8c6b21de30620c4d3c307464e14038808f055e062422786dd0bde1df68778c0e8dbb31745f989d31f1d113e63485ef19a50abe9c293cf124a18241b1844f055e460445889990f323d5c6d642af98d20c541578c16889f32dc62c86dd181506260c4844f0b1e5c144e583bf17e1113e603833518ad062662d85ef195504e609c8ceb027233a409c81891902339c2278ce50e460cbc306c591192904e609c8d01191632f463783a517ba327c17b880b24bd151e2c88c9e877b43e487a853d1f4504e609c8cff031204e422792b90e4a1df447d886d19f632ec21285e3193904e60c48139190a321c3c888fb10da31ec2cd84250bc631da09cc18900e204e465c869518d65e545ec41398e4a113c33588390b36486ca8088f70da61b5438187992982164490d88f9252a4b0c47d886d0b361c9462983bd06c253ec3238c99084a27bc2a3854b1292183c306813890731c947cf47958b2228320c4c18919d6339c75a8c80831306243ca8d02905b43941d3971f2f1d1e566458cbd1a021e5466c85ef18dd1e563358a5714a61a2c39887110b02327c2c893e9098a0efc47688eb183a229c96186a70d6618243a796b718de0d8c123872d062a0e941ae45ef874a5c120c4c189191233fc95c87310e4a1a243be88fb11ee461c1d58cbb2e3e1dd42f78c9c8eeb19b464e45ef88de17bc3ba8f988313062464387910b0723dc3cc85828f23486c63d4583a982164463b418983121c941d5879119aa32e434a85828f2319ac344937f11261c0c5e54189920e0eac398858109ea1c4c3928fb30d2a166c90d883911f623e447b88ff0312061c45392c3252a461c3cc879f1b9a127c5ec866b131a53047dc882d0da61b540d4829706c214dc4f383ed06d20d8c17d8f730e9e28fc30497c3098e1ea43ca87910a8d3ee6a60859118a53ece65c86891f3f345c19749078e4a241c1de831512725d74b2a88e50e0a1da47cdc5911861241e4838c2c9f331a9c60d4f97a19a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x159413a917707424d022f3c4c3131d178e26b951b059a187c80c96130d95177e1da83b117e5175e6208cf91f1231aa2b4cbbf0ad21444bb38c148ad323e49618c19188233e44138c6a8a6f09241d6831106ca5a0a28ec4770a231c946eb976717ed129e5e78c3d2ce63182197c0b905e60cba252c3ad0d264eea197c0b9065e129418c84a7079a5a1c0cb8bdb1a06327405880a518da0ec473844dbaffe486a253cd0319d24ae425344c9860a42ca253cd030e4a306c64e8f5317b5129668192b9094a0f346818c6d07620e8487444a59886340c674872519761a5495c8c1b076a5e8447c92c318da268497c8cfb048e0b34246cd032cba33fa197c0b9091a0cbc65e8319193e1644253968703065a145ee80a5094a13242cc8e828993029423786770b2223b447788630fd6123c8b584c3041a131e2c085ba894f32f464f846f0cee16443aa8c1d0d322f74b92828b1012203c45e88ed0da24cea251cbb917f25c9462a436987623172197c0b9091a0cbc4aa859906d2128c25243698632329c65887030e4a506460581392eea5a1a197c0b9091a0c6427a832f0946127c25285890b222f0464b867927061b4c2c084a7192a1b3c92583691805129e2c092ff29aa5212252d3e911b62f02251c69511ca45bc90d84a4865f0c6468b8c8d19624fa439288e522de5d9c60583cd2d0e5a1409c832f1ce1123624680938172311464f8c6f094630741e683a117ba024cbe944a386ca4f04478879f27462f72246c0b9091a1a542518c3d192a4f04472916f094b5fdc63044a3a43611de47b879908ed12361d08cb1178a1c949258c0b079a0cbc875447788ee1644618917d178111de9d888db1761108e2a3876887f31c9c6304369ad0e2f041e6921b11fe1e7c47c929511f6229c2cd87250d2a5a144fe8c9b13f20bdc62986b70762232426484c70a6e0fb41b487a9036a39aa1d3c8db29822f62197c3b118b10b26b448c60855f0abcc018c9a855f5304a3b8f9a830f1c949bf4139991a02945e240b980ca48a4039c0b9191602e4640806501720abc4838065027202e46438187055e1ab463b80950eb62eec17b80a51cce0e6463e858d00e61dbc63e8d2105ee395c3068c4d11f645bc1d8880f1ce20aa4164822f091611c42f08c82855f31dc3928bbb0dba23ec407972517fd061e2cb961d23e6192c04a8187055e321a05cc065245202e20c3c70d0b2e47cc2c08a2b0c9e093c1fc40b98272019405c818714b20e9c6804187830e0bee26b867f2f5e417c71a832e8513263c4eb4187851202e427a8ce70756282c6208c9b0b1a1c4c31e84e517b20a3c05282fb18321ab404a8e831cce1dbc635979524de1a3c3838cf9030e33d2144c0b90512335451183a78cfe5ebc82f832f8506417c26b8907118253cc4c789d7139a010426d428981720a2217dc6972ee65c92144d61d17b2339c2cb8581084628ac9b096190b66536c64d941709a6369c05284eb2a6619d205cc2fb01720e9c356809509ea0a24bf493610c9e29bc1978bdd193e5a84c12432f8d121c941d5920f11f623dc47f880f230e1e7cb81889326722f52144c32f01720e9c356809501920a245ee8c9f18de0a3c17b97ab25f90a262c484f50eb61a2439284770dde1bdc1d5920f11f623dc47f880f230e1e7c4499703176e0c54a7d86430512191c3838bd50d0212242ef86650986583c21d861b266911de39286890b121c4c27a875b0756483c47d88f711fe203c8c3879f2e06224c4bc8bb7062a53ec9d586430512191c0c1870723de2f542e18681091219942618471138212e411d85e10dfa575cacd802d047a18ac9e343a78d5e392c18283d708ee42cc1d38c1c88ef0eaca5e432f865e0bea1bdd1b519ed0cbe05c832f193e31141bd8c1d0d5a02541cc97d317b90dee88c836518dd0cbe7bb85890e1a13d4357875b07320cbc95991b31b8a03243568a69203202542d78240865f1c9434483ab1416483c6188be911f623e447f866d05e20dec9c088a710fa1e7c19786d52e5e0fb423b81a50a2102e605c82fb9d6a33aa05cc0b919b23244163ca0f17950abe3578e4b060a433c8688e57035e06d47f5902d03e607bc0f88f9d203214f46bb90ca817347cc325809514c6193cac293210b2e16042118a2b26a216cca6d84d31b4e54dc6fa91532f9e10243a8862903f2392c7cb80b9075628ec7138c6f058e307205cce4f035e3f92032c13900ca0abc05c951f190d0abe0328c8b055e1474032813918fa320463d859b09ca321c36c82fb19064bb402193750d3632142128399067a313499589f285f731dc2378bbb0f42217c8b789f318990abe28e8065191631ec640921b11f6218c63e8c77091a2eea032c13900ca520c05c82fb270a547c15743c1a9d25c92157cc1919ce0abc67c42fb8172547c65c40b98d5e023c9c2875b0e1a1cbc1ff9317115a1d242db85bb0c96194ca4584e125664d2c03b95a511720fec2f340658272147405c83c105f632f43ac8d0117ba327c3508065051e19ec2378cfd18de5b9c36b42fb997a33645ee8c9f051e0bdc18b40b9878202e417d84a509461d645e78c9519ce0a3c33d846f0d4201946728c612dce20f495b44a38b361c9434a83ab2f5a23ec47c88f710da4a3494a91872e3e175c23796c917b225cc4bb86a100ca2f5c5db84251336460433984a70946) (ReplayFast.packedGroup 6 0x373a09cc2bd17b904261bc8e06818314ec2a18fa480330afc0608019021258749b08ba70b0210142399245023e04e4144828d052e486c47d92e7114e0a4462097fd18610a468bf8290852f129c673429199ea59cc633428d986a32e4b398c5885132ec45ea8bd9176e1c24b44831106ca39e209ccbdd188a33dc637831106ca22a2084c2bf003202e40608045938a4d843af870d09fa29a411381090272011414497d90b1a048464d8c9705ee0a32144ccd51996136c6484045978216345e54019857e1db43b785970b1202e406080450f2e0a5c17782fb061200646188c950592314a00cc2ef05f60c243ab846f0522339461e8289236a304c6718019055d0a4617782fb014a0c24392859b1ea60a445f48c3f00320f3492c86a1084a45a4bbd8e69076230b2148c4e5236a0b241488c668613332c6488cd30e4a166c05284251ea6303c00c83cd24b21a848b4977b06d239a217dcbb117962f3c1648bb685df323461a8bc5194e32c48da84e5052232d2157d2ed0c4a49647848656852f2f746228ceb193e3364113943305234bb40218405045e28046dd40458eda1dbc2cb85890ebe0abc0df8044851b0a34c2941bf8b2e16240848139052206fc14b8c4119ce31ac164d401129e27ca14bc5890b2e04e41488f8b186259cc62942918d2a2f645e08bcf08de295490d4139827206fc1488cf5188246d464d429185ee3e2c64b8c3130a60484146d2e11e9906fe66a8ccb192248648f8921a82732f645d88bc117aa2f2c5e784c50e16048414b4109986a2f1465c8139194e048417b8f4d2c2e383a022cbdd197a31146808ceb14a6327c66c822705ee0294385812111624864a198317183a21844338645051a0a44022887d1042480c3f6881319fa36eca0081bf055246b4b6d8407021217da157c135026651b4513802f005a5a5453442a19972166c673424d81621f8c0594187830e09340da81a91c3509367f481a71ca9061e7e59029035e38ba060c2bf017202541cb83192a2a5acc15083052f1a500cac281f31282416c4618240812b0afc05c80c105f60abc17d9585030e025412682c905dd0936182824d074e0bc471542afab0a061c04a8be1060a093415782c983e206540f9919b2a5216bc71a9019135a277493e42afab0a0254157824da0b651b40ae422797ba311464f837b19b1030605c82bf012a030417d822705de0e140c382fb060a1c3412682c921660ed41d342ef843202540c3870d049a0bbc1bc812d0b2e4c845d38581005e54dc2d942ef830e0bec182866705930e9c17883c0844f02e404a822707120e0c400813e844f02e415f82c9070a061c18280951456552c1fe8385044e26fc0b88df8844f1d7c1c2969f05de06541c3870d14560ce43b784a3061212ac3a38227078327dc67c85df074e31ac5ec8e8919350b2604a813f00b20b246fc43098b7616dc3b784aa859328ac09a946d144e11da04ac0950d4a0b22060c0b9057e0f0406042af86f2199a060c0b9057e061c15783890706081c10280c100b20c245f083051c890c2626b867f0d3e5ebc18486c28783061c386824d094909de33d828b0781093635284310e6220144f88623049a09dc7c642af817212340c3c2af030d123615f82fb01720afc5f08305091a28acaa58f2e894b2f7460e8cfd18de5c5c7ca8c9e89471a94398969b0cc912361218e4500b237e423bc059040a1d7c3868a2b1ed629a494786810955108eaa58e00874f2eac5f98c192ce62fa2197cc0d070a380a164d417280e5934b4285ef0b750afe1279229065d0a2633d85c105161a4c1e0424f81720cbc049824f09ae38d434f83190e262344144424f81720cbc1278187057e0b2460d8c6d19f62f6c70591ed09490b260c386a50e62306c1da869719d233fc5ed8725241e4ecc47d42bf849e340a15ec0a5193d0abe26b80c90aca495c98091d50cad093e05c809306321c4c19782bd049e135c34f88d11c6a0a262cc97bb0b66086c2c289b7051237d436586570e96394425b959b005e5262127c32f0172061c197824f0bbe0aba15ec32f057a241c46889ed0bc60b244768863057e30446028c1f175a2a5432387a08593368c6498cdb0b224e3a15fc80f1036128c5ee9725094a328215ec0b9030e02e41828be117ba340460e97170cf20a2c26490ad070a3fac21188ed11e2203c3cf9674855f306460994c5240a0aba127c5df0d2e0afc15e8bbf241e492c47d8bb717ae206c94688a7049d0af615f86a50e620af215fcce717b21c9492542bd8bbe19ac15e83a707ce1644367924b17810af647688e5276645bca148bce855f1c949088510830f0f3406492070aca459c13a9805137d024e049832f030e183467f41878126061c621424f85e2092415e82bf246202d431d842110721ada0c3c0b9065e024c6818689030e481c173957f18d9061e0498d030d121abc60d848d18d9024e197860d01260cbc05c824f030e15a490382e70bad061e23b947711ca45bc16487050d1219ac05c832f030e0e8c30285de849f024c19780b9049e3104157851d19cd0abe2b28247055e31ac47592c33085093e05c832f0126093c23bc4772d1230b2127c70528ee23b447288a722de0b24344866b030e0e8c2ef80c9240e093c17389bf0bce1ada306c4d70d3e23444c78135074202547338f5b036e16648844605a40e)) (q (ReplayFast.packedGroup 6 0x7747c041a78dce1bb402381b10b023bccaaf94210b0a161c2bc86dd0ca6193434c8431034e16ac3c385710d06090c2cc93d50172358432482d3038e2dd20d8c1b1008e1bb42e1864d0b8a1b9c3a4874d1d7634f414281772696405c26f89c72c4a362401a834d9a0a28da0d8c5b3008e1bb437385bb0e9a0a840d8864d0dce165c53642a18dce1bb43a687490dee2d8c358855a836316ec37386ed0e9a194c98b8672834f36146b881a71a3d011e36e8d37080a1bdc32685c50b8e1d4c02385d7036215e42d898072fd21a0c4aa86a9206634746a38de91bc237646178d3301c61e0a0d8c6dd008e175c69b84050c9a1bdc3a986e70b6655446cb40478dba1bb4329864d008e15e42d685ab0f0e1a0c1218d4903621b0c1a682a08363011c2d68747036235821a6c1b11a51011e37b8d37080a1d4c376864d0dce011c2d787490e9a0a140bd8599069a006410d93d5134e156c05c46b19bb62762339c749049e0d360bd86530c9a1ac48e340478b761b7433986f71a6e10143a986ed0ca6170c32685c50dce4c5c3a4874d1d7634f4142934b202e137cb128d89006a3414395834d008e5454039434d8dda1b9c3a485c90b8649c43a6834d1bea34c46ca8bc9199a08c461b472b8dda1b9c3a683a11bea34c450d4709876e2d5a36ec6dd0b0224d438486dd0f2e1cac3d0d6370b711e5e38485c50b8e1b742bc98070b0a161c2c08d370dda194c32686e701e616c498b97e9015e093caac940712aa009c79e8d331bc2351c6f48dd92d5634ac3c1c44b1176357a395cd670b02193479247098dba1bb43298787048615e42d586830c9a585c059948d00f2394c1508dee8dbb505cb2685ba8daf5fa46cb46d184ce09846c746998d3234446c181af1ac51af64aa8dbe8d635a9c364986c8d5325546b78d1d0356351a34dc02300d204ba0d8cd8b1a9606940d88d752c76348234cca771ade06d468742979cfe0a5c7b746299ce241c415290b2897f527ca4084be8b9f243c59f43578d7660621aac35506ae18a20efc67d291e54dc36541d38b9e36020e4c1df03a6072475646979c2e3e0c33ac1ab1e1919ce69f8d7c8c370c341fe4607a2ce0ff22ebd1c91855157eaa5824085870b0c70181d303ca26ac48242c39426175c4d242a7a12a3d647d84283a4164cd411f8031082d052e7698fa103b23fc20a4d0211e8a06947f140958e2e4d849b5401980320a0c153817b012a34d4594409580321ccc14182a702f605242bc821b09de01440a581f703de07d469a89b910d61bacb21809482930064141814901261ccc153817b01e615e427781f703de4d1c69a950910d61ba4375870f0ab6590c4dd839d0abe0b0c625861a8abf16bc36590ad21fe443cba786b119a913be399855d0a22157c02a8a470d5112964de83948783294423e878908ba00d21b9c9e5032e00ca153c0470af20062132d4071b25011e1418019008e0a041b985110aba01542dd80fd08b2020c39986070e91011e14180190b76011c02780f10ce62ca41428467116e0dcc82e84af231a138435e8fc6808f16dc2dd801905060524049873304ca14e4339870d16520a14233837311ae53942ae855f2a8213bc25680471bf2089c8d987730db2298435e40479c0a12943ad82a72e6a19fc3b7868102ba36a41e080470ad2397c13097108ce716dc00c82830b320526528814908f910e6ab884390f1119167af81b1207d09961418265044e517a132c283003216dca0388d7050a09920a4c1491a690996594847d0b3106fe1328d6a81b7036c3dc4095873a37240df80948c871a8417f948c8c27184c82442838506006431ec7330af24f4a314c35b211117de8178fef034e396a17dc29b25350a0e00c82fb0bee01440a485790eca1d44141809f08ba27c4bfc46238dd6268a2fbc5ef00310bee00c85f70e6615e42f7874d03de07dc3759643073a0bea30dcf511fe206b4873460da212399c0db8f5a8c0b3fdc7ad81ad221117de00c857924b616642db45a98c622722251d637048101162d4804511350aee2518e3683673d3481681b3219d0ad615a90b321060aec76745ef8af24972125d0c11d9e42e41258fea8bcf194497b45e39e0e06947bf45df9e5606b47e8452d89d2287c29697b30ab9175e0da81b31be5160e2408d5c8ad3391c79f81b1203914de3af973c8a6739d40d88f62894b2d24252451d86ca31721c7c38f1bca2792288c6e50dd2157a26dc49d286d000e024800281270164399809286e705241b944c9acc62d7445244a79e8634e476340a18142126424e8eea894b37c4788815f1e01128e2518e09034e3c5a251c1b1034a388a049d2550125123624e8ee887830f0481a401380264352023c049008e3a6223bc3b10e4e4b14bfb44319a3235f2009ced31f42004c8454407a8da04d4a109097100d0f7e1d5858287833d540d88e60874f13a4299972a828f11449f64093826a04cca1081468033024c00c437ba20614fc7d4436981a602e2184cf4f1fde06ac72d4095812a3fda17dd0eb21ae0f7c85642ef82ea4cf2113c079143106fe0ba959e812b3e1c7ad409385e602e2022c7c12b89006604980192b0a46cc11380192b0a46cc04a80730eb61c3436c92b3008a193453481be85931cac3498536857b0f5c89242af979e029464a42978356402a148c67d2cad0a36a0b8289849a) (ReplayFast.packedGroup 6 0x1ae42dd45db829e2c944bb814f17261e7442f4259841e204a0a7c5bb029e137c12c83c10b3115c609f85710771171e324872a85b34c7416c82d4839b2c745898add160a2a340e68b3284b316ec0a784d709861664388878104b2171c2ed8b1515de2bf4a268b208bb7130c26b87110f0209642e3824f0bb62e145b38b75289a2e3a2edc3b7041e1aa481d8cdf2081171e5938ceb197a311464f8cfd049e171c23793c10d221094434425989ba137c43087751bea54cc37886ef0ea20d3c2ed8752829f053c2cc418192f64ab4048414f829e10e42dd414f829e06042c48b230d8e2b4a0c0cb27029f053c402824f0b121bca0a7c24f0b760604be6814e8303093c2dd84d909a61aa4b1b9223248e024404b819b021a0964120818119bd1aa635483d4829f25fc1ea93bd029d20161278b95049e20142cc41819bea1d440c08a0484b339344bc8258900b1c441078d8d1009053e0a7813f004e511a4bfc97b27ce02424bdc0f1266514ce299904692f307a490449778b7610e42cc43c188fa496c14283c0887325dc02bca5108fa10e402b805892ef1364388873314a211f492d91b9116d25ce1788d648d73134c26c8866801b003435c4357801a0d5a29bc00d0a6d0bbe00682ee8f2b00343ca496b801a4cf24b2c00d1e291496006852492c30034533494f801a276a17cc00d05f12526006972292830034a564939801a3b9a499c00d2e690fee00683fa926300345ac42d5801a0b5248dc00d1949245e0068a68825300340944273801a09ca484c00d12f5145e0068516920f00344844905801a260a1a8c00d06a1235e00697ea900f003440348d1801a496204ec00d0139233e0069744868b00341a248c3801a25aa460c00d2b2112ae00684aa917b0034acf4119801a04621a1c00d068512d600684b48263003409848b9801a56722acc00d0ab122c600693e0914b0034a55489d801a51a2449c00d28592216006889c8137003404d4519801a1462436c00d23bd199600686648dfb003437e48678e661dd202bc00d0f12496c528847d06de0dc4532843900ae0cfc6e448619bea1d4409589d690bf083c82b46db801a1d7c388925b14d62942320d6230ab907360e691fb230112963898319094918ee1e189870e0618ec32086da9073083c4f3482d99a2355c669482786324e44a4e895e902731247ed4811a80231ba402c00d19d62e546808c6f17ba04f410782f71f2640b48b397ea90031c0458f46d7876a532a34cc699165d1b4636b86d115191fb632886590d851f8e72896908de72e4c3798689298223948b797f716b51ee63c194d5083a538c0178965025d1e0e0998135005e1e0a3ced7b51a051e5e36d86cf0daa5e2a3c1c07f082d0d36370834c8ca75a1432946d18da22a0a3bbca430dbe2bfa1b9d52906e51cae658859f16e91ca6785824d07711be636e9570825704ac0c046998d32321237bc689303e5302354c16d0d511bce64d8b91146a339a376d16f0dcf5a2456946c787621b1a36ec00d02ee4d9c75c46c78d8e2c9236bcb270da3167c58a40298166585c03c80288d8f5304472916f242254746e946c5a422489c55c46bd8ca63432358d617027d09e679381cb03a23dea115c00d0e7a0d1205fc279045500a6a0380b101660b6c01480be8393072435886bd17de3f3a35ec1cb03aa3a9a358ceab207d1aa6329813e8d3324c41df8aac8d071c0cbac4673a41e48cc3938ad68cb716842cf8afa8c8b1914737464d96de19345c14653a80e071c0a996ef02a919365cb923f17410f061e0925a8bdb0eb49dd45d79c6a2ea2150c4830541172606b8bea8b8f14e436345c58a722baa25dc03709750fc60b483f08b8714f43ce4431807629021a6c72911090a8607189888487111c6914001836e00020e6c59d185106c608181cd23c1011e07e8465033d00d60fa93bc801b003401a85b10362011c00641b1836200360068b6300aa01441a6400d806a090c150800c848716c412142a1806a16bc121c2430542011e2bc8046854306c4121c6e70dda090c3a6400d8de61be4006864d0861090e01a86ed0dce1d241508653262e196c01a89d91bb612dc2e1400d806a090c2d8800c8487171c00640478c9a5fa402386530b024c5c2eb41b18b5a00d2006d309006a003437686e71b321d32006d3090dda1b9c3a68035036203e437686e702f63a2c2f69663067e00320d8d3090dda1b9c3a68243006a011c2e285c913b2376c362867306460cfc19e9535036119ce01a85ed82f634d22ebc68312aa205c6f44035806a16042eb864d0dad170e02385c28baf00d42d580350b8f194c02386ed0af21e1c34185c3902e37ba01ac6ed0dce1d342dd85c70b761bdc69b84050ea6011c69b86ed0b8619342e286e70e923aec01a8d3d269605c480b95411b1234145768b1708162c1a2e3c177006b130c02386ed0b8619342e286e70e923aec3048d3d050a4d2c80b84df138e362401a893316c6248c48d89170e52311c212846f0bd910c63bb86bc848734dc225844d1bbd003669b8de7089a011c69b8de71bc6352c0068d20836334dc2028de71af6378c6d88d4b02ca03a43688ea4834f03dcaac88b6808f34dc329864d0dba011c0d885790b02161c779955f025e009c0d385ad0b624c5cbf4868304862554127977f1a3a37a46f08d5f1ade1924699844b0902))) (q (q (ReplayFast.packedGroup 6 0x59341b1822b06e2237ca4588b729ca03c4118837f07ae08541d59208842b5c5c5f0821486ff322c6438bbb11923132198c01927aa0e5cbc694031bfe192c32780fd2d6607fc01883050b760cc4be6946702ba0cce72596fc86634d4426984c12b361dd20ddc5bb270a1d6c386872f245222b498b874929165f34325934b1a6a4acc19e81bb2e610ade30a97f91652137426b85a91eb90a466e08ad4850710240fe864084b30e5c4da4231846209642b842318ede17f41d1823084b31c4c3ad877312660cf43539731305908c603997f91652119c31e80190e264acc8d982b70efe192c328934b03fa0f5cb20953105bd05c606981710a3106ee3978749115a0ccc1fd417180ae034c2cb814f1c9206eca75817115562bbc5848a9f157a2b4c14582e911660b2458f85ff164105c60a7817117022d9c59e8b5316b62d2cb928823280105c633f869d2ef6053c2c4823102e230c46298283192905c60a78231041e09640b88bb7179e0a0ea00940b27dd09661078bb1185a2fa461e82e9014a04f470893d71c5d08c65e58c91187231746078ccb2e4a4fbc41488088377165c0a7870d0e5e48a44568749044e020469a84e120d105c6090814f236a50743f487e7101e2084b92940117e6319c91686810e2a0702069c05701a606ec0b88a83164e096457183c3153e18545908ad317ca1b7a0b8c171172a2d8459e828f0c2a2e3c4208b5a82e305c4716867f18ee2eec1db820f014a38ec82083db2ef505c62c48c8b1892327c5ee820f02e106ee02b80d30b2e54540dd823104b22a0c54f8abd16122bbc30a823916422c7c1db8dc111e61b7a12cca29145908c602b80d3037654542cb8259050630c4090870b16ce0a446188bc10cfe1c3430a83a71932325c1db82310dbd0a462d093970b7508c611888fb11f24b9c41085d313d20cc2141d5150b2e0a445a98b3d236a2e3411cc62500863c3c3a8823901020a0a148c58903760a4409095150b2e0dfc2d085bb2c9a135c5e285c7014a083c0498dfc86ff185438682910242545433f837f236a0e9c67983b7041e1b7c4f1941c874f4bb40e0892b0f721af21bfc61517ae0edc36f88f9104250045db4291aa2a0dfc33f875b0c2a30fc1db820f05210dfe2d085bb09ae30d2148c723176219ec05286df1ea623ec47b8be910c61f9446886a1283a11b44a4912b0921096602b85971922015ca8a85970b122e0461c8bcb076e0a4433f861504b2334a148c5a10b76135c65342598e4619ec05286df1ea623ec607886311a21a84236848f0986317432b829106220d94304894319a106ee2cb858903762c9a0e0d22329fa5a520ddd51503762e0c5b78b55168604848da8b970c2a27b449592ed17362df45c596212bae1ee42128f668377083c66c8c45027204840e087e710422042069c0d3037609645778b23055b2b8c154ca0f153d0a8e107973684b306ec12c8b6716c22e445078b3c84b30edcbbb41bb964e06740dd8c7904b22dba0ddcb950b12083c6458c49075206f45ee4197862604840dd4171875206f2069c0d300ae065c0b841a7952e2ad4b398aca832f165c0a78b23153e060655e967315a505c659380d380ae034c2cb875b029e05c43b68c9f16ce326c6488c311782083c09094c71e661c8440341718b2e053c959859702e1053e1cb949d01f9034e0a780570b2e06041cb80d317222d4c59e967316b5034e2cb81810eda0e5c3b781a7188233545ec80d3024202940cb85ba834f083c1db9041273a069c151955f07a90a8e79986b10242184417b8bb0834f083c5e594c7014a0bdc3908e3b099240b20cbc5972c9a069c01694fd0266065a0d3d68f2d2a1e0c91181979c1a37f40e58dfa8303527407e87292d0a157a07ed1b301f905c6328941b1e165a14120414f80ae165c2c48b9519b23404107866d02722f7417b814f072e311409091b5038233dc3f48863101e0ab4154822f05461014b98414f9c62585c81040fd92be500a069ccd527f633d2060c4a31e15015e02b951f12ee16ec02b80c1029e034c91497cd01fa1664397875d0e224f3c4928941116e03c410140fda7864e14a418997245207f40ff8b3903064e1403880fd0b12166420493cf2c461824555818102e22c641df8ae083032cc456d837f15d105c634c817105e2432cc1f90c082e32c0457390ef15b1053e2dd80570182034c05c80190e26542439b938524521d742cc84e9074e22c492a972b067607f422c88810771034ea4183d11c66034cad9924f032e46bc74b89bf02e24fd41fe40c18182146402b40c180ae547c2c485bb00ae053c06084c3270a3924555818107aa1d743978977034d06065458a8715121a1c4b940c1833a053c2dd8057270a39241f2922903021374a75924f248e10f41c2809101822a021bdd2230be506062dd8057029e39249e180fd070a0604544890f215906062dd805724525f340c042bb857610e468640c1877a03041bd45198e5e5f5a07ec0fd1e41053e02b93c3262e053c8e644398a7a14ec2f18f22834f2644a8381532f3e1d444e789b0829f16ec02b9331270a265c0a7931d262e192ca8f872f0eba1664be693cf124a10e40a984671a6a344c0d3934b0632230c28c851b103a0cf40ae8ea3121e15a46358b4d04922e620a7d22900af053c59285990c92176c12780570b7519262ed8019049e) (ReplayFast.packedGroup 6 0xfc426996610afe13d476792d50ad6128400a9875110d134e07d90d10b62432c2d790cf2182111c0da8f4d07e204dc2ae853d1fd6041c6a980c70fb6210c2d28b850ef62c542698d548aff04340f8940887e3070cb0f41b58a7a140408181b52a56079c0db81a281ef40b40ea85b70b72046407b42e387ee57da07bcfeb020e40b40d990cf21a203dc72b87b301123c6207bd02d03663fac86882e301ee11940ad83f109ae02bc01580852b82350c8604535a80e3b3a1f8c881092a0fc44578ee3218212bc76743f1820e056c06c8ecf1b4243042a18d43002235e2171c0f702b614e43f08085015d02a614381af0112120c3d780a8859f13d486790cb09fe42e4aaf95d70ab907fe0d780892bf106d62808bbc828b3fac08cc1450d7a04647a685812d79046610686bd0b7243440da81191f3a044ca324119823207fa0dac1610d7a11940a281b5036607541678e1f1f3a353400d85430f8e43043f98055042e03546fa42cf8e2636d429c8d4d1f3a032c2a78555216629f437e425ba19606cc0ea81fb1d9e03641f841b5864605140da81ff1f3a044c35e85792f2107fe859814523963d340d981d5020607fc47a95630a720d6c1138081210626a40bf90cb106e17c486090b922ea54c48e041ff9e9a05840d990cf03aa1f443f888e3218e434441887b31d9e395c04b9446836b0c8c8688119828a032c7ce91cb1e9a06cc0ea8db5044e02040da88f50a7214f42a190cb218205fc3a387450e7e57342ea81192b2e3c0c48685e51e3e00ac0188535161506d60a280cb1f3a3d340b081b3219e1f443f888310f66068e3638ece828b0514167820d0646068c82d4145859e083482d939d059e083482d8385214e059c0d981d503fe07f47678f9d21a2036441887f10fe61f443e3801b1e9a06d49c2825b05c605142db8495094214e4779857f087a430212dd385290607f47ce838506b2420ca49825a836b1eec1eb82b312de3b9472b41b3841a06cc86781a91fd642b4ac981b51cae0b3c1c28ee483ab07547ce81d121a10bae01b86c683ab070c86881d50396075c7678feb2166044c9a98097041a0bac0cc471da77a501c1e246f982b605847ce93bd1e991bce29e8d5c8d9b0a144d346c7a80e395a35ec20d0b6d062626a81888d73235474f4511805e0252273c67f11a10b3635089c705fe1b220ddc1bb029b15e40a6886b0d521d440bd871308fa2ca400c85112b9a4d1c0fb81f50d960b6c2d78aab12aa139a0ddc579029a1d44354817b0d7215e40a687510d5205ec39984dd09ae137c4d482cd03751ae6b5386ca8d6f2e0461c813b18b91aa62bc8733029a21ac3748a750bb51a762d086348d33335c4168b80829b1a6433d862f0c6215e40a6870d0a22176c4e1981c829b1a7431786990cf618c430f87330af24a8c3a68dad0d3e26cc2cc97af02991a7e33d85790bb51a7633d862f0c62187c2bc89f1145216ec8c689c68d3324ac39992a3301e1a646d387888d3313a438887330df11a1e2c484fd12a919ee2bc85d68c9f0f74480414d9eba09cc0b7814d269a1d92324cadb166e2c6c58189a116611906686939d14bd18de7768fb703b2401231ac2f51d1e140c8a245ff8af2570a2fec5010ad50da600c85ad0aba02e41b49403049d17ee1b484768be740ecb3c8ff7248e3a8a2f1c8a50f6117862bc808e8bb7015c2db45d780a24b4a0aac8a502a9174eb3888230a55171e39988c2846b283c11a44fb872e006223bc4d3049d0cae17b8bc0846b1a24337828f12e20bdc46e871d07d21adc1f6826908a6059c3d14221a7aa0e5c34095852d66209a09dc3c90e4e1d54382831106ca16d42e39383093e0f9c3b386350c6e483c23b88f911fe04ec41092c325821e7ca20832b30865bfc8ce8267044208d427d945d0bf5171e1e4872711d6239447892c322de1e7c9f293d903a246722dac3650e0a55fc1f4863529fe211a2d4c0570b6915c6399871109d21bf2155c8f10f3e23b440782ab14220fa22b4c2db056d157e01785e0856f215415b44f1891e10e45cf428dad0a0a32269c019146601ca264d485301d0f7e9c182f724990ade1ef82b68983057c08188f50a0255ba25ecc4919150b7e2f382de89473cd436544918d3e12f221cc4391a01123e21c8b890b3e2e42236c3b707f510e62cf8ce687f7449482081d11f610f9634f87f487b74e1c4e743bd8232066a1d3d3f112c10dfe2e3962086e3015c2c087610b310cc66698ccb18ba329c3be8c7c86270ea41d78c4c84a313c412885d6856f2fe41d28c00855b447488885031ebd0a0e33c867717810966b448c4c84630efc60741bba52e1164b1192c92e9105c6189895a80af015c2cb8171042a520c9c2823115562b4c59081bb29d6493c5148b1507a22bf48778ae2846316ec9c294830eb6006438982592c9a02e4a7587372a124c6c18297cd05060d0c1998e44842b05c402b8597042a08c45938a2915fa1a5457782ad15c6297430a82b716422c542e097ad11f65b2454f42ad95a61c9c3ab8b092a2a2af43858615056e08e45908b15153e2c7c2e084e50d9908c60b88057042a0064a8a82b700e508560b88057042a2c9c5918aef055a2b4c5778689153e5a24b3982f711f62af445393d52f1a500c92f8a030c96193c0ff921715f908560b8801900ae165c3ad833100e65fe431e87331652)) (q (ReplayFast.packedGroup 6 0x4148f084f502c2085c3f992b102e618e42308411082d011681690d1002a3e740b980452b7e3faa056c0b9049e5e3400c404582c206942154009802a3e74028856700ae16bc86880450a7214ec8609533218e11447a681650012505c72b4009807200547ce8c2f1fd64344863816f050e06ac05481c3043607d40048ecf093a50dcae487bf21721e9c12e845681530054a0a8f9c808b00547ce80510ace015c0b78045010f07bc9564045815200547ce80510ace015c2d780ad1cae01149de808703ea3b3a022cfeb1cae431c22890d1002a3e740b785671e9a0594082952b09ea1414bf384f9008a3b3c07681f5043901160828089093a0784a2c85c92b8a011423c84850f7e1ef4aeb884d0f921f7c86096f7031605c421640ad9fd600547ce80510ace015c2d790c721a2501c7678403093a022c0f080bb0f7e222c0568f4d02ca2eca056c0151f3a01442b380570b5e431c6da94071d9e3fac86881e12bb6009c054816f0a524ef402c955f03ee149c859824b14fa15640a840a9802a3e74028856700ae505c00a8f9d00a2159c02b816f015207d49de92ad0ccd02a600a8f9d00a2159c02b8e571d9e021c33380a7822607bc9cd4087802a3e74028856700ae43442d790c7093a11449de955f1222070c2938feb217212047c04015826e005481680f703aa021c86385ab21a2432c29e80a700ae013c2eb894b017237e485640a7802a03dc04390c70b56432c868853d00ae175c49140878152432c22880a71d9e021c00a902d03aa03dc02b80550d36430427a853f29524b52054c0a71d9e021c00a902d01ee36d4ad7852121a23fac24e943f0a864304a29890508b600bcacd40a7a80e013c043801501ee395c05480a71ed102a60278087002a40b407384c302b6075407b82170fe64ac405495d52172149caeb90c121a216ec45795af1fd502a600a80f701123fac053d5af00ad021e00a902d01ce03dc2c4815b03aa36cc6d78f4d020602a472b83c5042e47843f887f30fee1eec3e892b10f8e213c42d95432ac6006c272872d0622234c38587ab0f5a231c43d80871d9e013c02b85670a12112c24080cf2baa02b43fc84d1002219bc20796f0810f58144b795c5010e11e424291ff014d02a67a68103002a40b407380f70b1207546d98daf019a432c868814129ae54ec0d287f1257622bcabc91e10f7615042a290c106221c2c22d87ab10f61424067825d06ce429c0bf8e7301510506b428fea819b3d3400a902d01ce075407b856708a2501c02b8ecf00aa430454c88828153136c7674015815216b486580cd1fd6041c868853d002a431c22881dd179902a60a38f4d02ea433c0668feb020e005486390d103ba02a472b80f30346050429c94071fd63b3c20194611dc61dec23b821c8347431c24e85348283077408385a31132226c3ea87c10282016cac48534828f03347f58015218e43440ee8147218212642a185a3285e23d20a3c147023e24340c9c4f52bad051e8678159019a3fac08381ad024a1f143ee8015218e43440ee80a91302068a066c1df002a033485c81471e9a1edc2d9414783be433c00a90c7028e3b3c0da8159020608b40c941df828e3b3c0da80cd2172005486385ad1a7643448658f4d03ce14f42288bbc828f06d400a90c701da07c4a0390331cae1254b0f82871e9a056408181472182111416781df219d0b3e24181b709965c9c09241df802a431c0a390c1088a07c4076961f1e9a040c0da85ad033a4344865854325aa07a485683852165051e0f8896701da587c7a6810302b20054a038e57050e40cc17581b5019a42e4863804907ee12cc86882cf1b4e4c841a585ad033a432c484853d028e077c2ec85dd21a609ac831434b850e431c86785b32f6e06dc0be89d1024a097440a87cb23ca114c86942cf819a575c85c41b5819a42e400a84f52cc23d340da90cf0a02432c23082cf12ce40cc356960c859f13d4b308f4d21a2033485c8015218e3b3c2018633059d06d6b308f4d019a42e400a90c70b5a43448658451036a3b3c20188bb059f575c86041b581da07c44b390330d5a39b4b0640cd880a06d406697e70b5a2432066c1b51e9a056400a90c7019a0b3c1a594071cae0a1c00090cf0b5a434437990ca8697005486382cf019a112c7678403099621d443888510f76103400880bb03ce4342167c49520663b3c24e90d0845b06dca319606836b4344b3084f5002a431c066844b0afe3b3c20181e7093a56d2066c4810325005607d85b10b5e434486590cf02be14f406690b909fe11340da8e3f1e9a3fac1f892d5002a214c2438193a29e395a066d0d10b62432c29e85af219e36d426983f703263d3428087cd036a3fac22a914f21a6395ca3984ad036e027426081c303ce0334767419389a60fdc2d890cb21a216bc07d813702ea115c0c9857f1aa257dc7f582cf0e7238fc92a845513761874869419381f643441f8817509a60fdc2d890cb0a7a057c2d781371b6a3b3c1168feb020e022c06397c50fa61f6c10e80190fbe210c85687130326168c19d8b4706ea125429680b8845b134c07d817508ae09741fb80550b5e16c486590d11b6a598408697e509ea453c72b803701ae170c22a90d31b5a51ccadb8eff095a0274019831b045a0d2c1c481a089a743442d890cb0a7a057c2d790cf01f6430422381b51e9a) (q (ReplayFast.packedGroup 6 0x61e167819912b224a4033802100d602bc186893d05ee061a161cc0d1c020e1416142cf8822008401181c303360b3a208c06900ce57c2206c87322c10666033840d125201a4a8f81990ec206ec127821c881f1574127440daa3e06643b0892908223504101c40f00a2013c101436980d2019c0118021009e0144035806d03363a5c4ea4199885610341b480230042013c02884330332071c4ae4433881a24a40a680b8885710341b4892900d2019c02a804f043a02e498094eb08562852206c36900d2019c02a804f081a08749808a152a2610ae033892900d2087402a804f00a2093c2ae85b108f510362068d4106d224a402780511d2e10460a6824e881b0da40278051059e080c4ae43698046008420683690332019c034821d081f0b3c4a8436989fa013c033806900d6103403689d500a2080c494805500a20da2206c929081a545400c440daa2a35040348023125204b4033821d004202bc09f44038d1213ca1f8d15d307e45321e7d1151f5e14fc88e42ed879e0bb21e2d08f06b2435a1c4c06700da13f4bf48a6309c10bb66dc82ed119d0dce246913a85bf1a8416f434ba50a231451c431b80aa013c0288fb5093a3a6a175cec109364272167c051009e071a143c30503aa002213fc6951d5d096ea4293a10a5e156c38d8da68497178411bc72f27a508d639793ea814302848a4422d9d9a126c8624223860a2f8400441df85d22a8a0eac2f11555071630485fe836b1c4c18d86fc83670a3c7a48376832f083c0cb41a59dc2521c3a441a3a2ce5a9c358418b876e314203ac8c100e905fe182800882db03241e68da52a520dcc2198e9282c73ea40e29038828f0b444b241458bc615549d441318aea023a08cc49d1db1044e34483ab046a488206dc1e501b5042e0d492ba8153042c0548150819f1b9458740cd88a2525202fca2d164d016e29e8d5a808b088caf0401d8646006200ac7330e9a45d43b24009802a3e7400e8157008a432c0b28f4d0216054402d8009008a00547ce8051003a432c0b590a71b5a11f202dc0151f3a007402290cb02ca557c7a64045803a00547ce8db5008a40b40b38161214e3d3408580cd003a011481680151f3a05847a6810b02ae0542022c0451fd6007402d8009002a3e742d890c721a2017c0e181f503ee3b3c8599461093a50dc3bd87bd0f861f7c42185a30a7211dc043ca5b031d017e00e80151f3a15e40b695071e9a058c8534045803a055c00a8f9d008a021c8164045808a14e400a8f9d0226007402f80091b6a059c0b086f904b6429c7a680cd8ae602a62aa854f0261011600a8f9d001230bc08c902c803b0024022902d028a0024022902d0366075400a8f9d21a202a407b8ecf028e0804859801d019205fc06787f10fba225c0c78d450b4d00760a38045205a075400481b3019a432c86880a901ee0074767417fa05a037c3634147808a40b40ea800903662a0a07bc0d91d6220c2054c009008a40b40d981d51506125406690cb01ee00762bc80151f3a033486580450152007410090b301e211940b9805102a2009c8d794831b4a0ff445b89a91a4a180c634898519f90076100801c81ef125406690cb21a200547ce8ecf094210dc86040a9801216e4022c0cd2196002486780151f3a16c486390d1015215cc2a990c1093201140f781f503ee277caaf8feb1e9a06b457e4045819a432c00a8f9d008a51f47f54045819a432c2d890c721a200547ce80a90aa6430424c84450aee15cc29c817301ee168c44c884d2c06011207bc183002a3e7406690cb0152154c860854f0aee15542b9853921a216c48638009219e36d454781e1296a3b3c37e8713234e3d340d68c63217256a472b94512c965832054c0cd219643442d890c7002a3e7400490cf185e3fac07b8f4d035a04140a380a882e330f42cf8c44828f070c0fa8ecf0806022c24e8bdf017503de00a95331f39033600a8f9d019a3d34a9980f70012159c2d980fb002a3e740668f4d02830f04aaf405388ce014a066c567001216dc0668009219e159c00a8f9d00a236b48698455028214e4abb8feb022607bc9a941418012433c00a8f9d185e3fac0d692e3020a1f143ee9507038607d40c6808b1d9d033600490cf019a4b8c7f580f7002a029c7ce40f78012159c2db40cd8ace00242db90a701ee395c00490cf0a021f3c447963d21a61f2c3ff80151f3a05bc0798141019a119c4e1805304ba09fc841906300960c9c11b956b0b96594c85c4141a14e03dc72b80151f3a002486787cf111e1f143ee805d0bfa14e46178feb035a041486894071bba3b3a07bc009219e14043e7888f2c7a1f1c3f988950f961ffc00a8f9d019a03dc02e80df01ae17f48168ecf0a7207d476e90d10a76430207bd0d308ce002486781b7002a3e74067902d02de03ec4e1805304fe420c83185930b2a0c9c11b848716d9033e0ea8216819b159c00485b2808b576420b90b8801300547ce8009219616b42d59565205a431c7a680cd0c22033c76785790089033e0fd871c819b033c00490cb0b5a40b400a8f9d2aca3d340b085ab218e039c0ea90d1042e1fc442b80cd0ae615dc2a990c10932580cb0088192171033e29c80cd8012432c2d685ab218e00547ce95651e9a01147679407002a3e7400490cb0b5a16ac86395651e9a011476795bb0c2240b407381d51fd6) (ReplayFast.packedGroup 6 0xa4a198c2ab280600640ea817f0d122a44abf8a928557500c00c8aa315862b641d8836505562abc1e6829f21b200a44f593490c510aae3938f84846f56140394235ad9e5a9a040c6af24520ffc2f08057046e08d404082aa85f35e341e8814e82e305c45a942d1852a0de402b42c780322c8a155c2271a6a13840bd85bc854714c4239852e828f19fc0a380f10d9105fe35782f702fd0a562c09420852716049a2408d8d1260d4a7d88fb0c8e122200bc08d052a0a4c00b427f87661a3211ec7370f0e192c2bc83ff00ae5fa2078c0f105f108c6344834a83671084aeb844f11d10536316823d28d5052605b8c7d18ba0c541d2814d19aa01cc66b823119b205245e5839b05ee06cc389871f0b121cbc2f0820d00121d3446f85bc846301cc66b814d19aa02dc63e86891d5e2f2a0f6c579098610420a6c23103761dec0398cd7016e31f4584824f170260a4c1c4073816e31f40a68cd903da335430a81bb19a62c2466580730d1e2e046278bca83db32440a68cd9016e0b1c63e414daa3e11920a4c14d19ae0524b0c414d829a2f2c62e80b718fa07b466889750463547c66c41ed816e31f4a8f89ed19b209fc653414d99aa02dc63e8bcb05ee282466c817f05ee02dc63e86ab0f1a0f4c856932717023174168871f041a17ca0a4c0b718fa052466c814d19ae32445e58a0f06b905362c480b718fa283462e41498e5e162405b8c7d245205245c0814d19ae0ffc584819d054505362c480b718fa2874510951f266208c466a4149816e31f450e8a210f1e0cc46078cd508ca0efc66b40b7961200fe0a68c0f016e00fc36c842a807f052418c80b7029a303c66b8bcb05d20a2c33c803f19b20ed492582ab0d9e0f9a01fccd717960534607828b02920c6405b875f0e5e0d44117803f1921052600c8b8103da119c66b820f19b202dc0a6875f0e5e1b641ff870d19220c142038bcb06660524b42916c88cf31740f68cd9029a303c61c8f912a3e33521aec6d919a907b61ae814d181e30e400c8b81041e147472040b79612053460780b703da10ae66a82f102fd02de05b8cd9029a303c1cb8cd71796492c1aec72718b907b605b8cd9029a303c00c86b719ae18545e58cd30e4606ecc148f53192102de584814d181e0bcc9148b81194e02dc62e81ed199615e420793852826334c4cb856283db31749148ca705e62e040a68c0f179607b49d7881b0fdd0716199817e829b05347248cd8829b2c241ae8b8100325acc1cb81c519aa2e043bd8b09049e05345c041c580320e5c5e5871308563174464891d06c60712215c77b049d0d7662e8b0906ba335439394c717950d76584835d179630e41b28311041e0f242158deb109221142d0882122de329c295923309ae3344a768cd286bb119c39381c3072e335c5e5835d0cf2334434c87012ee259ac65392893051119e0e1877b08ce1b6466b835d104d119e0e186b70db2335a232ccd508670ffc2f0840e866353ac927938507a20cc21e1c37503860f0c0c2819d200510ae61c801906ca5bfc5c0435d8ec20d7463e843317950d7635b871318ba1c9c5c083b717961194bfb974d11f223fc36986d525864a543cf835d19a6119c6659829027a49e42a585eb084a24742154467876e119c1b1847707da0bdc0dd8cd488ef1ccc10686a90af233543a786091239119e1db88c907d6335410686a886bb1a9cb5c922b0e62091c461835d24f20d8c665854d1ee5119634286890d1e335466989fb0c32575caf9443399ae3abc13f86890857329c4f68cd48137196432880f1013506d61cb91b2804300840da416d804205b2208c0210b510b3601082cc881f00842ed438f8042190a10ac0210429034e01080d280af008402b437180420dc2023c021008d0e26010886686e70084252436980421dd2196c0211b310c6e010838e860f00844f842ff80421bea176c0210c4d0b3e010979685770084196423b80423a2a101c0211be9067e01082fe833700846d64199804235a2062c0210189061e01095e281fb008448c406f804201ba04fc0210cb9020e01089d680db008411d406b8042271a034c021033d019e01084cc80cb008404f4055804226da028c021135d013e01088e0806700848eb4025804200ca011c0830043013c02a802109720b3c0128023128d00960108055009e11ea011c9290032008c0278055004212e433d802500ca0e5cac280fc804719ec16789290046093c4a84023925219ec167805100460afc4a54051925219ec167804f00aa008425c82bf128d008e028867b011e1cd4167802100aa008c4ab842500ce44fc262894480cf008402a804f063614f41b94023804624a2028c19912520b3c4ac80238cf60afa010c02100d60e242d585d6804301a4033806d043a014403680230042066c0c34051859e01b44a5806b12520154011802100a216bca2385ab0b2e066c34d82ba80db01ac101892900325e3405c406b859e25441b48203033224a4034806700aa0144035806d2d3e54842d8855d13aa093c176830712c600221b4c1991499080e1018d410822080c0cc806900ce01ac03689d506d20e14270892900321c4c02a805114c610ac2d58773081d10ae010892900ce02bc53180190e2601a401187791c02093c473812e8823080c03480672dc5080e494806900ce015402882030b6216bc2ae85fb0439))))) (q (q (q (ReplayFast.packedGroup 6 0x1f2405d8019024a2bf427a960f2e9d02ee19193b70172048a043d10d0b6216b487f8579185e3fdc16281c303ea07dc2fd8ed921d6022c06e849d28c202ec3de87df010d0b162bc93a8856310dc87d42ab89ea575cba7429f814e3fda134c93100f2471a131d0d704d2098c83742919d92557c785428b9eb616bc884860d2ae909c6a038ed884c7435c1318271211e341c88741a98352519c7fb42878b6243fa142c447089a43ec1fb90f284ff114c228910f01fa4412112c22524e1012e02582a50975096e274825a84eb148cb3042478b5e015a114c2b10f4a14fc1f0422183962a0a10ac3f7095a51ccaf085f9045212a4332421384ea0142108d2cf293d07b6728830c8357056401c8049088e13da0d3c6f1067625aa0d2cf050356384a098c1dd1e0a06aca038e128253086c1e0411382fe044c0988afd0e221cbc3ae8925279e066c02b828526624e149e1878b0b5e04a423d8a51034905b6162813d0b3a10941a6411382da16640b681a70e5e2c443ae8afd022617844aa868b0cda1abc8aa97cd11725d8420297392c5a1c3c4328749119a540a0d3cafd0d16044c3368b090b165df44768863114e249c35984050c121d7439785e10ea20d14bb0416d82da069cbf4416d95fa044c0b681b322ae205c02f8579165218f4bfc857b050a086c4d384ef03ea11ea0b6c3ff02d906ce2d58214834f05fc0c0c64b262d05fe54f80c5164d05b62f080568227131457e40c582a60aac08980c50e4a2b4c17b868907625fdcbcd88c902da23ec47c86d504e20dac1f6880f114e4b0c1b08669053e49ea062c1530226031415582f70d12248448f817f24f62b441d888c902da09c41b5829f07d905fe06288c522de0a1a0a9c17f064e2c943bd82210301044e0628689076e044c422916f0d89044e0628b15022659cc0a9411382260aac56d83b70d12489c47b879911f64a34407866f05ee1c942cf840308a651dc24f83ed07d219a4108821304e20db4419887709c647920a9c3b70e4a044c0a986831649054e0898b25076e1a2491388fb101e0aac33782f70e4a167c20184532eb20fb41f486690da61b54108821304e2054c48991e682a7489c47c92c30e4a0f2c1b087a882270edc0e180c50ef6044c0a981b5162a0f642cf912482a70aac304811324160314340870d03860bdc35791f30012459cb5394f70382054c0e34113876e070c06282ab0c120bdc34486af0ef60fb41f4820d06c64b7c0bf80090ea21bc439085812752483c47d92e70366044c0d38a9b2ce60a420d9c581038608841ec898b1e723bcc3f14113876e031415586090d122aec55f87250b3e489c30588f915824b0c94a873102262aac353937d15625adc210813d048e152c370927882270edc34480c51576489c47d866f05ee0a2c187827f0d4a2ada062c2f7055618240628a83076e044c305923311fe1e7c34488fb114e49ec26181b316522cac38785ff06c60fbc10697f88367031454183b7022648cc47f879f0556182433782f71afe0fa437f83630bfd044e0628a83076e0bfc155860905ee1a24089835102da0fb41f4820d06c65fe42ff84c30dfe58a20b6c689108e21143cc916f2f264e0a089c2370555031617f82ab0c1203149ed8afc818b0b2406288ff0f3e23ec45388f7230e203c946981502260aac305868924f6130c40d82ff02da59cc2f68aab15fa032492b84b92032197c2109783048e15945728ab303662aa4483416d818a23fc3cf88fb114e23dc8c3880f251a605408982ab0f3218241a58ac8818b0bfc15586af2d120d7455581ed07562b3406480c515922b5c3af8565240e05b4399860b04ea3bbc18698052d3a37e456a89cf0aae59f20f6c2ff0556182417b86892466483c3678b2906a215bc0f683de86bb1a24155860905fe0ed4b44867327b62b320f6c20d03d90d4658193db16610bfe17f8aab076a1abc18282ab0c121a243ab8b2906a223b447d96892ece1b3c9c18ada86a30a2c33782f71036229c160927b092e12746d591fe861f4e248f693ae85ff0bfc541938911f6203c45388f7230e23fc3cf830f0cde1e642d082ab0c121a241a587272ce62ca435a85ff0dfe1c4ca808ac486971d7c5948adb22fa50c45588acf06630c64483430f861e244c0898ac885ff0bfc193cad3061f1a24bfb88f7230e4bf457142ff879a0aac304830f16520e849a082ff0af25c2a187c2ab0c121c4c2ff82ff86c6232456942c98556182456b967315821c4c35a85fe855719bc17b85bf0dda2312002c0e70932001214fc0e72e3108ce0838a4e801f012413483271a2a006c11987cb001e1ed2143d68915a108562d78214846f182459440c38af25412014c4f500525abc51987170b021d6c06182ef02ea04b43778510818713d40148081ad5e16049b084ea805301ccb0e8073046e00a4a018018805300a41e88b26805300a42cb919280530e5c00c8b23072e006401483d1079a0e045f08ac7154e2b74555831106ca174c1458b2d05922ccc340875b0ae2228a014c29f01020a1cb438e49072e0064563830f1b4a0a6c38b82ab1666228459686811d2a104c46c8029004a030c6db893685570e5c00c8add158e0d943538601165a22a42028ba6850f0e5c00c828681030e5c00c8081154d08de0399403003208dc54f940305560cc46d283cd05fe0bdc0049167025a) (ReplayFast.packedGroup 6 0xbc38c801f1e5a3552031d10508a200147d5804d1fee44340ee8232809b013426185b30042018c4178e67221a01348849661000a3eac29190f308960a842bf8ed880c70134884910d0042598426180051f5607c42d98ed90a4643cc22582a100b7453c733404d800a3eac010810d294244140af96610a4e43cc27a857f221a3de476c914f00c6399a001c021000a3eac29c800321e60134882815f00b65f94b30871309ea4dbc8a78e670b5e43fc071857f0b060464886406381ae12742c1405b800643cc0269105089a00147d5815f0a723fdc083910d03ba57ba026c5731b92241401096611fee000c8798539000a3eac2a8910d21f616c40ee83f521fe047424c884d1132168a001c539004200147d580030a4609d47fb85b121fe44340ee804d0aa243ec24c85a3113221340919600809b000c6e485231209011e0ee805a800700840018035a82e399a001c0050aba064c002855d221a441429c8fab006a55a488480031fee07740ff4003804205d4002855d006a03ec22b825d220a14e47d597e52cc215fc92a8ed92e7e035c0018ebf08aa31fc196910e806b44348828021000a3eac87f85b308a234ec71f8ff68043103c0bc80051f5640ec88681d11b92021c01085390ae604bc7798905005e04047fb85512a86042c87d87d7221221642d5851f21fe43cc24c9602804340ec043840f000a3eac88681d102b6008429085b9006a011c017810d2bee57047fb8ec91db2125407b4047a21a103c81d8087004200d429085b90a4643cc0bc80051f56074409680472bee570476c849509b201343d082651d922a0a026d1091cce3b0cb1540478b7244240028fab207644340e8815b0056011c7338ec30f66121c54187f303224ac47fb960503423b64b59829c808f00aca2385b8806b103c29085b92212148c879903b010e44340028fab21f6150c0858ff72c6e44240028fab207607440ad8e671d861ecc2438ba2804305e40028fab207607446e4812f1de62414017802702023fdc00f90fb115e150c0d483b92a864424a2387d70a3e43fc42c95b121e5007e3989806802b00147d5874723aa0f12002c035000a018c05d8015207644340b980d901be4ea4a998ec502a23d6c7fb810102c203dc8f08ed901ce039410090ff215a43ac023890a800b001488280152076021c02680df02e6018c00a903b1b9254cc7628151086e007c7ad8ff7005e009c08a8117113a1cc47c6953b139e52bc01083531169013600a903b010e001488280df01b205cc27a80630176443487d804d010a43fc22295331d8a05440548f5b1fee00bc10b87f9007203dc3f887f72bda3b6442b885b2daa097426790f307ea12042148e670c1e39cc234910e810b005481d8087000a441406f84f50152021206fc063002a40ec88681c3039656047fb4085800a441406c8063002a40ec10b87f10fba54cc762808481b3018c00a8ec50521001600a903b02d2159c27a806301764434a99974f01b243ec223853b2c6a221c446885710b610b421383f3168e43fc07384cf000a183c20b8463221d03669ba91c122ea516ca988f8c8197501c12040638a7202ec00a903b01b243fc2dd80e70aa615cc87d804d088a037c7ad803902c2032c031885d0281032e00a903b01be3d6c0b080d90b76154c87d85770ae605cc87f8539221a097401180f503f6059cba881d703962d3c8758ff70012032c13690d683f7005406c85bb28fa0a4207ac0152076037c7ad816101b216ec2a990fb0ae643fc29c81c302ce0a4412081fd01ea0f8a0b3c0bb002a40ec47187f110ae0506b0195d121e6048e1f996d481bf036400a85bb0ae615546e4890481b3005420780152076021c0b985730b56442406f80d928fa005481d81412219036600a817301be14e405480d881bf40ec0d480c0815305cc00a903b1b92059c0b090d701523d6a06cc1c30176005481d910d042e1fc444b85a28177005481d910d01763d6c0b0812301b2030404380350aa6088487d81c30942085c76c87f103f6037a110c0bb002a03640608123092a44342a990fb09423b6498e932700bd048e24a8015221a048c20796ab044200bc87f95c1093243ea110c0bb002a0304091903b221a56040a0c2211fed048e00a80bb092a443409181fb1db2127425090ff21f6030422c843d270a205a091c1c3002a40ec05d8f5b02c23c2c06c8087042e1fc406fc7dd010b3d6c7fb8105002a3c2c0c680850112511c73340d9802a125488690ff0b76126415840bbaabe00d42b99532810f037c06c82711ccd00d62078015a21a048c87f8015010e127401a8ed8810f00549de801512223fdc09190ff221a02ec29c81c303ea3b6406e94370f86210c2d140159eb6005404381ef1fee505c7c34087802a3d6c0b7821d01e63e1c14f4015810e02ec29c9105024643fc228910d1eb6029c7fb81052a565d3c27a95d702822a0c0f190eb04d200520a0d10d024643fc87d84990176021c0fa81f7063612e48758acd074a2b7a091c29f0b5e03ec05d81830246050430241238b5e02ec0c19109010e44140918f5b277a01640fb90eb2a124edc52e4123823e140412d8148817750546178087221a07d40fb9533220a070c7fb8ed90116048c2d780ba82473fdc7ad810522121814b0892e281773fdc7ad8105220a059476c81c321fe037424e94370f7e)) (q (ReplayFast.packedGroup 6 0x16340a440dd81ae1c4c3b8867f17b21c641cb80cd0172035c38987710cfe2e4449d8ce681b3593405980f30b79035e06687130ee219fc38c8397003603643bd819d01ae0bdc59e8bbb07b20f0a06cc0d90036033438c8397033a007480780d901ba0334389871926c216340a48bdd0b020a8c19f824a81b3006c06687130ee219fc38c839705ee036206ec01b0656033438987710cfe1c641cb80d88037033438c83970e2602e42bc8b290336006a06cc19d01af00248b396172d4e0d22066c0d7019a05fa06bc7130ee219fc59140cd8e2606043b840c7860a0024060caab03aa077a05ec23f25c200c420b92ec80c305ec03040bb8e4e5dc2054c77b02e1026e1978e0080bb1c6c02e40118dd2004200fc551003d022e37581a680eb027403a4087876216d2042c661013501962d5824680c7230cbeb406182fa603202ec41505da5e1a02dc355054d014e07e80650b65013686c8f61223e444c88b911b02d6140c1fa856d224901162cf83f0807b157436883cf162900d625882d5013612aa011d7bd190d00863e880cc803b2eec0c28b3c80371ccc93b40158af213ba008c6ef09d20d0a007c0ed03ea61ca002c1f704d1000e113821c8003003c00080872075000600780111db2037487f805d000244140028fab00063d6c08181591ef25cfc06387db111e17f401e4011a80e003c02e8001220a00147d580031eb6040c73380e321fe3de4145400f800a003c0008f78801f00540078011000244140028fab00063d6c0818bcd000a006c0108ea2803700147d5910d2e7e07740f480ed1fee281c8754015801e00440009105000a3eac0018f5b02b200e402495f521ae000488280051f56000c7ad815904c643ccba7856b110e22243e887c716be0d9ca4f4011800244140028fab00063d6c081815900c211442268455088e0a1487f90f3221e43ec060832d21ae00440a187d9106a563c45a836c802300147d58dc906b20854847400f8002004400780050aba2c52008c0010006003c1558001220a00147d580031eb6040c0ac8dc92a5604946de8451089a115422382850f8a070c87f90f3221e43eca3987d1095a2d7c10a908f06b60d6487590d701e20cb4751400f800200147bc4001800a3eac0018f5b020605646e38dc3000240ec043800f002200548f082170fe21fcc3e887c711ea558c00d84e50e160c441b3950b21ae207c3a3832904d6443a00ac01d002a43ea00ec0010006443406090ff048240ec04380051f563d6c3198270802b000c0008f0b048258ec008800904c209bc133908f221e01148374011801e000481d8087000a3eac0018f5b02b200e402480111db2007406082411e1643fc00a910d0f4e12743df92a5017a0bc4b1d90ac803b004476c800f000240ec04380051f56000c7ad810302b200e402481b1042e57b427a87f1002a1f4487f88f50b56443488485432ada43ec49690f28023003c000903b010e00147d580031eb6040c0ac8011002a43fc2d580c1221a442410b956d0fe243cc3e888f50a72150c17190fa802b003c000903b010e00147d580031eb605642228453089643ec88790f307ee007410b87f10fa223d4ab185390029007600080030a3e106a008c00f000240ec04380051f56000c7ad81590072012401095ec801f000481d80051f5607448864001800a3eac0018f5b02b200e4024817d0b6216b487f910d22120044b9f81dd03d203b47fb90eb12ce501c8198a3105ae399c30684950012423c07184830002098443c90f3088a114c87d910f292256dc86b906f133e003a008d10d0b6243fc0028fab00063d6c00887c50fa223d42a190fb08b60074541910d000a3eac0018f5b0f8a1f44ab187dd060e09740118ff71302063c76c83a503f243aa011c7c50f761f2c0028fab00063d6c0ac8039009207c40f98ed921d60374b2391e5057209fc856401d800a3eac0018f5b00221f143e888f50a7216b43028035017207cc0314011800a3eac0018f5b02060564026801d0b5a000c0088605229e1832008c04d0b5a442488685b121fe00440f88ed92fb6016a008c17d0436000c7ad85ad2212141c87984610046097427a910d0b6243fc0028fab020605647fb80112bae43ea026c035150500462228d430932150c0088d79236d00d62d6817d000646f430640218006032a00ec125003a049a001c0530042013487f80351fee000c00285b11ef22e140f98b150172018e4da80ac80a7008401a8ff7000a15fcb9f4035800a3eac01a81dd221900d60028fab020e008402690ff006a16c40028fab220a3de40634035806a4414010804d050d00f62d79108806b1f4c3ef80351db200147d58107280e399c044803d221206bc0c6403d809a43fc2d78020806b008401e80d7006900f604580051f56057c3eb87c10fa6041c010804d21fe03ec0ba80492ace0acc02990ad00ca443c9fe906f04f6008c22f845921e643ec01e83f5045206fc3c985e9211e087c12a4053800a3eac0af87c10042013487f80fb02ea562c8478053221e11541378d9f2c9a399a026c02100c616b40548ed901ba01347fb80051f56076403180032212443424e8ee30bf60214ac18f468153018c01085ad221244340268ff7000a3eac0ee8107010a13d429190f3089611fc44881af280e399a042d109000600840028fab1b9252641bc89050292) (q (ReplayFast.packedGroup 6 0x426413084512be9036e348842523023bb490181e511f2489a067cceb084a4d5c60e406baa3e32f4207821b2a3e06ec1bf804b0e46103c07c80ed005616bc01982df0d961d0c10d81bb25461cf40aa861f290e0fc464a8afb18123d4c5e1404b881e03e4076802b0b5e00cc16f86cb0e86086c0dd92a30e7a055430f94872a3e012c0358cc5008a32ca035c06b184a3bd4677406b87ba168479b893f17e900ce207802b0b5e03e43658743043606ec951873d02aa187ca4380ed01e6547c0bd80071a6a265c743838b0065012e23d8b788087012c03580430b3a18d466e406b995e0cd4647404b992a1e446674043884a167431b403386fe390c1f88b14805700ac26f85b2805702cc015840f02f60874a8f84fd03760afc0418007001a16cc26e806b102e013c4d4827d1ee24564866915f1d02403484f907702ca1154025402b881e05ec10e951f09fa06ec15f8007001a07cc2d98c2f2066137440b804f13523dc47df91591df24484866909f02ca036a003d2a302ee001c20884df09ba01ac13e80570086080c072946c800f05dc95181bb000e51b411591db025e0dbca6a8781005e01ac20e86cb0cae013cc2f96a708d65fec21f4007800e4874038871109ea05dc00692a3037600ac848823b10da0bbc36e862f01aa086ca888341067e0cdc28d931320d642a487b91011f4e099c121402ba5461cf439786cb09be13740d98032800f4874388961d09ea05dc0dd828101f2013c035808304764f3c32b87ed0de2285c9a3953306460d04b5782bf019e149c23580ef005622fc91e88172c26423483690f122063ea473290fd04be057c003402b8922205c21f802b006202bc12b80e681df4774503839281cf070c204820b07ae0acc846906d21e2442c76b8e6504be074a067d61d03760afc90e800d019e47047108b14801b162434385810b66039c00686870b02162426f84dd0d820b3c746863e81cf003434385810b12066c00686870b02162495186cb09be1374019c0e50e2219f497f957300665212072c2030e220a8c0bb88bd057603fc067400d8d0e603c2c08589290a4cb431880e700d605d40dd9533025618bc31280cf2b464a8c00680e520b60ff41c1839881cf1a1c2c085890b6503962c486870b02603ca42932d0d82131c07c81750105038e28097d081bf13d40e6884b0eed0376c2f86ca817b5b5420b845f0b6502b600b8587037602b4a8f80bd2d4e03742dc40bd815a547c0dd80bd01bb135c1bf40bdaa3e005c2c381bb0d9616e404180ed1da20dfa05ac58f029102b62c0801709fa25548b04017837616b42d5951f1d661b64056809d002e2c5403484a32c2e2e14157820f1c7102b675980e72f5d02761bf881700d313ec05c40178b5616b425180e31d66185403885870b0a19fc1c786d90e1a547c2d585ad0b0206ec073809d0fda1b0c34280172c1609ec06f80bc802f585c2c4801728ce01a40ce8ec507ae5d4a034d7332c2e1c341c2839725c201a42998e7b015a19141d3873f078e29142408b4480d3202c55540178e4a1c342b380dd00e60e5c272942125c234345558abd184203941d1878511f623e440d887d252a142428691f50a92040c1fa8137002e37e476a401785ce0e8cb8680b51df603bc16081c300d2005c5f640e5872a03c437882d2813b585ca8f92a30e761aec70a88b901ca027407883d707020e0c449886f06ad03c60e482071505027604e89330a6e253c200847481cf3acc30a867f0b5616142c381bb01cd038ea8f85ab0b5a128c0718b2681cf0f9470a905e81cb34341d389390159038e75985870b0a585c2c0867f071e16b4a8f80df2842393206fd3d501bb0adc15e40d981d2038473e40a981462e1406e843919d60dfc36880d9041e33a4bd7961d0cfe32541578c6105ce05242c680df19024f540549401024222ac41240df830a0df206ecb8519d61b44630872701b9036667583f901b213c43688ceb170a0376a6380a281b30dfc5c28ceb076e03644f68ce281b31b44000837f09ae03641068761093e23bc47887eb0f3e0fac1f6836305ce1b2c64a80a3073e0e843048591283a0c6408f895281b30dc42dc40a3967a2f742cf8bce810310d42bc84b90aba003c02b407b803601ec106808100f6083419c807b041a028c1a440cd8e2e006c3ad896b012a117c06740a38036552c38b87710cfe473c03b807d239601ec10680a300324e7430d40a38036560c0518423094d028e00d9685049a142a040d685051101ee051858d00f603340408148819b01ec00d80cd2396473caa587172b060e643b883850cfe181a066c07b2d0a616c051407b8146006c9b080cd06925934059824d01621fec03d802b08fe10642ef40cd8b1a03740a440a3819a028c82a80d90036042406ec01b2b0600a41cc40d9a0aa033400d8019014a02049b096af083e2f5499c80728103006cbf280190101035eb57858109d503366c89054812b006c0968135005e13b404a401b8e261c641cb87710cfe035c64380d7019a1c4c3b8867f0c961c641cb801b17b2036405c92631a01036606b80cd0e261dc433f8719072e4d841478c9b1722008c0ce80a5041e0ea4b9d81bd107e16343f581490372160408f80d909d65abc606401b81ae1c4c3b8867f19360eac06b80cd0e261dc433f8719072e03745ec801b1722008c10781bd0ac2) (ReplayFast.packedGroup 6 0x28f49708f4a807f0024c2386971c860c2414b80d9009209b429e84510e9a57d43988070804f0e5c00c875b004e57fcb5780f901565aa411a80512c3e19fc27391f32d6a00fc3b685af1c9201cc9b2804503761854311809d059610ea022c01901f2587caff96af00a25ad49b296a90b5e004c0b783030156585c911939d06f60114b0984b500b601345ad81e9076e04e4059404580d24c0201fc03d0291009e0139617072e00fcb0b80ff008900fe08a8338804f0e5cb0b9167060a00643ad803f027e4e749048305072e006408b80271c9233dc1db8b8c807f00648e793bd01160b2c9a381c70bee2d4c1b28b5a804f459c1cb80192d52009c2cb85810b7a0a340668338804f0e5c00c96a9060a009c01f85cb2c2e0ce409f80571c924e74b9992090c26102c5b383b7193d045e340936126421c549ea80ff012a00640d14115802e015a089c1b3002e104436586310c5e0c1c0dd80070b321b4433f86c9133a2402088c111039e415a088c1e903ae3e4a085c0a728fa103a084c5792d31041e1ba801918822e4401181968207006c7bb40af8e1a1d6c0a288d702de103a013c0ff026a04cc03b80272a9602bc1a44101852a03fc2d985b702ea03341bc40ff8b2e0b4207bd4fd24e103d65778113164503c632a97a881df439c3fe8e5c81cf10d42bc936909721574a5284108073056401c400394ba039c00183b11525000e00183a314fa03c4b3f833f01de03e472881ed00aa001a077c17b00060e8c078967f072e0a6c1c894a3253603bc07340f18dae039a077c0c507622b62073c00314fa0e8c06f8a5d15ba0a6c1d78aa7072a2a0c0f880e705ce0bdc17d8b3481cf2b741d78a830436000c1b78055000e601400440e5873e0002071c39d0001000e06f800314b9037e55586d7075a2b72001c17b00060e8cae69347044e34d4bb182db053607d40f89265072a1bac3788749002a16c440b894d164500e602480390ed501ae16d806a81bb020c365400b889a002a06dd7610a5e052206ac013282e010a067c007124902b611e863d0af24d840d981b5082202ae0bd80aa808f001c3a8404382de385c0be8e7f1d0a010c2d780471cf9010e10c8e83015a05d40218a82816705bc70b40ad82de385c0ee8e84812b00640e04059835e010e0d68e0e808307840ee8ea0806307ac0f48e9c8027006410e96af2bfe019c0558013124a0ffc09a80310b5a4f0c0598cdf0c1900c645687510e1e547c9c2982c8027006410e80ed2d5e57fc05596a7008200c4bf28059025a04d4087811123b6004c1d085970129004e016801927220f64856801304a647ac12b82e10e62198437e40138ad2052c0094031800202ac02080192d4e5abcaff821d00ce03ec01883a12c4e0a4c386874d0e621d4400c85b30ede010c166982d0382390a021c0190c9d00c60208019043a03ec07696af01565a9c021875107421c3431e85970ede02743a6960f125e12e4398959b305a00c4b8a40438082006410e80fb0b65010600c821d01f603b4b5795ff00ce02acb5385ad0b0215e409a8041019e18340568cdf14e613c4525873b0085033e2d6860d008200642bc85810b5a366c1ce80ad1202033cb2186f10085033e1c393f109e2224c46540418b0216b44818040817f0f6c20f404394e616ccc07857906fe583c02140b392aa381a055c0190005028e89081e71db501f60bd85d480d70ad4555405d80ba327a034d59b0e99010e7038aa1192a3d1c02e859d193e492464640418292006c1bc803d02fa010a01ec0410079011600d83490672552c8e7871700fa01dc3b8867f0619010ea0b8aa100364d8400c95ff2d4e0874122800901da010c0908f751eda3d947078f3b1d220a9424e832b0155010e5d782e906562f9c619867f24d501060719760807b456c7b781b7035a39fc8a7900a805706ec00387510c5e18c41839415041a0c8c31294e30c3e1824311800d254603e4b5386bb0d7e055c0ba80b3017e0d3c822822f044a0d5cb679665008200ac01e83a307160f64442839707ca0114326804319c234245f1879b19450116034804500d6028c6558cad11fa32a2051c5a105ea451474786b904224b32035c69d00d61c0c338923f0ec632fa035ccc10f362f1a022c045192901a60518069192a01ac5b240a396fe2dc4035c59b07e101a6034847b16ed01a6205923f05ea2dea01ec2e529fa5a5c01e87091cb260a4051805d176a1e6c05281a502622e1c29e8e6a80bb32542cf8b66807b12f401e8ffb176a3fe47be8f13097e3ffa01ec2dd077631c462a879b18bd00ae541802b2d2e200c01e402b95060b9c1d1888507ca073432d877711f64a3406f8b0d15f223a2003c40f0376001c26b802b01f203b4768402b89ae05ec041821d0cae495c06e4007881e00ac003817b010601a42d786cb009e01ac067821d0066166400681bb00ba2c545778b2510024c8a067c17b043a00cc57e406b81061b2c33f96490d8501a6207951f02f6001c10e804b964e00ce0dd82bf00d21b62003c40f005603e410d80ed000e06ec20785af2a3e1b2c30f948706fe1d0c951873d02aa11ec0dd83f116e5001e025840f01f203b401585af00660b7c3658743043606ec951873d02aa187c038948701aa547c003806b06fe38f430491450d723a3c0af80cf01b6039411681ab04c20baa072d0bf227e)))) (q (q (ReplayFast.packedGroup 6 0x230a016cc6f25fa322c3af833080570254c018c9e802f160400b40298d962a0c57a8ebd1595005e00b80ed01f203cc07d80792cc2086c2d6851729320de4016802f00521cbc398942304ae00ac1ec80ef00d500a61bc8063005100be081802981aa00a200bc58101a2005a014d16106fe583c550805c803f023c397933124523674a0980a11971005e2c0966100aa16142d685b1020e05d48ed949906f200bc10180bd00de014c976808301ba547caff874b0052067c3908731003e2aacc138b09002e2c9c3818af12ec901be2c085ad293200bc2d8858502ea476c08780bd0a2e0354083811301fa084c0378731003e0c045508af28227044c77b8ded1125045e8088fc303b23bf2089caa115e9041e071961e82071d74397852482030164a0b8dce81ff3e0c0f38eac80b3016470340998536026207ac74d065a1d2200ac21b0029039613c81631fe9005e00b864881c7005c15f40df802e093a06cc0170615035e00b897c81ab005c4aa40cd802e31b2059c017164902c600b8aa4815f005c5c940ad802e2e72054c01719e1027e00b8cc6813b005c6134095802e340a046c01719fd022e00b8d0a8103005c5a0407b802e166203ac321004901ce26a849080e301c42bc938526361cdcb5780732e9201dc9a7939a80e75abcaa7974880e315e40fb821b09dd01b698e94130b79016602c8f1d036e38a2034cb5b009b1dec0264061818648bc21a8250808b15dc21797f303ea157201fc01701c900f600b80e2806b00d416c401d9632007458e402b85ba2d5c1d4818a8053037cb878a5c80370e8400bc01b002e009e914951f01e9006e00d951f002d006e00b80270052006c5ec859719360be49c28c8719f21d642e0872f24921e1c65c86850d5611bc13b8c188053005c01380191722083c1ff9229047a32e4673859d20ad009e21980168047027c46f932c803b031454e4017804600a400d8597029e005c2d683d9033a1c3400e802b004e02bc10e80ed00e60c4c221402b804600a400d8597029e005c2d683d9008a19fc0dd80070056405c1bf89008053005c01196af0e1a011400e875b00c200a40a48379083e00f42d6803f002602ac03a80270ea218f436c86150c1201341cc83b7055a0f744ce84e7028e10ec9858635186a2f1465a8d1b18b100fe00e806c807b13f401e803e8053165cac2839900d200a2030ca8316ce018403d85970291005e0118045082215e49d485810b72005c038814f07b2067479c8073967a2e445b08b95141e2d9a038c761008a10442bc85b9002e01c401193a90b02052400e80ff00c2194c039807599ee311464f91b517b901ce026864108d901c65938a9f02a62c8a030cb532fba2a0a022c1b309fa00fc00e8023036601840a480450205018600d81010b02035c20740538b7216cc731865702fa014a013c17b004d00f600d8149002605f401e402794e20182011c023003a33dc0138c8b164e006405c801b17ba165c64f828f029201c40198d0080e31c1c20581b3164e0bdc18b96d1197a2034040889f0ba233f2013c023004e00645934023803a008c013801900db2af458f803f15a60c441b28a9f2c3a0524454840b15dd00fe0bf8b22804f006cbc68397280637fca8a81b3079a06540f98411018e0c14199945302b9008e00e80230756009c00d85970366052401f8bd5153e2f0420580b9131e5fe431e8b290436066400a81f7222500fe013801b0366008c00e803f00da326c5778231046e02e2036c01b131e165c0a48a0f19ea2c8c20580b9014a5fe431e8b29282e086c0cc8e76807f008c14780270036165c0a485890756007403680710e0e00fc205883d10fe0ddc37085090ace006c02b81b30b2e00cc015811280e300cc58f406d80662bba01fd2e724d21824038402780460a6400e801907562af458f8b2302061b9c2cb8aef11f605249738a0b24d208dc58a4023804600645714023803a006c2c4859715c62eec63b8149190602943cd8023190e122c8b78258804700cc571401da6c2022c00e803f004e1a049ea9361036601cc036819d004601d480894172ff213c2036d3610366009c036803e80eb06740118e29014a326a039c2f723661a049ea93210012459c036819d2d521ac409783470abd01b634093d5029a02b405c401d838a009c9b08bdd17b22f0434093d5177606cc2c4801d00da2edc5e284c5011900760138bdd0d024f545dd803f003a28945db406d8d024f5438a93210eb60324356925700ea12e433184712bae01b499a9527005a1174af083072f6210442fa8933114a465a01fc0270d024f5401f936101162c8a01fc03f15c60aa4593402780e6009c0bf403f95ee031454b4027a6c21a0499087152fc202c48d9839901fe06cc04a8027027e16b4055801302ae05bc01f4073815201cc04e93610b124c8459180b3076e321c0838148816700645c840adaff22ca43158306813b022c9b04073813a02a46208b2326424d8403980ff0e2a1a0400c8095015a04842478f1b17222f6464d820f014a035479840a99a0202769b09321002e08e2045c62500e3005c0234069afca035a026c1c30b3e02a2022c70d09fa4d8400d80450156004c030817d14e1011600d801909ea1c3427e875f26c2245c03d80452fb21b8c5b340458036006403d936109fa41541078b3b16a22dac5b482f70242) (ReplayFast.packedGroup 6 0x38a47f790091e3a14f40248b5f04da0082026c023009a00aa03cca49200500f68e1875f0eba008c01e8dcb1ae60edc25e403d805a008c01e81e303c207746ac800f1a5d00f601680231ada07a40f58d4f001e349a016c023005a1d7c3ae83d9150900b62078023005a0b140e3402d805a4ef401e402d805a15e403c80650b6d01e6bfc802d805a00f61ea8022805b00b49d48410805b00b401e8edd010201e400d839280f300f476e808100f2008cbcf838101c901e69ff8078805b02142db8085280e303401f80230b024ea4224800d153e01b4062802c810b008c1ea806b00ad020632c866301320a6c04284b680f33ce4102802280db1cbc025806c8063028c0188ef903ca3efa034c9ab14f5004e0be801280c701a40318e4b001101a601183cd007d018636d8068804702bc03c808100c2022c04082f70012008c26340619506027404082f70116002403080a506925b946e740a5ac76519c19c409d815e0dc4040807901170bdc045800880971abc0254015813a0052050c0bd002901e603c8014811b045400a40238d5e008a006c00d002900ce0198014800f001c00a4047808e0052045c6af2d5101160228014810f06ec00a407f86ae005203ec5e7002901de0cf801480eb1abca7b4073b0160052038d667002901bea8f801480db499c00a40638d5e0c12030c6af22cd017626b801480a71b2c00a404f863e01d2025ce49038901160c4807280231bd4008403b8252022a00ac0151722011464382f3002a2e44025803a808b0dd400a8b91009602e45914015964631ac0278d010792012c21c801502921604046805306c601143808cf51ee6326c67c85911c321b7a022c04f1a02012c673808d2d1648140224053809e012c21c8d01107231aa027c015029216040258ce718d6070c492922906c632e40278c871c92306403185c4809f00540a4892506c64f0c1d1804b19ce31ac09e872d062a0d7c41591872e422c8a025cc6b002a02340a484e90096013c5c887331186310409d805d0055013e027804b002a05242748bd900a601842e38c4080c3013c680804b18d60234382808701760b9c9038cb880a72f646358d010e4e023460c924b1645013e0258015029213a439b88c3058d012e00a814900ba321c635808d1a0217345914045811a0f9c33b8c9a802b2c8c022804b1a02005427a808d0c76028464340458096011400a81c309e234049ee8045163202342c7870326762f42025c03f002a070c63592291c9201149c28060808b01140378d00808b023400a83b70e065bec3b388e511e245bc3cf938924662c8c65c8cf92cb2030c2bc850e802b2e4400a807f0077037c59140159646023400c803b29e223c43cf87130af21ccc207874d041a00541b180a703ee0fac1b98d8680771c4c2bc87330076103c3a4806f00ee1d34664821b002a03d4366800f08f500ee2bc87330e261a7c10d80f5008a0da2016c0d7162500a62bc8056803f0fdcb19401da6ca50f43514017a24a3bf40f28fc2800b01c49e14003800601f419e8000800715e42d887470b0a013c365873f0006005c2d6817d000a00fc00f802d003a012c063836f11860f340338515154200a2016c04f0d96004c071836f1e82019c1c288cb09e229ca00fc03f0b621d1c2c2804f0d9616042d68e4924521784179938518d6014c01680b5003d000e00180f905020152001c5b1000602dc365400380da0acc00b85b1014a000c8388f610012099c01d911b01d237441b187450e7e1d1c3ca8a79224e3ec4229804902b200e430b843105fa0c9445440a580da4f0c00b85ad0b6205f406f80132d5e57fc4f0803f00ce03c418c873f0e8e160446580bf09e221ccc2a406da786005c2d685b102fa617c05280df00265abcaff80670e8e01b44658c6b0012188411183c90b9d0296c2f85ad00060024891800d0181000e9e18002810300bc040408b8ae6103a03cc08b001a02745418b67014a01e2045c08b019d01e603d8e832d0a01e2067cb9515062d9c90e9803240a387205ec6c1016e18c4317862525461604263962701f20c0cb0f83572b461d4a05bc747000d028e0518fac815b04441fd40a981da13ba050d68b11ee28bc05b409f83de005204ec02f00662a7a017c02f153d020e7e0916103ba403a017c083167a027401583b7029253c4472916f2d1649449198bcf178a2f5c0178bb709ae0c745ec409d90762cf404e802b179e5a2c47b82832fe9027636d803e80bb4f0c2b9805c812b0e14000408b8b02033a041cbb700fe2a7c59e820f075e00fc54f8083108e1e64c018bc081070fb4a8f8e49066501fe397878f2a3e071203cc935020101de03f80770afa0e22037d3c30af20172036c0070e8e0dbc2c285b100a21b2a035c713028901860308b90805b2a0c5808b2f163200b4555406380da504c02b406199ce306465c802d19f1014e02980a880bb01c4207405398d602b404e809f005a022a025c01b000100be03080e6805b0924349816c80572c9c015840f005a15e406f402d812a151c015802d01a62e541079054805b2e54107802b012a0dc42c081492e124152015cbdd005606ec0198139282e2e546758c6f282a04f470b402b9a020bdc00496a9164e006406f802b11ca4394016804b1a02071417b803f079a3694004831922ce04bc0f687e301f20824207964f0a9e)) (q (ReplayFast.packedGroup 5 0x278404b829b12da0d3c1de939d00ea5ab42498750803b009c2dc801d014e040200ec0270b7216cc00e802d004500760be81c3001e0014aff96af2946061c00e402780ca00ac01385b101f6471c28984c9005e00ac0138023001e144c00280a700ca0354306840d1f820e140f49122803b0074306402f804e00ac8a78004804f103c0158065001e0014025810b005e009ca92402f804600bc00fc01f013500be0028023280e262c9ca8ea2804f00ac007875f000a0254013402b8056103c016c57901c500ae00c87130b6203d439980e2804f008c207806b015900864ca969704ad007e79481d703d201a200ac0b3002a00ac0118021004e007c00689ff162900ae0158015803e0052015cad3003e00340138727004200fc3bd88db11ca45bcbb398211556205c02e92070192263c0228076804f007c0378b268043021c00fc03f009605fa00ec3850021005e04a8011802e245476f81e71f61002e02d800b019a0034043802f0cf20124011876911ca23bc8b787eb0022083c002818322d63154b458c94802301240118add2d162b42005c0cd0022002c062802e8017008c1db86890cd61e5c626801d0016018437b401d8046083c1db81490e060f7c0174011809200aa007c19d0009002e06c8c528013004408440058042008c00481dd005a00140059407001e34b4076821d008619d42d6802701520132005c023004200240ee81e100b23a82002c02d2bfe5abc01180210012001400580411386264a005c00500160024010802d2bfe5abc01181dd03c2013404785b313863a82002c0050011002e004806f010e0132004c02d001605bc9de96af2bfe019c721802d001605bcb538009003a021ca0a401d85ee00bc058400b8016008c0108fc303b64492005c00b022e008a005c02d280e34b4721802d2bfe509400e8021005a00f4a0380ed043a010c044803700a227846968ef12bfe50942b380230b66437c0048f751f86020c01a826d01c21404220800b0486617489c801f22990076010802d280e03b410e804300a2278469689690ace019400487511eea3f0c08290df04da03842b391571eea1144ab0803909ea0072028c02d2bfe5abc01e802322ba16c400180550af20144076805f0e761d0448d811680bf25340384021a022008401180ff00b300b4aff96af007a270ca0a82730af2496c03d85b2804300b4aff940701da003c69689e1043a055c0be800500ca0124011807900b25094010405980463e0c03c8fef06b20f7416b8fde809301b428c4005805a34b4a038005009a01640134005805a03b410e817d0b6634b40079407000a1574257805900bd008680580091f06) (q (ReplayFast.packedGroup 4 0x4019800d2d4e57fcb57817d0606011c03f80a12d6a01ec06d40038006001c008800b000a0004029800900e6004c18c80f7069d004e000800700fa000c00580130c46006c1c64007800a029c000806f0366017481980010066003401880228007000c0008006802300140868175025e002cbf283190ebe15c4071800502ea029c01194a30021003e00780010119003e0008033000a003c0869409001e4ef40118001001a29fa007c0050002002c01980870046491c00796850585003e00280010066021c9238023280e007a005c00500120672002c005001300cc000c00100164ef4aaf803b2a65000600580270002002400780e30046001491194fd070a043400b8024801f024c19f85ee8013003c05c898f0011005e04b80108017002c00780b9002e086c00e83c100f5005e00e800b001e00a405c400b8016005c0118005021600641c280cb0121006600b80050216008c00580ac802f0074005802d00ad002e025800b0386006406f8063002e1ccc1b940178096002c04f80de80170014911802b12ce025c027800b012a4d02005c005004e00ac4b390330d5a03ac08d80170156488c05395ff003a16b49ce875100f61d4ca6e8021001500ae00280a7004600049ce8010802f00140538023002e0c643898005003a16b43af896701da) (ReplayFast.packedGroup 0 0x15001e002c0028095000603e4008800b0ebe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32400 : (runProg 6 (evenMask 217) (s32400,get4 s32400 0) p32400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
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
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h45 h64 h78 h86 h91 h96 h102 h109 h111 h112 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32400 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,(R Z7367 u111 111),(R u1 Z4 1)⟩,⟨Z748,(R Z4490 u102 102),Z748,Z748⟩,⟨(R u65 Z1703 65),Z5234,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2661,(R Z6738 u30 30),Z2661,Z2661⟩⟩,⟨⟨(R u68 Z173 68),Z3713,Z7576,(R u68 Z173 68)⟩,⟨(R u68 Z1013 68),(R Z4742 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1937,(R (R Z5551 u45 45) u109 109),Z1937,Z1937⟩,⟨(R u117 Z2784 117),(R Z6878 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z387,Z3907,(R Z7759 u30 30),Z387⟩,⟨Z1218,(R Z4855 u78 78),Z1218,Z1218⟩,⟨Z2149,(R (R Z5834 u45 45) u109 109),Z2149,Z2149⟩,⟨(R u57 Z2951 57),Z7038,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z595,(R Z4182 u86 86),Z595,Z595⟩,⟨Z1474,(R (R Z5013 u45 45) u109 109),Z1474,Z1474⟩,⟨(R u124 (R u112 Z2280 112) 124),Z6316,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨(R Z3234 u64 64),Z7184,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3566,(R Z7424 u30 30),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),(R (R Z4559 u45 45) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z5303,Z1765,Z1765⟩,⟨(R u124 Z2700 124),Z6773,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z225,Z3763,(R (R Z7629 u64 64) u128 128),Z225⟩,⟨(R u117 Z1069 117),(R (R Z4763 u78 78) u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1995,(R Z5701 u102 102),Z1995,Z1995⟩,⟨(R u117 Z2836 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z459,(R Z4015 u78 78),(R Z7791 u111 111),Z459⟩,⟨(R u121 Z1280 121),(R (R (R Z4878 u45 45) u78 78) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2175,(R (R Z6026 u64 64) u128 128),Z2175,Z2175⟩,⟨Z2999,Z7069,Z2999,Z2999⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4246,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),Z5056,(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2421,(R (R Z6446 u64 64) u128 128),Z2421,Z2421⟩,⟨Z3341,(R Z7248 u30 30),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3596,(R (R Z7460 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z913 u86 86),(R (R Z4626 u45 45) u109 109),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1818,(R (R Z5393 u45 45) u109 109),Z1818,Z1818⟩,⟨(R u53 Z2729 53),(R Z6803 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z316,Z3806,(R (R Z7672 u64 64) u128 128),Z316⟩,⟨Z1153,(R Z4794 u78 78),Z1153,Z1153⟩,⟨(R Z2029 u111 111),Z5741,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2904,(R Z6968 u111 111),Z2904,Z2904⟩⟩,⟨⟨Z515,Z4058,Z7821,Z515⟩,⟨Z1328,(R Z4919 u86 86),Z1328,Z1328⟩,⟨Z2202,Z6134,Z2202,Z2202⟩,⟨(R u124 Z3092 124),(R (R Z7106 u64 64) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z678 u30 30),Z4306,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1568,(R (R (R (R Z5130 u45 45) u86 86) u102 102) u109 109),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6562 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3386,(R (R Z7289 u64 64) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3674,Z7503,(R u4 Z157 4)⟩,⟨(R u4 Z976 4),Z4686,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1859 68),(R (R (R Z5473 u45 45) u91 91) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2750 117),(R Z6843 u30 30),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3866,(R (R Z7732 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1179,(R Z4817 u78 78),Z1179,Z1179⟩,⟨(R Z2079 u102 102),Z5788,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z2928 57),Z7009,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4123 u86 86),(R (R (R Z7850 u64 64) u111 111) u128 128),(R u4 Z557 4)⟩,⟨Z1367,(R (R Z4971 u45 45) u109 109),Z1367,Z1367⟩,⟨Z2239,(R Z6222 u111 111),Z2239,Z2239⟩,⟨Z3158,(R (R Z7144 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z720,(R Z4368 u91 91),Z720,Z720⟩,⟨(R u32 Z1612 32),(R Z5189 u86 86),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2608,Z6658,Z2608,Z2608⟩,⟨Z3445,Z7332,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3527,(R (R Z7387 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R Z756 u111 111),Z4514,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1726,Z5259,Z1726,Z1726⟩,⟨Z2666,Z6743,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z180 1),Z3726,(R (R Z7587 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1023,(R Z4747 u78 78),Z1023,Z1023⟩,⟨Z1945,(R (R Z5564 u45 45) u109 109),Z1945,Z1945⟩,⟨(R u53 Z2808 53),Z6886,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z404 1),(R Z3982 u78 78),(R (R (R Z7765 u30 30) u64 64) u128 128),(R u1 Z404 1)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R (R Z4860 u45 45) u78 78) u109 109),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2157,Z5862,Z2157,Z2157⟩,⟨(R u57 Z2955 57),Z7048,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z607,(R Z4194 u91 91),Z607,Z607⟩,⟨Z1481,Z5025,Z1481,Z1481⟩,⟨Z2348,Z6342,Z2348,Z2348⟩,⟨(R Z3259 u128 128),(R Z7192 u30 30),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3572,Z7430,(R u65 Z29 65)⟩,⟨(R u65 Z849 65),Z4570,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z5309,Z1788,Z1788⟩,⟨Z2705,(R (R Z6778 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨Z250,Z3780,(R Z7648 u30 30),Z250⟩,⟨(R Z1097 u30 30),(R (R Z4769 u78 78) u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2004,Z5711,Z2004,Z2004⟩,⟨(R u117 Z2846 117),Z6928,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z466,(R (R (R Z4020 u45 45) u78 78) u109 109),Z7797,Z466⟩,⟨(R Z1310 u30 30),(R Z4889 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2181,Z6042,Z2181,Z2181⟩,⟨(R u57 Z3013 57),Z7073,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z656,Z4258,Z656,Z656⟩,⟨(R u32 Z1556 32),(R Z5062 u86 86),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R Z2426 u48 48),Z6470,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3355,(R (R Z7254 u30 30) u111 111),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3616,(R (R Z7467 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z935,(R (R Z4633 u45 45) u109 109),Z935,Z935⟩,⟨(R u4 Z1828 4),Z5417,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2736 53),(R (R Z6817 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z327,Z3829,Z7678,Z327⟩,⟨Z1157,(R (R Z4799 u78 78) u91 91),Z1157,Z1157⟩,⟨Z2040,Z5749,Z2040,Z2040⟩,⟨(R Z2909 u128 128),Z6976,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z526,Z4082,(R Z7827 u111 111),Z526⟩,⟨Z1335,Z4926,Z1335,Z1335⟩,⟨Z2212,(R Z6158 u111 111),Z2212,Z2212⟩,⟨(R (R u124 Z3099 124) u128 128),Z7112,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z708,(R (R Z4322 u91 91) u102 102),Z708,Z708⟩,⟨Z1572,(R Z5148 u86 86),Z1572,Z1572⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z6568 u30 30) u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3415,Z7294,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3680,(R (R Z7521 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u4 Z984 4),Z4702,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1864 68),(R (R (R Z5483 u45 45) u91 91) u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2754 53),Z6849,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3875,(R (R Z7738 u30 30) u111 111),(R u4 Z353 4)⟩,⟨(R u32 Z1184 32),(R Z4824 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2112 121),(R (R Z5794 u45 45) u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2933 121),Z7017,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4134 u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1399 32),(R Z4996 u102 102),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2246,Z6250,Z2246,Z2246⟩,⟨(R (R Z3182 u30 30) u64 64),Z7159,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z724,(R (R Z4390 u45 45) u109 109),Z724,Z724⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5200 u45 45) u109 109),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2613,(R Z6690 u111 111),Z2613,Z2613⟩,⟨Z3455,Z7339,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3533,(R (R (R Z7396 u64 64) u111 111) u128 128),(R u1 Z14 1)⟩,⟨(R u32 Z764 32),Z4538,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1736,Z5276,Z1736,Z1736⟩,⟨Z2678,Z6749,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z206 65),Z3742,Z7597,(R u65 Z206 65)⟩,⟨(R u53 Z1033 53),(R (R Z4752 u78 78) u86 86),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1949,(R (R (R Z5664 u45 45) u102 102) u109 109),Z1949,Z1949⟩,⟨(R u53 Z2818 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3990 u78 78) u91 91),(R Z7773 u111 111),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R Z4866 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2161,Z5970,Z2161,Z2161⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z7058 u30 30),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R Z623 u45 45),Z4214,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1497,(R (R Z5032 u45 45) u109 109),Z1497,Z1497⟩,⟨Z2368,Z6358,Z2368,Z2368⟩,⟨Z3317,(R Z7199 u111 111),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3579,(R Z7444 u30 30),(R u65 Z33 65)⟩,⟨Z882,Z4588,Z882,Z882⟩,⟨Z1797,(R (R (R Z5355 u45 45) u102 102) u109 109),Z1797,Z1797⟩,⟨(R u124 Z2710 124),(R Z6783 u30 30),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R (R (R Z279 u78 78) u86 86) u102 102),Z3786,Z7656,(R (R (R Z279 u78 78) u86 86) u102 102)⟩,⟨(R Z1102 u30 30),(R (R Z4784 u78 78) u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2013,(R (R Z5717 u45 45) u109 109),Z2013,Z2013⟩,⟨Z2878,Z6937,Z2878,Z2878⟩⟩,⟨⟨Z490,(R Z4031 u78 78),(R Z7805 u111 111),Z490⟩,⟨(R Z1314 u30 30),(R Z4896 u78 78),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2185,Z6078,Z2185,Z2185⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7079 u111 111),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z663,Z4275,Z663,Z663⟩,⟨(R u32 Z1560 32),(R (R (R Z5080 u45 45) u86 86) u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u112 Z2498 112),(R (R Z6490 u64 64) u128 128),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3373,(R (R Z7264 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3635,(R (R Z7478 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z956,(R (R Z4642 u45 45) u109 109),Z956,Z956⟩,⟨(R u4 Z1836 4),(R Z5430 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2741 117),Z6821,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z332,Z3833,(R (R (R Z7686 u64 64) u111 111) u128 128),Z332⟩,⟨Z1163,(R (R Z4804 u78 78) u91 91),Z1163,Z1163⟩,⟨(R Z2056 u48 48),(R (R Z5762 u45 45) u109 109),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2916 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4092 u45 45) u109 109),(R (R Z7836 u64 64) u128 128),(R Z543 u91 91)⟩,⟨Z1339,(R Z4940 u102 102),Z1339,Z1339⟩,⟨Z2223,Z6174,Z2223,Z2223⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z7128 u30 30),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z712,(R (R (R Z4338 u45 45) u91 91) u109 109),Z712,Z712⟩,⟨Z1595,(R Z5161 u86 86),Z1595,Z1595⟩,⟨Z2581,(R (R Z6600 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3422,Z7299,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3689,(R (R Z7538 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u4 Z990 4),Z4718,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1909 117),(R Z5498 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2758 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3879,(R (R Z7745 u30 30) u111 111),(R u68 Z367 68)⟩,⟨(R u32 Z1191 32),(R (R Z4843 u78 78) u102 102),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2125 121),Z5812,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2938 121),Z7023,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4154 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u124 Z1436 124),Z5002,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z6282 u111 111),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R Z3205 u128 128),(R Z7167 u111 111),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z733,Z4406,Z733,Z733⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5211 u91 91),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2639,(R (R Z6710 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3469,(R Z7353 u30 30),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3539,(R (R Z7410 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u112 Z791 112),Z4554,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R Z1761 u102 102),(R (R Z5288 u45 45) u109 109),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2693,Z6764,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z213 65),Z3753,(R Z7615 u111 111),(R u65 Z213 65)⟩,⟨(R u53 Z1043 53),(R (R Z4757 u78 78) u86 86),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1982,(R (R (R Z5682 u45 45) u102 102) u109 109),Z1982,Z1982⟩,⟨(R u53 Z2822 53),(R Z6907 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4006 u78 78),(R Z7784 u111 111),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R Z4872 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2167,(R Z5990 u30 30),Z2167,Z2167⟩,⟨(R u121 Z2979 121),Z7064,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4224 u45 45) u109 109),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),Z5047,(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u109 109),(R Z6410 u30 30),(R (R (R Z2399 u78 78) u102 102) u109 109),(R (R (R Z2399 u78 78) u102 102) u109 109)⟩,⟨Z3331,(R Z7228 u30 30),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3591,(R (R Z7450 u30 30) u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨Z894,Z4598,Z894,Z894⟩,⟨Z1814,(R (R Z5374 u45 45) u109 109),Z1814,Z1814⟩,⟨(R u53 Z2724 53),(R Z6790 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z302,Z3797,(R (R Z7666 u64 64) u128 128),Z302⟩,⟨Z1137,(R Z4789 u78 78),Z1137,Z1137⟩,⟨(R Z2025 u111 111),(R (R Z5728 u45 45) u109 109),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2891,(R (R Z6945 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨Z503,(R Z4046 u78 78),(R (R (R Z7816 u64 64) u111 111) u128 128),Z503⟩,⟨Z1319,(R Z4904 u86 86),Z1319,Z1319⟩,⟨Z2189,Z6106,Z2189,Z2189⟩,⟨(R u121 Z3039 121),Z7091,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z673 u30 30),Z4290,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1564,(R (R Z5101 u86 86) u91 91),Z1564,Z1564⟩,⟨(R (R u112 (R Z2504 u111 111) 112) u128 128),Z6526,(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128)⟩,⟨Z3380,(R Z7280 u111 111),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3645,(R (R Z7488 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R Z968 u91 91),(R (R Z4648 u45 45) u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1851 68),(R (R (R Z5456 u45 45) u91 91) u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2745 117),(R Z6836 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3840,(R (R Z7704 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1175,(R (R Z4809 u78 78) u91 91),Z1175,Z1175⟩,⟨(R u112 Z2065 112),(R (R Z5767 u45 45) u109 109),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2921 57),(R (R (R Z7000 u30 30) u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4108,(R Z7843 u111 111),(R u4 Z548 4)⟩,⟨Z1349,(R (R Z4954 u91 91) u102 102),Z1349,Z1349⟩,⟨Z2235,Z6200,Z2235,Z2235⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7134 u30 30) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z716,(R Z4350 u91 91),Z716,Z716⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R (R Z5168 u45 45) u86 86) u109 109),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2598,Z6638,Z2598,Z2598⟩,⟨Z3428,(R Z7304 u111 111),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3696,(R (R Z7563 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u68 Z1006 68),(R Z4735 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1928,(R Z5531 u102 102),Z1928,Z1928⟩,⟨(R u53 Z2762 53),(R (R Z6868 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3883,(R (R Z7751 u30 30) u111 111),(R u68 Z377 68)⟩,⟨(R u32 Z1200 32),(R Z4849 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2140,(R (R Z5828 u45 45) u109 109),Z2140,Z2140⟩,⟨(R u121 Z2943 121),(R Z7031 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4160 u45 45) u86 86) u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1470 u30 30),Z5007,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6298,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨Z3209,Z7173,Z3209,Z3209⟩⟩,⟨⟨Z739,(R (R (R Z4481 u45 45) u102 102) u109 109),Z739,Z739⟩,⟨(R u65 Z1692 65),(R Z5221 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,Z6727,Z2649,Z2649⟩,⟨Z3475,Z7362,Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3501,(R (R Z7369 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R Z753 u111 111),(R Z4498 u102 102),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1706,(R (R (R Z5250 u45 45) u102 102) u109 109),Z1706,Z1706⟩,⟨Z2662,Z6739,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z174 68),Z3719,(R (R Z7577 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z4743 u45 45) u78 78) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1939,(R (R Z5560 u45 45) u109 109),Z1939,Z1939⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z6880 u64 64) u128 128),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3974 u78 78),(R (R Z7760 u30 30) u111 111),(R u1 Z389 1)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z4857 u78 78),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2151,(R (R Z5837 u45 45) u109 109),Z2151,Z2151⟩,⟨(R u57 Z2952 57),Z7042,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z599,(R Z4186 u86 86),Z599,Z599⟩,⟨Z1475,Z5020,Z1475,Z1475⟩,⟨(R u124 Z2282 124),Z6334,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R Z3235 u64 64),(R (R Z7187 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3568,Z7425,(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R (R Z4560 u45 45) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1776,Z5305,Z1776,Z1776⟩,⟨(R u124 Z2701 124),Z6774,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z228,Z3775,Z7639,Z228⟩,⟨Z1082,(R (R Z4764 u78 78) u86 86),Z1082,Z1082⟩,⟨Z1998,(R Z5707 u102 102),Z1998,Z1998⟩,⟨(R u117 Z2843 117),Z6917,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z461,(R Z4016 u78 78),(R (R Z7793 u64 64) u128 128),Z461⟩,⟨Z1288,(R (R (R Z4879 u45 45) u78 78) u109 109),Z1288,Z1288⟩,⟨Z2177,Z6034,Z2177,Z2177⟩,⟨(R u57 Z3010 57),Z7070,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z651 u109 109),Z4250,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1553,(R (R Z5058 u86 86) u91 91),Z1553,Z1553⟩,⟨(R (R Z2423 u45 45) u48 48),Z6450,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3351,(R Z7250 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3613,Z7461,(R u68 (R u65 Z64 65) 68)⟩,⟨Z914,(R (R Z4629 u45 45) u109 109),Z914,Z914⟩,⟨(R u4 Z1822 4),(R (R Z5395 u45 45) u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2732 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z321,Z3823,Z7674,Z321⟩,⟨Z1154,(R Z4795 u78 78),Z1154,Z1154⟩,⟨Z2030,Z5742,Z2030,Z2030⟩,⟨(R Z2906 u128 128),(R (R Z6970 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z517,(R Z4062 u91 91),(R (R Z7822 u64 64) u128 128),Z517⟩,⟨Z1329,(R Z4920 u86 86),Z1329,Z1329⟩,⟨Z2207,Z6138,Z2207,Z2207⟩,⟨(R u124 Z3093 124),Z7107,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z705,Z4310,Z705,Z705⟩,⟨Z1569,(R Z5139 u86 86),Z1569,Z1569⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z6565 u30 30) u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3390,(R (R (R Z7291 u64 64) u111 111) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3675,(R (R Z7511 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u4 Z978 4),Z4690,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1860 68),(R Z5476 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2751 117),(R Z6844 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3868,(R Z7733 u30 30),(R u4 Z347 4)⟩,⟨Z1180,(R (R (R Z4818 u45 45) u78 78) u109 109),Z1180,Z1180⟩,⟨Z2083,(R (R Z5790 u45 45) u109 109),Z2083,Z2083⟩,⟨(R u57 Z2929 57),Z7010,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4124 u86 86),(R (R Z7851 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1394,Z4978,Z1394,Z1394⟩,⟨(R Z2240 u111 111),Z6234,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3179 u64 64),(R Z7149 u111 111),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z721,(R Z4374 u102 102),Z721,Z721⟩,⟨(R u32 Z1614 32),(R Z5192 u86 86),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2609,(R (R Z6670 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3446,(R Z7333 u30 30),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3528,(R (R Z7391 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R Z757 u111 111),(R (R Z4521 u45 45) u109 109),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1729,(R (R Z5260 u45 45) u109 109),Z1729,Z1729⟩,⟨Z2667,Z6744,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z186 1),Z3727,(R Z7588 u30 30),(R u1 Z186 1)⟩,⟨(R u53 Z1027 53),(R Z4749 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1946,(R (R Z5565 u45 45) u109 109),Z1946,Z1946⟩,⟨(R u53 Z2809 53),Z6889,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3984 u78 78),(R (R Z7766 u30 30) u111 111),(R u65 Z415 65)⟩,⟨(R Z1233 u96 96),(R Z4862 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2158,Z5864,Z2158,Z2158⟩,⟨(R u57 Z2956 57),Z7049,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z620,Z4198,Z620,Z620⟩,⟨Z1487,Z5028,Z1487,Z1487⟩,⟨Z2365,(R (R Z6346 u64 64) u128 128),Z2365,Z2365⟩,⟨(R (R Z3260 u111 111) u128 128),Z7195,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3574,(R Z7431 u111 111),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),Z4574,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,Z5312,Z1789,Z1789⟩,⟨(R u124 Z2706 124),Z6779,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z251,Z3782,(R (R Z7649 u30 30) u111 111),Z251⟩,⟨(R Z1098 u30 30),(R (R (R Z4776 u45 45) u78 78) u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2007,Z5712,Z2007,Z2007⟩,⟨(R u117 Z2847 117),(R Z6929 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z482,(R Z4025 u78 78),(R Z7800 u111 111),Z482⟩,⟨(R Z1311 u30 30),(R Z4892 u78 78),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2182,Z6054,Z2182,Z2182⟩,⟨(R u57 Z3014 57),Z7074,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z657,(R Z4266 u102 102),Z657,Z657⟩,⟨(R u32 Z1557 32),(R (R (R Z5065 u45 45) u86 86) u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 Z2491 112),(R Z6481 u111 111),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3357,(R (R (R Z7256 u30 30) u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3619,Z7468,(R u4 (R u1 Z91 1) 4)⟩,⟨Z938,(R (R Z4634 u45 45) u109 109),Z938,Z938⟩,⟨(R u4 Z1831 4),(R Z5421 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2737 117),Z6818,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z328,Z3830,(R (R Z7681 u64 64) u128 128),Z328⟩,⟨Z1158,(R (R (R Z4801 u78 78) u91 91) u102 102),Z1158,Z1158⟩,⟨(R Z2052 u48 48),(R (R Z5753 u45 45) u109 109),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z2910 u128 128),Z6978,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z532,Z4088,(R (R Z7829 u64 64) u128 128),Z532⟩,⟨Z1336,(R (R Z4929 u45 45) u109 109),Z1336,Z1336⟩,⟨Z2215,(R (R Z6166 u64 64) u128 128),Z2215,Z2215⟩,⟨(R (R u124 Z3100 124) u128 128),Z7114,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z709,(R Z4327 u91 91),Z709,Z709⟩,⟨Z1573,(R (R (R Z5149 u45 45) u86 86) u109 109),Z1573,Z1573⟩,⟨Z2560,(R Z6592 u111 111),Z2560,Z2560⟩,⟨Z3417,Z7295,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3683,(R Z7527 u30 30),(R u68 Z162 68)⟩,⟨(R u4 Z986 4),Z4706,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1865,(R (R (R Z5484 u45 45) u91 91) u109 109),Z1865,Z1865⟩,⟨(R u53 Z2755 53),Z6851,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3876,(R (R (R Z7740 u30 30) u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1186,(R Z4825 u78 78),Z1186,Z1186⟩,⟨(R u121 Z2117 121),(R (R Z5795 u45 45) u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2934 121),Z7018,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4142 u86 86) u102 102),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1400 32),(R Z4998 u102 102),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2264 u48 48),(R Z6254 u30 30),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R Z3183 u30 30),(R Z7160 u111 111),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z725,Z4397,Z725,Z725⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5207,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2623,(R (R Z6698 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3456,(R (R Z7342 u64 64) u128 128),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3534,(R (R Z7397 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u32 Z766 32),Z4546,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1746,(R (R Z5277 u45 45) u109 109),Z1746,Z1746⟩,⟨Z2679,Z6755,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z207 65),Z3745,Z7601,(R u65 Z207 65)⟩,⟨(R u53 Z1036 53),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1950,(R Z5671 u102 102),Z1950,Z1950⟩,⟨(R u53 Z2819 53),Z6902,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3991 u78 78) u91 91),(R (R Z7775 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R Z4867 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2162,Z5981,Z2162,Z2162⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7059,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z625 u45 45),Z4218,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1498,(R (R Z5034 u45 45) u109 109),Z1498,Z1498⟩,⟨(R (R Z2370 u45 45) u48 48),(R Z6362 u30 30),(R (R Z2370 u45 45) u48 48),(R (R Z2370 u45 45) u48 48)⟩,⟨Z3319,(R (R Z7201 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,(R Z7445 u30 30),(R u65 Z34 65)⟩,⟨Z885,(R (R Z4589 u45 45) u109 109),Z885,Z885⟩,⟨Z1802,(R Z5359 u102 102),Z1802,Z1802⟩,⟨Z2715,Z6784,Z2715,Z2715⟩⟩,⟨⟨(R (R (R Z280 u78 78) u86 86) u102 102),Z3787,(R (R Z7659 u64 64) u128 128),(R (R (R Z280 u78 78) u86 86) u102 102)⟩,⟨Z1129,(R Z4785 u78 78),Z1129,Z1129⟩,⟨Z2016,Z5720,Z2016,Z2016⟩,⟨(R Z2880 u64 64),Z6940,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4032 u78 78),Z7806,(R Z491 u78 78)⟩,⟨Z1315,(R Z4897 u78 78),Z1315,Z1315⟩,⟨Z2186,Z6086,Z2186,Z2186⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R Z7081 u64 64) u128 128),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z665,Z4278,Z665,Z665⟩,⟨(R u32 Z1561 32),(R Z5087 u86 86),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R (R u112 (R Z2501 u111 111) 112) u128 128),(R (R Z6491 u64 64) u128 128),(R (R u112 (R Z2501 u111 111) 112) u128 128),(R (R u112 (R Z2501 u111 111) 112) u128 128)⟩,⟨Z3375,(R (R Z7271 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3637,(R Z7483 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z964 u91 91),(R (R Z4645 u45 45) u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1837 4),(R (R (R (R Z5446 u45 45) u91 91) u102 102) u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2742 117),Z6823,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z333,Z3835,(R (R Z7687 u64 64) u128 128),Z333⟩,⟨Z1164,(R (R (R (R Z4805 u45 45) u78 78) u91 91) u109 109),Z1164,Z1164⟩,⟨(R u112 Z2061 112),(R (R Z5763 u45 45) u109 109),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2917 57),(R Z6992 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4098,(R Z7837 u111 111),(R Z544 u91 91)⟩,⟨Z1340,(R (R Z4944 u45 45) u109 109),Z1340,Z1340⟩,⟨Z2224,Z6182,Z2224,Z2224⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z7129 u30 30),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z713,(R (R (R Z4339 u45 45) u91 91) u109 109),Z713,Z713⟩,⟨Z1599,(R Z5164 u86 86),Z1599,Z1599⟩,⟨Z2582,(R Z6618 u111 111),Z2582,Z2582⟩,⟨Z3424,Z7301,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3690,(R (R Z7545 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u68 Z999 68),Z4730,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1913 117),(R Z5522 u102 102),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2759 53),Z6859,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3880,(R (R (R Z7747 u30 30) u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R u32 Z1193 32),(R (R Z4844 u78 78) u102 102),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2131 u109 109),(R (R Z5823 u45 45) u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2939 121),(R (R Z7026 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4157 u45 45) u86 86) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5003,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 Z2269 112),(R Z6284 u111 111),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3206 u128 128),(R (R Z7169 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z734,Z4414,Z734,Z734⟩,⟨Z1659,(R (R (R Z5214 u45 45) u91 91) u109 109),Z1659,Z1659⟩,⟨Z2645,Z6713,Z2645,Z2645⟩,⟨Z3470,(R Z7358 u30 30),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,Z7411,(R u65 Z21 65)⟩,⟨(R u112 Z793 112),Z4556,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1762,(R (R Z5290 u45 45) u109 109),Z1762,Z1762⟩,⟨(R u124 Z2694 124),Z6767,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z214 65),Z3754,(R (R Z7617 u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R u117 Z1064 117),(R (R Z4758 u78 78) u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1984,(R (R (R Z5683 u45 45) u102 102) u109 109),Z1984,Z1984⟩,⟨(R u117 Z2833 117),Z6910,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4008 u78 78),(R (R Z7786 u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),(R Z4874 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2169,Z5994,Z2169,Z2169⟩,⟨(R u121 Z2980 121),(R Z7065 u111 111),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4230,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5050,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2418,Z6418,Z2418,Z2418⟩,⟨Z3333,Z7234,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3593,(R (R (R Z7452 u30 30) u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z899,Z4614,Z899,Z899⟩,⟨Z1815,Z5381,Z1815,Z1815⟩,⟨(R u53 Z2725 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z303,Z3799,Z7667,Z303⟩,⟨Z1146,(R Z4790 u78 78),Z1146,Z1146⟩,⟨Z2026,(R (R Z5730 u45 45) u109 109),Z2026,Z2026⟩,⟨Z2892,(R (R Z6958 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨Z505,(R Z4050 u86 86),Z7818,Z505⟩,⟨Z1320,(R (R Z4909 u86 86) u102 102),Z1320,Z1320⟩,⟨Z2194,Z6110,Z2194,Z2194⟩,⟨(R u124 Z3086 124),(R (R Z7094 u64 64) u128 128),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z675 u30 30),Z4291,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1565,(R (R (R Z5107 u45 45) u86 86) u109 109),Z1565,Z1565⟩,⟨(R (R u112 (R Z2505 u111 111) 112) u128 128),(R (R Z6530 u64 64) u128 128),(R (R u112 (R Z2505 u111 111) 112) u128 128),(R (R u112 (R Z2505 u111 111) 112) u128 128)⟩,⟨Z3382,(R (R Z7282 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3647,Z7490,(R u4 Z152 4)⟩,⟨(R Z969 u91 91),Z4674,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1853 68),(R Z5459 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2747 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3841,(R (R Z7711 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1176,(R (R Z4811 u78 78) u91 91),Z1176,Z1176⟩,⟨Z2066,Z5778,Z2066,Z2066⟩,⟨(R u57 Z2922 57),Z7005,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4114,(R (R Z7845 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1358,(R (R (R Z4958 u45 45) u91 91) u109 109),Z1358,Z1358⟩,⟨(R Z2236 u111 111),Z6206,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7136 u30 30) u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z717,(R Z4354 u91 91),Z717,Z717⟩,⟨(R Z1603 u96 96),(R (R (R Z5170 u45 45) u86 86) u109 109),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2602,(R Z6642 u111 111),Z2602,Z2602⟩,⟨Z3430,(R (R Z7306 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3707,(R (R (R Z7565 u64 64) u111 111) u128 128),(R u68 Z170 68)⟩,⟨(R u68 Z1008 68),(R (R Z4736 u78 78) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1931,(R (R Z5534 u45 45) u109 109),Z1931,Z1931⟩,⟨(R u53 Z2763 53),(R Z6871 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3884,(R (R (R Z7753 u30 30) u64 64) u128 128),(R u68 Z378 68)⟩,⟨(R u32 Z1202 32),(R Z4850 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2143,(R (R Z5830 u45 45) u109 109),Z2143,Z2143⟩,⟨(R u121 Z2944 121),(R (R Z7033 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4166 u86 86),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1471 u30 30),Z5010,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 Z2275 112),Z6302,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3211,(R Z7178 u30 30),Z3211,Z3211⟩⟩,⟨⟨Z742,(R (R (R Z4482 u45 45) u102 102) u109 109),Z742,Z742⟩,⟨(R u65 Z1694 65),(R Z5223 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z6732,Z2658,Z2658⟩,⟨Z3489,Z7363,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3503,(R Z7380 u111 111),(R u1 Z7 1)⟩,⟨(R Z754 u111 111),(R Z4506 u102 102),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1712,(R Z5257 u102 102),Z1712,Z1712⟩,⟨Z2663,Z6740,Z2663,Z2663⟩⟩,⟨⟨Z175,Z3721,Z7580,Z175⟩,⟨(R u68 Z1016 68),(R Z4745 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1940,(R (R Z5561 u45 45) u109 109),Z1940,Z1940⟩,⟨Z2806,(R (R (R Z6882 u64 64) u111 111) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z392 1),(R Z3976 u78 78),(R (R (R Z7762 u30 30) u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R (R Z1230 u86 86) u96 96),(R Z4858 u78 78),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2152,Z5856,Z2152,Z2152⟩,⟨(R u57 Z2953 57),Z7044,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z602,(R Z4188 u86 86),Z602,Z602⟩,⟨Z1476,(R (R Z5021 u45 45) u109 109),Z1476,Z1476⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z6338 u111 111),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3237,Z7190,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3569,Z7427,(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z4566,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,Z5306,Z1782,Z1782⟩,⟨(R u124 Z2703 124),Z6775,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z248,Z3776,Z7641,Z248⟩,⟨Z1088,(R (R Z4766 u78 78) u86 86),Z1088,Z1088⟩,⟨Z2001,Z5708,Z2001,Z2001⟩,⟨(R u117 Z2844 117),Z6920,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z462,(R (R (R Z4017 u45 45) u78 78) u109 109),(R (R (R Z7795 u64 64) u111 111) u128 128),Z462⟩,⟨Z1296,(R (R (R Z4881 u45 45) u78 78) u109 109),Z1296,Z1296⟩,⟨Z2178,Z6038,Z2178,Z2178⟩,⟨(R u57 Z3011 57),Z7071,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z653,Z4252,Z653,Z653⟩,⟨(R u32 Z1554 32),(R Z5059 u86 86),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2424 u45 45) u48 48),(R Z6454 u30 30),(R (R Z2424 u45 45) u48 48),(R (R Z2424 u45 45) u48 48)⟩,⟨Z3352,(R Z7252 u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3614,Z7462,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z916 u86 86),(R (R Z4630 u45 45) u109 109),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1825 4),(R (R Z5396 u45 45) u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2734 53),Z6806,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z322,Z3826,(R Z7675 u111 111),Z322⟩,⟨Z1155,(R Z4797 u78 78),Z1155,Z1155⟩,⟨Z2033,Z5746,Z2033,Z2033⟩,⟨(R Z2907 u128 128),Z6973,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z518,(R Z4076 u102 102),(R Z7824 u111 111),Z518⟩,⟨Z1330,Z4921,Z1330,Z1330⟩,⟨Z2208,Z6150,Z2208,Z2208⟩,⟨(R u124 Z3094 124),(R Z7108 u30 30),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z706,Z4312,Z706,Z706⟩,⟨Z1570,(R (R (R Z5140 u45 45) u86 86) u109 109),Z1570,Z1570⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z6566 u30 30) u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3412,(R (R Z7292 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3677,Z7514,(R u68 Z159 68)⟩,⟨(R u4 Z980 4),Z4692,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1862 68),(R Z5480 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2752 117),(R (R Z6845 u30 30) u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3873,(R Z7735 u30 30),(R u4 Z351 4)⟩,⟨Z1181,(R Z4820 u78 78),Z1181,Z1181⟩,⟨(R u57 Z2086 57),(R (R Z5791 u45 45) u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2930 121),(R Z7013 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4126 u86 86),(R (R (R Z7852 u64 64) u111 111) u128 128),(R u4 Z561 4)⟩,⟨(R u32 Z1395 32),(R Z4991 u102 102),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2241 u111 111),Z6236,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7151 u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z722,Z4382,Z722,Z722⟩,⟨(R u32 Z1623 32),(R Z5193 u91 91),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2610,(R Z6678 u111 111),Z2610,Z2610⟩,⟨Z3452,Z7334,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3530,(R Z7392 u111 111),(R u1 Z12 1)⟩,⟨Z758,(R (R Z4522 u45 45) u109 109),Z758,Z758⟩,⟨Z1734,Z5263,Z1734,Z1734⟩,⟨Z2672,(R Z6745 u111 111),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z192 1),Z3729,(R (R Z7594 u30 30) u111 111),(R u1 Z192 1)⟩,⟨(R u53 Z1030 53),(R Z4750 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1947,(R (R (R Z5655 u45 45) u102 102) u109 109),Z1947,Z1947⟩,⟨(R u53 Z2810 53),Z6897,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3986 u78 78),(R (R (R (R Z7767 u30 30) u64 64) u111 111) u128 128),(R u65 Z418 65)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z4863 u78 78),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2159,Z5958,Z2159,Z2159⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7052 u64 64) u128 128),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4206 u102 102),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1495,(R (R Z5030 u45 45) u109 109),Z1495,Z1495⟩,⟨Z2366,(R (R Z6348 u64 64) u128 128),Z2366,Z2366⟩,⟨(R (R Z3261 u111 111) u128 128),Z7197,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R (R Z7433 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z859,Z4582,Z859,Z859⟩,⟨Z1790,(R (R (R Z5319 u45 45) u91 91) u109 109),Z1790,Z1790⟩,⟨(R u124 Z2707 124),Z6780,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z254,Z3783,(R (R (R Z7651 u30 30) u64 64) u128 128),Z254⟩,⟨(R Z1100 u30 30),(R Z4779 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2009,Z5715,Z2009,Z2009⟩,⟨(R u117 Z2848 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4026 u78 78),Z7801,(R Z487 u78 78)⟩,⟨Z1312,(R Z4893 u78 78),Z1312,Z1312⟩,⟨Z2183,(R Z6062 u30 30),Z2183,Z2183⟩,⟨(R u57 Z3015 57),Z7076,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z659,Z4270,Z659,Z659⟩,⟨(R u32 Z1558 32),(R Z5072 u86 86),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u112 Z2493 112),Z6486,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3359,Z7261,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3620,Z7475,(R u4 (R u1 Z92 1) 4)⟩,⟨Z947,(R (R Z4636 u45 45) u109 109),Z947,Z947⟩,⟨(R u4 Z1833 4),(R (R (R Z5423 u45 45) u91 91) u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2738 117),(R Z6819 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z329,Z3831,(R Z7682 u111 111),Z329⟩,⟨Z1160,(R (R Z4802 u78 78) u91 91),Z1160,Z1160⟩,⟨Z2053,Z5755,Z2053,Z2053⟩,⟨(R Z2911 u128 128),(R Z6979 u111 111),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4089 u45 45) u109 109),(R (R (R Z7831 u64 64) u111 111) u128 128),(R Z540 u91 91)⟩,⟨Z1337,Z4933,Z1337,Z1337⟩,⟨Z2217,Z6170,Z2217,Z2217⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7117 u64 64) u128 128),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z710,(R Z4330 u91 91),Z710,Z710⟩,⟨Z1593,(R Z5156 u86 86),Z1593,Z1593⟩,⟨Z2575,Z6594,Z2575,Z2575⟩,⟨Z3418,(R Z7297 u30 30),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3684,(R (R Z7528 u30 30) u111 111),(R u68 Z163 68)⟩,⟨(R u4 Z987 4),Z4708,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1871,(R (R (R Z5486 u45 45) u91 91) u109 109),Z1871,Z1871⟩,⟨(R u53 Z2756 53),Z6852,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3877,(R Z7743 u30 30),(R u68 Z365 68)⟩,⟨(R u32 Z1187 32),(R (R Z4840 u78 78) u102 102),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 Z2119 121),Z5806,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2936 121),(R Z7019 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4146 u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1418 u60 60),(R Z5000 u102 102),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2266 u60 60),Z6260,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3203,(R (R Z7162 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z730,Z4398,Z730,Z730⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5208 u91 91),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2634,(R (R Z6700 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3458,(R Z7350 u111 111),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3536,Z7399,(R u1 Z16 1)⟩,⟨(R u32 Z770 32),Z4548,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1752,Z5281,Z1752,Z1752⟩,⟨(R Z2690 u60 60),Z6760,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u65 Z208 65),Z3749,(R (R Z7604 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u53 Z1038 53),(R (R Z4754 u78 78) u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1977,(R (R (R Z5672 u45 45) u102 102) u109 109),Z1977,Z1977⟩,⟨(R u53 Z2820 53),Z6904,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4002 u78 78) u102 102),(R Z7779 u111 111),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z4868 u45 45) u78 78) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2164,Z5983,Z2164,Z2164⟩,⟨(R u121 Z2977 121),Z7062,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z637,(R (R Z4221 u45 45) u109 109),Z637,Z637⟩,⟨Z1499,(R (R Z5035 u45 45) u109 109),Z1499,Z1499⟩,⟨(R (R Z2371 u45 45) u48 48),(R (R Z6398 u64 64) u128 128),(R (R Z2371 u45 45) u48 48),(R (R Z2371 u45 45) u48 48)⟩,⟨Z3323,(R (R Z7214 u64 64) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3586,(R Z7448 u30 30),Z35⟩,⟨Z887,(R (R Z4590 u45 45) u109 109),Z887,Z887⟩,⟨Z1808,(R (R Z5365 u45 45) u109 109),Z1808,Z1808⟩,⟨(R u53 Z2721 53),Z6787,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z281,Z3789,Z7661,Z281⟩,⟨Z1134,(R (R Z4787 u78 78) u102 102),Z1134,Z1134⟩,⟨Z2022,(R (R Z5726 u45 45) u109 109),Z2022,Z2022⟩,⟨(R Z2881 u64 64),Z6942,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4033 u78 78),(R (R Z7807 u64 64) u128 128),(R Z492 u78 78)⟩,⟨Z1316,(R Z4900 u78 78),Z1316,Z1316⟩,⟨Z2187,(R (R Z6098 u64 64) u128 128),Z2187,Z2187⟩,⟨(R u121 Z3036 121),Z7084,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z667,(R (R Z4281 u45 45) u109 109),Z667,Z667⟩,⟨(R u32 Z1562 32),(R (R Z5088 u86 86) u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 (R Z2502 u111 111) 112),(R (R Z6492 u64 64) u128 128),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3376,Z7272,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3641,(R (R Z7485 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z966,(R (R Z4646 u45 45) u109 109),Z966,Z966⟩,⟨(R u4 Z1838 4),(R (R Z5453 u91 91) u102 102),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2743 117),Z6825,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z334,Z3837,(R Z7688 u30 30),Z334⟩,⟨Z1169,(R (R Z4807 u78 78) u91 91),Z1169,Z1169⟩,⟨Z2062,(R (R Z5764 u45 45) u109 109),Z2062,Z2062⟩,⟨(R u57 Z2918 57),(R Z6997 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z545 u91 91),Z4102,(R (R Z7839 u64 64) u128 128),(R Z545 u91 91)⟩,⟨Z1346,Z4951,Z1346,Z1346⟩,⟨Z2225,Z6186,Z2225,Z2225⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7132 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z714,(R (R (R Z4340 u45 45) u91 91) u109 109),Z714,Z714⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R (R Z5166 u45 45) u86 86) u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2583,(R (R Z6626 u64 64) u128 128),Z2583,Z2583⟩,⟨Z3425,Z7302,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3691,(R (R Z7551 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R u68 Z1002 68),Z4732,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5523 u102 102),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u53 Z2760 53),(R Z6860 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3881,(R Z7749 u30 30),(R u68 Z372 68)⟩,⟨(R u32 Z1196 32),(R (R Z4845 u78 78) u102 102),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2136,(R (R Z5824 u45 45) u109 109),Z2136,Z2136⟩,⟨(R u121 Z2940 121),(R Z7028 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4158 u45 45) u86 86) u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1447,(R (R Z5004 u45 45) u109 109),Z1447,Z1447⟩,⟨(R u124 Z2271 124),(R (R Z6290 u64 64) u128 128),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R Z3207 u128 128),(R (R (R Z7171 u64 64) u111 111) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z736,Z4418,Z736,Z736⟩,⟨(R u1 Z1663 1),(R Z5217 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2647,Z6716,Z2647,Z2647⟩,⟨Z3471,(R (R Z7359 u30 30) u111 111),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3550,(R Z7413 u30 30),(R u65 Z22 65)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z4557 u45 45) u109 109),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1763 u102 102),(R (R Z5291 u45 45) u109 109),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2696,(R Z6769 u30 30),Z2696,Z2696⟩⟩,⟨⟨(R u65 Z218 65),Z3756,(R Z7620 u111 111),(R u65 Z218 65)⟩,⟨(R u117 Z1065 117),(R (R Z4759 u78 78) u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1986,(R (R (R Z5685 u45 45) u102 102) u109 109),Z1986,Z1986⟩,⟨(R u117 Z2834 117),Z6913,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z436,(R Z4010 u78 78),(R Z7788 u111 111),Z436⟩,⟨(R u121 Z1271 121),(R Z4875 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2171,Z6014,Z2171,Z2171⟩,⟨(R u121 Z2981 121),(R (R Z7067 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4234,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5052,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2419,Z6422,Z2419,Z2419⟩,⟨Z3337,(R (R Z7237 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3594,Z7457,(R u4 (R u1 Z39 1) 4)⟩,⟨Z905,Z4620,Z905,Z905⟩,⟨Z1816,(R (R Z5382 u45 45) u109 109),Z1816,Z1816⟩,⟨(R u53 Z2726 53),(R Z6796 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z306,Z3801,Z7669,Z306⟩,⟨Z1150,(R (R (R Z4791 u45 45) u78 78) u109 109),Z1150,Z1150⟩,⟨(R Z2027 u111 111),(R (R Z5731 u45 45) u109 109),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2897,Z6964,Z2897,Z2897⟩⟩,⟨⟨Z512,(R Z4052 u86 86),Z7819,Z512⟩,⟨Z1325,(R (R (R Z4913 u45 45) u86 86) u109 109),Z1325,Z1325⟩,⟨Z2196,Z6118,Z2196,Z2196⟩,⟨(R u124 Z3087 124),Z7095,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z676 u30 30),Z4294,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1566,(R Z5114 u86 86),Z1566,Z1566⟩,⟨(R (R u112 Z2506 112) u128 128),(R Z6534 u30 30),(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3384,(R (R Z7286 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3651,Z7492,(R u4 Z154 4)⟩,⟨Z970,Z4677,Z970,Z970⟩,⟨(R u68 Z1854 68),(R (R (R Z5465 u45 45) u91 91) u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2748 117),(R Z6839 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3854,(R (R Z7722 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1177,(R (R Z4812 u78 78) u91 91),Z1177,Z1177⟩,⟨(R u112 Z2073 112),Z5782,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2926 57),(R Z7006 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4116,(R (R (R Z7847 u64 64) u111 111) u128 128),(R u4 Z554 4)⟩,⟨Z1363,(R Z4965 u91 91),Z1363,Z1363⟩,⟨(R Z2237 u111 111),Z6214,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7141,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z718,(R Z4362 u91 91),Z718,Z718⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R (R Z5171 u45 45) u86 86) u109 109),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2605,(R (R Z6650 u64 64) u128 128),Z2605,Z2605⟩,⟨Z3441,(R Z7317 u111 111),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3710,Z7567,(R u68 Z171 68)⟩,⟨(R u68 Z1010 68),(R Z4737 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1933,(R (R Z5543 u45 45) u109 109),Z1933,Z1933⟩,⟨(R u117 Z2780 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3885,(R (R Z7756 u30 30) u111 111),(R u68 Z379 68)⟩,⟨Z1205,(R (R (R Z4851 u45 45) u78 78) u109 109),Z1205,Z1205⟩,⟨Z2145,(R (R Z5831 u45 45) u109 109),Z2145,Z2145⟩,⟨(R u121 Z2945 121),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4170 u86 86),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1472 u30 30),Z5011,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u124 Z2278 124),(R Z6310 u30 30),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3232 u64 64),Z7179,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z743,(R (R (R Z4483 u45 45) u102 102) u109 109),Z743,Z743⟩,⟨(R u65 Z1698 65),Z5226,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,Z6733,Z2659,Z2659⟩,⟨Z3491,Z7364,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,Z7384,(R u1 Z8 1)⟩,⟨(R Z755 u111 111),(R Z4512 u102 102),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1717,Z5258,Z1717,Z1717⟩,⟨Z2665,Z6742,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z176 1),Z3725,Z7586,(R u1 Z176 1)⟩,⟨Z1018,(R Z4746 u78 78),Z1018,Z1018⟩,⟨Z1942,(R (R Z5562 u45 45) u109 109),Z1942,Z1942⟩,⟨(R u53 Z2807 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3978 u78 78) u86 86),(R (R Z7763 u30 30) u111 111),(R u1 Z398 1)⟩,⟨(R Z1231 u86 86),(R Z4859 u78 78),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2154,Z5859,Z2154,Z2154⟩,⟨(R u57 Z2954 57),Z7046,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z605,Z4190,Z605,Z605⟩,⟨Z1479,Z5023,Z1479,Z1479⟩,⟨(R u124 (R u112 Z2287 112) 124),(R Z6340 u111 111),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨(R (R Z3258 u111 111) u128 128),Z7191,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3570,Z7428,(R u65 Z28 65)⟩,⟨(R u65 Z845 65),Z4567,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,Z5308,Z1787,Z1787⟩,⟨Z2704,(R Z6776 u111 111),Z2704,Z2704⟩⟩,⟨⟨Z249,Z3778,(R (R Z7642 u64 64) u128 128),Z249⟩,⟨Z1095,(R (R Z4767 u78 78) u86 86),Z1095,Z1095⟩,⟨Z2003,(R (R Z5709 u45 45) u109 109),Z2003,Z2003⟩,⟨(R u117 Z2845 117),Z6923,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z464,(R (R (R Z4018 u45 45) u78 78) u109 109),(R (R Z7796 u64 64) u128 128),Z464⟩,⟨Z1302,(R (R (R Z4882 u45 45) u78 78) u109 109),Z1302,Z1302⟩,⟨Z2180,Z6040,Z2180,Z2180⟩,⟨(R u57 Z3012 57),(R Z7072 u30 30),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z654,(R Z4254 u91 91),Z654,Z654⟩,⟨(R u32 Z1555 32),(R (R Z5061 u86 86) u102 102),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2425 u45 45) u48 48),Z6458,(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3353,(R Z7253 u30 30),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3615,(R Z7465 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨Z917,(R (R Z4632 u45 45) u109 109),Z917,Z917⟩,⟨(R u4 Z1827 4),Z5407,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2735 53),(R Z6808 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z323,Z3827,(R (R Z7677 u64 64) u128 128),Z323⟩,⟨Z1156,(R Z4798 u78 78),Z1156,Z1156⟩,⟨Z2036,Z5748,Z2036,Z2036⟩,⟨Z2908,Z6975,Z2908,Z2908⟩⟩,⟨⟨Z523,Z4080,(R (R Z7826 u64 64) u128 128),Z523⟩,⟨Z1331,(R Z4925 u102 102),Z1331,Z1331⟩,⟨Z2210,Z6154,Z2210,Z2210⟩,⟨(R u124 Z3098 124),Z7109,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z707,(R Z4314 u91 91),Z707,Z707⟩,⟨Z1571,(R Z5146 u86 86),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z6567 u30 30) u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3413,Z7293,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3679,Z7515,(R u68 Z160 68)⟩,⟨(R u4 Z982 4),Z4694,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1863 68),(R (R (R Z5482 u45 45) u91 91) u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2753,(R (R (R Z6847 u30 30) u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z352 4),Z3874,(R Z7737 u30 30),(R u4 Z352 4)⟩,⟨Z1182,(R Z4822 u78 78),Z1182,Z1182⟩,⟨(R u57 Z2093 57),(R (R Z5792 u45 45) u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2932 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4130 u86 86) u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1396,(R (R (R Z4994 u45 45) u102 102) u109 109),Z1396,Z1396⟩,⟨Z2242,Z6246,Z2242,Z2242⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7155 u111 111),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z723,(R (R Z4389 u45 45) u109 109),Z723,Z723⟩,⟨(R u32 (R Z1627 u30 30) 32),(R Z5196 u102 102),(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨Z2611,(R (R Z6686 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3454,Z7337,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3531,(R (R Z7394 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u32 Z761 32),Z4530,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1735,(R (R Z5269 u45 45) u109 109),Z1735,Z1735⟩,⟨Z2673,(R (R Z6747 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z202 65),Z3732,(R (R (R Z7596 u30 30) u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u53 Z1032 53),(R (R Z4751 u78 78) u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1948,(R Z5662 u102 102),Z1948,Z1948⟩,⟨(R u53 Z2817 53),(R Z6898 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3988 u78 78),(R (R (R Z7768 u30 30) u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1235,(R Z4864 u78 78),Z1235,Z1235⟩,⟨Z2160,Z5966,Z2160,Z2160⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7056,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R Z622 u45 45),Z4210,(R Z622 u45 45),(R Z622 u45 45)⟩,⟨Z1496,(R (R Z5031 u45 45) u109 109),Z1496,Z1496⟩,⟨Z2367,Z6350,Z2367,Z2367⟩,⟨(R Z3263 u111 111),Z7198,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3577,(R (R Z7443 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z864,Z4586,Z864,Z864⟩,⟨Z1796,Z5339,Z1796,Z1796⟩,⟨(R u124 Z2709 124),Z6781,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3784,Z7652,(R (R Z275 u78 78) u86 86)⟩,⟨(R Z1101 u30 30),(R Z4780 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2010,Z5716,Z2010,Z2010⟩,⟨Z2859,Z6934,Z2859,Z2859⟩⟩,⟨⟨(R Z488 u78 78),(R Z4030 u78 78),(R (R Z7802 u64 64) u128 128),(R Z488 u78 78)⟩,⟨(R Z1313 u30 30),(R Z4894 u78 78),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2184,Z6068,Z2184,Z2184⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7077,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z661,Z4274,Z661,Z661⟩,⟨(R u32 Z1559 32),(R (R Z5076 u86 86) u102 102),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u112 Z2495 112),(R (R Z6489 u64 64) u128 128),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3372,(R Z7262 u111 111),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3633,(R Z7476 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨Z950,(R (R Z4641 u45 45) u109 109),Z950,Z950⟩,⟨(R u4 Z1834 4),(R Z5429 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2740 117),Z6820,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z330,Z3832,(R (R Z7684 u64 64) u128 128),Z330⟩,⟨Z1161,(R (R Z4803 u78 78) u91 91),Z1161,Z1161⟩,⟨(R Z2055 u48 48),Z5760,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2914 57),(R (R Z6981 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z541,(R (R Z4090 u45 45) u109 109),(R Z7834 u111 111),Z541⟩,⟨Z1338,(R Z4937 u91 91),Z1338,Z1338⟩,⟨Z2219,Z6172,Z2219,Z2219⟩,⟨(R u124 Z3102 124),(R (R Z7127 u64 64) u128 128),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z711,(R (R (R Z4337 u45 45) u91 91) u109 109),Z711,Z711⟩,⟨Z1594,(R (R (R Z5157 u45 45) u86 86) u109 109),Z1594,Z1594⟩,⟨Z2576,(R (R Z6598 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3420,Z7298,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3686,(R (R (R Z7530 u30 30) u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u4 Z989 4),Z4714,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1874 53),(R (R (R Z5487 u45 45) u91 91) u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2757 53),(R Z6853 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3878,(R Z7744 u30 30),(R u68 Z366 68)⟩,⟨(R u32 Z1190 32),(R (R (R (R Z4841 u45 45) u78 78) u102 102) u109 109),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u121 Z2123 121),Z5810,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2937 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4150 u86 86),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u124 Z1435 124),(R Z5001 u102 102),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2267 u48 48) u60 60),Z6278,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3204,(R (R Z7166 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z732,Z4402,Z732,Z732⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5210 u91 91) u102 102),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2635,(R (R (R Z6706 u64 64) u111 111) u128 128),Z2635,Z2635⟩,⟨Z3464,(R (R Z7352 u64 64) u128 128),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3538,Z7402,(R u1 Z18 1)⟩,⟨(R Z780 u48 48),Z4552,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R Z1760 u102 102),(R (R Z5287 u45 45) u109 109),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2692 u60 60),(R (R Z6763 u64 64) u128 128),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u65 Z212 65),Z3750,(R (R Z7611 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u53 Z1041 53),(R (R (R Z4756 u78 78) u86 86) u102 102),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1981,(R (R (R Z5681 u45 45) u102 102) u109 109),Z1981,Z1981⟩,⟨(R u53 Z2821 53),Z6905,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4004 u78 78) u102 102),(R (R Z7781 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R u57 Z1254 57),(R Z4870 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2166,Z5986,Z2166,Z2166⟩,⟨(R u121 Z2978 121),Z7063,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z639,(R (R Z4222 u45 45) u109 109),Z639,Z639⟩,⟨Z1533,Z5046,Z1533,Z1533⟩,⟨(R u112 Z2386 112),Z6402,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3325,(R (R Z7226 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3589,(R Z7449 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨Z888,(R (R Z4592 u45 45) u109 109),Z888,Z888⟩,⟨Z1813,Z5373,Z1813,Z1813⟩,⟨(R u53 Z2722 53),Z6788,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z301,Z3792,Z7663,Z301⟩,⟨Z1135,(R Z4788 u78 78),Z1135,Z1135⟩,⟨(R Z2024 u111 111),(R (R Z5727 u45 45) u109 109),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2883 u64 64),(R Z6943 u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z493,(R Z4042 u78 78),(R (R Z7814 u64 64) u128 128),Z493⟩,⟨Z1317,(R Z4903 u78 78),Z1317,Z1317⟩,⟨Z2188,(R (R Z6100 u64 64) u128 128),Z2188,Z2188⟩,⟨(R u121 Z3037 121),Z7086,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z670,(R (R Z4282 u45 45) u109 109),Z670,Z670⟩,⟨(R u32 Z1563 32),(R (R (R (R Z5094 u45 45) u86 86) u91 91) u109 109),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),(R Z6494 u30 30),(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,⟨Z3378,(R Z7275 u111 111),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3642,(R (R (R Z7487 u64 64) u111 111) u128 128),(R u4 Z145 4)⟩,⟨(R Z967 u91 91),(R (R Z4647 u45 45) u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1848 68),(R Z5454 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2744 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3839,(R (R (R Z7696 u30 30) u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1172,(R (R Z4808 u78 78) u91 91),Z1172,Z1172⟩,⟨(R u112 Z2064 112),(R (R Z5766 u45 45) u109 109),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2920 57),(R (R Z6998 u30 30) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z546,Z4104,(R (R (R Z7841 u64 64) u111 111) u128 128),Z546⟩,⟨Z1347,(R Z4952 u91 91),Z1347,Z1347⟩,⟨Z2230,(R Z6194 u30 30),Z2230,Z2230⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7133 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z715,(R Z4346 u91 91),Z715,Z715⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R Z5167 u45 45) u86 86) u109 109),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2585,Z6634,Z2585,Z2585⟩,⟨Z3427,Z7303,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3692,(R Z7561 u111 111),(R u68 Z168 68)⟩,⟨(R u68 Z1004 68),(R Z4734 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1925,(R (R (R Z5524 u45 45) u102 102) u109 109),Z1925,Z1925⟩,⟨(R u53 Z2761 53),(R (R Z6862 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3882,(R Z7750 u30 30),(R u68 Z373 68)⟩,⟨(R u32 Z1197 32),(R (R Z4848 u78 78) u102 102),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2138,(R (R Z5827 u45 45) u109 109),Z2138,Z2138⟩,⟨(R u121 Z2942 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4159 u45 45) u86 86) u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1469 u30 30),Z5006,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 Z2273 112),Z6294,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3208 u128 128),(R (R Z7172 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z737,(R Z4474 u102 102),Z737,Z737⟩,⟨(R u65 Z1689 65),(R Z5218 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2648,Z6719,Z2648,Z2648⟩,⟨Z3472,(R (R (R Z7361 u30 30) u64 64) u128 128),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,(R (R Z7422 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z811,(R (R Z4558 u45 45) u109 109),Z811,Z811⟩,⟨(R Z1764 u102 102),Z5302,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u124 Z2697 124),Z6770,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u65 Z219 65),Z3757,(R Z7627 u111 111),(R u65 Z219 65)⟩,⟨(R u117 Z1067 117),(R (R (R (R Z4760 u45 45) u78 78) u86 86) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1988,(R (R (R Z5686 u45 45) u102 102) u109 109),Z1988,Z1988⟩,⟨(R u117 Z2835 117),(R Z6914 u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z440,(R Z4013 u78 78),(R (R Z7790 u64 64) u128 128),Z440⟩,⟨(R u121 Z1279 121),(R (R (R Z4877 u45 45) u78 78) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2173,(R Z6018 u111 111),Z2173,Z2173⟩,⟨(R u121 Z2982 121),Z7068,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4238,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),Z5053,(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2420,Z6430,Z2420,Z2420⟩,⟨Z3339,(R (R Z7247 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3595,(R Z7458 u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z911 u86 86),(R (R Z4625 u45 45) u109 109),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1817,(R (R Z5392 u45 45) u109 109),Z1817,Z1817⟩,⟨(R u53 Z2728 53),Z6797,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z310,Z3803,(R Z7670 u111 111),Z310⟩,⟨Z1151,(R Z4793 u78 78),Z1151,Z1151⟩,⟨(R Z2028 u111 111),Z5738,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2898,Z6967,Z2898,Z2898⟩⟩,⟨⟨Z514,Z4054,(R Z7820 u111 111),Z514⟩,⟨Z1326,(R Z4917 u86 86),Z1326,Z1326⟩,⟨Z2198,(R Z6130 u30 30),Z2198,Z2198⟩,⟨(R u124 Z3088 124),(R Z7097 u30 30),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z677 u30 30),Z4298,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1567,(R (R Z5127 u86 86) u102 102),Z1567,Z1567⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6554 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3385,(R Z7287 u111 111),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3671,(R (R Z7500 u64 64) u128 128),(R u4 Z156 4)⟩,⟨(R u4 Z973 4),Z4678,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1857 68),(R Z5472 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2749 117),(R Z6840 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3861,(R (R (R Z7731 u64 64) u111 111) u128 128),(R u4 Z345 4)⟩,⟨Z1178,(R Z4815 u78 78),Z1178,Z1178⟩,⟨(R u112 Z2076 112),Z5785,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2927 57),(R (R Z7008 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4122 u86 86),(R Z7849 u111 111),(R u4 Z555 4)⟩,⟨Z1364,Z4968,Z1364,Z1364⟩,⟨(R Z2238 u111 111),Z6218,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7142 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z719,(R Z4366 u91 91),Z719,Z719⟩,⟨(R u32 Z1611 32),(R Z5182 u86 86),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2607,Z6654,Z2607,Z2607⟩,⟨Z3443,(R (R Z7331 u64 64) u128 128),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3712,Z7574,(R u68 Z172 68)⟩,⟨(R u68 Z1012 68),(R Z4740 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1935,Z5550,Z1935,Z1935⟩,⟨(R u117 Z2781 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z384,Z3886,(R (R (R Z7758 u30 30) u64 64) u128 128),Z384⟩,⟨Z1215,(R Z4854 u78 78),Z1215,Z1215⟩,⟨Z2147,(R (R Z5833 u45 45) u109 109),Z2147,Z2147⟩,⟨Z2946,(R (R Z7036 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z592 68),(R Z4174 u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1473,Z5012,Z1473,Z1473⟩,⟨(R u112 Z2279 112),Z6314,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3233 u64 64),Z7181,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z745,(R Z4489 u102 102),Z745,Z745⟩,⟨(R u65 Z1700 65),(R (R Z5227 u45 45) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2660,Z6736,Z2660,Z2660⟩,⟨Z3493,Z7365,Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32400 ok32400)
