import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s32553 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277113) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 1144040758250029158) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028805) (lf 1022398488803180558) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404901) (lf 90170288537626) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1646737) (lf 3408231) (lf 1646737) (lf 1646737)) (node (lf 26941189316623) (lf 131953878499386) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396716473473078722576) (lf 15235022880) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175194319) (lf 114361021104176) (lf 16175194319) (lf 16175194319))) (node (node (lf 1543675923) (lf 13825531982) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447603) (lf 1135001672419590188) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798002144061571270) (lf 1044959921408114758) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16443547829)) (node (node (lf 14966595739) (lf 98964972961844) (lf 14966595739) (lf 14966595739)) (node (lf 12685107373) (lf 1008919572671840334) (lf 12685107373) (lf 12685107373)) (node (lf 12986944728738332016672) (lf 8560036925811680657422) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3227913))) (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 11879653541) (lf 125355869110316) (lf 11879653541) (lf 11879653541)) (node (lf 6107521091) (lf 1022407285298987028) (lf 6107521091) (lf 6107521091)) (node (lf 909355) (lf 108862389141536) (lf 909355) (lf 909355))) (node (node (lf 11476787339) (lf 3359091) (lf 11476787339) (lf 11476787339)) (node (lf 1071953480082866318) (lf 126458199326806) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1728595) (lf 1022420480646676518) (lf 1728595) (lf 1728595)) (node (lf 132507192074417) (lf 118759872987196) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1243006692703223812) (lf 16107233392) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9002857885867424645268) (lf 8412724199592309817390) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384969) (lf 6051171644292049518604) (lf 14564384969) (lf 14564384969)) (lf 139654554501334)) (node (node (lf 1297089471455625232) (lf 1080966174076698682) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685090977) (lf 8412724221582542372950) (lf 12685090977) (lf 12685090977)) (node (lf 1876195) (lf 8560181040999756775438) (lf 1876195) (lf 1876195)) (lf 3227925))) (node (node (node (lf 1351813) (lf 3227987) (lf 1351813) (lf 1351813)) (node (lf 11611234443) (lf 11677925422) (lf 11611234443) (lf 11611234443)) (node (lf 129756332376204) (lf 1022420479572934678) (lf 129756332376204) (lf 129756332376204)) (node (lf 1663147) (lf 101166076067876) (lf 1663147) (lf 1663147))) (node (node (lf 9961593089371192508422) (lf 3416479) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11879686313) (lf 138553498501216) (lf 11879686313) (lf 11879686313)) (node (lf 16443285653) (lf 15235153968) (lf 16443285653) (lf 16443285653)) (node (lf 974931) (lf 122059750096976) (lf 974931) (lf 974931))) (node (node (lf 2214797335) (lf 837764097616855084) (lf 2214797335) (lf 2214797335)) (node (lf 11511025036863824265240) (lf 9298167918430513791028) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690034775) (lf 8560036924712169029644) (lf 53332690034775) (lf 53332690034775)) (lf 14020088513050675347516)) (node (node (lf 8338730055520019054755) (lf 1026938371710943318) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 8486529217773582450784) (lf 1613893) (lf 1613893)) (node (lf 9003056068993060733092) (lf 6789194534027151147028) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3244321))) (node (node (node (lf 204817) (lf 3195229) (lf 204817) (lf 204817)) (node (lf 97318390292645) (lf 13825065014) (lf 97318390292645) (lf 97318390292645)) (node (lf 131406606508239) (lf 1022425977399590938) (lf 131406606508239) (lf 131406606508239)) (node (lf 2072813) (lf 11140579366) (lf 2072813) (lf 2072813))) (node (node (lf 3288473613) (lf 11543830572) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 139654889193596) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 1044959920737026108) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056371)) (node (node (lf 12416458905) (lf 1080959577006932014) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124557991190806554) (lf 8265069188806141919290) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114603743) (lf 122055186694156) (lf 17114603743) (lf 17114603743)) (lf 140204511772910)) (node (node (lf 8412526040113757855876) (lf 1080987064797626464) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023060679) (lf 1022399588180606988) (lf 127008023060679) (lf 127008023060679)) (node (lf 8781695141208057757862) (lf 87970996813846) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3522861)))) (node (node (node (node (lf 155659) (lf 3440955) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 139646903238776) (lf 3825541159) (lf 3825541159)) (node (lf 13490512069) (lf 1022408384407977998) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388489) (lf 114359544709146) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7379454317793767374980) (lf 3211625) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122169870) (lf 117661569302606) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448465) (lf 1022418281489170468) (lf 14027448465) (lf 14027448465)) (node (lf 16040911023) (lf 103366441533496) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 737287) (lf 10134659219) (lf 10134659219)) (node (lf 103915996995733) (lf 9298194935630231552044) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061472918) (lf 1022439175163199568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8121147495)) (node (node (lf 10403111055) (lf 1144013270325116980) (lf 10403111055) (lf 10403111055)) (node (lf 12685058221) (lf 8855446074954330406990) (lf 12685058221) (lf 12685058221)) (node (lf 123709622460577) (lf 96766553096206) (lf 123709622460577) (lf 123709622460577)) (lf 3178765))) (node (node (node (lf 1597579) (lf 3227975) (lf 1597579) (lf 1597579)) (node (lf 15637815465) (lf 138550008840236) (lf 15637815465) (lf 15637815465)) (node (lf 13893198019) (lf 1022425976996937748) (lf 13893198019) (lf 13893198019)) (node (lf 1941731) (lf 8191327234213792120864) (lf 1941731) (lf 1941731))) (node (node (lf 7453250302387237781643) (lf 3506547) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688749) (lf 139652339056726) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107586579) (lf 1022435873809694758) (lf 6107586579) (lf 6107586579)) (node (lf 132507057660081) (lf 972891874627551294) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12147925139) (lf 16912523388) (lf 12147925139) (lf 12147925139)) (node (lf 65424767508503) (lf 9298185929530488422446) (lf 65424767508503) (lf 65424767508503)) (node (lf 1008925627905540248) (lf 78074720927756) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 13872496543863466033208)) (node (node (lf 1297089471455625232) (lf 1144016568860000314) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12617973936) (lf 9371981935014948159574) (lf 12617973936) (lf 12617973936)) (node (lf 1876069) (lf 122055320911886) (lf 1876069) (lf 1876069)) (lf 3162391))) (node (node (node (lf 188423) (lf 3490135) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 102266661453876) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784587) (lf 1022435872735952918) (lf 52232238784587) (lf 52232238784587)) (node (lf 8389533805) (lf 11006361636) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892722831) (lf 3539325) (lf 13892722831) (lf 13892722831)) (node (lf 16174686377) (lf 15301804132) (lf 16174686377) (lf 16174686377)) (node (lf 1098997070428668052) (lf 124806918291512) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 111830139851395718072385586) (lf 127558247841886) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825410069) (lf 1080958477495304236) (lf 3825410069) (lf 3825410069)) (node (lf 12416622745) (lf 8855473082258443518004) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701911) (lf 7231952416195958210572) (lf 69825498701911) (lf 69825498701911)) (lf 139105000063164)) (node (node (lf 88255274378863047984037892) (lf 1144031962022789206) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 8855473106447699329120) (lf 1614019) (lf 1614019)) (node (lf 108203214782563847118798918) (lf 101165002326036) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195173))) (node (node (node (lf 598057) (lf 3244383) (lf 598057) (lf 598057)) (node (lf 97318390243469) (lf 15301640246) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439662223) (lf 1044959918455324698) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584211047) (lf 127554489745446) (lf 7584211047) (lf 7584211047))) (node (node (lf 5436219409) (lf 12080685108) (lf 5436219409) (lf 5436219409)) (node (lf 31339638579237) (lf 9371729710346070769708) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748119) (lf 124808529051710) (lf 119311441748119) (lf 119311441748119)) (lf 9224480056518695862450)) (node (node (lf 1269787) (lf 1144009971924451374) (lf 1269787) (lf 1269787)) (node (lf 1126003273486450858) (lf 8855446063959214129210) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1144037465621446862) (lf 81373390077966) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3162371)) (node (node (lf 30239724199971) (lf 1035953267681312868) (lf 30239724199971) (lf 30239724199971)) (node (lf 7896134315035445444742) (lf 1022408384273760268) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243941) (lf 96767089967126) (lf 62129454243941) (lf 62129454243941)) (lf 3178801)))) (node (node (node (node (lf 548883) (lf 3309885) (lf 548883) (lf 548883)) (node (lf 7046766629) (lf 95669054717996) (lf 7046766629) (lf 7046766629)) (node (lf 14027399365) (lf 1022435872199081998) (lf 14027399365) (lf 14027399365)) (node (lf 8855486620552901755048) (lf 7674638256163890004000) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1812062219) (lf 3441003) (lf 1812062219) (lf 1812062219)) (node (lf 97318524477583) (lf 126457662455886) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101206729) (lf 1022425978070679588) (lf 15101206729) (lf 15101206729)) (node (lf 1974385) (lf 114361557975096) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 15301640197) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 927837186790375470) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769431) (lf 1044959922616074328) (lf 66526963769431) (lf 66526963769431)) (lf 8523800663)) (node (node (lf 87971266216078) (lf 126452763508790) (lf 87971266216078) (lf 87971266216078)) (node (lf 1135011022429913260) (lf 9371981930616901648462) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 123709957996704) (lf 7674692289463813898254) (lf 123709957996704) (lf 123709957996704)) (lf 3326221))) (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 102266258800686) (lf 3154485291) (lf 3154485291)) (node (lf 13624713357) (lf 1044959918052671508) (lf 13624713357) (lf 13624713357)) (node (lf 1958115) (lf 8560036937906308562980) (lf 1958115) (lf 1958115))) (node (node (lf 1206988890464952324) (lf 3408249) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 11215841098488869093392) (lf 16107044954) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728659) (lf 1022418282294476848) (lf 1728659) (lf 1728659)) (node (lf 8892402629997261095088) (lf 15570108478) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10256632912558071889926) (lf 17046741118) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93696104730989123407855638) (lf 9298239972726016966702) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6107586587) (lf 84671790792716) (lf 6107586587) (lf 6107586587)) (lf 1040507)) (node (node (lf 15100813457) (lf 1008919575289135182) (lf 15100813457) (lf 15100813457)) (node (lf 103366442483872) (lf 1080987063388209242) (lf 103366442483872) (lf 103366442483872)) (node (lf 107598678076773038304280644) (lf 82473304375316) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293463))) (node (node (node (lf 1237127) (lf 3277145) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 123157382692916) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232238784527) (lf 16845553686) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389500973) (lf 6789194543922755797030) (lf 8389500973) (lf 8389500973))) (node (node (lf 13892968591) (lf 3441023) (lf 13892968591) (lf 13892968591)) (node (lf 3691421747) (lf 15436021862) (lf 3691421747) (lf 3691421747)) (node (lf 48934106587207) (lf 1022439173552586808) (lf 48934106587207) (lf 48934106587207)) (lf 2007251)) (node (node (lf 5973155865) (lf 810743599498428462) (lf 5973155865) (lf 5973155865)) (node (lf 34638710399003) (lf 1008908577555300406) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825364451407) (lf 103363488743436) (lf 69825364451407) (lf 69825364451407)) (lf 69826438225983)) (node (node (lf 125906229436579) (lf 126452897726554) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369576645) (lf 9372026978707803340900) (lf 15369576645) (lf 15369576645)) (node (lf 131407277777063) (lf 999880487445446676) (lf 131407277777063) (lf 131407277777063)) (lf 3162407))) (node (node (node (lf 1384583) (lf 3375457) (lf 1384583) (lf 1384583)) (node (lf 6936768500368374268044) (lf 16912449590) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297806) (lf 1022420480244023328) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735143) (lf 8560118009296671146032) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940559) (lf 1089590) (lf 14026940559) (lf 14026940559)) (node (lf 31339638464533) (lf 1144008871808253996) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415303) (lf 1859646) (lf 135804250415303) (lf 135804250415303)) (lf 8121131061)) (node (node (lf 1270064574753816586) (lf 98964972716084) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1126002723126591642) (lf 963883575995449422) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510338081) (lf 6936696425724523053070) (lf 6510338081) (lf 6510338081)) (lf 3293443)) (node (node (lf 88859811120682653817520134) (lf 1135032459349426276) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489704943750) (lf 124803965501452) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500754985) (lf 103364159832086) (lf 66527500754985) (lf 66527500754985)) (lf 3424565)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 11342766245) (lf 113261241024556) (lf 11342766245) (lf 11342766245)) (node (lf 15638077641) (lf 16845488142) (lf 15638077641) (lf 15638077641)) (node (lf 909421) (lf 103364830920736) (lf 909421) (lf 909421))) (node (node (lf 10403029131) (lf 3408241) (lf 10403029131) (lf 10403029131)) (node (lf 131403384938639) (lf 139651802185806) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948497) (lf 1044959919126413348) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488510795824) (lf 12616974396) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161240211) (lf 15435874311) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 9298122879135705120814) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900403601495359512) (lf 15235530846) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 7986667575)) (node (node (lf 122056529330318) (lf 138547391594550) (lf 122056529330318) (lf 122056529330318)) (node (lf 69823216672815) (lf 1080981565830021206) (lf 69823216672815) (lf 69823216672815)) (node (lf 827491) (lf 972855590743687182) (lf 827491) (lf 827491)) (lf 3260687))) (node (node (node (lf 303109) (lf 3244369) (lf 303109) (lf 303109)) (node (lf 3154468875) (lf 123156980039726) (lf 3154468875) (lf 3154468875)) (node (lf 15906414733) (lf 1022407285433204758) (lf 15906414733) (lf 15906414733)) (node (lf 1859787) (lf 8560081973902582349860) (lf 1859787) (lf 1859787))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 132503030849709) (lf 125359358771296) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564352149) (lf 1022435874480783408) (lf 14564352149) (lf 14564352149)) (node (lf 974965) (lf 118760544075846) (lf 974965) (lf 974965))) (node (node (lf 14429642899) (lf 783720902222528556) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136309) (lf 8486430114392524308532) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389402715) (lf 7674566187574735667212) (lf 8389402715) (lf 8389402715)) (lf 2089211)) (node (node (lf 11476967587) (lf 113257751363591) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 1135033558256894042) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 6493992585651732906004) (lf 128108474179749) (lf 128108474179749)) (lf 3244315))) (node (node (node (lf 204807) (lf 3440987) (lf 204807) (lf 204807)) (node (lf 33538124849165) (lf 12080578612) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609573945547) (lf 1022413882771505178) (lf 122609573945547) (lf 122609573945547)) (node (lf 16175177901) (lf 8560118003799113007142) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731791) (lf 1089543) (lf 2214731791) (lf 2214731791)) (node (lf 12550840499) (lf 138554572243056) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 1022425979681292348) (lf 48934106488855) (lf 48934106488855)) (lf 2023635)) (node (node (lf 14563877015) (lf 927837189676056622) (lf 14563877015) (lf 14563877015)) (node (lf 34638576050203) (lf 1080987063388209206) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862871) (lf 8560181039900245147660) (lf 140202833862871) (lf 140202833862871)) (lf 14093884496544365527102)) (node (node (lf 6641602578041397330052) (lf 139646903238746) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98530627489893313900199942) (lf 1144040757646000230) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 114359142055956) (lf 131407143297191) (lf 131407143297191)) (lf 3309863))) (node (node (node (lf 1384581) (lf 3391845) (lf 1384581) (lf 1384581)) (node (lf 8707709974640019669132) (lf 12482986042) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412361) (lf 1022435873407041568) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523735087) (lf 103365904662576) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879587985) (lf 12483338298) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025198314593337380) (lf 8486466138791496826924) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211661586583) (lf 16845930564) (lf 118211661586583) (lf 118211661586583)) (lf 16980549861)) (node (node (lf 12550627467) (lf 1026919680147488820) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860077) (lf 8855401038958056620110) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510288977) (lf 6936714440123032567822) (lf 6510288977) (lf 6510288977)) (lf 3547567)) (node (node (lf 783718705347707014) (lf 126452763656294) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973286983) (lf 1022439170599796748) (lf 5973286983) (lf 5973286983)) (node (lf 66527500738601) (lf 114359276273686) (lf 66527500738601) (lf 66527500738601)) (lf 3522871))))) (node (node (node (node (node (lf 90119) (lf 3309881) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 1135039056419192944) (lf 1384489) (lf 1384489)) (node (lf 5973352521) (lf 1022399588314824718) (lf 5973352521) (lf 5973352521)) (node (lf 128108608659657) (lf 96767358402586) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1384601) (lf 3424615) (lf 1384601) (lf 1384601)) (node (lf 34637904994319) (lf 12483231802) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448521) (lf 16845635616) (lf 14027448521) (lf 14027448521)) (node (lf 16175194287) (lf 118759067680816) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812111379) (lf 14362402902) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740197) (lf 8486511174787770613804) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191327264458147414166) (lf 15235334214) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2007221)) (node (node (lf 10805764239) (lf 98964099989511) (lf 10805764239) (lf 10805764239)) (node (lf 16980091067) (lf 1080977167783510094) (lf 16980091067) (lf 16980091067)) (node (lf 123710025179345) (lf 91268994875406) (lf 123710025179345) (lf 123710025179345)) (lf 3260681))) (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 12416524453) (lf 126455380754476) (lf 12416524453) (lf 12416524453)) (node (lf 1695947) (lf 1022408384810631188) (lf 1695947) (lf 1695947)) (node (lf 811051) (lf 7969930276531855818784) (lf 811051) (lf 811051))) (node (node (lf 13624270987) (lf 3391859) (lf 13624270987) (lf 13624270987)) (node (lf 1071953480082833550) (lf 131955757547606) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6107619411) (lf 124805710331942) (lf 6107619411) (lf 6107619411)) (node (lf 132507191877809) (lf 122058407919676) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182836929063844724740) (lf 1089656) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930791) (lf 8486511175887282241582) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384921) (lf 6493893502061884063756) (lf 14564384921) (lf 14564384921)) (lf 66527500640313)) (node (node (lf 158336117121048) (lf 102263507845178) (lf 158336117121048) (lf 158336117121048)) (node (lf 12685025441) (lf 8855446079352376918102) (lf 12685025441) (lf 12685025441)) (node (lf 1892579) (lf 108861181181966) (lf 1892579) (lf 1892579)) (lf 3277077))) (node (node (node (lf 1613957) (lf 3408215) (lf 1613957) (lf 1613957)) (node (lf 11745452195) (lf 138550143057966) (lf 11745452195) (lf 11745452195)) (node (lf 129755929673868) (lf 124804636590102) (lf 129755929673868) (lf 129755929673868)) (node (lf 9224444023323630321834) (lf 8191201135623248773156) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81605370723237347941498886) (lf 3441021) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 132503030833321) (lf 139653010145376) (lf 132503030833321) (lf 132503030833321)) (node (lf 134154915823812) (lf 11812167728) (lf 134154915823812) (lf 134154915823812)) (node (lf 974899) (lf 127557308317776) (lf 974899) (lf 974899))) (node (node (lf 3825410071) (lf 94566926204972) (lf 3825410071) (lf 3825410071)) (node (lf 11511308765289750265880) (lf 8486529193584326639668) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332690034767) (lf 6789194529629104635916) (lf 53332690034767) (lf 53332690034767)) (lf 139105000128748)) (node (node (lf 1351717) (lf 1080981567239487574) (lf 1351717) (lf 1351717)) (node (lf 1459205866317692932) (lf 8855464099248444571744) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 9003074083391570215076) (lf 6936768486617095995412) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277089))) (node (node (node (lf 335889) (lf 3244381) (lf 335889) (lf 335889)) (node (lf 97318390292621) (lf 14362001462) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609573945487) (lf 1022431474957811738) (lf 122609573945487) (lf 122609573945487)) (node (lf 16980484269) (lf 114360350015526) (lf 16980484269) (lf 16980484269))) (node (node (lf 5435957261) (lf 11678031918) (lf 5435957261) (lf 5435957261)) (node (lf 837768498751226002) (lf 783720896786710572) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 103367511432038389123694614) (lf 12617277500) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1859795)) (node (node (lf 14563942553) (lf 95666438078510) (lf 14563942553) (lf 14563942553)) (node (lf 103916399648939) (lf 8265105217603160948794) (lf 103916399648939) (lf 103916399648939)) (node (lf 14967038159) (lf 127552744914956) (lf 14967038159) (lf 14967038159)) (lf 140204511772894)) (node (node (lf 1368103) (lf 1135030260326170720) (lf 1368103) (lf 1368103)) (node (lf 118211393151171) (lf 1022401787203895308) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076843046387410583718) (lf 90170020102166) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3440943)))) (node (node (node (node (lf 286731) (lf 3473723) (lf 286731) (lf 286731)) (node (lf 7046766631) (lf 139646433427463) (lf 7046766631) (lf 7046766631)) (node (lf 14027399367) (lf 1022418280012775438) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388457) (lf 122056126218266) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1138699) (lf 3260777) (lf 1138699) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 13825163342) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132505178595529) (lf 1022420480512458788) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718415) (lf 936849882932035640) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403094675) (lf 1106010) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 1008901980485500974) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 1044959922079203408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8121147479)) (node (node (lf 14966546583) (lf 102263507337270) (lf 14966546583) (lf 14966546583)) (node (lf 16980091061) (lf 9298167932724164952142) (lf 16980091061) (lf 16980091061)) (node (lf 123709958062288) (lf 8191183109130111352846) (lf 123709958062288) (lf 123709958062288)) (lf 3195149))) (node (node (node (lf 1335443) (lf 3260743) (lf 1335443) (lf 1335443)) (node (lf 15637881001) (lf 139649520484396) (lf 15637881001) (lf 15637881001)) (node (lf 13893197963) (lf 1022431474555158548) (lf 13893197963) (lf 13893197963)) (node (lf 2056429) (lf 118757993938976) (lf 2056429) (lf 2056429))) (node (node (lf 9887652990688889487364) (lf 3539315) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695688721) (lf 15033172058) (lf 62125695688721) (lf 62125695688721)) (node (lf 12470404365078690807826) (lf 1022439172344627238) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 132506789224625) (lf 13959299134) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12147957909) (lf 16912449543) (lf 12147957909) (lf 12147957909)) (node (lf 30239992635415) (lf 9371972905825460846638) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376087635) (lf 6051198665889813790732) (lf 6376087635) (lf 6376087635)) (lf 113643491687329514818043960)) (node (node (lf 1319065) (lf 963883578881130574) (lf 1319065) (lf 1319065)) (node (lf 12617973920) (lf 9298239994716249522262) (lf 12617973920) (lf 12617973920)) (node (lf 57731139018789) (lf 127552879132686) (lf 57731139018789) (lf 57731139018789)) (lf 3211543))) (node (node (node (lf 319495) (lf 3178841) (lf 319495) (lf 319495)) (node (lf 12550758539) (lf 113261777895476) (lf 12550758539) (lf 12550758539)) (node (lf 44535523139599) (lf 1022439171270885398) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584194605) (lf 8560181053094384680996) (lf 7584194605) (lf 7584194605))) (node (node (lf 11745222795) (lf 3359103) (lf 11745222795) (lf 11745222795)) (node (lf 16174686353) (lf 138553766936676) (lf 16174686353) (lf 16174686353)) (node (lf 134154513055892) (lf 1022425979412856888) (lf 134154513055892) (lf 134154513055892)) (lf 2023669)) (node (node (lf 5972893717) (lf 94566926450732) (lf 5972893717) (lf 5972893717)) (node (lf 101716906541208) (lf 1035926878395613236) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825498701903) (lf 101164465455116) (lf 69825498701903) (lf 69825498701903)) (lf 1139548161054703804)) (node (node (lf 88255274414891845003001860) (lf 1144031962157006934) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369543875) (lf 9298194964217533874272) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798886) (lf 846758097967349780) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227941))) (node (node (node (lf 79791760605869320014184452) (lf 3277151) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915728511117) (lf 15435874358) (lf 103915728511117) (lf 103915728511117)) (node (lf 8781650092566125297862) (lf 15234973722) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523751535) (lf 6936804530807277813808) (lf 8523751535) (lf 8523751535))) (node (node (lf 9731956877) (lf 12080021511) (lf 9731956877) (lf 9731956877)) (node (lf 29140480991253) (lf 7896017206044386557996) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610110881991) (lf 124809065988158) (lf 122610110881991) (lf 122610110881991)) (lf 2007157)) (node (node (lf 50031738707987) (lf 98964972421172) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126003273486450842) (lf 9371954898024021098554) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1843297) (lf 82472901722126) (lf 1843297) (lf 1843297)) (lf 3195139)) (node (node (lf 56628540203047) (lf 1080989263820882020) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486430125394151096454) (lf 1022413881831981068) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 7674674279463350894614) (lf 66527500755045) (lf 66527500755045)) (lf 3211569)))) (node (node (node (node (lf 548899) (lf 3162431) (lf 548899) (lf 548899)) (node (lf 3825606697) (lf 98967589650476) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 1022439170734014478) (lf 14564270277) (lf 14564270277)) (node (lf 1049465172316979368) (lf 96767761055776) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2885902347) (lf 3457387) (lf 2885902347) (lf 2885902347)) (node (lf 131403519221927) (lf 131955220676686) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948553) (lf 1022431475628900388) (lf 16174948553) (lf 16174948553)) (node (lf 62129454063665) (lf 122058139484216) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013723795) (lf 15301910628) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 8265069182209072152622) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426882121) (lf 15235481688) (lf 66526426882121) (lf 66526426882121)) (lf 8523800631)) (node (node (lf 999887088542466190) (lf 131950321729590) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 34638576148527) (lf 9298239990318203011150) (lf 34638576148527) (lf 34638576148527)) (node (lf 1013431976446263456) (lf 7969840194643703595022) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162383))) (node (node (node (lf 1089541) (lf 3490127) (lf 1089541) (lf 1089541)) (node (lf 3959791659) (lf 113261375242286) (lf 3959791659) (lf 3959791659)) (node (lf 15906513093) (lf 15234924564) (lf 15906513093) (lf 15906513093)) (node (lf 2056431) (lf 6789194542823244169252) (lf 2056431) (lf 2056431))) (node (node (lf 11610988683) (lf 3424633) (lf 11610988683) (lf 11610988683)) (node (lf 11216124826914795094032) (lf 983130) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134467) (lf 124806381420592) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367919390896) (lf 122058944790596) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10256777027746147745798) (lf 17046683655) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93696104703966975552176150) (lf 9372026949020989390894) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6107521051) (lf 6493974566855176880140) (lf 6107521051) (lf 6107521051)) (lf 1007707)) (node (node (lf 1335331) (lf 1026933973664432206) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 1135030259721961562) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 84672327663636) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326231))) (node (node (node (lf 1368199) (lf 3342681) (lf 1368199) (lf 1368199)) (node (lf 33538393350181) (lf 125356405981236) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232104501263) (lf 1022405086678351898) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175177957) (lf 8560081975002093977638) (lf 16175177957) (lf 16175177957))) (node (node (lf 7600842263877932630150) (lf 3473791) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959857203) (lf 138553901154406) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587159) (lf 1044959920468590648) (lf 48934106587159) (lf 48934106587159)) (lf 2007219)) (node (node (lf 10268893333) (lf 95666437537838) (lf 10268893333) (lf 10268893333)) (node (lf 33539064487963) (lf 123151745499190) (lf 33539064487963) (lf 33539064487963)) (node (lf 69825364418639) (lf 972854491232059404) (lf 69825364418639) (lf 69825364418639)) (lf 14093884496544902529118)) (node (node (lf 99517413531813) (lf 131950321729626) (lf 99517413531813) (lf 99517413531813)) (node (lf 1876165) (lf 1144039658134372452) (lf 1876165) (lf 1876165)) (node (lf 135805324288199) (lf 9932619796) (lf 135805324288199) (lf 135805324288199)) (lf 3211559))) (node (node (node (lf 1646727) (lf 3490145) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488486564) (lf 17046683702) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125265038) (lf 882793494539173920) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449927759) (lf 101166881374256) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715085) (lf 442375) (lf 10805715085) (lf 10805715085)) (node (lf 64325255864357) (lf 8855274919476792344620) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441649815) (lf 2056254) (lf 119311441649815) (lf 119311441649815)) (lf 8389566565)) (node (node (lf 1270064576834265106) (lf 1008905281503756340) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1548349) (lf 8265105228598277226574) (lf 1548349) (lf 1548349)) (node (lf 53332690018385) (lf 720654009865863182) (lf 53332690018385) (lf 53332690018385)) (lf 3326211)) (node (node (lf 96218610196643) (lf 1144039658604183652) (lf 96218610196643) (lf 96218610196643)) (node (lf 1646665) (lf 1022425976460066828) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 936831191234363414) (lf 66528037642341) (lf 66528037642341)) (lf 3473717)))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (node (lf 11879653543) (lf 117659287601196) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 1022399588717477908) (lf 15638143177) (lf 15638143177)) (node (lf 892971) (lf 936836688792502304) (lf 892971) (lf 892971))) (node (node (lf 11476770955) (lf 3441009) (lf 11476770955) (lf 11476770955)) (node (lf 792729753094504590) (lf 14362034262) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 132506252353737) (lf 15235055652) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488242360368) (lf 107764756545596) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7748434236364146507923) (lf 15436144742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 1008901980485795886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103972048137830297584074776) (lf 15571116136) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 17114783975)) (node (node (lf 122056126677134) (lf 139646903238710) (lf 122056126677134) (lf 122056126677134)) (node (lf 1432179320012849198) (lf 117655797973078) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 843875) (lf 1044913185855356942) (lf 843875) (lf 843875)) (lf 3326223))) (node (node (node (lf 565253) (lf 3260753) (lf 565253) (lf 565253)) (node (lf 11745468587) (lf 125356003328046) (lf 11745468587) (lf 11745468587)) (node (lf 129756332376260) (lf 1022408384944848918) (lf 129756332376260) (lf 129756332376260)) (node (lf 1859755) (lf 96768029491236) (lf 1859755) (lf 1859755))) (node (node (lf 43433863553039) (lf 3219847) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702697) (lf 126458870415456) (lf 11879702697) (lf 11879702697)) (node (lf 16443449541) (lf 1022439173015715888) (lf 16443449541) (lf 16443449541)) (node (lf 958563) (lf 122059079008326) (lf 958563) (lf 958563))) (node (node (lf 963853893275631750) (lf 810742499852582956) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 66524279136297) (lf 9298086853637220974644) (lf 66524279136297) (lf 66524279136297)) (node (lf 23354671194) (lf 87970325725196) (lf 23354671194) (lf 23354671194)) (lf 2056379)) (node (node (lf 12013838499) (lf 1135020364721520718) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 1144040757645852762) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229124) (lf 8560027921910960783380) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277083))) (node (node (node (lf 335879) (lf 3490139) (lf 335879) (lf 335879)) (node (lf 59926403915789) (lf 138550545711156) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858300559) (lf 1022418280818081818) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980484325) (lf 101166210285606) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473615) (lf 8926461959) (lf 3288473615) (lf 3288473615)) (node (lf 12148170915) (lf 139654083887216) (lf 12148170915) (lf 12148170915)) (node (lf 52232641470535) (lf 1022431477239513148) (lf 52232641470535) (lf 52232641470535)) (lf 2023603)) (node (node (lf 10805780629) (lf 963865986829303854) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665770) (lf 1144037459110920246) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101321431) (lf 108861046964236) (lf 15101321431) (lf 15101321431)) (lf 115457101795695841518534718)) (node (node (lf 8412490009117514285188) (lf 1026943869269082208) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217785703672605851654) (lf 127558583541864) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 122055723565076) (lf 135805189808295) (lf 135805189808295)) (lf 3375405))) (node (node (node (lf 1646725) (lf 3424613) (lf 1646725) (lf 1646725)) (node (lf 8707709976289488437388) (lf 123157785346106) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192783) (lf 1022439171941974048) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449731119) (lf 11811668016) (lf 7449731119) (lf 7449731119))) (node (node (lf 14027071633) (lf 12482723847) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025198314593337364) (lf 8855401020266358947884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068487) (lf 1022431477910601798) (lf 135804653068487) (lf 135804653068487)) (lf 2072821)) (node (node (lf 102264984453258) (lf 1035926879268028468) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570810925) (lf 963883578008715342) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510288929) (lf 8191093037137563779086) (lf 6510288929) (lf 6510288929)) (lf 3383707)) (node (node (lf 8486285992611741450374) (lf 126451891093511) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 1044959917515800588) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642281) (lf 122055857782806) (lf 66528037642281) (lf 66528037642281)) (lf 3178809))))) (node (node (node (node (node (lf 155655) (lf 3359035) (lf 155655) (lf 155655)) (node (lf 2751782949) (lf 1144046255673950320) (lf 2751782949) (lf 2751782949)) (node (lf 7047094345) (lf 1022401787338113038) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404873) (lf 103364428267546) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1646745) (lf 3457383) (lf 1646745) (lf 1646745)) (node (lf 34637770711055) (lf 138550948364346) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101206735) (lf 1022408385884373028) (lf 15101206735) (lf 15101206735)) (node (lf 17114718439) (lf 122057602613296) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812127763) (lf 737285) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740181) (lf 8855446056262632734764) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571222) (lf 16845946950) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2023543)) (node (node (lf 14966595735) (lf 1135006071070359604) (lf 14966595735) (lf 14966595735)) (node (lf 103916399665325) (lf 1135020364117262414) (lf 103916399665325) (lf 103916399665325)) (node (lf 123710025179297) (lf 7674638246268285353998) (lf 123710025179297) (lf 123710025179297)) (lf 3293449))) (node (node (node (lf 1204363) (lf 3162439) (lf 1204363) (lf 1204363)) (node (lf 15637749925) (lf 131952938975276) (lf 15637749925) (lf 15637749925)) (node (lf 1663171) (lf 1022418280415428628) (lf 1663171) (lf 1663171)) (node (lf 109412288176133264657432618) (lf 8191291205416773091360) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476885643) (lf 3424627) (lf 11476885643) (lf 11476885643)) (node (lf 1071952929991475342) (lf 14362280022) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839151171) (lf 1022425978204897318) (lf 5839151171) (lf 5839151171)) (node (lf 132507057856721) (lf 127555966140476) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1243022086067363844) (lf 1106040) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 34638441930775) (lf 9298167915131978907694) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101272265) (lf 6936615359831718608908) (lf 15101272265) (lf 15101272265)) (lf 13872496543863466164312)) (node (node (lf 158336117121040) (lf 102262634921991) (lf 158336117121040) (lf 158336117121040)) (node (lf 12416589985) (lf 9298167937122211463254) (lf 12416589985) (lf 12416589985)) (node (lf 1859779) (lf 114358739402766) (lf 1859779) (lf 1859779)) (lf 3293461))) (node (node (node (lf 1105927) (lf 3424599) (lf 1105927) (lf 1105927)) (node (lf 12550791339) (lf 139649654702126) (lf 12550791339) (lf 12550791339)) (node (lf 129756332327052) (lf 1022425977131155478) (lf 129756332327052) (lf 129756332327052)) (node (lf 1941613) (lf 103365099356196) (lf 1941613) (lf 1941613))) (node (node (lf 9961593105863866925062) (lf 3473789) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11879686289) (lf 126459138850916) (lf 11879686289) (lf 11879686289)) (node (lf 118761350267028) (lf 16845766704) (lf 118761350267028) (lf 118761350267028)) (node (lf 811091) (lf 122060286967896) (lf 811091) (lf 811091))) (node (node (lf 5972893719) (lf 1008900883457245228) (lf 5972893719) (lf 5972893719)) (node (lf 11511308765289616048152) (lf 8855464075059188760628) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825498701915) (lf 8560081960708442816524) (lf 69825498701915) (lf 69825498701915)) (lf 1139548161054703804)) (node (node (lf 55528894341157) (lf 117656670634070) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940559313576148996) (lf 9298185957018279116896) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 8191147083631627206676) (lf 1892455) (lf 1892455)) (lf 3326241))) (node (node (node (lf 598033) (lf 3277149) (lf 598033) (lf 598033)) (node (lf 103915460059277) (lf 737334) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405666967695) (lf 1022435873004388378) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941677) (lf 118758396592166) (lf 1941677) (lf 1941677))) (node (node (lf 3288604689) (lf 11678048302) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 6862972516317008347180) (lf 1482805) (lf 1482805)) (node (lf 122610110882003) (lf 16845865020) (lf 122610110882003) (lf 122610110882003)) (lf 1859763)) (node (node (lf 14564139161) (lf 1135002772535476270) (lf 14564139161) (lf 14564139161)) (node (lf 103916399648923) (lf 1008908577555562554) (lf 103916399648923) (lf 103916399648923)) (node (lf 17114587351) (lf 8191020979543525720078) (lf 17114587351) (lf 17114587351)) (lf 140204511707358)) (node (node (lf 56628003282983) (lf 1144037459580928096) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023044291) (lf 1022405085738827788) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 7674593214670058078230) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457327)))) (node (node (node (node (lf 548875) (lf 3506491) (lf 548875) (lf 548875)) (node (lf 3288670245) (lf 139647037456504) (lf 3288670245) (lf 3288670245)) (node (lf 14564270279) (lf 1022425976594284558) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110461640) (lf 127553684439066) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1006739467) (lf 3359083) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510375) (lf 123159127523406) (lf 97318524510375) (lf 97318524510375)) (node (lf 132506252353743) (lf 124805576114212) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718383) (lf 12348538936) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013707411) (lf 15033171973) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 1035923578652377134) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 15235416144) (lf 1777753) (lf 1777753)) (lf 8121147447)) (node (node (lf 14966546575) (lf 113258623778870) (lf 14966546575) (lf 14966546575)) (node (lf 16980091053) (lf 9371954909019137376334) (lf 16980091053) (lf 16980091053)) (node (lf 1013431976446263456) (lf 8560117990604973473806) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3244301))) (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123428) (lf 98967723868206) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027415749) (lf 1022435872601735188) (lf 14027415749) (lf 14027415749)) (node (lf 1941707) (lf 122056528871456) (lf 1941707) (lf 1941707))) (node (node (lf 1206973497100812292) (lf 3252619) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 62125695672361) (lf 15301640282) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761491) (lf 1044959919260631078) (lf 1761491) (lf 1761491)) (node (lf 1085498367919587536) (lf 14496235582) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 810731505810817156) (lf 16912539772) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638307581975) (lf 9298194936729743179822) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087627) (lf 81373255860236) (lf 6376087627) (lf 6376087627)) (lf 13872496543862660726840)) (node (node (lf 1319057) (lf 113258623877198) (lf 1319057) (lf 1319057)) (node (lf 12617908384) (lf 9372026971011221946454) (lf 12617908384) (lf 12617908384)) (node (lf 64328745918533) (lf 5903633724897170210836) (lf 64328745918533) (lf 64328745918533)) (lf 3227927))) (node (node (node (lf 581639) (lf 3211609) (lf 581639) (lf 581639)) (node (lf 6862972516324592599178) (lf 117659824472116) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 52232238784583) (lf 1044959918186889238) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389501029) (lf 122056797306916) (lf 8389501029) (lf 8389501029))) (node (node (lf 13892706443) (lf 3383707) (lf 13892706443) (lf 13892706443)) (node (lf 8855234388183685070992) (lf 139653278580836) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 134154915709076) (lf 1022431476971077688) (lf 134154915709076) (lf 134154915709076)) (lf 2056437)) (node (node (lf 3825475609) (lf 1135001673023848492) (lf 3825475609) (lf 3825475609)) (node (lf 1531963) (lf 9298194940028278063156) (lf 1531963) (lf 1531963)) (node (lf 52232909938767) (lf 7969840193544191967244) (lf 52232909938767) (lf 52232909938767)) (lf 2089087)) (node (node (lf 99517413499043) (lf 123154228576346) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369543875) (lf 9372026976508780085344) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563297027211302) (lf 8560136008302017871892) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260709))) (node (node (node (lf 1187975) (lf 3318163) (lf 1187975) (lf 1187975)) (node (lf 130304007577741) (lf 16107044918) (lf 130304007577741) (lf 130304007577741)) (node (lf 8191291231262545068174) (lf 1022408385615937568) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211023) (lf 7231952435987167510576) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715087) (lf 12080701492) (lf 10805715087) (lf 10805715087)) (node (lf 33538930286629) (lf 8855247897879028072492) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653084887) (lf 127558583386174) (lf 135804653084887) (lf 135804653084887)) (lf 8389599349)) (node (node (lf 50031738707979) (lf 837768495663366196) (lf 50031738707979) (lf 50031738707979)) (node (lf 1126003273486385306) (lf 8486529196882861523002) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 6510338137) (lf 84671925010446) (lf 6510338137) (lf 6510338137)) (lf 3227907)) (node (node (lf 88858040197222780681601030) (lf 125353252028516) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466154191170060422) (lf 1022418279878557708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273498665) (lf 101165136543766) (lf 57731273498665) (lf 57731273498665)) (lf 3309873)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309887) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 11543167020) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 1044959917650018318) (lf 15638012101) (lf 15638012101)) (node (lf 1080992019110232232) (lf 101165807632416) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5033385995) (lf 3285391) (lf 5033385995) (lf 5033385995)) (node (lf 131403519221903) (lf 13825409102) (lf 131403519221903) (lf 131403519221903)) (node (lf 16175079633) (lf 1022435873675477028) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488510992464) (lf 127555697705016) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161207443) (lf 15301640199) (lf 14161207443) (lf 14161207443)) (node (lf 103915996881045) (lf 9298086850338686091310) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426882073) (lf 1044959923018727518) (lf 66526426882073) (lf 66526426882073)) (lf 7986798679)) (node (node (lf 122056529363094) (lf 8926462006) (lf 122056529363094) (lf 122056529363094)) (node (lf 69823216705591) (lf 9372026966613175435342) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709555343520) (lf 8560136005003482988558) (lf 123709555343520) (lf 123709555343520)) (lf 3211535))) (node (node (node (lf 106501) (lf 3178833) (lf 106501) (lf 106501)) (node (lf 3154468899) (lf 117659421818926) (lf 3154468899) (lf 3154468899)) (node (lf 14027366541) (lf 1022401787874983958) (lf 14027366541) (lf 14027366541)) (node (lf 1958091) (lf 6936768495413189017636) (lf 1958091) (lf 1958091))) (node (node (lf 11611021453) (lf 3449251) (lf 11611021453) (lf 11611021453)) (node (lf 11216124826914660876304) (lf 16912449626) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134419) (lf 1022425978875985968) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367650955440) (lf 127556503011396) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10256777044238889312262) (lf 17046757502) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 93696104730988573316399126) (lf 1135002771931463726) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 50033349713947) (lf 6936696424625011425292) (lf 50033349713947) (lf 50033349713947)) (lf 1007675)) (node (node (lf 2617548835) (lf 1080977169192976462) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 1144037459110920282) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 6789122476433113088020) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162395))) (node (node (node (lf 1630343) (lf 3359067) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 126455917625396) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465414) (lf 1022407285701640218) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980517101) (lf 96768163708966) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 139653412798566) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 15235219512) (lf 52232775721031) (lf 52232775721031)) (lf 2056439)) (node (node (lf 10805780631) (lf 95666571755566) (lf 10805780631) (lf 10805780631)) (node (lf 33539064422427) (lf 126450683035702) (lf 33539064422427) (lf 33539064422427)) (node (lf 12913153249393756520526) (lf 999876089398935564) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 14093884496544902529086)) (node (node (lf 125906229469349) (lf 8926462042) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 9298240003512342544486) (lf 1630279) (lf 1630279)) (node (lf 135805324288167) (lf 8560181044298291658772) (lf 135805324288167) (lf 135805324288167)) (lf 3227943))) (node (node (node (lf 1187973) (lf 3514795) (lf 1187973) (lf 1187973)) (node (lf 8707655931444491223180) (lf 113262180548666) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092016033906830) (lf 1022425977802244128) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927727) (lf 8191201142220318539824) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456909) (lf 1105974) (lf 11879456909) (lf 11879456909)) (node (lf 33538661720085) (lf 9371783753541599313964) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415255) (lf 1022425980218163268) (lf 135804250415255) (lf 135804250415255)) (lf 8389566517)) (node (node (lf 1270064576834265098) (lf 1026919680013271092) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 33539064504365) (lf 8412679181188222074958) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690018337) (lf 7674566188674247294990) (lf 53332690018337) (lf 53332690018337)) (lf 3416479)) (node (node (lf 127005338443943) (lf 1144039658738401380) (lf 127005338443943) (lf 127005338443943)) (node (lf 4899528773) (lf 1022431474018287628) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227497) (lf 10066837526) (lf 62129454227497) (lf 62129454227497)) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 12416524455) (lf 11543461932) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 1022401787740766228) (lf 1663051) (lf 1663051)) (node (lf 909411) (lf 972865486348337184) (lf 909411) (lf 909411))) (node (node (lf 13624254603) (lf 3457393) (lf 13624254603) (lf 13624254603)) (node (lf 1071953480082866342) (lf 123159664394326) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 132506252353681) (lf 1022413883576811558) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312604388730732592) (lf 108864268189756) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1220629) (lf 16107217008) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 1135002771931217966) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691900407449987383320) (lf 16846225512) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 17114783959)) (node (node (lf 1318945) (lf 139647037456438) (lf 1318945) (lf 1318945)) (node (lf 1432213954964701230) (lf 1135024762163773526) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 811075) (lf 9529966606) (lf 811075) (lf 811075)) (lf 3178773))) (node (node (node (lf 1155205) (lf 3293521) (lf 1155205) (lf 1155205)) (node (lf 11611234467) (lf 126455514972206) (lf 11611234467) (lf 11611234467)) (node (lf 114362766885004) (lf 1022413882503069718) (lf 114362766885004) (lf 114362766885004)) (node (lf 2056395) (lf 6936804524210208047140) (lf 2056395) (lf 2056395))) (node (node (lf 43433863536651) (lf 3375485) (lf 43433863536651) (lf 43433863536651)) (node (lf 11879702673) (lf 131956428636256) (lf 11879702673) (lf 11879702673)) (node (lf 14564237461) (lf 1044959919931719728) (lf 14564237461) (lf 14564237461)) (node (lf 958515) (lf 127556637229126) (lf 958515) (lf 958515))) (node (node (lf 1253401) (lf 810742499986800684) (lf 1253401) (lf 1253401)) (node (lf 66524279136281) (lf 1135006070466101300) (lf 66524279136281) (lf 66524279136281)) (node (lf 23354900576) (lf 6789140486433576091660) (lf 23354900576) (lf 23354900576)) (lf 2072701)) (node (node (lf 11476983971) (lf 1144027563976278094) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 1135039055815114842) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229092) (lf 90169885884436) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178785))) (node (node (node (lf 598023) (lf 3539291) (lf 598023) (lf 598023)) (node (lf 90673421238059478307651620) (lf 139650057355316) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609573945543) (lf 1022420479841370138) (lf 122609573945543) (lf 122609573945543)) (node (lf 1941733) (lf 103365233573926) (lf 1941733) (lf 1941733))) (node (node (lf 5435957263) (lf 138547391594503) (lf 5435957263) (lf 5435957263)) (node (lf 12148170899) (lf 16912449656) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 1022435875286089788) (lf 52232641372183) (lf 52232641372183)) (lf 2056419)) (node (node (lf 12416393365) (lf 1026916381478387758) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550665754) (lf 1035953265466703926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862863) (lf 114358605185036) (lf 140202833862863) (lf 140202833862863)) (lf 140204310388959)) (node (node (lf 8412526037914533249156) (lf 1026943869403299936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821732469624815622) (lf 1022395190134030348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394310) (lf 127553281785876) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440941))) (node (node (node (lf 1253521) (lf 3457381) (lf 1253521) (lf 1253521)) (node (lf 1433647) (lf 125356808634426) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502259728) (lf 1044959918857977888) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16175194343) (lf 107763951239216) (lf 16175194343) (lf 16175194343))) (node (node (lf 14027202705) (lf 12483354682) (lf 14027202705) (lf 14027202705)) (node (lf 93091568007182266614972436) (lf 963864886311043116) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122609976533143) (lf 1022435875957178438) (lf 122609976533143) (lf 122609976533143)) (lf 16980549813)) (node (node (lf 10805797015) (lf 1035926879402246196) (lf 10805797015) (lf 10805797015)) (node (lf 1423171021246464044) (lf 9298122896727891165262) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 6510223393) (lf 8560027918612425900046) (lf 6510223393) (lf 6510223393)) (lf 3178761)) (node (node (lf 1035920284480454790) (lf 1135033558861054054) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416069) (lf 15234859020) (lf 5436416069) (lf 5436416069)) (node (lf 108807456308923179341512744) (lf 127553416003606) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211577))))) (node (node (node (node (node (lf 548871) (lf 3391803) (lf 548871) (lf 548871)) (node (lf 3288670247) (lf 138547391594616) (lf 3288670247) (lf 3288670247)) (node (lf 7047159881) (lf 1022407284896333838) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404841) (lf 10335272986) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1646761) (lf 3539303) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 139650460008506) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16174948559) (lf 1022413883442593828) (lf 16174948559) (lf 16174948559)) (node (lf 16040911055) (lf 127555160834096) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570256915) (lf 1089626) (lf 5570256915) (lf 5570256915)) (node (lf 103915996995749) (lf 9298167914032467279916) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076770979996205891734) (lf 1022435876628267088) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8523817079)) (node (node (lf 14966595727) (lf 1135006071204577332) (lf 14966595727) (lf 14966595727)) (node (lf 139100906021045) (lf 1144027563506221134) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025113761) (lf 8560081961807954444302) (lf 123710025113761) (lf 123710025113761)) (lf 3326217))) (node (node (node (lf 1335435) (lf 3211591) (lf 1335435) (lf 1335435)) (node (lf 12416589993) (lf 11543707692) (lf 12416589993) (lf 12416589993)) (node (lf 1663115) (lf 1022420479438716948) (lf 1663115) (lf 1663115)) (node (lf 1958125) (lf 114359947362336) (lf 1958125) (lf 1958125))) (node (node (lf 13624369291) (lf 3473779) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 138552827412566) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 1022431475763118118) (lf 6107586627) (lf 6107586627)) (node (lf 132507057856689) (lf 13288128574) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268876947) (lf 16912449541) (lf 10268876947) (lf 10268876947)) (node (lf 31339772698647) (lf 9371954891426951331886) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272217) (lf 7674485122781442850828) (lf 15101272217) (lf 15101272217)) (lf 13872496543863466164280)) (node (node (lf 1297089471455625232) (lf 1135009369605242938) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 103366442483872) (lf 9371954913417183887446) (lf 103366442483872) (lf 103366442483872)) (node (lf 1859747) (lf 118756785979406) (lf 1859747) (lf 1859747)) (lf 3326229))) (node (node (node (lf 122887) (lf 3473751) (lf 122887) (lf 122887)) (node (lf 11745452171) (lf 12080037940) (lf 11745452171) (lf 11745452171)) (node (lf 1695823) (lf 1022431474689376278) (lf 1695823) (lf 1695823)) (node (lf 7584194661) (lf 999889283538468900) (lf 7584194661) (lf 7584194661))) (node (node (lf 11745239183) (lf 3506557) (lf 11745239183) (lf 11745239183)) (node (lf 16174686381) (lf 131956697071716) (lf 16174686381) (lf 16174686381)) (node (lf 134154915823764) (lf 1022420481854636088) (lf 134154915823764) (lf 134154915823764)) (node (lf 811059) (lf 127557845188696) (lf 811059) (lf 811059))) (node (node (lf 2214797333) (lf 1026915281966759980) (lf 2214797333) (lf 2214797333)) (node (lf 12416622761) (lf 1026919679140855860) (lf 12416622761) (lf 12416622761)) (node (lf 53332690001999) (lf 96766418878476) (lf 53332690001999) (lf 53332690001999)) (lf 139105000128700)) (node (node (lf 88253503491431971867082756) (lf 1135024762768031830) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1459221259480481796) (lf 9371972933313251541088) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 57731273252903) (lf 96766955749396) (lf 57731273252903) (lf 57731273252903)) (lf 3178789))) (node (node (node (lf 598041) (lf 3342685) (lf 598041) (lf 598041)) (node (lf 103915728511141) (lf 15033172022) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609439695047) (lf 1022439171539320858) (lf 122609439695047) (lf 122609439695047)) (node (lf 1957999) (lf 122056931524646) (lf 1957999) (lf 1957999))) (node (node (lf 5436088337) (lf 12080021509) (lf 5436088337) (lf 5436088337)) (node (lf 33538930286643) (lf 7895990184446622285868) (lf 33538930286643) (lf 33538930286643)) (node (lf 119311441748167) (lf 124807857881150) (lf 119311441748167) (lf 119311441748167)) (lf 1728691)) (node (node (lf 7969822190145161576596) (lf 1144009971790233646) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916399583387) (lf 8412724206189379584058) (lf 103916399583387) (lf 103916399583387)) (node (lf 17114587343) (lf 8559955861018387841038) (lf 17114587343) (lf 17114587343)) (lf 1148555360443678942)) (node (node (lf 56628540153895) (lf 1035953267547095140) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023109831) (lf 1022407284762116108) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 91269531746326) (lf 1908841) (lf 1908841)) (lf 3522863)))) (node (node (node (node (lf 286739) (lf 3522875) (lf 286739) (lf 286739)) (node (lf 3825541157) (lf 1144052852743716988) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 1022431474152505358) (lf 15638012103) (lf 15638012103)) (node (lf 1080992019110461608) (lf 90170691190816) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1812045835) (lf 3391851) (lf 1812045835) (lf 1812045835)) (node (lf 97318524510351) (lf 125358150811726) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178595473) (lf 1022424878559035428) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040714415) (lf 108863999754296) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161191059) (lf 15033491552) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 8264979110216524578862) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348809) (lf 1022439175700070488) (lf 53332287348809) (lf 53332287348809)) (lf 8523800679)) (node (node (lf 14966513807) (lf 125353251864630) (lf 14966513807) (lf 14966513807)) (node (lf 139100905971885) (lf 9298194954321929224270) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709958062240) (lf 101164599672846) (lf 123709958062240) (lf 123709958062240)) (lf 3260685))) (node (node (node (lf 1597603) (lf 3342663) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 11677384750) (lf 1400875) (lf 1400875)) (node (lf 14027415693) (lf 1022439171136667668) (lf 14027415693) (lf 14027415693)) (node (lf 1941675) (lf 127554087092256) (lf 1941675) (lf 1941675))) (node (node (lf 1206988890263601156) (lf 3375481) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 62125695672337) (lf 15435874394) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728707) (lf 15235072038) (lf 1728707) (lf 1728707)) (node (lf 1085498367919587504) (lf 14898937918) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1237015) (lf 17046683653) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 9371981913024715604014) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6376087579) (lf 82472767504396) (lf 6376087579) (lf 6376087579)) (lf 1024123)) (node (node (lf 1843361) (lf 1008919575154917454) (lf 1843361) (lf 1843361)) (node (lf 12349472928) (lf 1135024762164019286) (lf 12349472928) (lf 12349472928)) (node (lf 64328208785445) (lf 6789077440436839301140) (lf 64328208785445) (lf 64328208785445)) (lf 3277079))) (node (node (node (lf 1171591) (lf 3227993) (lf 1171591) (lf 1171591)) (node (lf 1417261) (lf 12080332852) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 15234940950) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693613) (lf 127554355527716) (lf 7315693613) (lf 7315693613))) (node (node (lf 113811198697611) (lf 3408255) (lf 113811198697611) (lf 113811198697611)) (node (lf 1466419) (lf 131956831289446) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1022435875017654328) (lf 1761367) (lf 1761367)) (lf 2007267)) (node (node (lf 5972959257) (lf 810743599364210734) (lf 5972959257) (lf 5972959257)) (node (lf 34638710399019) (lf 1080962874669400116) (lf 34638710399019) (lf 34638710399019)) (node (lf 69825364451415) (lf 8191201122429109239820) (lf 69825364451415) (lf 69825364451415)) (lf 69826975096895)) (node (node (lf 125905692565667) (lf 125353251864666) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646789) (lf 9371981942711529554020) (lf 1646789) (lf 1646789)) (node (lf 131407277777095) (lf 103364025614356) (lf 131407277777095) (lf 131407277777095)) (lf 3309861))) (node (node (node (lf 1253511) (lf 3342687) (lf 1253511) (lf 1253511)) (node (lf 103915460010125) (lf 983094) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781587041621250719886) (lf 1022418281220735008) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584210991) (lf 8191183127821809025072) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879456911) (lf 442373) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286613) (lf 837764092583657516) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110881943) (lf 811070) (lf 122610110881943) (lf 122610110881943)) (lf 8121131109)) (node (node (lf 1270046982567772170) (lf 927840488345157684) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9224218816401005428890) (lf 8855464078357723643962) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510338129) (lf 6493974567954688507918) (lf 6510338129) (lf 6510338129)) (lf 3260675)) (node (node (lf 88859811084653856798556166) (lf 125352379449351) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489772093574) (lf 1022420478901846028) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66528037642343) (lf 846759197478977558) (lf 66528037642343) (lf 66528037642343)) (lf 3391797)))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1138821) (lf 1138821)) (node (lf 7046897705) (lf 102266124582956) (lf 7046897705) (lf 7046897705)) (node (lf 14564335817) (lf 15234875406) (lf 14564335817) (lf 14564335817)) (node (lf 1080992018976014504) (lf 846764695037116448) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9597722763) (lf 3375473) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 138552290541646) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101206673) (lf 1022439172210409508) (lf 15101206673) (lf 15101206673)) (node (lf 13577312605488510992432) (lf 999902477678002236) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013756563) (lf 15301927012) (lf 12013756563) (lf 12013756563)) (node (lf 6936804533563976614036) (lf 9371873826633658515502) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691792317210438467608) (lf 14898978910) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 7986798647)) (node (node (lf 122056529363086) (lf 8053506055) (lf 122056529363086) (lf 122056529363086)) (node (lf 69823216705583) (lf 1008923970718351446) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859683) (lf 103363622961166) (lf 1859683) (lf 1859683)) (lf 3244303))) (node (node (node (lf 172037) (lf 3211601) (lf 172037) (lf 172037)) (node (lf 3959808043) (lf 11677679662) (lf 3959808043) (lf 3959808043)) (node (lf 15906513037) (lf 1022405086409916438) (lf 15906513037) (lf 15906513037)) (node (lf 1958059) (lf 8191147092427720228900) (lf 1958059) (lf 1958059))) (node (node (lf 774698310208405636) (lf 3473785) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702701) (lf 17046683738) (lf 11879702701) (lf 11879702701)) (node (lf 14564352197) (lf 1022431476434206768) (lf 14564352197) (lf 14564352197)) (node (lf 1085497268139327664) (lf 114362497499206) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14429659287) (lf 783720902088310828) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 8855274923874838855732) (lf 1515577) (lf 1515577)) (node (lf 104576584825607806998102042) (lf 720652910354235404) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2072827)) (node (node (lf 11208532131) (lf 1080977169327194190) (lf 11208532131) (lf 11208532131)) (node (lf 5570650179) (lf 1035953265466703962) (lf 5570650179) (lf 5570650179)) (node (lf 134705812644005) (lf 87970862596116) (lf 134705812644005) (lf 134705812644005)) (lf 3195163))) (node (node (node (lf 139271) (lf 3391835) (lf 139271) (lf 139271)) (node (lf 33538393350157) (lf 131953475846196) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929465358) (lf 1022408385213284378) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974509) (lf 7674674288259443916838) (lf 1974509) (lf 1974509))) (node (node (lf 1140973581) (lf 3539327) (lf 1140973581) (lf 1140973581)) (node (lf 3691405347) (lf 16107110512) (lf 3691405347) (lf 3691405347)) (node (lf 52232775720983) (lf 16845832248) (lf 52232775720983) (lf 52232775720983)) (lf 2023651)) (node (node (lf 12416393367) (lf 837765197128482862) (lf 12416393367) (lf 12416393367)) (node (lf 34638576115739) (lf 1026943867054456886) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025162959) (lf 9395748876) (lf 123710025162959) (lf 123710025162959)) (lf 14093884496544902398014)) (node (node (lf 125906229502117) (lf 8053800967) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687948871) (lf 9372026979807314968678) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 108861583835156) (lf 128108608413863) (lf 128108608413863)) (lf 3260711))) (node (node (node (lf 1253509) (lf 3375461) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488486540) (lf 117660227125306) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 1022431475360464928) (lf 1712209) (lf 1712209)) (node (lf 8523735119) (lf 8560136023695180660784) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940557) (lf 12482723845) (lf 14026940557) (lf 14026940557)) (node (lf 64325524299797) (lf 9298086849239174463532) (lf 64325524299797) (lf 64325524299797)) (node (lf 122609976631495) (lf 15235317828) (lf 122609976631495) (lf 122609976631495)) (lf 7852564533)) (node (node (lf 12550627475) (lf 1026919677798285319) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 8486466157483194499150) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332689952801) (lf 87970459942926) (lf 53332689952801) (lf 53332689952801)) (lf 3514795)) (node (node (lf 127005338427555) (lf 1080990363332509798) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416071) (lf 1022435872064864268) (lf 5436416071) (lf 5436416071)) (node (lf 66527500738633) (lf 108861718052886) (lf 66527500738633) (lf 66527500738633)) (lf 3473719)))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 1138823) (lf 1138823)) (node (lf 15637749927) (lf 123156845821996) (lf 15637749927) (lf 15637749927)) (node (lf 6107553867) (lf 1022405086275698708) (lf 6107553867) (lf 6107553867)) (node (lf 909387) (lf 10737926176) (lf 909387) (lf 909387))) (node (node (lf 10403045515) (lf 3482023) (lf 10403045515) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 125358687682646) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8855446076609906933904) (lf 1022418281623388198) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192074449) (lf 114361826410556) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10182836929063844724740) (lf 16107044871) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857884217955877012) (lf 1144009971320176686) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272279) (lf 5903597691702104670220) (lf 15101272279) (lf 15101272279)) (lf 16577781975)) (node (node (lf 158331889188880) (lf 1026922978548154426) (lf 158331889188880) (lf 158331889188880)) (node (lf 12685090993) (lf 1144031961552732246) (lf 12685090993) (lf 12685090993)) (node (lf 811043) (lf 107761669537806) (lf 811043) (lf 811043)) (lf 3195157))) (node (node (node (lf 1220741) (lf 3342673) (lf 1220741) (lf 1220741)) (node (lf 12550774955) (lf 131953073193006) (lf 12550774955) (lf 12550774955)) (node (lf 1062963874826322060) (lf 1022418280549646358) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 2056363) (lf 7231952429390097743908) (lf 2056363) (lf 2056363))) (node (node (lf 9961448974183116652550) (lf 3391869) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16174686383) (lf 15033368672) (lf 16174686383) (lf 16174686383)) (node (lf 16443449493) (lf 11811971120) (lf 16443449493) (lf 16443449493)) (node (lf 974947) (lf 118761215164496) (lf 974947) (lf 974947))) (node (node (lf 1677910037) (lf 94566925910060) (lf 1677910037) (lf 1677910037)) (node (lf 66524279119897) (lf 8486511179185817124916) (lf 66524279119897) (lf 66524279119897)) (node (lf 1826911) (lf 90169349013516) (lf 1826911) (lf 1826911)) (lf 8389500989)) (node (node (lf 12013854883) (lf 117656670388310) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 1144052852273938522) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8707908163813707907236) (lf 91269397528596) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3211553))) (node (node (node (lf 139269) (lf 3178845) (lf 139269) (lf 139269)) (node (lf 90673421238059478307651596) (lf 12482723894) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912858267791) (lf 124804905025562) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906676909) (lf 936839987327385638) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731789) (lf 11543814188) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 17046683768) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 1022439173821022268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056403)) (node (node (lf 14563877013) (lf 1035923580733145134) (lf 14563877013) (lf 14563877013)) (node (lf 94905178115550791936065562) (lf 1144040757645852726) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101321423) (lf 118756651761676) (lf 15101321423) (lf 15101321423)) (lf 1148555360443678942)) (node (node (lf 8412526040113556504708) (lf 1035951068658057312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007083520195) (lf 1022398488668962828) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870068535266394278) (lf 6789122477532624715798) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457325))) (node (node (node (lf 1384593) (lf 3359079) (lf 1384593) (lf 1384593)) (node (lf 34637904994343) (lf 126456320278586) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396716465226540187664) (lf 10738229280) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17114734831) (lf 108863462883376) (lf 17114734831) (lf 17114734831))) (node (node (lf 1204243) (lf 13825064965) (lf 1204243) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 1080958476085837868) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804116066455) (lf 1022439174492110918) (lf 135804116066455) (lf 135804116066455)) (lf 2007269)) (node (node (lf 10805797007) (lf 1080962875541815348) (lf 10805797007) (lf 10805797007)) (node (lf 12685107381) (lf 9371909873022863589454) (lf 12685107381) (lf 12685107381)) (node (lf 53332287299617) (lf 90169483231246) (lf 53332287299617) (lf 53332287299617)) (lf 3211529)) (node (node (lf 1035923583082487942) (lf 1135033558995271782) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973286981) (lf 16845471756) (lf 5973286981) (lf 5973286981)) (node (lf 108807751456828358694338600) (lf 87971265249306) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227961))))))
set_option maxRecDepth 524288 in
private def p32553 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cbc3aa47e38fc60a1a80bc6f30c9a1d063978740a02b0b1c11f82748fbf227c3ef50139c8a373c1788e88a02300f4021849508893b8611b8ee0a01f1a0424686b29e9319f435747558e823d243aa48058a9e1d4a3bdc77b1009139e27386e890fb1cd411b839306b51fce17c887d113e1fca806c03d00820ae411d8274a01718dc35950098fca202a452c8b509422292803c20519592e7e5cf806a86e30a3c1b8500580d62e7c05850038d02123435650018cfa177a7ffc67f0ec13ff634182bf0d5d220e44188b510613fee44f887c9ff3157c2c94ff78ce217223c0c8ad0f0201aa3e2c83f0342205c3e24fd380d63f4c0e34ff590f622d44614ff382ae02227f8c4eb09e60662425c84b0f5322e43d44fd982c23f62451c8c111461b227f7c1a11fc33f843d6479f91761e7a7f6c3ff0a392e7e7ee877e972f1f040d44b8d820204ca5bfcb8d0a82150c2a28b7e971b2e5c5c6854d174d2e5e2a7855116e52e065c08553172d2e1e5cf8547170d2dc62a4854b16e11e2e0cf817582ea1e2a24ec49d01113fae46887f5916a1fd27f4c6f71fcf22d4452c8a50d911fbe46087ee909f22b44274fe58f7a1e4e45c87929fc7213c7f0c8ad0f812df67f08b7d17393f862a7855317093f7e442880a9ea71c5426f8f530b9120de41b8fdd91761e2a7edc1631fb303e40444fd781f602227eac54f0aa22dd24eec9db13ba02227e9c7c90efd1e0e035878310a13f46201814f0afe14742408fcf909e22b441c4fcd808600f421f4fcb873e1aba7e4c04f05491f2e45687ca93eb27cc4fa80889f8f03c40444fc582ca02227e1c2bf075d2df62a88b7c9f830b2c16480889f7f0ae4266c6830541131626286d109993ef61de83b909853eee17082df1ee53c0639c8f009f731ce438d86850ec13ede39a839510e53d2e39b8f4a9f2f3e5c3b04845916a21127daceb30b5639327d9c66b0a9e1c4476a4fb181fa0222407c819101d3ebe15b829c910b227c4424f518ac23b4a465c735072a3d423aac8cb100a1cc43aa86c306b53eb677d88bc8e8f0e0c3a34f558b363d527d5c70f0ce21d4a7d4c3d70b913e9e36982df09860f240184fa5890e11ba7d1c42308753bc620a808886db1cec1b647478e761d1c3a486d31de11ed645c87b49f431f0c7cfc78300d53e763e087ff915a1ffa7cdc2250c29200e436880289c3128c2704f998cae1ab27cbc6db06d13e563358752917f1a0c3594893912618923afc71d0ebd1dd63ba88be8ef71dec45e87409f271cec122836c9f2309143214f8f81a211c27c6c3d308753e2e36986e7098d3e2628684c690ab233442a47598e621d623b2c67f0ec921ce38987568eef1ddc4394f87895e12c40184f858e760dc2284c8550ef6225c34c45038a121b642814f838cf21cc438983990ea910a6215842900613e06398870f0ce21d522e6c59b0b993dfe2d1868707ce1c7c2f24f7d88463caa7bdc21f043216f27bcc5a30b4e07ea76aced50ea522363bd888d0c493dde31288bd119a223242dc77710b53dd646088569ee7109c21280309def3bdc42b4f719eb223427b7c5a50b4e00c27b6c7110aa61d4a7b5c6610e913da645f88c111313d9e76688969e5719947954f658cd63d8e39887549ec319743214f5f837e08027aec0d11eb7091415047e79e92232a3bcc7790fcd1f8e3f18f59916a220a7abc8d10ea5223e44786249eab0f5c2e64f53910a227c4234f478eb63d1c1434f5185aa0d6a7a7c23705aa0d823a9c7310ea53d3623b86949e971bec3a14f49919a22f23f2c89f0fc93d1e3f2889f11a53d160fc868903f93d0e02981f90d123c1a7a0c03d021e04b23c1c8950f053cfe1dc83ea8ba3014c2e8829303f50c860208219036e077218bc3170da60c8205bc03d04d602da08fc1470206047c0d18f3d8f3e05d645d87be82e705d400481729e77037c0cf410f821e04343744f3985b20da2272c4e509da1ba279bc03f02ba022279ac1b703b53cce02a83bb08460fa2798c65d0cae1842233c46707760fa2796cf2d1e5e0fbc1f6845d077210ea797c409081610ea796c4670c1d3cae39d823f0c853ca60b2841b1e493c9e34384230c853c860298f209e4b014c10e80889e47042c09647eb821605740964001841a002c0008253038e1fac1584f2183fa00bc1f644fb89f613dc3744f1f8816117424f4f1d80aa103c0444f1b9c5e1a4c7134f19807a3c4a78bc5a30e721c6c3744f1584de3c32789c10b062204b2788cf0d1e1f19941394f0d807a02da785c3a51cf51fae3f587c991761f22783c2191e0d3c260058001038e193c0e54f0780a606dc0fe4f0580a6086c0ff482591722092781c49101113c0634687609dff10640444efd8d1e11d277dc8cd10093be639882d50e260d8477187549def1dd44674ef587c600c2779c73b047e0e041b64edf8b321bdc3278ede9de318bc1b447458e6e198c37d838d0e893bbe16c831e8b7716842dd4eed8f5a22b43cb4eeb8e6e1d1a774c5a107a6170a773c6f50ca20dec3a04ee58e621d5c3ac86b90c321d02771c8cf100f23044034ee185a60d6a3a5c7370e953b7e0e285b49dbb06742c04edb882a185276cc5e70e4d3b5e3c988b910693b5631288cf111f23044474ed38e721d92768c2d506bd3b3e16f81fc9d9b23344654ecb8eee2352307c3bb07e1183630680870c1d) (ReplayFast.packedGroup 6 0x1e043cb50c983d63982863c21d03fd4316313862f1165430e36586d30ec2430631b8368a17f1a3412288b2a17b18743a950bb895a131a85cc3c9098542de16c831aa16b075c859c65f0b8542c61c3874aa15f1a3c32150ad847e0da2855c2d90dd142a611f909ca14f0924852c24b1f0d428e04d8f0ca1430734139509f87ce11aa84ec37f1e71426e38d90998d0a1d9a848c5dd0bc6189c3448f7b212207e284bc50d0e491f9e3f38740a12b1a242ee509383760762848c1b70b7921261dc83e890832124420508f8d0a1c6c206841b0bb9423625684c29c43389c710844f1aed422e413881d0789422610f81f8a10f0f0c411806aa10b1bbc2d8508390ea22ba840c86f0bce1c926f0ce2b1c4213646f043d18cba0f442dd507f910a22d283ec337063141ee3ba88b0a0f3059429450778456184283ac6ef0bd61c9a839c23f06dd41c61158614a0df0a84151824303f941b63f6877ea0d705740965069848a0da2833c5a107a61324832c10f0259418e2428590a0c3075c18c505f87a6130a82ec76b0f29416e1e984ad0a3e1bfc2615059890a415e2118f8d8cba3e3280dc485084611aa15dc2bd0576022280ac68d0ebd40163468ed29fef197437f83d30b753f6638e8f009fa319843a14fb389d614a27d4c6f90cb61d0a7d3c19d075d3e5e11081e0858b08a430842c1858a0b040444f538efe1fb415a4f4f8a221c927a3c23706c13d0611486149e5b1a2c3b348319062211426f4f1384622242236c63508d93be61dc83ec9dc30b847d34ed1806a40125c6c7311f6523363988f469183166c7a948bb82b63d0245cc0e71fa122d638a8fa891671ce47cb48ad80aa3cb2455c3951df120ce2cd883286e31cec1b848a98e6a3b82453c049171922862cd8ff6913f196480d489d8cb2405244ac2271fb1224e1c98f4e90e71cc4439488b82ba3c4a2d8c5990b6117262cd85c8839300e40e441cb8072072a0e3c039038d0f1e01d83c6878700ec1e143c580760f12057c035015d02ae01a80aa815b00d405640b1806a02c2099c049026504d60248134826301240984123806e048a05fc047017d030e02380c28183011c06040c5808e03120f7c04b03dd07c602581f083db012c0f64125806e0492090c037024121fe39a8ed087b701341ed43dd809a0f721ecc04d07b11d5e39887568b97166c2e54879918221e23c2c8cd0f0921d6466887e8edf22543b74821912a20823ebc8950fad1f3644a87cc8f1f22543c7483b912a222a3ccc8950f3120ae44a883a9053225441544ab915a12aa3b6c8ad0ed9207e456881e8fab22b43ea47ad915a1eb23d0c8ad0f41206645688288ff320643fc47e190321f82424c8751091224644f889290f7227c44e486f916a22ca3f8c8b50fe121b645a887a902f205c4374867902e219a411c8171045214e40b8852907f205c41f482f902e20ba40ac86d1029204643688108fdb21b43f647d990da1f623e7c86d0f9d1dae45d876a90c322ec430481d917620723dbc8bb0f6d1da645c8768902722e440947d191721f42364c8ab0d91210645486c88f0f229c364478591421b22312c8910c4912ae42084aa80d71e1c035477f8f0a01aa3bec77f00d51dce3be806a802b1dcc00a476f8ede00523b8c77100291db63b680148ed71dac00a4857919e230442b853686b71cd41ad43618e6a0d821aec73506b90d7e39a835e8eb71cc43ad45378e6614da2d9c5990b6516d62cc85b4a08b015482250358b4a40d27ffc7391ffd40062d19000a067121c819502d8cae40b2808c65720213efe11d8fbe8ecb1ce43b2475f8e721d7a7afc0531ebd174610d85d09e8708647a14f4580a63d1205bc0f5016d3dee2d08f7a9e7f015479f4f5d8d1e3d727b5c7371ed53db633b8f6c9e731cec79c446780aa119a79ac2191e691fae01f87ea9e4700fc7914f1982ba3c6282ac0991e2907e602981f883f7014c0fd41fd80a607f2100c05304010fb602a83ec87e301541f843eb80aa0faa1f4c05507d10fbe02a83ee8c1f015430747638e721d8a3b0c7390ec11d9e39c876683ff014c0ff41db8082076a767c0531d9d07062d381c0877f16941df412d807e04b2069c04f01a517962d185e48277014409d45bd8b4216f22e0c5a10b81178e2d185e28bc3168c2f045df8b46177a2eec5a30bb9076602081d883c301040f041dd808207720efc04103bd0da639d836886d71cec1b5436f8e760dba773c72f1dcd16fe2d085be8b8716842e147498e6e1d223a1c7370e852efe3978bbea01b19648064f7980a63de2829c25704a634fa3b4c7690029414621184408147028c321504f83d617bc734504d9d0e3a0c3918e72a0971ba408d8ecaa09318ec12582490dd212d625984b50061411e70c8e9f0afe3a82765c63b0c7202a47b748338ce2172a22bc7310cee115c3ad8ecb106541161dd83eaa087013c029829ea083193c0e2825c977f1ccc3988bbea07f0154281503d9b3a0a04730503b8cf219c45965039895a132281bc54b170b15145c25035881a104c1df50338d0240c62118470a05f16540c0858aa05b1a0424386b2a0571a0424786b28ef71cbc3bd50299d9a21da813c3970726266a812c93f126e0e4c4a0501d8b3619d438b901ca0471bcc11b9019872e4062810c1af075d407e2f386aea03b07ac2e5501b858e09ea80cc6790eab)) (q (ReplayFast.packedGroup 6 0x28dc1a9887923fa28e47e88a430c9219ac7d4909f0e820dcc21191e1146a1c4440291a9147a168c3438f2b14223b9c51682d91482473482c8a3aa39b3f4452186491f52473483e51a98cd647f451c8fd1148621e41a98fa90c92427c8f08a35100a234443788d31ff6233c25187110e820dcc39888e311ca166c90188a3059e46a426190a706d147862ab851f2361427e33591fd147222f47668805146a21e41a988c51ff6427a8dac3e70e3e14028d8c1af0b1d427e2ab8fd1148619247d48423090a12b428f909f098628f41e083d3236a28ea402c71110090d4e7e88a430c923ea451991b1095a28d47b688cf06a61dd43a043539f520d4a8d8d1b11465473e3c08b96a36347f451c8fa9239e143428f8a41146a47847b688d110de46c28e7cfd11486192443c91cf0cd6130c52087070ea6234c7fd91e323fd481e32f8276a4073ea42868a410bde1c928d4d1ff0bd246a28ffc3c11f5216c48d451e38be646a28d8c7250bce17cc7fb8a3a90f346c48ff853f0da21b2c8fe8a391fa2290c37f8a41147617cc43c91cf146628dc2a78a350a3e14041ea83e723c521e63248fa91102221443c8775116e480c3a052058be61c92901cfa90e061bfc5208a2d147617cc393920185da16ca8ffd1b10cd61d4c7d488d110de28bc38186ff148228b451d83390be61c9a8fed1a70e8e290a8fdc81114893c9e2d18f26a3f30f042d851f791a221bc39246c7847a090436351f5901e235c7b14ee98dfe3ba28dbd1b70b6547ce8db8724a3e31c948f7d0830b913f4637d8fd0a3db3d8c310835aa3d71c9c8f4c86f1135479e38f85dca3cb180433e86aca3c7228451e51e18e1228f43858707146a29142ac909aa3bf22443c351dda23e3d8a8edc55d2135476611281e0a3af0b443c24fa98dd63ea451d86f30dee290c8e98a2c9f533ea452186ed148147561eb88c0a3a70e2c77551d184660d6a330c66121d946962f38ff6a34319ac38385f323423d8a8c7c485035e41ce2af859086a7233c3ba8f7511a21cbc1b988e311ca128437384ad146a28dc3888553083e14dc0b49073145a429451891a506a6075c7f3859914754296373918f214a0dba839c37306ee3b9c51890731421473e2a88a36a39b17cc52051cb890a3e8a8e4c3c9077d41f646988d11ff621bc2d98727038641f20ebc70303ae197c77451b3a366234a8e3c3d30cba170c18a84caa38b075c32f8272a38721e444c51c1a26a23428dfc5f30b6646f68db8726a37712b429451b98be616c28dbc879116143fe7fd90fea36b17a42d851b390f61a5a8d8c713145d46be7668752a35b1bd41bb8740a3573d9c3a951a987a628ea8d3c539146d4696518837914213b7623b8edca3470f4c26550d78cbe435a871c73b21c546867b386948ff340740f588870ff20cd28cfc28503d9467606c819ea33704ec08ac11502261ba28ccc82f0f35465e12181f7232b1a2414e51938202048a222c6270c6a10fa21ec4450c5a10f28c8c0e70f8a11f28c7c2df04920dba8c6c1230682200c3d2516187ea0ed409091610785462e2e381eea313197c2de518781ce2e5a8c2c0030159460e0ab821d069546063d48130a2ff037c01a8049020245f63be917b8f3e04828bcc62f0c8211028bbc02b004e05ea352c6a50d3e190a798c41b0c263cc42e151758e02170a8b9c82f0f6511ce1da83c288db11b423951718afe3b123c8c3c310461e428b7c61522db020c294516b80fa14a28b4c0f7093d459e098800f03d940c63459030a2cb1b2c36c84c6a2c7189c31a8440a1cf1994873516190461e9a8afc1630a5145763498ec8a2b7021c03f849ea2b30fec3c051578c5a190413950c58cc643128aac42f086e190a8a9c22b21f512de25b84bb0dd1454622f80d2822f045c04c836502f5453e16d834aa29b0404090514b843207e28a4c5b90c2d451e279813aa28b442c0905143820604828a0c45d09fa0fa20f8c327036a07c289fc08d018202b489ecfdd0f2944ee091911702651b1e16e80308d7f1afc36391399ec64486771835a9deb12d4890850102723bd289bc22103b93bc60218ef0a26b21bc39351338e1614442a084dea2631c0c7c384c8a25f1e144574ff59fea16c2896c6c306b544ae08281309c23036c06c8e10a2530244060512781ce03746b751258806342a891ccfd1952171c6885121896a1412144c23705113be62048ef8a23f21bc46841c7836a071a88ec26903b5446e1679072a23308fc1b651178f3e1eaa88ac6790eb5444e3f882faa22308447cf510f848a3c0436d8f84a21b0dac1b686db0c6e1d82885c78f0f4544261228f84a09341241b4510785a20cc2882c6371f09440e38186e8a2030e343a548cd8cf2233287fc1c30b6543f6343871f07ce177287dc41b0c2d43e60e286f70b6543de1688fe6a1eb0ddc45450f3856e0e241d650f1870242b2862c6fd0e95430e2f385b290230e0c86190c50e951dc64088770a1df1c247f350ed8dfa0e2c3a550eb86ee295a874c23b0541439e11d8642a1cb071417c50e385b2412479c50618e024182860c7631da61b6c86050e1890a108c84fc687213d437e38085baa1bb025c01850db8d1a1d9a86cc37f1da618dc79c50d783ae16f286acf712039434e16c836a9e2719ec78950d184960db2867c24521393e867d0819ea19b16643798fe6a197) (ReplayFast.packedGroup 6 0x1240028d6a80bb1e0c28b405b8c4e18bc1504005982e30640258d83009a368c28d85db11b20454002884d1b4d00164bb85a9000a012c6c191831b1e305c60c804d1b46146c2ed88d9022a175c6d585c500ba016c39185ff1076214490d85d9027525de002804b1b06460c6c78c17183201346d1851b0bb6236408a85d71b560c846bf89771b4e1c8c4c1920d05e204b46b449778096360c60b8c19009a368c28d85db11b2045442648d9809a368c0258d830a36175c6d585db000a306460b86d30dfe460c1908d8f1afe23646d384b7097e367c4bb8d6891b7197c2dd451b8096360c0268da31832305c28d81fd005606fc46d84f91e4204ea46dc04d1b46012c6c1851b03fa00ac4268da71e0e35fc00286ff2306363c46c8dab081e184a46cc6ff13de1c8c6cf898309820bc46b4484d82b2451a28dc04b1b063c1c6bf804d1b46021c041851b1b4e13cc1f6802d0275146e0258d83043a363c10f8dab01060014391898305e235a402cc109025900160258d83009a368c0978c19182e1c0c00284fd09e613e46d382cf037e0b6402c81fd0402087c10e90151b56363c3918997134a282c4fd8713072a0cd47f58f8080b301346d180050096360c2798da709fa36a42eb83e7213636ac02c821d1b1e1c8c4dc8a0b0aa2275a02cc04d1b460014381805909e6146c6bb88d91b1e06b446d40598096360c60b8c19009a368c381800509f206fc279808302aa07f428d8d76800b012c6c1804d1b46001490b815702b23c846c78da70bae1c8c6d5400585ca001402c9217025617646b48b971099485e90b87030096360c0268da31832305c90c45d980b201740aa81591aee369c2ec851ca43701346d1805900ba133c27985191b4d485e90b804d1b46103420480850e06132425684b10275485e0428703009a368c60c8c170212486c6c78305242d486e0268da3081a021c04280810e06236a4f7c7230b5627ba410c82110a125de17885ab12ed486609d802d022a176c1f648d98096360c0aa804d1b46306460b84f9037e07f41f081ad11b23c9246dc04b1b0601346d18c19182e236c0fe802b037e485e27c813a91b7369c0258d83009a368c0288c19182e175c2ed8dab022a1c8c09d88db07c2022227cc4f909fe1ba228dc04d1b46305c60c84ff09f21ba42678da70bb2012c6c1800500ae01642eb8dab0a361c8c6c7918305ca0c146b481a70f7e2e5e3cf81228a37015c02c805d0a36213c5cb4f21810a020c7905213843a07f28a0c10902a604ea2ecc04b1b0601346d18c19182e15ac2bf85751b4a36a4205845d228213f423383ef005a00bc2eb85d90276020c03e81f91e3e195c357828d09f548360a981571ad20bc46c751fd836e07628eac0f51e19473610d82290bc544ce2519132a3730b7c1248368a113179484485dca35f170c11285baa163199413c4e7582be3c8a721c6ef2371353e07d80fd07591aa66a78e4304aa39d2351c0f501fa10fa27dc6a90d46190a1a9c051009e066a0d8c353147e13ec8588a350eca29140d8854f146d06c690b8a43216228d427d8353147e28dc47188e5094614e451c8657092a162c2c8850d0a4a149c0d88fc101121acc80786b5235e19f451985e723aa28f28d7c6670ce21ab43038a3ca1a7128c29b50b1a3fa28e427d8353147e417e28f84950b153ea63898f62945b46bc45744fb86a628fc516870309f6290c32a90b089f728b438192191f5213ec51d90d30db2417a869cfa909f628ec2d090d3146a28b416c873b22053ea68698a35239a291451687030a7e238c4728fab147a1c7c1bf90e289f719348e68a451482434c51a8a2d0e061c1c16c8353147e3ea439d920d242641f451e85e70b461c7c33e84faa433434c51a84ed145a238c47290e3241b0dfc516ca2d1482473452290d3146a14fc1a98a3f0e0e485c521921911a6233c7fd87751dce284411f91fd1472155c2568a330cee125428f920d243628ec90ec6ff20bd486e7738a110cb23ea432682c704e6430e35a81c3218548668e68a450e0e434c51a853f0ea619dc2b18a32a42f0d4c51f92158caa0e0c3a444fb89f61772909c64d0bd641f2908c5a30e3e440a905c7990f75440e2569102a1a7434c52291cd8ac228e48e68a36a1a7434c51c920b234e290a905d0d314720e0c1a98a3f234e290c88dc6550e91434e905853f0abe28cc51b841f0946484486981690a6e216c46a8f6ca1a73f44521911b06da08fc508837b21a628b288dc4a31fa2290c38887311f521d4c9078ce311a219447f3911b1421484638883731fa2290c1a98a3f1f5212549068a110ca2483e3f38752a41b0d4c51f865706e61d4c4678775202e28ec1e98ee904de10f2905d20b148a159c7dc8a330ce628f2905c353147e19dc519855f146e28e429c8a43241319547a546b79f821ad635b86270d6947fe33b8a32a3c3195c24a86ac916b166c45a507f8a72290a1a9ca3723c2290c9018353148a41fc7dc8a3ca0ff0d4c52291ff146a2904334856123c241fc521455d8aba3b4a901c539147147fe51b8353148a47fc2ac8a39239b14e48e651ff86a629148fdc71d0ec5478e01581f8a3c30d4c8fd51cd9022290a8d4c59b0bde1c9c84188b4a0ff19241a98a451f52426c76990c1147a1a2c1b9859b0bde28cc3a0907f1189427e462887b0d2921e6286850486a7))) (q (q (ReplayFast.packedGroup 6 0x479632991e4a23b088488e4e1181ba3842893c0e9224d20ce3878832914f04fc45348a18e1e2282449c7351125222e01f888a8567036c15987e9a4321fa2518c1b11461498604b9260814303bc0504005808e0012916c0eb245942d638090b4909310244244f43836e3d0a79fc4091e7d3cd60208f34a65f1a3c06882a4a3eb0e548fa88caa65b08cc1ca835aa5e70b74979532b8fce3ea2994c6190c3644e284cc56521313f161138fc4a64f1a242f0532584420762991c2290c2d4c8627a813aa63f1bfc2e04889903a222298ec40b08ba0fba2dcc4150b714c6e3918342a633021c04281f9005604ea98bc049028a1e0286fc1d921be076a98ac20b0b5606d40e453138ac6140a061c00d01854c46123829901454c3e347846ea61b040c0a58120a617085c984c1510f014c1e79a91fd0e020f42982c6590d61001e01d881f0f02001c1e1530381ea4b8a980ced708f94bfe31b864108e905d60ba8f3aa5fb0bc409252fb81323c34795817a90cb1e3c43252f98c4e18dc13952f781e2034a77fc2291dfd4bd605380a50c854bce16d8030a29706dc8a54fd782aa3f5a410c82107854bc638e8ffea1571cec85552ef85b60b7421452ed8b4a168c37186d70a024bae20583eaa2d7088c1d082709ddb44a40828eec854702048b5429b854618dc14d52d7a5ae10ea974c37914f54b9e15f84cca5cb03cc971c0991e194b8632b82290d563bc421d52df8c9246b296ec6ed241d4b6e059824101514b6611b88aaa5af1994786843ca5ab19f42ee52d387ae17ac46052d182e21ed43ce50078202401a948c3fd076a1134948514d827e4532967d21102594b3632985bca593023496452cb8c1a3ba632e8ee8a593035c05652c780260722953c44d254d15562b7852f0aa94b160da81eca58700ec1fe8f9ea583008400c815f082e022295fd21701594af62068088a5770244935528182824a0213dc40b08be0fa2138c2710c5e09ea898c025004200640159130a57345cc1ee4eed9dda04c22dcc5b90c254ade2e281fc9043208428b52b582ca0d2a959c5d703f94ac60ec88db03b94abe09192ad9e7a067a955c0f31e194aa604780aca52f051c94b52a787ee0f627f7c1411fde04ca952c22b01114a8e0a1821702624a861a1929f90061ec2803c13f248e401a94ec08d01ae030294dc1651e494a6620683e8a52f04049205295822204ea949c7bf034d4a4626e83d8a51f042442652899fba2074944528d8d163b4a945c4170b1214a2944c3c3001a02b2943c0991e214a160269158a50700640108088862706ec171430386260c0c3744791802200243c880aca50301247d045cd914622042e6527f882e117427583e8a4fb0024056527b809a0ed484352798606077293bc22b0c2549d6187906aa4e7051c8a15271861e1faa937c09b013a190a936c285017d47f610c91fca4d7113c0605269850202fa8bec03722f9499e01b814b080645f2932ca7d14a60ddc5655263876a171c1ed526181d63c3292fc4ad0a15497601e80f30111496e22d84650c8549661fa83b507b2495e1e1881d104d43163768740a0070e3c86242958ca6400a147c28f052a190a92ac4d90265494e08182f10245494604180850bae18525a3c209168d452620a91489fc706847f185168b6f16dc190524f8efe200c1a0524d8072051402484072221492e0a081051fde04c2924c205036a072a923d1170241491624f92438cae110a050c0a1051e034a920c1a11e7a048291fc40908d2212277fc0fd1dfd48f601d83ff1f3d48ee04880bea203198c3679100a46f136462640b181be02c2663c09f1edd25de4bb8ab8991318ec91b4c27984e322466382f5184948e606c8c0ea46f09e45a782769673171c59c523585de05240915233827e401e0808130968f0c8c1a04b438b42168c5a18b470bde2d12642cc85200e326289bc2f5038d2006020803d04f10d167cf872310020d125a7c5a10b4e44da5a5cb4f1695309e9198c2705da3082919c2ef05e2322a642c21104163212647c03b0072323a5fac0df01ce2fd25e4cbc9157d48c64dc8c68a45f0c44428522d812e034a64ecc9d197a081c6564c9d842a082c64e4b81881a2e02915d22b1a0e15d4684522b8afe15dc68752298f5e04ca913c6ab20ed48964dc8d1aa4470a0460a51a18c8e46824dcc5a10b4626e2616c141028e312402c8c2ca443051426b8feb8266212c28b49b993723fac562c5ef0be62b125a7c5e9169d487e06b8f9ea4373c8c03785fe80b3054c02c52198f2602fa90bc175034121462d085a710a12f262d085a3157617ac55c4bc397862f042f98bc8978717ac2f78bc2a41b316c62a82f11839451e0a08132a1af01340248c449ea703947a9506d804a04b280ac6d70dc6168c2d285070a0a11741f54feb8b42168c567cacf0bd62b1a790c0c908e1367e2d185a703f9334e2be857b1a0d2e5e2d085a7044a07725c0c5a30b4a13ac1f640ab9fba02aa505c8e911da02224fdcd131a1a15fc64049ef858608ac35745ff807e17fa4ebcc9918620bc466949b98b42168c4d2cac915ae17a456849978ace159420b916b093d260e2d085a300e601c43084977957617a455e48d9a0da0ac2428c22303b920ee3a68b7f17011e0e67f8d0f09b2312a2ffc10b01323dba2edc0fd093d176633587071ec5146e38090d6800b) (ReplayFast.packedGroup 6 0x2a4ca09c6770aa21d6a994c6770aa61d6a58ac6791629232e16a839526521d044659412a85719ac8fa54298e3e1a242ef542780fe01f41a554258cae22faa11c71f07c2140258ac677162950862f386b4a83f06bc1d8541d856e4ce2a0dc4950d69506633e85e0a82f21242f046058c0a1c7c33e83e10bb9471615f93388d8f4cec34b8337054e418436391c4a66f0e5499b8a5aa5b319e496c50e18aae438216bc59f05ae1e121e5c4b51ee60f2c01854158c7e0a82903c23f240d441e19c9106a8274ca424e48cb917a188477d88ca8dfb1bf477551e78d12479a80fd01f0e4d504632c86aea7c719f49f151c38be6470a995c66b26554d7e2f9935e9f9b195c021803d277e3f32a07c62722c6110c208849ea81b01f4166540b86920d1c7e0808909321acaa04c3e3077d501e021803d0885444e88988c2a80b0e649e553f7856e4fda9e1c71d27854f969f285d8a80708cc8fa49ef84464be44f753ff8bde1c347ac886f27460c8c39341a58ac603449ff41a3834601840d25401890e3e629ffc3e708463bf27efd39d06464e8a449c5ef11263f7c80e53fd9ffa0a6c10f906ea7f70dec24e53f982ae04ea9f1c65327c54fde11d91c4a3e717cc8f98e42a7eb087c0ff53f383d64e8a12dc5ef0b910946128825b11214fc63838f949def3bdc40253ef8cd620129f6d2f502f54fae2d1860d1a354fa619b83ae917f0afc45f51df85a61c1c89cc3970cf208dc89c4f57855246ca296c73123be3f9c2968f56a7cf03443478f8f0c820a829f2c8cf100e4cda9f1c6010d5d4eae20f93aaa7c319e494445bb8ca616ea9efd22d032d0f2e1f283cb077d4f762f58832a0330de4119865120314f6e3238890a7b3086c16653d79d423a943918e88a7ab1c7437453d3860e1ba29e8c041007e0c7a43cc12f10f14f3e1f3871f0d0e42229e6c86f27391876398861ca79719e47b153c99d9a17629dcc48727724f028f6c21903f51b2640491ec8c3b18743648fe7101e47b646891ec8c3b188c30e428b81720a2a9e3c66b25114f160cc8195013e034a7c8c6831f214d2e341934aa78715943b15033890e40ca7e6c07b008600f403a92451f994f0632b848720a14efe2438423087d4ef62b38f2ca3af1c348eb53bb808601042e150ef8b3643ba9dcd26108dd4ede242858ca703157c9c053b588ee16329d9c65d087d4ec62d583c4a75f10143c05381890a4e029d6c2d922114eae33d8890a75311342e453a780a601542f247d783da1f5c3d753858cd24e129d2c7b702dd20de41b847ca74719a42f787090b954e867f281a0a57f023c06f92bea73f040c091539d8bde1c2439353918b364e429cdc7090b914e662cd867311214e5e01783cb26cd46fe0738fee8d87192c0e285f3237e16cc36187f2a72b191c2f98694a387390c8e18694a727087414d53918e2a3f9a9c7c6850e36177a8c3c781230d4e36316864104f110e62118438a717010401e8270a713121482850f78e1a43da800c71f20014e1e0f5936aa70b17bc34b4439890a11c2218c4310872190a8dfc647237d4e0e32385f31c86470c34b538188463e3a9bfc62726fb18d421d537b878210ea9bcc66f0d2d4dde035883f08f94dd62f381c30b790f9602a83e500614dce07b92e2a3df47bc393537190ea225a5e7c5ef179d4dbe053809908812eee028804f03312eb62a68bac97532eec5d4854d17214db68d786150b754dae38486690bde172c84187269ef73dec2de8edb0b854da62af80d1032d4d9e2e191af03b13e3e3478f8ea067108c32b903324c2110287fc5f30dde191c8d985d9054e234c87f8272a6cb0b1c32c86b2a6c708dc16a87f783d60cbc14387e50fed4d8672482591aad428611e90a0a6bf3fec43d85b304a61a5a9aec5e70d2d4d6e1228f38a6b3032423653578cca110a781c4971e0507a616a8237119e07a44038360a6ab19649a9c23f04e54d462f9933ba38217623f1c1eb0fc64cea9a7c22b0c2d46ce33586470bb217cc8d9534d8bd640729a5c23b0cb2190a9a4c40f07d14d1e37b85f326654d1631386cb0ec14d0e1d683ab054e0cdc8f5d1eb0d2d4d062f9933f87324ccc88f85d88fcf0dec11882a91dce41043f0c7e1119112763f38f628937126c24e533da35a3eb487a533b8bd2407299cc1af07594cde169837523a107a646988d111221fd47f38095065e041c29a83b703d21dbc3dd8170a66b0cdc1d4533386721c3439345cd8b36173277ac5631de9412639d9048a0cf1bfc8334ee18dce3b82995c64926554c6e2c18fb290430ffc4105241828e490293dc3f524f546360a4918ca3eb1c4c8fa530b82a24c6a96ec40726153fbe0828feea5131c1c96e526981be4a228e3c571252d45fe0489268a2df05048bf47018e02471a798c22b1e611fe620d916e8d7f1c5c3fc461d8c3a1afa08fc037023d4cb616a932c9f5319ac7d4530780824c1a97ec14925f93f5e0288fd6a2d7089c8b552538292494a95dc0dd257549ae06e926aa4c710049315255828a495289bc205226d30b60a78c2c93df19644f75331828e048289fc0d7227d462e105918aa0eb1c2483a50998e364262990c159264116e611285b8a517058c94552db884e4b6a898c129226149e61119278a29308948a452b384564ad290cc21f2565071e10281c69c87191c7214c898c52322245ac6731169)) (q (ReplayFast.packedGroup 6 0x565be8395039a176446888cf10de1dd400a82950de24d1c99985e725be3fdc5e24295802a2df45608295002a2eac50f4295802a2aac0e68395002a0b5438685d911a21fd414a8a51121a241c0eb8ab8866b05147f542958096012419a4015872a07342ec88cf0eea19ac5be870d05aa0d341e6845711be1bb49958649235a22940b6816b06aa14c4296801503ae167c2ce8599122224543b581af0f7e0a5200ac59f0b3a166447388eb24ca1dac00a81af07a61efc41181a3078e31ca452c8df0dda07341ca932b05aa1c341e686490bb2233c3ba91ad08ae201c4698ffb11a22df417d873525b20d8411786231fce12842518a110e0622940eb89131476245c54f82b70cca147c139827703a602d43634a11894612841a688e711d62934483851f243a499246fc457079a07345be892b124e237c52d890703ae2b2a483c3950bb2234443788d31ff61c3416a87350b321bbc8d993512342390c59d8fe701d20cf419d83ff0946017246fc3950bb2234443786f1268e4ccc8d28aca8d8f1c0c26184c7079e0d7222bc395039a1764467877511a221bc469887b1ff619ac38682d50e6a115c3768bab0c9246b446f88e114261c0c4528a210cba0f4c7fb8ee90bce074434a872508ee143421d91311ee5115e1e68395039a1764469866b16fa1cd451482330c962d344558acb02da05ac0d784571122107c82c8a9688af2df4493892b0b3a167c22b43cd872a07342ec88cf0eea234c43d8ffb11a219ac17d870d05aa1cd45ea86ed0c9246b45088a4f1216241c38188a5155a146c85a85e7079a1b1a508cbab1439115e3b487bd052b068c63f41cd88ae2af422b81cd052922fe1fd91ce839b50cc5d586ed05f60e543868921123a289487588bf147e08ec15b866504e609dc0e680b31f0e1c0c0d79381285a0e9c4688337062221bc5c748bf9562075c56385990c9a284222bc295165222fc38683950dda50cc1bb8bab05f6287c52882c70cb2075c55c85990c9a284451c823b04e6070c34182c716123efc54680b92826154420f88d308ae3fec23b85b30bce4c12508c2d50e6a501496c88d31f12234245fc3950dda2eac17d88bf058e1964807870d035e47141d88b2d066e234443787270bce506a45fc70d11be238424a8657117e2844a0288d110de06bc2ca850d0a4a149c3928fc128412ca614a8aab05f64714a19837717561bb417d8a1d058e4e2ca0f89ef16512cb67b1940523fd2ca619b870d1216293c51b8349280a126c46886b510de3b6214ac29516fa2b6214acb7d15822df417d83950e1a0b5414a8a29058e196480791c5283e2c5459483371ec623443fa832f148607ac5e54b298cb20b1c8078b7d05f60e5438682d5283e2c5419b8f6311a21fd4437832f177a2ca483a8b2d092a19f49b24bbd8e1a07ac5698acb0cfa1bbc80f429597aa2df417d83950e1a479414a88d3110a47145218bbd234a40728f2cb7d05f6471452190738e1a0b5439a940525b2234c4688acb0b321bbc3278f899fce14d45c54b8f9f121ca214ac6531ec63e0433b8295057e2e3a5eacb7d15692e3e9f1900f171d2f2e5698a29058e4f8a5decad3092a479214acb15052a40ea5d9c659201d2eae1bc9432914b21bc4524b4d8dde0e542ec88cf100e234c335864b16992e4e31a844297171cd433c8237112122962cc86ef114a2d025c2c6f126652df617d8f6a969b4d7c9964b419c862cec1e08b3d8a1a130a59dc6ef24092c96377935e960f12348394b018826132a406c657092a106c209937d23c11b2611586b486bb04ac0444331847609ca17dc37306ba50cc7e8880d05f62c042a28b7d1f6d0bee1b9839505aa1c341ae86c910de1fd43f8913906721bc499982fb05f20cc419787290416144458387b1114d2c2606882b70d1e43a2583c1b5285d20361b9835d28661c3416a91391fa208cc99691f5101e19c433b88d71f6e15242a28b85173a2c740d28bb889a70694553435d9fa20dcc38684d328660d744068b4090b7101c3c0480d86e60b5489c8b2507122c1c119932d23ea203c338867711ae2f2c5c58fb71766153c0d28ba486bb216c1b994330e1a0b5489c8fd106ba05a452181af26d10d767e884d306e650cc42d8b9316021c3416a9139072a0d74407880d11ae17647b18fb71f02199c29f8b3b095a147c8da8b4d07122c22580cb3d07122c025c9c373265a203c46b8fb70a7e08cc8fa86710cd6199c42d94330e1a0b5489c8fd11726153c59d84ad0a3e46d481d8bd501a20afc02d93fc96772c6459d8baa97270dcc11991f50cce093ca19870d05aa44e47e88b1d177a2cee06882bf091a016c359485b86e61c34a1984d31fa22cec1ca885b0cee3d8c5bec8cf100e50e452d4b3b86e60e5416a870d0d921fd4a198fd104664cb48fa880f0cd619c433b8b1511ae2e4c5c78fb70a7e2df4256851f0e3e14140978331066e2bde15f902090b72cec1c48af6852b180414a480d901e235c406885b0946153c3ad861f8c3e14daa1cc373265a0e245145425892a5092a1bc505286b1c7c79f54338e1a1bb446544d38de2134aa18c5ef116950be3ec87cf03de41d40e4461d8e5204747c444d386e61c341ca82d50c3a1b2443787f50fe20ce499982fb0e520cc4080813f080e134c7f5542b87ce142aa00c68128012ef65808bbd046650aaa16c5d91562) (q (ReplayFast.packedGroup 6 0x80465542878cea0a1a9d8c37904660e5c9d4c6790d714e5e11382cca72b19449fd537d86f6483a99ac2a706e64cd2419cf811ee220ca9b4c40b07d93d5638a8f54a6bf10ac0668474a24316649ed4f778b3219347bb90168ef71dec1af47558b461684309430b8616132a35cc7550d721af489046b99ec61ae43aa5351872a3ea2804c6490e810eee2f285df07764d22143c39308ae07ac80482869f5f08ec7d753378e06452c0fc821d06314cce11281da90ab0b7c1248f848c3f3b3442a84a30a9e187c4024f558ce63d52996c66b241d22ce33f88b29f5f1a347d7532b813200c2994c195013e0662985c703008200fc18e4b8796fe2e1a969c67325a53c3e11f83851e1d3e6633f8f98a15f426c85751f18e160f5c33991f0a60b156c8d84f4f8e163d3a957c67d211146862cc91a0a54b156c2c7527986fe0eaa90ec6410875481673e85ab1c753e3e83d90c49e9b3d347c751ff8bce45fa8f8c5eb23e147e61cc849ca3cb0e5c8d9425f81d2038c12f51e19d82162471651c1892a16528d0c64f1e2545fe33e91e09f3b05340d48f9d0681459e00a8a70a277433c0d8511f8e0e4fc488f8b3aa25f1c4455248cb86f2232a896c1af160d43ae118888ea1870b1c86190ea8eaf29047c18a6e8c431d643ab8621225943e615382a0a1d7196497c86b2a15f18347645097a7521a5283ec147255d41ce38988ca8d4f1a9c321503b87c6142a81bc37f06d52cb632b8b2ca03f1a0c15f86b0a03b19dc2a88752a01f15843b14feb8e0e47049f84fcd8dfe0f4c21e91af1e053efe24a843c9f6f10649524f918d163d427c4c5490e223e527a9d1a50e493cf633f8f509db31c1c3a94d418dfe16f263fc1630112103420b846c8ebf15943af4c73843606f414681f897ab1eb43ea916697a3023405f4bcb84d64c0a5e2c4130086013c0778fc4977b056c7914bb98846121c21d4bab8bd607ac6a04b9d81ea10f25c7c65722121b947dd8b2c971709148574b7d823a132a405c87b10152d3679e81248cb7195c32d4b3d820245f24f7c2c313dd2cc62d093ea965b1cec7c84b2988024ec258ec65d272d2c6610b930a962b036c8bf4ac787124fda508c711265124468088fcc921b195c9df49098c9e43e2483c65521d924160dd927891bf1bbc83e4331856e0cc246dc07f0c2d1fce32790f9038a1fca46ac6570d5d22963008ff690fb17ac5e8485da78a03bc0cc472d8276009406946718c4e1d2a32dc4950d65188e42c885d1fce203c311835e8c3b195c35692e10d6517e63468f50876308841d845f78cb64eea2dac6010b7d155e0688efc8a6b19b423d869489c317cc56644d3868e3cda22bc2d510f90d862ab93b6867b16648978b3a85f7040489d41e98cda11ec9ca41d58e3e50aa0e6c23d03f1041e37f88da802b0e543868b7d002a041c0ea8fb71f0207342a290370a922ee40d28b9c83ab07a40838b7d072a1c3416a873511a623444678807156a28a4119836103aa2b2c83985990dde193c5218fe7094614d444886710cee0cf20eac70d072a2df400a8107119e07a44038ab514524cdc49689290a8a2344437884511a6221417d8ee91fee07542f384d3154e1444270872d064e0cdc4198ad30c06115a269cb7d119e201c0f481070e1a0e545148ff70bce4cdc77481d507a624b449488d110de0bec269872d066e115c2908eac89a712b43818b3c895721bc14a445787560ea47ed8eac876f1a04237435d88f61a62197c66b0d290bf606f8fa083d30b543868b7d002a041c0f48acb05fa07344688a430e6a1bbc2cc8fe725b214c455a42fd820e00545be82fd05aa1c341ca8b7d020e07a456586ef0b320adc11d82fb0e6a2344197886f14b63f9c250866521fe2b6411d86832086199413981d304ee02d49c587030d8e143439285e7260a10d41ae433d95a6134c54b432f8de20ce40f48107002a2df41ca870d05aa23443fa886f065e4ccc39481e30bce14445538acb285241d456941e996fa041c19e83b70cbe07a40eb8a5a83d31bfc468886f020e00545be870d05aa0ce437893330e52179c28885bd038607a455343b7820e00545be83950e1a17647b18fb7280a2cc458a903b0a92180487e8b18867b041c5be82fb27ee296c32f82fb04760adc13981c3020e00545be83950e1a0b5419c83b716120cf21dbc6f110de1ca42888aa70dfe07a219ec8d11ec619dc54b41e9895a07a217ecfb7161240da0f4c7f110de187417e41cd9f6e50142a28b1c820f2eac08388a51439041e22b81cd0dda005417d870d0cca075c29682c7114a2ab42cc864d0b6a28dca0288d31ff622145c5934d083a2abc33e81e9090e041c2a58a8a83d31ac421d85e723f1041e51b92d90e6a0b542cc86ed0e1a50144688fe7020e19344698b8b012a0edc46a877710de1f9433c8905121207345d58015072a11dc0f48171067a1ee42558f4f0bf217dc39185810f023d4c06c82888b6b075c556890b0cca0b1c850938b072a1a0c11d827304ee070c0e980b501663e1c2da88771d9a3d8c7db8f810cee15245578a8b034a2a6a2dac7030b6616d42f383c1260a0d76265849306b9229629c80148a5b14e45584457a8660ddc00a83cd8a72293a1e3ca53052b1bfc7fb83d30bce425c26141cd802a14e4a198377149e075c3868015072a14e455685d911a221bc8d085791675) (ReplayFast.packedGroup 6 0x71e67b81c71a1a44fc3e54a91874a32ca47fc13f16791f2e21a8bfc8d5716842d184950c190b162d085a3058911fe1fc9308858b1aac16241c787aa0fdc67b930108fe18e423b8629088233dc31c83d50c6202e423b846f07ee03740238c531516071c29c94b0838f529c48083cf24ba080c47f85a315221684547847d10721e040e38c1d0292316c54a945f0bd631a20e3c4bd18ca03cc02183cf08fa497441c82030f961e0498b8151186a316c02c922f112a3c94172830f18aa316462b8c5d04a6071a629c0f30c720f5431880b908de240437186cf25ca52742ff9101152e131c2d08a8f0de633dca5389010b462a4436b86310c721b8c28681810a162a2438a861d152a47cc549447f8c7218c405c847708de037402385a10b46314ca59949d186e2a3c54889010bfe4cac60f80ff027e526c209914d22fa1e8c10185ed105631f423f86910c2152ce23b9496a60318e41ea8631017211dc2379301296614e454554b38c720f5431880b908ee11bca58530187ee037498054b18c521b3c3a18a96a95f03742d18f3f088e5292a56c6310c521ab2a53c0430dc6020c037807d02c6529aa55cf3f1df2158c23854a98ec215a2a53c6c70dc61b3c1e784c702b64a0c0965301a6024aeaa52d30101ba44a2a51c4351a19519e31885a10c52168c30694670d65528643e86d70dc6168c79f850b16fe2dc65b8883aa93f34242278cfe8f071e0ca4f84d509ae3112a4fccfd09ba3122a4ec05102224caaa4dc6e30d9e131aa4cd0a902f5525e31c862908815256228845319f527fe905817093bf1b5c371805100aa141a4e8c9d113be14e44ff4955865a255286ec04f21b9524e14182b2a923057ca47c4170a512f0e2d085a3178552360848f6ea9172afc29c8adca9130d441968a5ea90f15c40a081a0a88b013ca2253698b4616949b4532b8b4e169401e932aa90b086c1488f78a90708549425481872a29faa3fc0e7034151f6025820b0ef951ee37286cf289e0c6c5a7547984de4982a38c097016d33c6104832703d927ee2f585e915ad25a6318863b009e014c152487d92d233545398cf10646168c2d3887d13f53da634b8f69201121f643e8d1b0c6218ec2d085a328020a7415f860c9f93168c2d3821b03f9280650080530c6218ec7e48a018dca2802a22c03f0b4e169404f810b006121f631485e71ffa21f2a00c5a30b4e087c0fe4fcb8f7a067a638ca5d16672b841bb8a86965f30ec62685c718892cae3189444941b315c61a832718b527ee1008cae92d327ec68d89fb0c6218a45978b33044e2cac4b4816513f618c437285a10c52168c36793d110fa1ab416584171f8228344fa4b33844e4ad44b44b2f8d5e21f2595c9fb1a3651c4a00839f13f63f2c5958caf18e233c2595c5a10b462cbc59985e9165525a64fd896928f15006318863b073e0a724b4c9fb0c5218c435786ad01fa0b243678ffd0dc65004264849328e23cdc02a8968a80327ec31486310d5a1abc07e82c91ffa51c437185a30b4a1b3c20884c728023cdc1f58968a8f321f468d547598f630bc5fc916f18953d2e3148f4a98db51d467d4bd798da31d25e7c4471e7d21f65e785a10b462b5c43e8bd6a24b449420384051a0d44968928d10a8ef0fec1fc8d10a8eb342c2e38ca698db31b42e38c7ca8df51bc68d5473889a3452a38c5a30b4e484a67accf50b563242a37ccaf0b8e340a500c99d2211272e68d8cf70b56326a4cec17702f23dba4b4c5a300a226745008969202a07ac4e58ca91876136465254638c62196aa22c63b0539489e2d085a30832489a638c27f198127ee2d185a10c1a08aca228613010a518c1a5890708360fcc348945f0b4e07f4318863b0dca18a49b286b326660e944fd836918e251b65158c8fa8da2a1a638cc8f18e2337466d8c8b1942053c073804b040a01ac41f8480a8db0de4570546b8836519aa34c22b2889519e1148754a8cb16842d3944ca8c718c4314839f0d653f2e31886291f95517e2d085a30456517aa30c6310c521acaa2fc4150c2551760ed830d04ed3e3e7c78726a8b7087c0fd545998aa316412a8be2a8af106c3aa5455810201fc3aa5453882e1b94367831b02be010431d862904ee074c07b8088a8a315f467d518d8b46169427983ec941b28042f58a0c97b30bc48c64b918cd219b45c84bd39936330412a8bfc979f168c5e785f30bd22f625e7c5a10b462f3c5e9544f8b42169c133944d8442076aa25c0092661331e0888cc6a89317ac68d5223a44632b2a23c417093d511620c8754a88718bc31b86aea1c71c0c9e890e2a88315643b1543f95aa2b7c2f78adaa87b037ca1dc147033d3f1e20b8fc6a873393474282551ac144d689a88c2a867383c69d82551c2550be1bd8a0a9d7f15f42bd8ebea85b36942298eb6a8573b0475d844f1b513e963408055009e108c7d24ed98cee3b62a14c6850e364e9a22cc6810c5a11643565421881a105c23550eb8ca243aa432c0ad10ca14eaa0fc40d109a13cc01683e8a81308740fc49b780a2015428549b5936e26d40185407890a10f25d2c66523951086210853697432e845d38ba51746193433591c2a80b135426c8dfaa7ef158c0ca53eb860a484295ec05525794f6e320862f280d4efe07a80fd22f140de21183c9281120be16c9036818701ac3c0882f0f2e030c1ed53b78b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x33dc2d18c4d153e3fbc2678ef8906b33dc21a82b5224a071c66980430dc616842d385a50d9e020c037807d027a1b1c263812720d6486c0ee8031012e105463487c596ee305220ad125038e26e4348836116ee303c6088c0b0e4622e21b0cc6518c6261c45c42b599ee105415a80830ea90ad667b949b038e10d4669819d0b460ad40a787c500aa3cfc77c85ff088e0d84267883518c63fbc5558c470a5e13f46844835880611f47e785168f8b071c15a814f19ee105421a8cd30f8a33ec20187550406087c1128ca519221fb602588348f8b0ad40e38cf7086a334c1fc804d038e053c67b8415086a1f143aa8203044a20d464947c587f2071c0a787ed0d221f1424047ed8b42168c30642b58b4233dc20a949b038e10d4669819d0b46341c4c185ff18ca1fb467e804d07ee0ad43089077040608945cd8c95106b00e48e747ed838e067467b85a31e7e3be41b084cf15563fbc2978c4909fa343a15ac69119ee526c0e3819d086a334c4c185ff18ca341c31c83f7090220d441e87930fda4aec60880eb24c23bc4970824f04060ad465c49839a0e013c02a89831f4a304467e844f0b2a26c2629c1c7029e33dc20a82c5187a168c3558bf3009a0fe48e74c3d81ca037c5f54c1f9786473c3be8fdd015a15ec5fb4be5a8ee33f42038d009787053c0a08c48975f2dec86b8c151822301c5ee8c03181a101c0a7857b0422037c26c805c974301340258ca49737053c0a68cce96f700e401a8be696ef011c0e38cf70b462dd40d0827d0f7a1f0c3c99129088e3cfc5bb8f9f0072324c95d8c9096ef080c7bc8c8496eb4e8491d4b4b81ce48e25a4cc01185230ac5a1c44f23212cf601b803918412a7e6348d0b189a46fc548cd11246e3402519cc4d07f631124fdc2010459261e6328c690e46316a49cca63002a29da3e5c5a3168624e44fd85f3169117c619290068b73041419a41c7838e320467b85b90be24a2c60b86d70dc6168c0c381830a161aae22f8f3e8be312f402186390c5211042d385a5182e013c04b80310dc61b940c1817f023516e667b85f10d5616843e58415058a10d431d86290b4618342dc848704ea2f4c50c47cb882a519a355c6ab0f9524e62d18b4b16851b765e18abe8d5733dc2f885a10c52168c21a86ab2712161c79f92ed182e060c3c18b7516ee51245bd46ab99ee104407d86d70dc61aac24f8c1708c6117c28085a319ee3be420880fb093e3f44318863908ea060c3c186dd17362afc29c8bae8dbb1b5c31887671fa211dc2d08ba11a2615b468c46ab88221b8c36784c702b6010c31886290d5e261c60b45f1808618c437186290d9e111c2f8841101f624e4263815b0d56305c02786dd093e3f0435746dd892a4892355c5f1182e03ec20884470d56127c36b818703063ffc36e49398be2168c2238f3f0dae1b8c9458939182d261e0278fc09273061c0c1850a8be317c4a3387ca8be3168c2238f3f082a17c236ed4a11a3117c649c8c151a1634040c39472838f33dc0e386dd0be125e632391c2927352b44dc46dd8b4633dc2238f3f0dae18c437186dd292a527c49c84bd035e061428394a892731b8c36784c70b46111c79f9495293e168449c860d1372342c2278d00927318e43148441030203cc0b186d70c6218ec3728fff1f0a21f430e874b91fa249400a88f48dbb33dc49c86e30d9e131c54f8411088e16240b185a31e7e1b5c36e853f0a1614a236ec6e30d9e131c54f841101f6111c2c4849f086a1d2c36e4969872a21f24a8c327200d24f609f82fa8e9701c407d84470dc61b3c2638589093e1b5c3188fff10fa25443a583a30eaa23523a5c96900e218ec37285a10c52169c367874b06d223f418d81dd1912309c49e49518c6218a4a3483a50d5d24f64a8893d130e25e4327837920451b7634886e30d9e131c0b185a3088e3cfc05c80430dae1b9436e80892096080c7e08181152228cc65d808d05652a7e2088589086a05f402880b900863b2c09c915e952302e4318863b0b460a8465d8281276d28ce5f9845317f124e667b84350172010c49c8051021205f4765493999ee12f4208843501f6168c2238f3f0dae1b8c28389390f1a4b245f9845314662fe249cccf7097a168c2238f3f0dc61b5c28385a1082210d423b80430c6218a43678a910f0624e43a184950ece21f433b8a9f154e2a8c552864d238524e63c186e30dae141c07d8447093e2a6c54e854319fe2fe449c8d0e952312f42d18f3f0dc61b5c283841101f628ce2c3849f1ffe15a249cc0d7006a056c07d8047017218c431d862907f228cc98b847f187e48bc7928c39187606d454882c504560a7c61e8275011209541408938952330ec3ea8c4d23160a041428a909467056c07d85a10b4e080c04480531466321464e82c703b528ce10187548be3168c2238f3f00861b5c3718c75089e114c63b8c7b082210d45f2803501ae4b243c687a1109e28cc25e8c7907f22cf461b850709b24c5c0a28aa1040614642f8875518f92cf605c80510212062c7654a338dae18c437186cf183e131c8a68583186e13bca5441c7838e33dc5198435167a44fc5f94b3d8b42168c79f8487086a44fc30689b917f528ce05c8cf70c6218e42d194ab0c7218c405c846f0b4233dc3e584150b46184c05c86310c7608a410f8cb5194a0a7c1408a328f9718c431486ad2449) (ReplayFast.packedGroup 6 0x168c0ac918d011211bc114821b18ae3184634844f167122e608192408fdb071c0a38cf703ce104c6058c05181e301c601820f231a303402683f704f1172e0e3814700a2015445c9297038e311460183f716850bee07a85a70b42447467b843503ce104c25e81c7008618c431c86e50d9e0c7c2e587ed178a3f145a5805100aa11bc17d88b9123e31146018c391882113c17a896e923f4a5c0e348b9838e2d2c94b8c4685f718e4318805508de01440e3814719ee079c25e86cf0dca0c7c2d194511172324c66d8c4705ea0bec4be83d712dd22e62be81c68fdb071c3f688518afa528c67b483d87f63e7a3f6ccf703ce172c0e381470b4e168488e84bd184e04943a1c79f0bdb1efc0d145cb99ee079c25e85a70b42447459e80f5086a104c0e38043185615f407385cb00a205648c68fc5011230a46128203009a0fdc0a691ce8b97071c67b81e7097a10d461580e70afa169c2d0911d1842306c2e58c27184a3f241078c23064e3e722e5c1c7028233dc0f384bd086a30ac2be80f50826010c5e28fc500aa30a41fb8b48882b16842d38c9d223a32121b0c63b0b4218a42d38c8728ba214215ac77d1fba4aa213cc10322f9079e67b836108220ad413c84152802079c3aa8cf70822071c2bd8be900960b145f58207187a053c1128b7b18a6473c5ee83f90502172c5f941e7838e0ad41b08cf7082210541628c3d280209e42d085a3006a079c30645cb8c6218ec31485a31e7e1aac9c4829f1471079e2f381c7029e33dc2d086290b461b3c24a84870e863cfc5d0857b14ce2ae45468ac115761c5c339864d0de616c443b88750b9622d42e481e707f2017220ac27906c20ad40e385a30b4e105403f80fd01e225dc0fe85ed0fd910560e38279029e33dc1b084110dc61b3c26382b50b46169c20a8c3d136207f41018983123e20f480a8ef917ca435c4c39445117120f60e382b506c233dc13c86cf1362260c2d18f0716f6169c0fe82030402105461e814f0dc6131c02187c50116032c0568915107926c620a827906c20ad40e389830bdb32740e382b5187a09e40a785a119ee0d8420886e30d9e131c02185a30b4e00d451e90151df22f945d0877d1da23f7412780ad2592022c04785ed1ede04a408581df28b117b62d085a700e2013c0ed8bae882b09e415a85a10b463f244d8805100aa277c48d891712062cbc54884d90bda10545f949b19f9209e467b8361056a071c02189b1130610567e481c704f2053c67b836108221b8c36784c7056a168c01a80df147a405477c8be517421df47688fdd049e02b49649465011e2ebca228c690af6105251ec1c701be053c67b80430f8a022c0568fdd0f7e28ee2bd81a0923f247c65e49778b42168c07e8499092e32f42bd8976907b20f45cf49b18dc616842d38203190a1b1c0ee4987806a16847688781049e09543c68f35255231524c1cbfb123f15ec4dc8495179124662d086290b46121c9c48976922b16842d1804d008e245448c8c0d182a17a479f8487123d20f6203883d182922e601a85a10f023b443c6824f04aa4b2479a8c06907b33dc2d18be51e7e111c89f47ed8c7618c4153829f0b42168c5fd8bdd17d215ec1408a3b147a28e42f48495147d09e667b836108221b8c36784c7056a071c5fb80df107a1e243c98279058a32e43f68c1101be5004654828117a11fb61b08cf704f21b8c36784c7056a2fdc0e380df107a3f743df804f01e21fb409e8b9b106b08ac77847ed9e76071a13cc6e30d9e0d8426382b517ee071c06f883d1fba1fb401a8d11106a2f948918ca904f251f241ec0ad2592023c608944518c909e65fb863b0c52168c6168b9b061e48bc13c8cdd192a0964511483586c20ad45fb87ed17ca344467e804d038e037c01a8cf70dc61b3c263804300a620f460880f1288a52146328cb9011e08540568c1f0f1a016441a86c6907b037c01a85a30b4e4b243c681fd106b080c10e8b9b25091fb667b85a31e7e1aac223913f18210d8615a94968587063c68442b5838e33dc02186e30d9e10d415a80d501ce03945a58cb7009e025c7b78361098e10d4685804f0086025c7b78127058626e21b0d49b0452049c77842b58dc61b3c26382b519ee10d40e38361293a17fc4ef805500a616842d1891b122e240c8918c6d152217ac2f488b886c320d467b8435056a071c6698361130d10562d18c6518aa30d401c82110092017426784d91df231821b0c62906c248bc3718cf7086a0ad489281c719a6010c31884150d62089c07a883d0fda2f0c02886c68fdb18c43148cf7086a1ac407a8227245e071c5bb8983190a1fb402783cf1e6d1fb660387ed1811260e1138d9e907b089c2d185a718d2319462a814f04221fb40fe8c56882b0ad49188361245e33dc21a82b5038e334c4dc84148f8b0144a46441599ee10d489281c70086169c2d28d11107a053c028810916ee00c404b8c1486c333dc21a82b5224a071c66980430b42168c2d385a5173626c41b08983137201440848c690062025c60a8b7516ee09f488e8cbd23da488a1b0c1c7173633dc21a91250c621b942d086290b4e1b3c34886b1223a0c6405b809706c210543e249b1838e0ad441a8cf7086a334c4c3c059025a0b0c4c1c98324610b0e21a8043079e0b0a4c1c9b910790b0e01280210c6218a435891d501ea0b0c044483d838e)) (q (ReplayFast.packedGroup 6 0x79c3d881a90fb2315c62a81c72589079e07f8067290a013c03080d5228e04c4267936903ce0cb41938ce719924954113815d1f8e33aa0f3c0ff194632941929255193e32a411392c08353019c13e8097016e013c01e8f6f01fe52142d385a1223a019403180030f621eac3ec87b7103a06a40e38ca319420d440b7800d0785071e2d385a1223a00f403180d5065a0c9c6468cc9036a089c913815d03de0224676840b0b8e339a0d4c8150fb2071c0d48c8d258a328a0e3cca1258a322a0d4c351073504963eb813081631ebc41483d880cf039466040458e8649ca001ccf7038e000c0338c3d086a0112033c1c700ce049417d80030ae206a41618bfd10a202c41018215042e08441b08cb08353019c17d81e7038e06a44288bf917022fca0d4c1c719ee019c0d487ab0c5218e422082fb0b4622e43558101229a1e8c8a3878f099e4b2477c8bf28d5733dc0f384130d5633fc8c68c4a8d572e04622818b18c10b0e0e381250ae2019c0d482fb028e00dc026877d07f62ff442880b181621e343d0914d1a32313c0c58c6a8163071c17d812517fa21442b880030b42169c96480b1049e0b0c9998bd2858731a460a818d1a29019e67b843500cd06a667b82fb038e1e7c939812504f245340d48435058652742be8c46858704940e3857d18c506a609281c717c62f842b8818b17f104960e382fb028e00dc0018cf700ce10d461e8125058606a43df87c104f22faca418bf28353071c67b8067086a000c61e82fb028e06a2161c12500ce33dc2d18f3f090e121436e4125838e33dc0338435000630f417d814705861aac94981c7000630f417d81470f3e09e40928bed05ca0bc45cb8be68d57071c67b8067086a000c61e82fb028e2fec2e5c27925250b0e03394691a3509e67ee879f289602b2033c62900ce011431c844105861e6c35585cb009a0fdc13c479b8006168c2d3820303fa327213cc1c705f6051c13c88ff18d2527462646ab8c6218a400180670d6226e22e5c2fb19ee079c20981c71a022e048c687ec858718c4314800300ce1ac44dc8d0a80cf16842d1860d00065182022c003038e039c0728cb6800733dc0f384bd0826010c31c862900ce110407e82c5000630c41618c29008a085c1058c252536308a161c06719ee079c25e800317be18a431c84410b463cfc3558447227e3002022c1c7000633dc0f384bd008a30940a6806717be037c01a84130c5218e422082c518620b0c02688be808b071c0338cf703ce12f40018bdf01be00d420986290c7211041628c3101fa010c5e28fc51802014402280552592306c614878d02824562001c2c319ee079c2098629097a18e40338441058a071c37285a30d9e000c06f80d917f62f743559485178a2fcc5f4947b063a2fb42e38be705e22cfc24a87ca8007000c0e381470586485a001c2c30c5233dc31c80670882168c433879b00062fcc48c8f3e8007219c3cd85cb038e051c67b81e7082618a431c806708820b140218851259202b40458003001245f445c91c7122a01448c68f6f0222318248ac5a314661aac60148b983ce33dc2d189150d5622e46304915981a2e0460948b98b461aac0c68cfe90cf33dc0f384130c5218e40338441058a071c0218bfb10a24b246348c15009e063466387ed9a2a471c626479b809a071c0a380370c5233dc0f3863900ce110407e841300860fec2e588ff0efa45f43cf8009024a02b41728be1169e01445f38fc525fa2fb22e5c62919ee079c31c8067088203f42098043042e084410585cb17da4a6c5f445cb99ee079c20986290c72019c22082c5038e4b24058824f28ca3214a428c06858733dc0f384130c5212f431c806708820b140e3819d0086168c2b885cb009e1aaca428bc528f63214161818d198e345467f83fb28e90b0e67b81e7082618a425e863900ce110416285cb290a2f14a3d8c850b461aac5d082fb038e051c67b81e7082618a431c806708820b1468d8bfd18d6340c06f82c28b97071c17d806703ce1fb45c0879b0b962f74602885181be49cc41fd10b2551172e67b862903ce18e4033844108260b140e3891505f6051c07e804301b2172c02881591d96022407f8203024245f43d1878f25922fec1fd8bf28fdb071c2b88d188f370bec67b81e7082618a431c806708820b1407e81c700862e040c585cb17ba30546068c0307f645bc10b820b18164a6c60445cb85f633dc0f384130c5218e40338441058a071c06c85cb25921e343d0914d189d172e86b8bfb17e62f841fd88ff04163f245f442fb99ee079c25e8c3280cf019c42881c685870fec13c406785f62f2c67b843503ce12f40e380430dc61b9403380e7169630ac631804f012e49cc7b787a70236219c29d852f0585019e17d8bcb19ee10d40f384bd038e172c6158c1d0fda300445c879b0f2620fc3de81a100ce11f4a57844f185122e667b81e7097a168c95d9129179e30a23f6c5a70b42447467b81e7097a172c610843518560bec5e58b3d0826071c02186e30dca013c04b9485178a3dbc6118c250236012c102814d231a30a41fb91868b9733dc0e380430b96013c04b8f6f01fe49022e5c2fb179603d42d385a1223a33dc21a81e70826071c02185cb1f8a247c3f688b9186a169c2d0911d19ee079c25e80f50086104c7e282fb1796483421a8c630dca1b3c18e86310c72) (q (ReplayFast.packedGroup 6 0x5ce1788dcc80cb29e40328a7b0df614e454240658d9601948078a8680cb2a0c3818a490dd61bfc37d8a7d150a047c53b817315020194049c5f30cd6193438380931f2905ce0d78173160e29d20b9c11f14ee1bfc53e86fb150a19343818a490dd619dc7b6855311a64a247fd837306f6285c24a90c2823f147c982409391a64a247f58ffb240101962a78a78804329d480e8a78803f313c00183c10dc61b3c0b981cb003e1624261401f839605cc08f80d500424984971806703362e0494580d5023e008416184cf003e4b8c93080610c6218ec2d185a700ca206c15087a9040204cc09a81051419007e08f81cb00420354786801f25c649840b9803d00060f0437186cf0986105c0b18fc1093e066c2b1928a80430b0c0e58173023e00f400183c10dc61b942d085a70d9e019c20b81630996024c88e826b05820c64010812c8127000c1e086cf0dc6132c0b9806703960b0c08f80612516133c0d481330f562074032805501262e042ff819a80cb05cc03280030dae1b8c285818708e60b120d4d28b02c6105c37191010dae1b942d186cf01fe04140d4812d07120c64a2981d31e0e01544e889b70eaa0b140c08c690b8e315a162ccb501b63032161c1730586000c1e086e30c7618a436783a1074a09cc91784ca858705cc0b081cb023e035400183c10dc61b3c786801f004a132c261812d082e134a0f3c00307821b8c36784ca839718a431c937b000506a601e85a70b4a43720b9c0571901047e00183c1012b18e4314844280cf000c1e086e30d9e130a02bc06501aa000c06f80d900ce015c5fa8bdd035252145fd8be901262fcc1da85c7012a2f8408f8be3020a05cc1ee9173228d05ce0498bf300060f0431c84dd09b22fe45fb84630b06105c922411f8006024c5f983b5288a06345ef8bf909ba02c695c88a6812b037c02b806717ea06a45fd80d917ba52145f4809317e6171c058804f198e0252058c0030b42168c02089e70b562f9a04ac0df00ae019c06c8bdd290a2fa45fa81a917f6024c5f985c700061b5c318863b0dca16842d18095289e2f9c2d58bf11f0a29fc0c7876712d22d7204acbe3290a2fa40d48bfb0c761b945f7836f012a2fc42d1835114fe171c06681cb17e50256a428be903522fec02785a317e20d4447c8a7f1ede171c09c936917e5015e03380e700c2000c1e085a10b46169c367803d223a015c5a594711926013c04b948519b63dbc65380ff012a16ac68580b10586318c0f387c502e630ac67487a505ea200c08f8b47031e3334798922a8587169c2d0911d192617fc6159137049e4c0a0f3c0e700ae311c0338b4b290a329ca388cdb0c761b94631836f291233a20e4c35114bd02c607380570b4e019c2d0911d19262d2ca428ca7009e00f404b8f6f01fe51c403087c70f9a1e8c0b98c47016233a20b9ccdb007a05ca04ac0e70b4e019c2d0911d00ae324c5a59485194e013c01e80971ede03fca388cdb00c233a404a87c70f9a1e8c0588c4702e71f1461582f5024502c6030832d230102560da80630392093c8ea405781b2015c60b409388be072a02bc0570d9e000c1e0804f0bfe1b8c2654057809e00f404b8f6f00ce52140d485a70b42447402b80d50dca02c404980d304fa0dc404a81cb03ce05cc64d41e781fe000c2d18c35187230ec6228b2f036a0ed48c58a7f05861f4a0e5c5a30b4a4baa0b9c003012a16ac04b80d50126034c033804f007a3dbca4286d70b42168c3e2818f0272436c9b4887d02e630bc61181cb185105ce04b86d701aa034c86d887d000616ac027803d1ede03fca4285a10b4605cc17a947119be328466c81cb9faa171c5db417380c2018c2d081230f3a1e8c3da87cd2492072c62b8cab00163f540b8409580ce06a468d40938162013c01e80971ede03fc03394850352169c2d0911d00ae01840328063000600ec36b86310b2e111c231845f03ce0b146808c4d195a31a464c8bdb076a1f140da8c310ece33b443e874f0ea20d84091879d0f4620943da87690f9a0f6404a80931e12492426d854f112216bc0b983570f0d0d8661885a70b42447464c82f513ae0e7c67042c58b4e019c2d0911d088e118c22f82c5290a000c36b86310c761b942d18c5718aa318493181b50b8e20b43b38f8518be29fc3ec887d072e462a17dc52f176d0b1606885a700ce168488e8097009e00f47b780ff088e118c22f86e50dae52140ce806100060f04318863b0ece06547c2887d0f8a0b146148ca5192233d41b087cd0f46048c92982f505f50d8692482f505e20bee66c839f19950b16027803d012e3dbc07f8067290a169c2d0911d00ae32bc00183b50b46171c9318a7f104e0b0c6468397072a2c32161c003007616842d181b50b561dac0b68bb683cf1b94033948500ae000c01d863b0b42168c6558c9718ce33fc68a81b5076a16ac2e39263176e209c3b58f8502da2db20d4c419058902c60338097009e00f47b780ff290a018403280d5000606a4069844708c6117c0f38cab194a0ed426e80b10265079e37186e5025e046c07f806700c203540f3914702621e0c19392c1044e334426e8cca83cf019c03287af0f5220a43de81e719fe15c40d141e7825e000c1da83d924c613743c18d15082e0b120e3c3b507b106a62d380670b42447404b804f007a3dbc37186e5025e046ca42806304fa) (ReplayFast.packedGroup 6 0x226417a877520111be603a807b05f21a442fd8043007a10f424f844700823ba401f84c50a1a01dc03c85290c2e133c37c8ec91d6a3c7c92c8ebc8df3010477485fb05f201dc03a807900f625a44c1911f13b917ee17c8691007e00f4019801d0082010c03c807b0bf61e0c26287671dd210f430b8477090a160c8f083e91d9239346b08ddb1d66051c75d821101be49ea2fdc6ff0e061bac17c803f007a010402184c50df214343ac900906e61d9c2fd898127b63b9c858894a8bf7447c2fd4767807a010ca0387668eb30be446188bd10de3b343ac870716761f2c9f8475985f219ac4e2880513a9127638889d885f30be43d2849d0eb2404449b47598eb2238c1cb891111f1238e3a888e2922300f4020889c8eb3244430c864d13b600f4021890d0ea201dc03a804100f201ec48c901112ba26cc4ee854b0eb2233c40389d7113a267a488c911202225cc4a1c53912e1244601e80410dea250c4ac88cf0eea1d041b9938d1221250e383898c893b1e9417c804112fe2524774866513d619344a1849d0e0e2b5a4a1c75112c20e644c9449d8dea1d444b08679267a12744d08373119708fc40047a585f2010402187a50cae45d44654937928614e44a248cb8ea2274c4658373071227443e98937204a254e11b93a8919700f4020889f139e24fa3d2c2f9139e264a17cc75100820be43d289611dd227ac379901913a626823d2c9190ea2274c3d2895d12ae254c37988ca8f4b19443a68679046223e481386b986f21ae217cc6510ea21e9438982f912c225fc1cc86790dea4fea17cc7510082010c4ef898d13c23b9c168833906f6230c45e87f110de3b3417c8b851f0607142f3931f12b9263680889688f4b264c4f090111dce22f4766803d008624344b4898d0f4a3b624f0c6510e9a1d4403b807500f201ec4a789810cf240443e2942f2511277e37686f51301276e48c897493b315243a945b58ca616d24acc751007a010c9e58f630cee24344ac49d7872e43d24e9c03f00821c0c1bf8eee8b6b010402185b4939f1c0c01f803d0082273c00a89d11dde250444f89a093a30e241bf8940939f00f40208ad712960e2444f49cd85a224524e4c453227d271ea01896a9383160c21e49bf929a17dc4a348cb8e26232a4dec041008619742e149bb8cd61a5a47fc0411dd11e6e01e8041008638fc6a482551cd91e0e01f8043095a147c26447518ea223fc01f803d0082010c03c807b0f363ba43c189ec8f371d4447f89bb0bf71d3403b8075007e00f4019801d0082010c03c807b1dd2131421e90110df211dc2c184850c2e27ac4e083e90f3635848f08ec91bb63acc75d814701be17ec93d49bb8ea223fc01f803d0082010c03c807b0b521e0e262843d20221be42c184850c2e1d9c7da8ec88ecf1d343b3878293630ce416882f8935f0f540f18814935715149f849778a963b623a8cfd100823ba43a885e712d225dc4f885f31356280a4bbc75112d2179c0208ee912ee276c2f989ab13c125de3a889690bce14e44d58976935b152c4d6497780823ba44bb49ad8cee483a4d5c6571ff9260e4b480411dd200f4021890d0a7225da4bec5ef13cd25de4e985f3139d25a67e889768ea323fc7e88751201a25dc01e8043121a3f440208ee912fa1f4c4c189af128a19dc4b4870312e61e944c3c37b2511260e0208ee91fa200f4021890d12fa1bb4383803f13061c9428684c4930700f4021890d115e3b3429c87a51db226b24bec707007e010c4f189f1129a26ec377854b1db2234c4688ffb10de24243928f4f130a14344e3870320711d467e8875112ef2afc503853913a91d46020807900f63ba430b8e4f007e37747e888ff0e0e1d4450189eb0c9a25bc4be897e8ea30104727803f1bba00f46b18fd10ea2247c38187cd12ed1d4647f866b0e0e19244b7875112fb1c0c48f475191fe1d343e2928906e609643a8893a92ef01dc03c834b1d2925be37682f505e23e3a47fc03f008201e403d88ff141225bc50289771dd227cc30b86ef12fa3f4450789830e0626246ee8e4f05ea0bc489a90169307281450480411dd201e403d861712ee00fc01e8043123e1be4262843d0b0612144ec87671d91247e03b803f008601ec48f497d91fe2824386899a92ef01dc03a8041008601e403d85e70be64c7c4fa496f91fe1bee4b486fb141e40444ec853913c925a603b803f008601ec26284cb202246ea48fc4c52376132a48cc04100861bfc32985c29037206c22149158b323fa245fc077007e010c03d86cb117d23fe41b8f00917f1b6438e8529099122e601f80430e064c2c433c6e7099520de01f8043105b1b2c36c84ca9037108c24f481581a24bfc99747ed84b224ea3edc99f0bee269a3ebc98f0bee26623e9c64d0ca2251a3e6c999130a0ce450347cb9382153c4e747c78b3222343ed90408f4b1e944e6854b13591f164c489730a8a25c23d2c5450aa226ba3cdc9f50aa626ca3c1c9bf0aa626b23b3c7670a9e15344de4767939215444d54751856e4e2a37cc03f0086147c26245f78df217da3a7c053009e190431a82a48dbb4b2422788368d9f16ac9638b288d5703bc9ec45af82ee0b8488445a7806a011c90f459780fe020c8368f0c89b73d1487481f889a703749614371897212fc3744361a2ce2b721abc54514f10b160d48a7a85872a140d4c53914f1)))) (q (q (ReplayFast.packedGroup 6 0x264a1c3c0170e0600cc03b807500f201ec348866f05521a5c1c385e713ea27b49c7838c89ef0064403877508ae1d043768994871f005c3818751137a2572175c019002e0104021864522ea1f4a143c0410086005c8ba865300321bb456b424d85aa266a0b9c9d3002d02f605e801680333f440198a0f002e1c0c4de807b00f2006400ecfb90c2500667e88033141e005c38189bd0032280c32b801d140e19fc4f8875112ca00f400d804100f21abc1c781fb13fa17ac4e982c7134e26644a6828703d62eac12c8e30803b0a9c01e80431fa2005c38189bd0032280c48686570066283c33f8751007e006c00e807900f6235435986130e364abc84d83e909ee49fc26440199fa21d444b2801700320a9c154894d017b0e249c540199fa227c4348807900f6185c7e8875112ca19bc0198a0f002e006c03c89d3134e07e44cc823707264e3c3f189fc802f1bac32a8fd10ea200fc02080191f7209340b980bd002e25944af864912c61c246ee896f1c9d05ce02080430b824d142df4017849a006c03c87510dd63ee40fd8173002d09363758fb90b6a01e403d861482e73ac41428e68817b1bac7dc80190b6a0e344fc85e913d9005e00b80750ea215740698d9b003601e43a886eb1f7207ec00b80750aba034c32a803f008236046be8d6704fe0bd41788d871b2a0e7c6c640198b6a006447f89eb0dd6179c1c7824d15ad02ee3138b92803316d47e88a0311fe27ac2cc801b002e00642ae801d136a1d444b086eb00f201ec37c856b02e60fac30889f715ae02ec9e189c281771c2432a86f50e5e005c03a87510aba034c01f803d008222d41eb88851ab237546d08e4b05d602f405d87870946219237cc5b50aba01d403d849f007a010c21e46eb806624c22aec03312621a2c2ae88bf2779198e38b93628cab19544b98fd11286261232ac6550066403c4c446558b6a25fc3a8894f0066262400d807900f61c6c0fd897b13021854827896a82e71d4400d801d00f605ca2fbd07b170916d62da88371ffd16d601986fa8b571c6c7ff455980661d444b385e70bd64e3c4af44fb9cf2351c12c8e3a871f1d4400d807903f24e3a143c237050d0e36126897c87071bdc87242f983d63d52126c5f30bd627da0e2c7510036007403d91db02e71a1438d909b0ab20fa48444033924616ac12685f700661be43a8807700ea00f4020807902e60d2c17c82cd09f60e0c0e289eb128e25d415483391cd638cc12c8d42838b00cc37c86ef071a071415493411275071603c8077069600f4020897f1292071419c8e3d04ae34f21c6c07500661d4403c82cd0df23e0c468886f00ee0d2c1cc8707236625fc4a48339071d0be60b980150df20e6412682f90cc60e349c58801054e08fc2da91b30fb505ce12681730706195433188ca8cab05cc12682f90df219e42d5870700f200cc03d85f70c2e0e0c32a80750ea20b3437587d7007a010437786470be638e48f58d451cee0bb43f646eb8066264a32ac0331326093415386eb0df20aa449f417380f200cc03d824d0bee185c38385ab0df20be401f80410b6a05cc15382a90dd626fc4a0893b0dde17cc1cb843f26760bb41778dba8b6b00cc48e4173849a17dc2d585b5071a244c03c803300f609342fb86170e0e1be433c803f0dde191c2f991b30d2e47ac1cb889b12da21b40b985b28b6b00cc37c82f90ea201d403c82cd0b6a26fc8f289408b6b01e4019807b049a17dc30b86f905f216d43ed8975072e4f922dac0410be646cc71c8397038a25b22d5c24d00661be433c82f9007e01041c5900313a60c5c19b89230e0e13ec4c987d7127e1bbc32385f3055247aa27dc0330df20be41cc8015134225047ab87da870f010402193bb0b8219149ae42fd8e063bba019c24d00660e1c37c82f9007a241c17e84fb04aa35441c185ab038a1f6c1cb8d568b571be433c89c712d913ee1c3803305fa241c37c80411c8a0e0c27d896d072e392227dc0411c8a0e0c37c88f923be248a17ec03d0082414a019c03305fa0934483807700f216ac1a584fa8b5700fc02082ed05de36f227dc03f0082390417a8dc885fb00cc12689070df20e1c01e804112d60e649b0424d85f224a2019c6f9070e08c417c85ab049a00cc4f885b505fa27f221fc2d322710bf617c8a070e0e261433c89990f9a0e6416887f680670be412685ab130a237437c8387046200fc01e80330082071482087dd10da3b7c4848401087e38ec6de8d3f073e0e8c7208e0f0292085c17e443f80823912126d11b0df216ac2fb82f9070609344ba87db05a644e438389ec849b1d4400d8017070e093c39886f90cf208c42d586550706093439b88e90c9e00f40208043038a1f1c71d8c9b083a13ec21f45ab920e1be41c382310cf20be44e9899923ea269a1c7c6ef00821e6c71985ab0e4d0e1e17c8387223600f4020889f12990e1e17c8387129a281c17c803d00820e3c44e89a6871f1c1c1b986f905f244e4169838913090e1e1c6838706e61be449d838312820b4c89c870712950e1e1b986f90cf20e3c1c38941046e47d449f46f98ea20be47e889648dd70e349c5417385da05ca2fdc377072e254a17cc5fb05f219ac348874d00ee01d401e8041008601e403d8ee9087a11dc24f86f9123e185c37587030f8a1d644b489830be627723acc649007e010434a8ddd1c9e) (ReplayFast.packedGroup 6 0x5fc1d642599ba23a5c723825913ad277e2a78551151127768b88ec093b70e6451849d9956e29e41ca8a6493af0bd450949d588f6292a4e9c1fd05492746040808705991aa635490531d09273e7018e090d263832494c9291af2095469249c781a2016a4dfcae507322bba4dec9bd137d27164e28b6b16b60e4c59349c5938a2c3c1cc8b50938b0e5c1ca8b0a91bf2dfc5b888df1769270e2a28a64937f2bc41c98ae8937b0e5c1ca8ae2936b1bd41bb907293670dac1b6824b128526a637484c30782000a268c70b1eb221bc87785c909a21c924d3c2e102ee0daa2d9c6ef10da21bc2d9872703860cdc18c49a386721c3439447e99602131a158c45d0ad1000612980db041a0a0c15880010fd1073611d81cc9343040c5ec499f86320b6c0fc41a7864a069c7f0891091e315ec0a788208c370ddc30d4125820a05c2005c37f11e100261038bd50f2e02fc004800b024926764ac939293370c9409a4999872e44524cac3a904420c624c9c4eb0ad109666aa82591c8d26460a8924e931f4e943ca448f891e3c824c6c5d51e0d262e0d681ab011126261549378930b10941df4983825a00ac0ec4981805e25fe49f83be92fb197439d86431e56092c58e803092f734bc6af84d91ab525d645a8f711ed9138e07a82cc86570cac2714919873224624b9c10502dd20c60ff8201010e00bc1f544558e2a0f5c339854d083e128c4188454802f005c7e34971802e28024b7c017133925b600b92bc92d7005c7e646b7802e1ada4b4c017171d259e00b8c7e8d8f005c36343cb802e0f2a4b2c01728150f9600b83e492c7005c781449b802e126a4b0c0171fad257e00b92ee92bb005c9794959802e3f124abc0171dfd254e00b90a6929f005c852494d802e3bd24a5c017209112d600b84b48577005c15d42c1802e0b024a4c0171fb5225600b8894928f005c7dd4945802e3f024a1c0171dc110a600b84289283005c7b9493f802e3e1a49dc0171e4924de00b8f289263005c78e4031802e00c2044c017011124660f589189253095c1298d209247050c3e2491f9aa2095472247d7970a1f5c457491d8e724f5248ccf551ee2284237bc5990dee0b444514913802e105c7d84911828604c2486c4510ade11f476b929c91ff193c59240418806010213cc0df04f11b3e10886ce91f3037ca43447f809a11fa478c2d921c523a639790ea91c71cbc7bb48df8ad62e1a46ec6ef23e11fde34087f6871f158c1c748cb8e762e2a269c04709a50eee31a83ba917f04fc8c9442b820648d20e3c3f5038d010e21580428067103401946ab85221aaa45cc2052589227e06c923a894f1c74a204421894e1082259c4b3206d227606b8bd091071c0c85b48658e0642aa18cc70306310c7e381831e86371c0c18d484b858e0e049aa48378e06237a400c635281d1fde21193b88d871bc436147f38de24cfa3f6c0f325f51f8e37b87f28fbb1bbc8f947db8e664eaa3ebc6f123ad1f4e37890f68f9b1c1c99d47cb8de24d023e3c41926351f1601d927a8f4b005c20d82291fb516de38185b68f3704fc08084dd0df248a2020c57300811e0e1bd8a5c8c371dd440382d3235a186c1ad42ff8cbe1bfc1e98ee90386073c17f8b7d0ecf005c1e984b11f0e3dcc05984428eb34fc48148e4288df189c316846e8ea31b2c36885068e6f15e4712431d8e060c72395c14f1475181e3038f488e2f005c7db42b5806a0ad237dc0d916e91be63cc8829018200341ec46eb82920bc41a04663876a0fd41e24655886a1312322c73b05b24842308c3d7226516d6040807f0c291576385866d07ae17bc2acc5c909ef220c22a438f802e1a3c38f83e70bca155c9af81f7085212d409c850a871b037c95443878aa6447a1c1c70b05d7144459d42878686093694f8134838b0adc874829b1e864be20b9c2d106720e0a016c029005a05ea067c0f122a102f61ff83c280f7027c0bd40798072444203bc70305ba0c7a03ac1450265010e12380cf015101060a584d70a2e212c453403f850a467c00580c4807b005c0288ff2806713cc426802d07d9006e192923280332134a0f845f022211740cb4017806605cc00c8017049a26a200bc01700320b3c985870327a20e7c03c8751003607e403a85a902e600f4020807b1f72184c47882d512ae268c4e88a7f0bd607ac5d58e3104aa394a00cc03f00860e1c19b8075003200cc80b88c3117a21bc77d86f900ee41d405e8287038a266a143c04300ea006480b88bd1df601dc461886f070e0cdc03c8751003607e437984570e1a156439340bd8ea2257c22b899080ef1d444b184571329010e03a801900ee405c01fc0170e0600fc021837310ce4f4203bc01702e6262c4d1870d0ea2255c01989a9070e0cdc03c801b03f2006403a86f30b321cbc381803f00862314461888510de3f9c9a684a114fe4e3c2f3872b0a1a132203ac173002e1c0c03a89bd133d01d600b80330ea201dc03a803f007a006c020804300f201ec1c78287216a27d41c480bd03f2263c18b889f054e0e4c19b934f13d64e3c337866313cd0a1e1c78019002e010402182eb050e45d44a38379131e115c40788c913da431400c4287802e1c0c14389bd128d0a1e1758286870f22e400b428780320de41c78751003601e40fc84f711320e1c1c68457101e23243a086ed050e27b21c6c98f0ca6)) (q (ReplayFast.packedGroup 6 0x51c09f8dde93db013c4f64bcf80a602225e2c1b519e12f0e5e18ec307f63ada5e1c40507ee3af23c7c7a30f1e4b22214c4291df91a7634e8d6f01ae34ca2c9c5931786038c06e8d1e978734e406b8d748b27037c07380d91a4d046e49f84cb02360e2a255c59309552ee60a681411b5d2ede02780eb01112ebe06c8da4975715f47554ba19c22449c6c24b4d828e2d340cf469d81be0364691469b883614a230cc69d0c321a6a5cfc57d1d012e6e32486ed1ed12e5e315863d08811bce80b86f31fe9028e12380a3053d2e4e06d8d74971f01542048088971704149104b87804a04ea5bec9fd1e0e0c7a5bdc4f122052dde06d80e11a3d0ef642483e9077a132a5bac15725292db60728b6c96e303043c98fca96db036c6bb4b5d9bba2cf46fe483d828e2d34a1e404d809a20f25adc09102e10d16203834496a30a0c05f4b4f801e33c25a5c539156d2d2632b8bb8968715242a08ab6967f051c9569272967b14a42678b39914e2cbe88b914c965310342798b2582b214a2587c03b210d2c061d28319223a09a401392aa932b0d1c4ca46a98d5226f257bc44f257646640e34af595ea2bdc10a82071cb12bde57a8e51041639c257ac209042e084c7294a779cb6081c73940bf833e3f9405f43619e1a197493740c386c22a12023c047089e0fdc0614a43842e4eba502c96d083642524f5c18b0a01257e10d81f8923f04fc192801b253e0d0247ed0d100610a0638f850680130a04004479b88a61e6a471c3f7089a1e6a439cd89089e39fa338d42b08a211346d145939ad2113c6eb452b841e084c71d44fb89f6414c48f44ab9b9235a46d98db11b7e050c4f5438f802a2b6a185c54515350bae16c88e305b21b9c36982eb14fa3ba41e9830a85d70b6454186ed095629ec16e88fd05b6250452f82eb150e1c4c39780a50dce0b3c36985990c9a14ac43b88af16822a0424a865708760f041e4838f12b914ae3898ecd0f0a21cc2958a78871f1b9437085b11c8617ac5408a7f092a195c33e926f08810e2e1e4803085d72bd451882d914be029416d82eb0d0a29fc10090c885d71b6c3b040a585b20bac52f80a514620e64543838b150a29e436d900f0a7229ea1c5c6db0da60e2c3388760814b0b641758a83014a1bb447140a585d60b640528a7714be2a0c386838f15021b9c36d86d30b2629ec8078a870cd6276440288d311a23fec4378295168229f22c9c2eb05b2238c17584ab85b206a2052c2d905d6198454282c505d60b645418661150a1bb41c78a810c9212ac7ec8a870cd6297c47e82db05ba1b6c0d7855b12be029453f85ef27fe164c44d93b50d290296344909507ca032c0528a0492bf0a9c5218a7f12be4252521d3ff11364e124afc55b035e0f941f09329026e0aea255c2d905d63f64541838f1502179c255859311c7198454245938a1a2a1c3358a5f0e1a19243768725116e22bc43d8ecd0d2a3e542b7851f14f512ae16c82eb071e2a045418fd9150e19ac52f870d11fa1b4c8e98a850c921bb42558b0d14f512ae2f386e70db606bc2ad93430a0a164c180813712ae40821c7c2eb05b21b6c52f8fff150e0e645188af714f6241c5868a8485d71b6c1758f0105d61b6c8078fff277a4f0c7dc87610c4e43b418384ab072629bc5318a670a220e3a426c60d081e3cfc9b644aba34e28e21c7ca6114ce29b45318a6514d60d6623d8454860f29c41c98a4285d72c041ca82eb109a2b6a175cb01072a12ac1c58ae111c60e24515865106e60d645618393148a1d0446288c310f60c1c5668adf10de24d438681e905d64ffc54c838f15510c1e25583071dd1238e3768ade89572c041ca835915860b647b584aa871f0e3c56a484d96020e544838ae106b22b0c16c8b0c8aaf03646c844ab961a2b821accb01072a06bc2ab8adf0cc22b84376870d0726291457b8adb0c920b6437382cf109a2a6433689d9083e0d642558a2b0466323c3bd44ab8dce1b9436d86e10476199415b827306060e9a1acc6ed06a20d644718741159a12ac461484d96020e541c993811489155e5808395072629140d7893505ba1b9c3698309161e2a642af895f01a2155c0cc884d098d2c3e5808395071228ac119838b15c20e4c5228af715b60b64373837313b22a7c3808acc960329cc1cb8a2f160229b45878a6715ef2bdc18091c4961f1984583cb0714e12c063308b0116152c3629c89d8961729c45338b078a722992580ca6f0cc229c45398397145e299453987070dda1b9c369938114c2407446988d11ff621bc5a0829514d12bd636d8f0095e323f41bc892c95df0c143f54ae981ea4e5a465c97111952b964a08f2a95c7058407d87168d7308cc35c4a9f883e19b44714a918cd628ca51ec70327a528ee32893b0946708cc1bc91f4942343547c14a0f895a14842644017809e005a42fc53b10c6217c40f87b5078600340b84a0d83720762504c4030b71281e36986e709850f6e22792bb23320f6a052c09f014a0a82502c19709fa0642501c14f1fc52806078804f02ca1c5a4f0c083281926fe34789e0937b26f44df49fd837e07f24fcc39314e527de6fd83251d2527d6042812d0fd127ce54e854f155527c60c8819501a215a24dfc9bf15e927b6077808893d70c9c77649e7a65205ea4f2c0ed01de0eba4f1c053043e02224f0c0d120dd077e0dd81de93af) (q (ReplayFast.packedGroup 6 0x1a62611cac314722b0453d85fb14a12dde4d3882f02592c866118a20932f2c8415489968d17009c0de8f10860f276429c83071509111677990a306d90006222800125191116222868b00024014916914116ee066260ec099021605ea5bbd28b0d16000425e937f1da527266178c248d1700044e4815921363074796868b08462ddca10901b0a5130762228001139230b48028bf127bd2fe620d8f4097bf07ac2e646718ce250b4a154b779df220b24e4c445000230b4802928d245a06622e1c1cf0b85200606e80e91b1100265ef8008888b2fe40ac80010276009484d8033200a1a4460e8ff7100211142c88485092e034c4e4444580022fe40ac8529082e104c2228ed290034a2c0c190311da62ddc625880097f300048028c53251a2fe24e4d09b0d2226946d590af1ac6272475e4c5380021a440d781ad1da64a3440040e181c2038c7404bf9a78a2fe40cc4c2d80021d8c36c86cb02c606bc62d4bf981e2164415149d3a01e3b4c36d91048d3b274c34e4b778b12458a580c147028236c24e0c147029a3722135c07f1001000639c800104d627042b084bd02be042c0968099054630cca4892d725c617fc9bf862d21524fb24e0c26b097a27045804b03882e10f24cbca210bd22c0a3fccb7717f11fa650686428ec331546fe426b80021a440c08561132e09ac0008761082614a40b28c2c8ec31a442b080010316159c7dc87f91fee0a8c40087610d961b6434887f90fd214a40b289a51d6237f46ee85f11d2930c601581fc985f14ac74a4baf97862ebc8e74b23a00e371a590cb230bd22c82616cc2d0755302e31b862704ea302c1894c2d97960eba000c5610001307620d8615044a4b2a60ac1bd03f1303633282650c852fce09f81491bd92f76211930e9773314c7434b77982a37041768db89603524457ac4bd0879274e0728b768ebb287429c8a2884d74dfc6174001800209ac34889970ace3ee43fc8ff70eba12f49bf843d22821d8436d89d303222f7415b926093a712f40af8c030d221fe46088187074a2c04096802b17e626947278ec31d7a3a5475a8dab1bfa083c0a180dd0f891d763488fb90ff23fdc2b38c0304d6000461982a313a60eac4ac8413134a37747068e2f1d7a3ad40a3875c93a7159c616818508263ee434887f91fee300c4d28ddd1c1a3af46fe8eb5027e1d76081916080031d740af8529211e1a6c25f83d104d630441d683a9030e0d2c172831100011d76135875d0d961b641d687e9185920f633282768ebb1a4413589970ec20eb462c8c2c800326947528e871d6236ac0008e4e84d71a444cb8c110eba12f425f84b917b64dfc21e8c0d107a02dc1358027012e274c5dc483d8eba12fc3488997097a4dfc0af869b0a520f4425c9141181a10f45f08c11134a20f4837818724c20ebc1c4834a907b1a444cb81ff17ba06441d08af518491d763488c111fa2307436d871b0ff23fdc3ae8c31221e0e8c15b839f07220b9418e81db004e02dc4d2883c98631a443fc8ff718220a8c16683a304d621464d28d631bba38bc4288e0c8ebb30743ae86d90d9630c41d7816518b71fa42944c259d2a3a1c7618ebd1d6a37f40a180e90f89307662d8f010d22265c60882a30ace1d844008bdd032205646128c1d075e09ac1664c258e0618c439c8529082611145ee8c2498b71a444cb8c2d0ec23166209937e98af37f46f48c558d2637e2629ce550b8e39fa5d0c6931d6100365d0800c989f01c41c54c4b81f603cc8b140099d02398c7488df91b4a036c0a1800898930cb41938e8c988f37d46f383231bd931063db8170987b057c34d4c3b863204b261cc4bf06e130d66a38d630d263572619c07300de14a2615cc2b1b8d30c66168413185f20b43b04c2d8b0a457a615cddd0d263762614d2051d0d309e78d8e12984b466c0c84c0183ce3002611c5e91445308621380a887773ba41dd8f8c983f3c1c4fe831c983b304495a43bba3fa0eea60dc1790715305e314863908750e2e4a0838b12fd23f68dc89a711f927564ea8a50982b2fe417a82ef1c65304e8dc80309823021c8b64c0f829a1f12605c6270c6e18c451e827486e3302c1b84c0d8e72168c38d8f1718170c245fe4c09845227b2603ca5115820ddc53d4c0595ba2a0c1bb8a5897a3108c9ab4ac5843627f2136c26304da190a4d2c69113491e063c08bd0934b2b144d24c03881a0fba600c4b708792ff60af906497f719942204b3ba52a0662323c6470dde46dc59d4b918cd62e4254fc23306f22a7a5fcce351cd60bc46e14bf785c200c25fac02b040125fe4bf803097e74ac437f81dc97e3056494a4bef8c92427c5f6c6f520112fae0a087c497d3106c7cd4be7843a27f25e8cbd11b5a050c6da4be5806e00e401a8d2a84f309e43df4be382ca088c1a54be1881a3eca5efcbdf1d1637cc1938e5e97bf2f7c6f583231bc92f7e192832d1cad2f762b3922c90cf1b4c4334bdb8c5e48725b8c09116e12ee64e889e10a510c868fe810706412e860728ba08aaf039c2ab4b93a1361a34837400d801a2e823c0c147177100360748b92800f001c5ed800c8157023479d80bf0f7e0aa4055400d80761e043c680ad001a421a5edc78d23092f66029821b01112f560c58e02907b358c6ee883d1c5d27ae4f5850697a718bc121823b21bd0d1610b8344975f039c5d74bd18292) (ReplayFast.packedGroup 6 0x95472640a797423aaa006d26f18f10026004800d07420c3c25f84bd00b249c43488117032a158c2768c8f18b1003600483a10d22002425680a70012003407993c30a42059461380ab176e49847e883470702046c63a8571191603444f9411b98562cf429f84ef032637a2079c69103ce12b45008c8f08b603c423290fd18c6011c9308c2f0d9a3032023c9a51ac638bc13c8ddc801b00241d08047001a03cc08b84ad00121a440538099184e30ac5a6943b05ca1efc3cf933101fe05ec1c0942725c503ce0238009095a1a4405380ab984e30ac13c8c34808f1a4400485210156011c8b48563022e06649b9809902223232055c4ad014f318c8a940478d220024256869d0a42318c053849f22b601b49e18c8b022e3fc458f80ab1d5e376c6b08e851b52011c71640ab895a318c0f3852102ca13bc5ae89a50bba479c2f18633017612ec25b8b1723c60c048a782e2814f111c87e89a5190e358a023c14716a1002634880ab095a148400484bd097e0ebc0798047012e060c0c392611e2a099485980a7023631dc38f84f118c20702053c097085e45a4232845f18f6142a023c0ab0012029c3488047023613b427a819a808f12fc290842f22d2158c023819a838326944e4411b8012032625f84bd18b1011e27a84f300b231b406484750c62440a004c3af2786046c2908523095a318c11683af2786046c05389d5001217c464581851d090026053811b075e02ac25680f318c64f0c290852313aa1a44645819313c6185c30682030b8a08940048801008e06147578e671c9a376c7498c231c15011e4a884eb095600dc59e8bf31ad637d46fb8283008d002600481851d81064e6158c75167a13bc3b0411b83ce148429184ad0156029c34884cf01ee10d48b484cb10ce318c21b8fd1088e158c3668703023631540cd839109e604e4137826525b6070479389a51d7a496475a411ba4c2099492d40ab81562bd408d40c98c6618f423a40ab882e046c05386911fa212b425e80bb0ebe02ac0278c8f0192158c25980d1019a2f4440d862f0cba0ebc0c18bf703aa3e1430689970d2218344d283071d6102ae08d84bd012a029c7e8869101562dec4e740ab823612f40de80a7012a12fc05584f506e102ae25e8095097e02ac0c984ed06e102ae34e8c5119ae33140a180aa837b18ac31e844282371a4405383af035a046c9e185210a4612b463181bd045b061c0c18c7d0d22313c64585f10d2607543068b5c837b1a4405383af035a046c21e83c9172e45e42568c631fa2079c2908523184209d402884f509e604e40448363180230b40de895d062608b213ac691014e0ebc0d6811b22f2308421e83c909763f445cb84ad18c6079c29085230336139441f81bd84ea185c0388bf68237079c2908523095a273c2b18fd118c60d4c0448b7b08be060c066925f03aa1b2c36a86db105a183408d843324b606f40dc822c96f7158c1a984b3084612b40cd84f509e604e497f8475184218cc05d84b706c6302c5fb483f985620fc59e8df893f7289c50b8015142927562b1846d09e6066a4e7c41708e303ec24f43858e26291a08bc19109de065a053c0a702fe0eba053c0a70132045c29189cf0ac627540858f2302f60e1439d846d08e22dea4eac9cf0ac6029c04c85210a4612b434883af02fa4b9407981d504de318c1c08b090c1a05ec01589fb2505273e05380990a46273c0858f2306fe05ea4e7c6910a42029c8b483af02fa060497293c304de0e246458c4f13aa1e3e6ed89cf1d25029e3c78c830a463c8c2b1842306fe12fc25e80a7017613c423a4c838f1e158c2908523095a1a441d7817d03aa318c3068bff934a2d723c7d3c30a421a443c784bd075e06b424f843c8f1f324c5ff817d191635846d4878f19112ffe6498c8b1bb63584716827984f250f2055cbff190602ac60c4c9383020eba648ce7b1bd20c9473948318bae20c2647c0f1288d32361c0817a88e318e43188470963f13b427a8198962f1cec1b2896f09c92c4658b854b0a8a2c4258bcb1f0a862c5a645cc8b191a2a642a28a8a991b150c2a58ab696a302345a84c8b95862a342a88aaa824b02440924c899bb645346fd4c87a27e36aa2f8ce731b8e39ec2f88de8990b35dc89f8d3a98ff15f4a3f438581324dcc1c2817a939f0bc472649519d26376c6fd89511ccd20fe61589cf186a2fcc8a180e3107d31f67498eaf1bb617c46fd4c7b8dae1b5463ccc0d1e1931de21192d698eb3b048ae8e8498db1b843728370932f271473d89971d6130be0f38435185e132c36f8c0c98cf36a489f8d60989f37647558e910be237e20e0cee913c643ec0e08c4e98cb0154018893f0772132a631c6ff2345029e08584bd012a05ec1b880a70c56110a630c6170c1a01fc10f919501a5317e3a5893493bf317c4ef8a8b0aa62a6a62fcaa9156e153454c4c5d9eca3d9c4dd4ba5974a4982313c6270c5e0a72611c323134109d6332843d22f2452413a4b438c924a224f9cac10c92308a1b1c3c9096e0b7c1708363184200c2185c30b15862d0c554430b93e62d0c1854c5b94ca005453c4c59982e0dc4315863d0875315677990a31f09314e8a5820105b60c62237c42308de10ea625c10b1cea0b640bd4c2f83ce10dc21a8f0d09961b7c937443f8e2210fa616c053037e0e2a5fbc95d072221545fb4c25a356)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x182e3058609011106e60dc944c8b870244a4942fd90923ccc92141b182064b449cf4125824a482c8944077864a244201ec0671ed60c2c2e18077007a0bf45df8ac3153a2aac7c981b10cf2299c1cc87110eb6233c251894f0dee45040ca46f7a2ca318c4328ab90dee294217ec5c313e21c0c8dc82fd02162bce0bc89f3927e42e401842fd8e06131444182fd098e0f3c1e983470692254c49f81db0582026441e49f18b8627c43f583aa93e313141e4817916a1155e2ab8ac0936719e4907483b90762b0a2e1c03d1195120e468886f11a63fec2f988370dce2d0203bcf6b00ed0ac67f2912880ef00f403b82b1090626cc4f844838ad22d241e488fd11950ac677988ca82cf197c2e1407780ee05e40bb82b080ef059c03b803d090627c65608ac3143e29ec55e8a9114cd232e3758abe91572b049748a1e89074f042b444338cd622aa0b3c077086615a40c58bd1079e0eb416083490256059a219c077007a15a4584842327822fec2308f2b09050a7e3858ba680ef00f404c8569031610cc0c68655056201dc08c89a716122714263829f0e06301a2abca5106f6287a241c9f315790a7e70b8def1b96155c94b403d9ed600f2066c0f7053d00f64b78989075a15a401e80cc8587029418d403d81fa120c1d5822700790336066896e853f428c8aa40cd8ad20eb416189f10322118c07780cd053e31dc1e488fd060d0b0e161896e90a3250c87844338216026415842c3886626242b4810b056202640bc818d0585178e2f3861885870eb42238b31166e0b0c15384772782178c589946d15ea19ac34c88971d9a2bca2f1cb09060d0ac60bd91b916a2250c1c583c906d20ac45ed443392de15a45a6807727822624262842309120eb421983ab044e178c16688cb10a101de26283d30792026498192e3074e01fc03e8b5122ee05ec0ed807706952d468dc89a700612d3626285690846111c0c68b09169a2fec2308b311efa0c1a5a6c4351311059e1d3816705812cde59b857b1a9a44fc6c94b379a6a44fc6b84b31966215ec6b9913f1a6d2cc66cc913f1aa52c5e36c84c286eb2a1452d837514512c4e5408ad906f2289249cc93915492c0e50b839514292bd6324864b14511e0e570878314552bce9a88f8914c528b652b8ad906ee2a0246dc08111b52806579837b166d0a7e14f85790af6386a1a2c151068927a612292e6877f104420583be822f194408b429f9d5215f470e41f783ee0a7a4f2c21d182927761bc89fa93ab0de41bd8a488ebf2a143af8adc93a71c1c5168726939f19ac77b853693372a745468ab90e2219dc326920e8e6f266c39b44938932124c044423d847a00c24e4cead0af6387a4c4cebf1c5615e4713473793ba1cdc714496f92de26224cdc56d0ae215bc711499981b22dc242bc41f10ae40724cbc41f10ae504a4c4ce2d0af63b124b7c56d0ae238aa4b2c57b1c31254630f88bc923f18b431a86b290cf18ec372896f1f090e3e1c78ad690a30b0c3af8b4b0a72206a1c7ca81071e29b241fc0b30715206e62d8ab28ef700545324761978e2d9c00a8b568ebf459c57046f3979a2da400a8b588dd72b0c358ca67002a29ea349c65d26cd178ea458ab28ab3195c320824b17b6110c24c8f0c88d71a0c9fe445b8ca2116a232c41b082e1ac222dc2330ef50b7620d84170d690aee2098b02856b013c02a846c84d70ad4316902a837b3b8c4cc41178c9a2882069d46f13d1002600485a10b461a444d28b3081934b2489e889c808f0c946e44009819200242908523022e0e8c0698c0921fa033405b85630846458c23584f3008e0652069c56308c903262908009022e0e7c0de89e501a613bc27684eb0a462f646048ff70bc603245ff40d380120e7c1d181bd13ca013c348852305762f6460489ed245a034c42e8ff704d6027c27a85df05ba21421b8c3711c4e15c476043718ade15f471641bd86e213b42778009074606445e5845b097a06f461c445b80120e8c08b8bcb0b2613ac277839f099e1e0422d85591909116e2c985591c410dc600483a30332002427991fb0746045c0cb8bcb0ce21a4a08bc52306e2002408b8691082e176c2b186910012105c2ed80fd17b23dfc5e583a317f2011e7fb8199008e042c791837f00f50dc6004815900a2244c27a84f3239a255c274811717960e8c16e8c63008d045e0048691082e176c1d193f71fa200240ac8051122613d427991cd12ae045c16ec4f5097e0dc47fb845a822f00240ac80511226088420b82c107460e7c34885db05ba0e4442a84f300a2045c09c86ea85bb13cc028831d05ba0b6c08b86eb819a0e2a36ec2f11c751b565888b128d9b40f413f82831b051a767398de91b8e247c73d43db87ee0f6a349cc8b18cd0f961f2925e8c572a6454a8a75002a29822eec3b507ea0f722acc19f0f7a1efc3d48fdd0ab24b242558d6a8ab334b44538d2e89973adc75e86931cfd12ee93092e3033512ce45386f90f5d12ae3de87bf0f523f7493e8132891f05040cf4475820a451a232cff108d9116e4d28d1c86c71974828433d81b2068208dc3f702350c3e8638c52860315844e942e38c9a1bca15ac681091d09e60a0899a84eb192c4c44265841e1baa0f8c20503e10956377833c845b195c4b241c18ce615620c9c0df0569046e07186dc81271bc404940f39a62095470040ab9ac2) (ReplayFast.packedGroup 6 0xa1e192828689cf13c427341df81e2077a349d069215a0b322dac94f0bae16d21f2c71f07c9077e22f89ce8377077c0dd86928d1706dc3454b2d843a3d12582c57f14110176201805c95e746e48bb49cf8816127a4e3c15b20c91fa68ec82250cba1fa24b4cc0312d1268e37889a2938b1cc433c82311da926ce7378e3705e2371236ec6dd1ce526be25189ce9337266c2a8854f16f1266e5c18553173125c6013883a90a317bc42843ed805e0fb24b4cfbd07e1259e33685ef212d254e3288f128883125432b844092a34efc8bc849505990ae615c86830cb5245634482a0921315848d84647838617cc3234243a1064e720fbc24303ed22d6376872490b3157c83145c98cd217bc9d189af0b9120463269288901b203429389448ecf3ba414a81cf09251a5e38393ca8ce302244a286068b9b15840d7854c8b573cbc1f7454d8002163a249c6650ecd0cae2a9920e820f041c2b38a9d020e124c2e692091582124c0838a9d0b9a22d450f865114ce1d9455f86ed151a2aac2a685ab1576128c399890f06560dcc3388657115a269c8dc8c1a8b9b204455e8a8d1556153420f84a31582173455d8abf28621bb44408f750eea1a5a195c3d70e2a1d0446288c3110a21149c8832b1ea9173655e8ac1151a2aac2a6841f09461ccc48785a30e362afc38586ed094a294453382d10672173442c88c30d2f14dc80481690ce117364378915019a1c9a249ca8d153a29ec34b89091576482455f8ac10dda0f5c33987150b361cd45558a6709460b542e688a303d622042498a38921316ac08346979fa2242454e8abd15762a3456086490cda2afc37694310bde22047ac88850eea226c45b87410d2e4cd49ce45678ace4a32484cfb9020d22ae0b4882e90a34fcc9b882749077197445544a5a13a254c432445b8b3a12947f3443fa6e21a52083cfd1087e232c083890f08b5188e7fb8ab888b71c0c1bf882f2372269c579443f95822b0c54e8711121e294437a843f119619c47798a1f0ca20c2c9968abd12d226cc51c443f958229445618a9d02d22aac21f8a1f12a23b9a21fc43f02f2041c4878850887f05a45608a510dea29ec60382d3087e116c50f443f95862a745608a5114f60b4c60381690dea1c4421f8a39161220ec5468aab0946107c3118536887f2b0c21f8a9c91bf091434182bf208625a245ad0a9058e0e041d683a9035627bc1a548af895e42e23a7c9710b5e2cb48dc874f128122ae1e986ff26cd228606e94a490af17cc48447619d4237c426b8ea28de71bd48fc41c187ae0702311c7350c451a6e06889c708d5124e15f8f55116a078c2f386271ff910c680b87410ca228821dbc5ef17350a8e32486ed0cd6402490788c51186221443785ef11421354392429f8bce2842083ca9d020e2aac2518abf00022af428687650a7e159c54682a3053e2aea151c107000216ac55e429f8ce60f5c96988c1019b469455c409d9e1a03342188657013a10ea083c107157e1a6c90a86ea820f0a8c1858abf15821bb4561829f0d3614342498aab020e4f04546899b203a3fdc84088d0820f2afc15181070d361bac77983b689272afc33886ea85471a6c55f816905462a74561829f06162aac25193c110ae2a32151c169157e2b043768a9d15860a7c34d82a3020e14349718aab0c3e22bc45e87250e52179c19b8ff71572405c1b982c7074d0ede15192611e1a02746198c110322065c0ac8b290ad2124c1db429f8e0e0a7a35bd2b507551a6e7e88abf0a1a2b0c54e8abd15821c1c33586ed0c92232c34d867102d20c2c555911f0c3e2ae44578f528d370c2c94446719de620bc2ab463582be14a20dec397037a22a2316c6db233511660fa9194870f15345c442b59676065a083c163020e4a2c34d83a50d6a0e1c0b1810718222afc15a818109961baa15ac10708b20e946088163056a132e417834a88b34a2c0b1869b020e0e9435a8abf0de60c2c63a42b582c61a6c94586b5054630cc608817f02fa259c2654107a51611640b181070eca18b434d8681056a11bca1086b68c5b058c34d81ad020e18b422c863502ee05e40b186b508de0e8c16491b912da457c619841312fd18d60b183530d36058c35a846f0d6e0e8c47e89c506d518b68af810708b20b741d182c711be3a8c88d88aa88df18b431a86ac820f058c1c3869b020d0e1e0008abc820f06b422c8387056a041c185915f1822259c0bf818301a23bcc4178855097627440ec8c7528722c12083c459070e0ad40d6915f1822259c068830b020e0e8c237410788260ea44e881070ec22afa1c3c38702fe11648af840d0ce22a324e2c6e720690e1e4e2845902c60ea41c389a706da04ec050819a870f271422c8f6b0a1a237c55f8ea31c163abc60388ab06a2146c5b18b6b16d22d841c38b668997457c206867116e62e2462b8c7509ba132a4e2c3a308b2237c237cc7515791166945846f0302061c0b18b510ace457c6088be10d36104c22c81ad17ba271222cc459076d2d460b1869b0ad200047cc8abc938b2afc1d482cd1de6041c3b0c6f30ec227142f98eb088df4a2c23740a7814e39ea237cb51030e15a40b1915f17c2104c2374b5180020e8c55e82dd22bd2d3610e8b7d06952cdea0483aa966308241098e5493e30b1ca08494f881e49444f140a9849602a23adc22303b11bde042807d093d)) (q (ReplayFast.packedGroup 6 0x9724e5c051207d1da62b2810685af0b5c3b446b18ab61594561855b069a1ac2488c015148d153651b854d24051fee51b8fd10a9a41fc51c454d8a9a244451a454d899e06bc3fd8a450ac21d942a68a3e8ff71fec518491194624f0c52287fb945e005452047d1864a050c5a382850ff61ea43e88b4f1221267e8a5899e8d9b1b3473d49c78dea3b9c1bd9112937319443a0488d8cda22324c3c41f08c9236e2d08aa90e162b7a1bac66b130d0a8e38482a2847b090411e417b82f60dd224cc49911b51be606e844f0df126de0a28101248e229a4d7c41b08de50824d0c99d148a27e4543499d8c1a297c1cb8a2e930307ac732476da2820c6a2cfc59f0ed925f62468ff8813f027c97b4897a792225a4b5c7150381259e1cf83688d4b0dfc1d6400380061a9231bc0030c6d078600181e08c5b000c31647e980061fa2273c00309cd13b600184ec9247000c4e3491d8006419204ec0030139129600184a484db000c136490d800630e2006c003001923f6001919a9177000c5fe488380062b9243ec00314790d8600183608147000c0514871800625f2433c0031239219600192f48fdb000c9a5475580064c423a5c0030fd91ba600188648dcb000c93746e38006496a147c003051d0c0e001830289f3000c27c46d78006440a08ac00302291ae600190e6896f000c25b46b380064552087c003021d1ab600188ba89cb000c27246438006190a353c0030dd10cbe324832e8c770d1c1a4849a8c731c244b346298bce3e621eec3b507b9183e3bd8ab28c1b0e544ed45ff8e0e1c4c537455d883e15722d5c37f110505ee4ea8a1706ee284a018d1b9006105e6417837f02f205ea121c24304b71c2412d45a582a201722d1ca83072a29ba12dc66904b51686383912e8b033d8c7c0871314d515663358677152510e6242843888cb153c4d744618c1e16aa17ed3c105f9105611f8558804700a401141a78282069a0e5c08703950fae2c38460877702d447e41bb8da606ea033c08500cd0c1e3838b5683ef1a240fb41b984c206e217dc005175d079e82b83ba817f036405f4023804626020e5c0711339038e071890c81a70fcc1e140958cba25aa033c0871409015e32886b8803f083c4d040038006025403386e30dae30cc4db80570c761b942b2818110fa3e143a540038396019c00f80570dae02547ff887d10ce11dc286819d00060f042d18b4901a6322c315858110e23b344bb8fab15a1007e0e5801f2959072e912801f812a019c02b816328ae080ca2a841b13c616842d1927728d6183400183c10dae18e431485a51e962cac4338fff10fa2d241f58c8b1a32119400f80d3060e339c66489231885034e3588abe812b015c00183c1182e162403340578b46015c02980550eaa02545eb891a812b015c2d085a3012a245c49285eb1235025602b8051003e1d5402a805300060f046268d010282025420a87c480af320400183c1182e025407b8067082e034c31c86290b4616940e581e702be52440448203179215c44dc8b4907d6015c2778059068e2e9a02bc5a30c5218e42d280030782072c04a81e700ce305c20b815f01ee022410189b916920fac200805700760bec35987c52502311217dc9b916d21a9a0e5c05700060f0460b809501ee019c20b80d303ce057ca4880890406072c2b882fb1a2a2e042778d0117d6313217dc05700060f0460b86390b4218a42d185a50c1a51a45a48cd507d605343e28d028397000c1e0809501a6019c60b81e70bfe52440e584cf00ae31a45558fef0a5e31342778d148397019c2d085a328d61ab430640d380060f040e5805300aa1d540f38095190210545e3922f01a5072e6408bcb00ce072c00183c10c7218a42d185a523960fac24b8003078202542c184170b42168c0f385270bfe258c1018bc7245e24ec68c946f18d6272c17d4bcb8b461684306806728d6518a5e3c0570006340c6078cd4974f015c0018cff181e33425d2c2e506892da607e841712b11abe29c890a81a7000c1e085a10b46272c06946318ab64502232c6310c521192353c6310c521a9c357475580e601c43aa46b38d6631bc0a18c368d6705040a68c3e8d5b18c431486af075e1a9ea3486b28d4307fc0fc802b259d11ae02d846a8c6f1a84353462f988e0c945b4462d8e0618b2305c2cb0c6e18bc4a2860b0d5a10442dd446589de1192598c93f098d29de5988a7688cb11945924ba181f63c7a5cbce61189237d25c4cea10af23a7a5bec085010e0d2a230c46108e1184e35a867d0c2517562ea860c96f702144c148fd8cca122482843eb9e5e0faa0f0ca0d1ec2078226dc68b09b500c647e817900612dce38391dd0e512dc6105804c96af1c345ab4b6b841e085c7274b69865a396a266c2450999279e4f3819496cf1bdc0964b6395ee3a025b0c6cd1cf639541428d88964f45944f54af79cfe362473e8af71c051b5614186d48dbb18bc805469d8d3a1b746e3417b982605ea588c5d728b526a625689a9098650d428144ed89da2ff236ac6d516222c6c2a88b268e470ed41fa925707b90a1e391828696bf087426d4b5d8c163fda5acc3250e464a8a283c4ad0a0d2d5e3848b5e96a30c8c13245058a06141438f83ea96774424122829b122a27f21f1c35311fa0db41f192fe929f00c425a903a887310f49bf8ba508711b4636586d10a09) (ReplayFast.packedGroup 6 0xdc6f48061020a04047018dc702fe2ef46c48e7b05ca1f42030c0371bd2020c04380fb13c6395419382251c7606d401a81430406012409887b10f561f6440188b904ca0d0413e8dc705ca2ef40968e03004a023c73d876b050a0ed46c480cf1cfd00de0aa8079006e3a0407d817d030a060c6c48e851b8e380c081814b012239ec15887b90f761e843cc812100c2052493684df1ce5052e6e383f3082e10442058e831cfa39fc0a583b508a613541ec917b104d0c361128e868563380c74280518a5e05c201bc0791b8e0ac41d08e73029239ec0be8e03006e055402881ad030a060c74280051b12200422891290f2e1ffc5218e87061a087c1128e5516a238ea186c0891de224c420d8af71cfe135474142b180f2371c0be8e031cf2040c73d8351030606146c488011d0a0244228898f225101e673d817d1c0601640c2882f1d0a14bc8a093c313b1006603c80191d06053c0d78e1280f3147c00c81af1c2601e46f481471b8e042409e813a809b013470940198a76384c1de8481090a15ac29d8e13061a3a0c26982b100323622158c0d905620cf2269c447061a3a0c26980198a3e01e46f4830d1d0614ec24085831d0a14bc00c8e7b01e2105c0ac80510276009497b85f90b5e0ebc38b893b17724c9c5aa94811751134e223830d1d0612042c18e8500f237a46c48453283e39fa240c53b1c260c3474180791bd215ac740859101ce31fc27787bd0f7e1f0c3c9881d10561624223818f1cf63624439923b2532212413e8285005e0ecc73e8e5509a60ff41e28b11090217d474345898a76384c7408c7f0f7a1e4c073859100f237a48948a348a770c34741851f061a3a0c2c28e850b123a0403c8de902fa380c297853b1b8e040c0c18d891002024422885ad93fe030229dc079228237a2274d1090ff50c360d780791bd214342c7830d0c62371a24cc41913c50c3628680791bd215ac1868e130b1e28dc920810317a90c3624c8e8500f237a40be8e03261a040c297879d0f6a060c186449980f206146f4430d96b6362203cc1af00f1090e043820307d20ecc5874157a28a4b2203cce13061a01e42c181571d0639f42ad849880f301e42ca415780760c347098141009215ac2c18e8307fe090c6c480d9252e068450191cf1b8e1efc3e084d90406055c4278e7f1a8e3fb402a840b01ee013479b8e031ce60cec9254243861a160c7418e130ad633140c684631c06090c2dc8d47099e13649168e7f263a102c34484670d72498226fc93b1ca90c36709858f0b22013427440799c260ef470981411d02164429f80e70ad605a495f924b0a76351c2998531061a01e46c4430d81ce3fbc9258719099e04140a08c7f0f7e20743de87b50f2614346618cbf2576024437d91291cfe137c0b7867b046e111c206884907d2211c42182d51cfa0ecc44888a307fa16b41e240799c2605047408c7f0f86039c2c88049025e03ac51c8e7b19220cb472a821d126e4ad474383ad00f20c3471d453b9c2605042748e8118fe1efc430856b0a7513a62c1812f032912662bd804d1c06072c73f83f909b216e21dec04d1c05090e0a7857b01be06843df81571cfa1e7c3de87a9261a371c3188de9020a3fbc92a84cf1cfe072e22e884882af0ffc934404d9f4e01340e585711d0a062c0c68de91b1203640ab87eb1b8e040483e415783962e7c2b88e8502ae15ac7d38165198a1c0c73d80a509ca523a0e5c157009a3e9c12181cb0316160c0c68de91d0236240a08c7f0f7e3f743cf92c9117e351c6e384bd183a49c45778bdb06d1072e7d381cb1b8e49c40ce83ac839706747d3804d02ae090c2c88e85077a12646f48b75031239ec8fd8a47168e509c52e81cb0c1912660268743117d0ef60a3811d02ae105c7d3804d0e0612645ba8de9127a22fc26e879f1cfe1efc5028d8908be0ef224cc703198a133c24c4243998a29440838703099e090c6e38499927a37a427484f51cf60294353424382ca3314085888b15de4b3c25e8f31263e30a455c4157809a3e9c19b819d198a3a0c2bd81571bd21264742858f09ae294408389b70e06140c6e383d5021605749388aef259e1bf44d48abf15762b043768243205a2af224cc1571bd23a0c2bd814f009a3e9c0ce818d1b1203640d087bf0f3e22fc6e392710759055e741857b009a06746628a451cf6133c0ab8703014a13e473f83f91d0615ec0c48d8901b2280a0abcad114a101367d3819d05ca1fac6e38147009a3a0c2bd81a30f7e1f043cf884f229a37a40288157148a133c26290bb0dfe145c20384031d0e3a0424c8834809b013406c8d8903122902026cb2f099e3e9c17287eb1b8e051c01b819f0f7a1f0c3d488a71bd213cc73f8b47040608ac0268e86968f4ad47d34b2f9f4e2dd4520ca411bd12cae07380d91d02005c6c44a419f4e059417287eb1b8e39ec5209233065a395459580d501ce24ec20b8e809657371c572c147147f067c51f87be95a3062c2c74a458316163c0834a41965e371a51fc79f229928f64fd8a2a9473100c1fb83fd1d0639fc73e846909d6212251bc0d9146b063c6c44a31813252649724a2f845624c2502c571067910fe33785ef087e4fca136c65708461a0481686e504da47524fcc35112e5276e082832d0261275614180be933f086c4cf49538e5e254a3f0c38126a5097632889b90fc2))) (q (q (ReplayFast.packedGroup 6 0x140c9f586a108d616d2006c0371bd2135c0068e73035a058401f8bbd05ca222c9388e7b02fe362401b8de909ae0514024800700c204cc09a800f065a395449d83f300f2136c97240799c7600e46a384fb01ae3f4a030c0371bd2135c0a2853f000e00643d98853008315b428681070a2e272c1f98088807f39ec0bf8d89006e37a426b850d0a7e001c6e3810100823a0407d814b01122f3c4e58e5505360a144ad400d9cf600dc6f48145064a04d43d8880306820b945de8b22800f080c006833700c2380c0038e8302a200fc73d8079006e06046f48e8509ae1a74143830c807f003419b83af001a001c741815100c2380c19b8203006e06045de8de919223a1417284d7049a0d02003c0611c0600fc00683370032331403c818107523a140568dc7121a001c2788e810ade041a056c083003201e401b8de9010e2cf2030c00d003202b40578e13006e37a40a1810502ea041c26781330f66214c0708e831412145c74083ff00c103860578e13006e37a4082801902ea041c07080ad02d2064c01f4175815e384c01b8de9020a02b40b4803f02ea0384742856d1d06064e278800d066e080c662819b075251e4486869c81c300dc6f4800d0286133c09987b10fb200fc19b8203010601fc043818709d6362473d80e1209a08944f18e3b1caa0a145e24175815e384c01b8de9020a003419b820302ea3a0c64880e10a22298a0bac0af1c260064043915e81c337a40a183371cf632449508076815f067403c4097812e10bc0ef87ed019d02b60068d47015a384c0a68175071902b60578d47011e00fc0068019006e061c6f48e851cf6041403b87ab1fba02b407081df08be1d9464540af9a8e00fc00682031b12064c70980371bd2050c08281b50b4e1ebc05741b5806e37a40a180d7010601fc04380071d0210141fe84031d0e39f474189e31caa0c9c776844708a221242758e84832736240028d47007e0034101808300fe021c00c814d227e4afc0c9844708f23a044e786570c0e3cfc1f78e7d25e210041ff8c8b1d0e3a0c3e38e84815f01dc73d403f801a0cdc057803e829f12f46e340af806e0eba01fc03f00f34fa4006403f801a37a40a18e7f066e080c0578d89029e380c0c08e7b19223a1426e8453026a1ec43d787d90f3220a494e803f038e351c72a8e7d043e10d403c86f91d01053e73f80af1b1237a4082800d1cf601dc3d787992576001c74040af801a37a40a18e7f066e061c0bf8e851922380c26e8105026a1eac3d987b7103a205c0258e81015e351c21a8e7d02630fd423940af9c06023c158404b8aaa00ce73f8873089a061c742400d8406020c03f80871ce624ec111822b001a384c0198079015e04c45dc8e8101ce38ec01c8e55009600645cf91cf029e051c7418dc7097a12fc614937f0b8217845e041319ce6003470980af1d02039c115803300f2088c71d803900fe021c041893b1caa012c10181311f3e1f0c63f41318282053c0a38de91d064a3c6e340af9ce608ac0198079001a384c1118e3b007201fc0438083127639540258203003210d473e8c29015e45a421b869111aa181c341922d1b12036409892eb08c20ecc26783c511e22074741877d09e605046f441319d0e39fc5dc83b50bfa22241e240af9ce6088c1158033086a30a473e80791d0e01fc04380831276395422380af1cfe0ed48459262815f39cc1158033086a088c03f8019001a384c81684370b7e30a478f8e850ae22ae203cce87080a10047408061886a39f2019ce73001a384c6a380df044638ec01c807f010e020c49d8e55036a012c1158e87040639ec0198d8900f237a40c781891d0a380c04780af1d06072409881471b8e12f473e80610f121ed43c882b08393101420083fb1d0239f473f845f077213cc94c413181be39540258fa0815f053c2038575239d01e6101807f010e020c49d822b044638ec72a81b5007200347098d471cf600cc6c480df1d0e050419680791d0649343d7813513b6023626b8e03031a3a1203cc1411cf6351c06f822b1d0e01fc043808312763954111820300f228fc6e340799c7600e402584bd1cfa10047cf877d0f5e1f244ed93151c0649c427d4061871a351a019c0df1caa012c743808d050a49b43cb87d5233e07bc19685c5177237a40198e83029e216a006c0371bd2088c71d807f010e020c49d8e5507423c2c1a38e79065a291c17a8dc70fd6380c5bb81c8800f080c01b8337000e351c00692e5075209bc1c08c1d0d3900360438337000e351c6628061006e37a470181050286080c07d80af02621ec43d588030f9e20741a082e50b2e10dc2178435049e39f403c8e85075209bc0068e3b07d61b3c34f8e86815f0cdc01b8c9080c300dc2f84007800e00dc6f481430406020c04380fb198632fc0308e87044a278c71d8e55064e0f647018105011e04c43d887ab0fb2200c7ee87b7117207c41a083430cea0ba4179870902e214cc298878704a202ba1ecc337006e37a40bf8d891cf61a743e882e51779018601a8337006e37a40308e0302fe362464880d7164600dc6f48049097a2ef45d28e8280c300dc6f480611cf50cf629781b080c304145ac80771d061eac25e879f229a371a003ce7d00c23a1c2008203006e37a40a18337000e035c6c4818702fe3a146488e0300f314bc53240618106021c07d89e31caa) (ReplayFast.packedGroup 6 0x207413d83b30179003e00c803f000f001c3d9885300363a0c0068e13009637a40a0804d1c062c1474084351cfa0ffc2bd8516800f00dc6c480eb00363a0c0258de9001a384c003800f00ea229c23a8e7b19220cb407f8dc71c06395493a8f19250e0734930406180363a0c0258de9006e36240068e130f5601dc030806300ea229c23a80ff1b8e380c3f58f1900f63c3c93040638f5639ec0258de9001e0cb472a80770f7e006c741800d1c26050401b8d89198a135c26c8e851cfe11a4916829705321acc74080e70afe0682007c01b1d060034709804b1bd2050401b8d89001e023409a40618f5639ec3df87fd00363a0c0068e13009637a40a08e7300c2018c6488279068614440d140778f7e00347098d4701be01860068e130096123c6f4401b80c200347098b9f001a384c0258de9006e3624003801702be05946e38e73020239ec648801b0f621eac3d488030f3e1ef41329235287a38ec73c94791a8d01860258de9006e362400380611d02005c0af81651b8e39cc03b801b1cf501de0258de91b8e040473980371b1203c40068e130f561e7c91a8e7900ee018c06f8d4700f249cc70140798096415434e4077809637a4080800d1c26069c73d4061809637a40308dc70202003470980e7248101860068e1301ce012c6f480371b1200640308e85031a380c01f8fee80c3003470983bd02be0034709804b1bd2050403092bf1a8d01860258de9006e36240068e13000e03ac5db896d082639fc73e84dd252245cc23a404b806e36240068e13000e063c74280611b8e054c0258b2b002e3a042bb807701d62edc4b683f3082639fc73e844d076a11f441c881f01a501de01b8d89031e3a140c48e03001a01846e3804b1c26054c00380171d0215dc6a3838d1fba17b2025ce8300f23a042018077006e36240c78e85001a384c2ba8019009501e603b80371b12063c742800d1c2615d40308dc702a6013c00380f101120fcc2058e7f09aa280a03bc0371b12063c742800d1c2601846e38153009e001c06a80e701123a0420584111cfe39f426a83b511e101860068e13023a018407380df1d02351c32a800d1c26001c0ac8b2a80c30184006943b1c2501863df80371b120624701800d1c261e7c939404d801a0132025c03f140500de0068e13006e0ef201fc4cf020d00de01f803704fa05a405c800d000e331473d8191050a3954025810927f207fc9f59182809700341d7403f801a384c06c8dc7007e01063cf87bf287500fe6e3800d24e6384a01bc00d1c26227c3c987bd006e37a40a0919c806f00dc0068e13113e1e4c3de816901b202e40cb803f1ce605340cf403f8212003470993f909de1cac7414037801a384c44f87930f7a0364a1d8dc6801f0504895400d801a3a140c38d891cf6003c72a829b050a1fea007c00f099e00dc6f4800d1d0a06047018105030e3624024800700a600fc025802f036607dc0db89bf1c760fc401c8e7f09b23a0c020898a8097014c003898b007e09f400780371bd2003474281811c06061c6c48049000e0fcc0258e8309b239fc205840f08123a047438e7d100200ec91d879725ba4c5c7398211165a38ec5e982a0809700347428187000e06047018d89082e104c2068e811cfa39fc1da92b707b50106048841708263a0473e92bb076a417201fc03f1d06058c029800d1d0a061c6c481811c06001c0ff85c5035a262c4b68417082639fc7408e7d076a0f6a01fc00d1d0a060470181871b12024401b8de9020a39ec01f87af0f7601dc73983a113f239e201fc00f099e00dc6f484d91cfe00cc743800d1d0a061c003804108163a04400803e8083014c4c54033881e2c442eb83ec801f003474281811c06061c6c48091006e37a40828e7b001e3a0c03a87af0f3200cc7408801257649b491d80c11cfe395413e84471062003474281811c0600dc6f48105001e3a0c03a87af0f32061c6c480331d02200473d809124da395491d827d1d0e00fe926914b1c7500ce01b8de9001a3a140c08e03020a003c74180750f5e20a40c38d8901220124003803307e61064208840b1cfa39fc01d83b507ba1dbc2e28bb9036607f2019c00d1d0a03ec73d81871b12001c0d5898b179e395414d828511c9003e01b8de9001a3a140c08e7b030e3624003816300c200cc07d800e806700347428181030e0184003803300aa262a019c00d1d0a061c7408801006e37a40c08d891cfe2d8c01983f70966053a006c0371bd2001c0068e8302c600fc70180411b12013c076801712da02247408e7f0826137473e9291103221a40254061882e104c2068b62808300fc01b853f0172066a01fc00d1d06058c003801902fe362401f8e8108a201046e384bd0ade39f408383fd099e148407192591a8e39fc02a925c808305fc6c4803f1d0220040068e83006e37a400388e31cfe0154206898a807f39ec0bf8d89001a3a0c0b180371bd2001c07d8417001f2f3c0448e5505360a144aa400d803200dc6f4800d1c06003c74080fb0a7e135c0d5810500ea1ecc4298145000e0102007c4d70ae62822006c0371bd205fc6c4800d00c601a4007815b02c2371c7398a770f36085c2958e7f1d0e06dc90c400f807e2ef40078e730a560c541d4400f807e2ef40bf850d0a7e00dc0038019198a222c5778e3b042208147438e5500a62b8c7408573020e)) (q (ReplayFast.packedGroup 6 0x61c6cb421f843a397404380e1000e3a6413f87fb0c4e0a6c198817f030e49847c9900509f628f208acea5131a06dc2db821f19ca03fc08a8df1060612c435389fd256648642e28ea107e23a72181cce5131a12c4181417782ee00c218cc34707620c62214c419091201ca03ec07d025625c478644098cba1bfc1e991af1fee3e8c5a484190c290fee27a86d687e349548b984d90bb903ae10d80ea87df086c0e643d98db60c2448e404b820e0f942b283d90ff6033453d80c7157a426455f8abb0096299a1ecc3d907cb033446543d99fb2041a066c3e5143e42a41f28a1f07020f6455f86ed018e2af45338a5106720fbc3fd9387157603345618685215a46e417081ee819b031c55e8abf0f9603343f943ef87020adc7c989d703890f965338abf07b2031c55e8fd1049e0f943fd90cf14a2155c19c8ee70d86230c43780cd17090f965338abf018e2af439d885115760f9416c9211020d0f961ec80c7157a2afc154866f049e3f4452885570fce03345cd40c79556041c0638563151a107c3b48ac30a7e133c1ec872f157e1c1c3588ed914f6234446787f510de1dd453383e514a22e144d185e7080e188c80b89cd06e612a43a783350c1a441a1f2c563151a14fc3b48ac307b22afc76c88cf0d6229ec33b864521522aec50f859b11d244ea063ca670eca2b0c06387fb0c1a0f9455d81eb157e20cc2f385eb0c450f9608383ef14ce1d9456180c70c1a12b4389871f0c8a29441f288d10fea21bc55f910710f2268a1f2ca670eca2b0c30687fb0d2e2afa063c3ef020e1d945618683219e27a412285af057e032c06880c7053a322c1f88605232e0f9422c8137179d0fc654686771fa20f64783884b143e155c3289289157d0fbe55f87650dd50fb62f38ff713490fae9e185cc87bb21bc436870316821b9c2d942eb814a015c17543db8ac2041a0e0c5e903810f667e88ac084bb19a48f541c9871609741ec81070dda1c2c33f89f10bce144429c872511621dd43f7901714ca2ab416a81d70392293a12ec25d07b32afc1e5c53915650976376825d1372287c29c8a1c84bb041c4638777117a3bec461886f0dda1c2c33f85111e9e1ca42f3833707961fec22b8a1511aa179c37682a704ba3ffc7dc81c30d9629ac96685eb14d10f2e15f90051f861ad429f8edc87173f4455383cb07162a721e5c3cb154624e479e8aa887970edc54e89390b9a2aa21e2cfd1154d0ef64d38030876f3f44553838b8a722a6a1aec55f08710d6e24a86130cb50d4e399841f11190d0e43688c308610d062b19032865b12c417086a6864b0f043ac430d9016023212dc9f108324d920f2c70f072e4f2c469887b110a19242fd86ed0bde005412d93a3270a01ec3e681e505560bfe1fc899084bb0de4119825c852f1b7414b944285eb1bc4383939480f30f9c03c42f38e06120a174c2d506b5013e027880c8583013c3b3400b809e002a11ec04f04790ac6027863a8063013c01842a5809e2da20bcc04f02f10a66027860a852f013c571428b809e2cc2143c04f16b909ee027894e84f3013c4c5426f809e1292132c04f0ce1094602789f2849b013c41f403d809e00f2116c04f12fd0816027838a83e3013c21441ef809e220a0efc04f10e107560278492839b013c48941c9809e0bfa0e3c04f0f4906d60278716812b013c04a41a7809e1b1a0cfc04f0c39067602783ca8327013c1164175809e258a0a9c04f0935053e027895c8297013c4ac4135809e4972097c04f12ad0476027894c8213013c4a540f1809e12d2076c04f058103ae027894881c3013c44a40d5809e251a069c04f128902e60278942815f013c4a040ad809e24fa044c04f1e6d01ce027808880e32eac70f406fa13e4312036c66b1849015676294051d75014e3269084809f013c7e8892c809f013c49a8053124201540b4890b0a72243c0d78bbb0ab6157c481898712010156027893500a62484335864900de01b4038807311ea1c4c02a882f1de60d4c50588e10a7e1bd49be4055809e317a029c0ad035e2eec29f80ad0ab6157c48189011216128c02789350cee1c44397805500a623d4057891b283219f42f285e70c02249436d89170dda3b642cc864d0fae483c4768373106d02be47a804f126a2464a1288e4815b1abc487404fa852246c056892111ea013c2a681eb0cfe4bc47a88903124a01bc0298073121e14a42888e64809f19fca14804f00e20afc83740ad924a50a448d86690e7a014c02780ad11ca3ebc346829b054a2384153824515e20eda056c9252852246c2f780710d2201cc30a805311ea07ac734408d8cda0d7203dc70723ee176203cd0fd08363dfc10f871f0d0e4e9c25681d502b202249ac84ad03aa056487e871f0d0e4e9c20d8f7f043e1224044407785d61b5a030c5c91eb2226c0688061270a08bc87c40638cba4db2030c59b0cd217bc2e488811eb2223c44d841d1e9901361c4851b216a41841a38eda80970b541c982370cde224c2f793f303d605a435f8887025e1de4145819a80871e6491d403f8a061b442569437211900de372804280371b2c58b4019880605443bf400f862247f2006cfb91805001e0068e13077a003470980071a8e01847ee838c800f006c741800d1c26001c740857f001d001e01b8d89000e133c00d8e83009637a426b8e8509b239fc91f8e7d00c2) (q (ReplayFast.packedGroup 6 0x111c2278569001a3a7206cc0bd0022061c751856f00d6381429780451be2041425e8e9b07fa217a05ec477171200bc00881af020d01ae00881811d4615bc0858011177a11dc017810702fe40bc6cb84bd1d360ff40718a311aa100be008802f00d602f40aa8bbc817b00bc74d806b1d420ffc0228df11c0a02f47518b8b00d63a8405e80bf8ada3a8a05ec02f1d3601ac75083ff017a15ac05f40bd9c0a02f474e80451be204140178e9b00d63a841ff84cf0022056c19a8b8901f6102c5d08073030e1a4416482031b2e3a642e18006817b38140178e9b076a01146f8810500d63a8426780750f56207405e406b805e3a6c03584eb1d3a12fc67284e5099e01146f884ed060a3a240a180d91c0a041409987ab103a04c206cc181002101ae008806b1c0a03640bf8d9681b300bc74d852100d638140418e9f07fa3a8c25f84cf19ca114407192591aa23a7404c8146810700445de82e502b601146f880fb00e60d1c0bf8e891d320ea46cb87d101d63972035cea30a5e01146f88105097e148428f802f1d36133c0088ce500d63a7c07d8453278604cc3d5881d02623a7427884e71246043c16d8c8b04f6022c620406b8a3e15bc025402f897a01ac0178ea31d4215b4025406b808a00bc2c58485007d00be0178d511d42133c0088083008a37c4082808f00ea1ebc3cc801102b6061c6cb8e9901ae227493682831cba39e407c821b179e2e3c2088e9d24d63a7a017cea1005e01ac05fc4cf002201146f885b901070604702406b886a2e22017c403086a3a7a008c0451be238640418011099e01ac74f802f1d3612f42608ea1208e100c58283351c0a03fc04c8c1d23720942017c06b1d3e004470c80bf01b201146f8814101ca3a842758e9d0afa0ed4017406b8022386405f80d9010601146f8814101ee01ac74d80e51d42057c275852100e63a7410187c480d710d40414011817e386408a8ea102be12f474d80110afa3a7c035840107ea3a943e38e9c80d70454750815f01063864008857d1d3e03dc20b8073040612f474d803b017e03640228df102820124035882302620f0c74e83b324fd045670c857b0023004408340e58a1a386405f80d9010601146f881410782039473c80f5029e0454744815d034228bc0da8e9d208e13641da882083433a94108820b1c8a3974188832081b3039c06c8e9f1b2e118c0e34115810603d46728217041e08247528e451cba09a40db85d106c23cd2072ce1901ca053c10981151d11053e70c857b008a37c470c8141009248f43e181a0822b085410682071c8a3974188811520d5020e70c8011029e3dac00880bf097a3a6c0418e190afa3a7c20b8d51008a37c40ee8e05020a023c1c6878d0f121eb440f87b508ea04c40b884cf1d3a14e422e899305fa000456c41dd9c32037c0228df1028206346cb878b2591020e0258011817e00446a88e19043e15ac0228df10282020c0c692bf1c0902260e58e9a810701146f88e190282365c0d087bf1fba4b22008c0111d3e165425e8e9b0a3e149470c821f0ad602fc0228df1028200bc1d983b51d3a157c1f4402f87fa0f0c40e9292802338642b580bf008a37c40a085831d4200bc21a8e9b10420ffc0088334805f02fc2c18ea101ee386410f80451be2050402484cf09b23a740e5845d08163a6c1f4803b07fe00bc1d98fbd0e061bfc0448e050fd63c8c24a8e8901062c3c30b81dd16d5022670c821f0ad601146f8814100921cac8e7924b0f82080c42780890a3a0cec744414f9d4215ec02540bf9c323a8c2b880be828f312c27340bf809602fc28f80bf028e12fc751906312d2426c4ef4147817e12f429284b91c32087c0af8ea3008a37c474e84dd1fde381473a8285130a02640a78146850b01146f88e190282354425588f8828f164407b831900e502fe2c7804a808b0a140a680bf028e38648a08bf11b9e0114702421f81ce0a3c74f40bf817e087a131c0df04c6354205fc147017e147c2c7428f890a071a142c147043e02fc2c7421f829a012a0e3cce501ca037c06c8e791aa2365c916842f086e0a3a0a6c1471c3202fc2b88ea2828f05f470280bf1d4614bc0a38ea10ada05340d78b531d3247ec5da839507322d947c98b1a82ab1c0c846414d82fa38140a38ea1017e3a8c0c18d97012245047028dcf02064c3429792d0828f06bc0a6841712c203ec0be8e05028e13d42798155017e3a8c297821f1d323a7474483a9038e2f648e68ea51cba0c8c2e38b54829b05f4702814709e63a7426780bf1d463a7c1fb844d0306365c37c886b0aa9051e0aa813b02fa38140a38d51011e03fc05f8ea30306269c6cb80d700960e2c2a385410b59051e012817d1c0a02fc7518183134e3a6429792ab14ca29e40e283930ff502fe0c28e19050a02fc2bd8ea0817f063c0c58e051c32365c04883ef1d3a05346e78147017e3a644ea8e79054a3a7c2278998817f0fbc74e818b1c0a365c0ac80bf1d310fbe142856b16510a160c58e05029a373c0818e1908be49020a6c461228102fe0488e191d1205344cc80bf13aa113c1428e791d3e0fbc72e44698f3e4c32230ce1908be133c2778ea109fa3a741fc857b1405117e06c818f1b2d114e09e814300e63a2410fc223043d098e67280e701ca036474f8e791b2e4984332842f04c61b8c147922c876302bc9d9430381ae) (ReplayFast.packedGroup 6 0xe8c00682c3008e020c7c98ef30c1a1d1c3c14083a18206048864047874a0e8c03582c3001a011c0418fb91fa205ec15b82c70ff628b41c98a4914fe0bdc17781eb26d63012041c3a3010601d2018c06b07460034639803106d2027404480758ff6183403a408987460034639803106d20e9403582c301070adc7b5817a80630e941d1806b008e0b0c07c81ab17b20fcc639821b001a06bc36d86e7037e27f44af85c51f720adc0338083134e00c41b683b307be05f40c089eb06163aec02a80b11bf5020e3698eeb02f501ae1d1800d0356011c07c83a51d1a0bbc041821b00d605f40c08df51d5e24f426b84dd1d5a25b4753406b810601ac02383a3001a0e9474682ef035e381c025810308561e743c987b5011e37d4194893d099e027404b819b1d5e0a442a48088812f00340c38d9d012205bc1aa8096813b086c1d28fb91fa23c1460f82b702f5025e29f81e3054e15a422380c504fa2334044408f874a3a341d1800d08561e743c981af00960bbc0a4818503063abc6ce8091036215042a18545071603149e1827d0113267c52e4083808e0e8c00683a51d1a0bbc0a48b9702fa06140c18e071d5e3674048833c80d7011c1d1800d074a3a3417780f90b5646e40358b9702fa3bcc222932526c2284a035c3a50b560e8c4d38031237206ac0d780f9043631cc4af829100d607f45ec836d06d20adc85f83df02fa060436d86e7149e4b940f882590a162dfa023c0471ba60e941918dc8808f36fc6e983a3074a0b0c035804680eb0e4c543404787460034023817d1b660d441d28dc918e60db418b8dbd05da2922035d14b056e47f2023cdd31b620e940234069a146027202fd2e5088901260bd8010808b1d7c4ee946c80830f4c7c6865d235e05d201dc0870a42069a019c51f007d0046019800d04c63862006c0330022003401d8d9701ba035c74f86551aa100ee0088ea1008a37c40068dcf020205fc70281870ec201d423487aa806700440198b890066004475080bf008a37c40068dcf020204fc020803b1c310106019856b00be01a474e840b00223a840228df1001a373c080813f0092339407d8ba10cae0104267850f10920fa498e84671d360ecc33e8243161e0f0c3218073104605843d38e890246084c10b82e5202639e475282610fd101a60088ea1008a37c426c804080bf017c02280111d4237c40358e9d09b2111c6cb800d1b9e01a4259406b80660044750845d017d01a601980111d4200346e7804500d237c202fc0111d4200cc02f80be80d3143c59c405f80660044750818712c900ce02080111d4201146f8800d1b9e040409f8049099e1d8426c8e9d02421e8c0199267247a022474f4033808a37c40068dcf020204fc09087a710a6004475084d91d3a1d842678ce500d214740358e1900be3a249eb82130412103c73c8e5d08ce00cc2da828d0c6d017e101805f1d4a08541d28e7880bf05840228df1001a373c080813f081e061c09a80828023004402f8e19043e15ac035c0451be2003494b8dce80bf06bc008c0451be2017c75180111d3e00346e7806b1c32058c59c84cf09ba3a74206852880d7040407385772481017e02f806a8107365c0ab8d5080d7004474f800d1b9e38140358e1901ce2cfa035c0111d3e38140228df1001a373c080813f0242401c3ce87930f6a061c6cb8e99012201ac1c9897280d7037491d405f8302004474f8e190afa012a008c05f1c32004400682631c0a2cfc6e7405f82c6105c0228df1001a2cf46e740118022133c020c00d1b9e011459c8df0802300440c08e1904c601146f8800d15ca373a01dc0410241004675180111c3215c40834011882e457a006c00d1d3e00ec7028011082e020a008c02f00be004401d8e05020e0604751856d1d41017e0d78010807701146f881050022003474f802f00764a2c008800d1d3e03ec017815b008a37c4750807524aa1d8474e858708164c745d0865704c900ee01d8ea10022003474f802f251500ee3d587b7008a37c40a2805f1b2e01ac74d83ff0f66214c40e8105001a3a7c01d841908163a9474e84d907e2198c2f5851880771eac3db80451be2051402f8d9700d63a6c1ff809700761ebc008800d1d3e03ec0ad804900e6023c1018f9e812f003474f8011008a37c42b5858717163a8a047c81d0f6e003474f801119ca023c6a89261012e04c474e408f808a37c4082808f060605c42978ea280d701146f88105001a3a7c00884351aa2023c0b8852f030e3a8a02fc0451be204140068e9f012201ac02f80d701b6354473c80bd086a3a6a05ec00d1d3e00440ad812f1d4a1ec440187ab008a37c405e8e5d01b23a7420580e11d120c9c58c40d98b8e0fc205ec011001a3a7c07d815b008a37c40248ce517b2086c2058e9d076a0fc43b585c5036607ec149828d0d6501ae04880451be205143d787990f560414008800d1d3e03ec0ad8049247609f40358e79025e3a949268e45044201cc208840b1d363a7401d83b507e22dc43b585c51cba06cc0fd406b808a37c40a287990022003474f80fb02b6012458a8e5d09323a942038215247a169c74d84351aa1003606c8d9701ba01ac70280451be20034751852f08a20492006c0bd0022161425e8e9b07fa03646cb80dd00d638140ad800d22521e5c40f847317c23a72006c011017a161406c8d97005e))))) (q (q (q (ReplayFast.packedGroup 6 0x4543fd4117821628947e88a2915ea045c513807d9fee179c77483d30cd61c1c9f886ed11a6234443d886f0d2a1c9414a84770a1a12c47c6843d098a02bc03e81d10259045e0858a251fa228a457a866b1442289c38393f10eb217cc88f809325120f04286810106e6281c41b4115942a288c5908a10822314e403b410b8286042c51083d3169228645138707114a288c7fb85e700ee04443768ed912ea234450d886f095a0a52085c0770216044629f855120662862085c9fb0216286439d81148217289c2d48657021604440258495241210ec51483c1022e3b644698ffb210a179c2f5917f144504460888076821701dc085804b022314e4514874713f5042e320810b0cee01dc20f8a270dde1c1c2d485990e664824514811725123b641b988d311a2233c4488f750222286c25190d31fce0d54167836f142d04461b984270c82147c4fd80b906dd042e33b8077083e111c51385a902d205040a2804b241228a408b92891db20dcc46988cf1ff63dd486985371436128428f810b15e602ba085c5a9022e044408584c5098e0f041e78751210a47fc8224145828a01da0a0c0770282051e02581458a72050e7e88a28828316a432b8495088210ec98192e3079e01fc1ad413f95060de456e41358e0e0bcc9f8407780ee04c67e88ab481ff47f407f4077826a2adc39c8ab302862ac450e86ed027e2a6c256871d00ee231445e8ffb1df605040a2810110ae04c45564145895a1ba436b8a79059e02948e8414186f20dec53c86e9020101de77389b902020de403b413f82862ac455986ed026a2adc50e864b0ace0fac545804b028247a409f413582862ac450e8ab30cd61c1c7e88ab50dda05140a48147095a04d40808ee7118a230c7fd886f10ae0a5455641498dda19ac383864b0ea6483c46988ff06f621ec55681011fee433c2f382750ff5051e3a689df231e0c2a0a2cab50e9a287453c89d900ad050e0a18ab7028a2aca0a1c567028505160a18b49079228740a2837322362ad41bc837b14f204044d38178828b050c24384231f1a2ab43778a1d0c9e40cc29f8b490782195c0a28907156a0b8c94485e70cf2407c3fd41458286121c2118f8d155a2d241e08a1d02023f4476f83431569050e0a192091569050e50e86511516050c55b8677028a04041bd8ee7117a3b347b68a9b15664a2429f905f191505165598a8b02862adc33b8a1d05d6194439886570e0e051454d89df1eda4a2446988d106e60de453c873b219e46e43fd8a65266e2464557867d114a2ab42d991a10bce10742f08643109210520a2cab7026a29e45198a64826b433c32287fb14ca2abc50885eb0269050e33f81430096125432d804f001a16520a1d2f115362acc54586570ad614447ff87651f721b6455788ad11ba0f5c5568eb91fee318c3048634828307a409a8534827f3d3c1c181358bce3fdc5564133970a29ca098c6ff07a63ba40dd8866824b1c0c45786650e0642840928241047a04a414541258cca4284139827703a602cc05a80ad034d04060978a490202049452e412f94b204c43fd8a4f0e8e296c0978a57284a048a097c12f1496040452e8707149e1d1c52d86ed203a233c3ba88d110de234c7fd81310ff640241b990690da61b9c5a083c6826304cc3a38a5b149e04c40978a4b083e040452e8731203a234c46787751de6284c4a9865123421aec3a08a5306e646e441d41338e8e296c527810114ba04bc5258551083e05a452c8ed911a6233c7ba85370d8a04cc4a98381142504ce527812f1496107c0808a5d0aa205a43a38a5b0a72012c1a68131026a295c52c8ed9119e3dd429b84a90d8a1084468886f11a61bb432b849526de19dc39888e711d646e405680110e7e0a5452991a10266224209ac10114ba293c0978a4b0aa2107c33b873111ce23ac7ca846511a6233c5268f750eea416c29b842114a612a480b9121234204ce1be8239046a1dc203cc3e700f24c4a098c101070a2972097c12f1fa2296a097ca4f0a72463c025412592222962091c53900950486896804a822b09b49e0410592ee3d9c0f441018202159c5254101820a040452b8001022a012c1ed91b0822b291c08a87fb020a29342a3810114ae11ec3368fb914aa048420f8a4e82430f5c27b82f8822b041452685470202295c23d8f010e36296452a855d149d0406080867f1ea2012a082c4a7009604067e883cd14b503fe2f293490bbd01261c8804881f32d2c57040eb8da60f62073c6f1136100de432803681cb10948e440e38e760cb2070c5610ed10206370862c80cf020403340dd80f246d206cc3a9001a0eaa06bc56307c5031605781de817f03d41b040bd98ca0812006cfd1001a06bc58540b194be29c41bc8a14812f297c523837714e102262708ade80d712b429083e1050100c64fb8eae801b00c40d783a3074a01ac025800d0112025c0be8bbd008e31cc4cf909d056e027204bc089074600340d7806b009600c40ad8b77012e02763af80450351025e035803102b606bc1d18b77012e012c1d282b701da01d44cf8047228206142908eaf0ada3ab204bc08907460034018815b074a0164096817b008e00ac15b895e811f2654039408987463daa041c30b1d5d01ae7dc803102b60e8c1d293c32282011c10d81fd158a3c1c0158c3a808f18bc5cb4031874a01ac018862f02fa) (ReplayFast.packedGroup 6 0x289a018c031030e00340d581ad00a209e40a4805b095a148401d83cf098a30c4096405b80560144035827880a300c40c385630a7e4f0c02881ad0356003404381af00960dcc0a481e313c6195c46a86070cce3f4414380f900b62a5454b8811151d016e02d853915662044556405b95ba2b2c56989771ee24f72028c0870062061c0c08563035e012c015800d035606b42388fd10292278c0288ab10a722b62028c1490432001c9e184cf014e315c59c8c2b00a2033c02d81f501d6350408b91091d8611ec31540518ff6268415483810eb900e65588539006f3f4456c40319fa200341d0802b035e012c9e18031006e3a34028837f025e00e42a28a6506722aca028c75f01822d2a01bd3c3006e01444d0875f01461cbc328804b2786322c06080790d1e2b7c56a869b060e018456d4051a786012c6458f5d007218344e1403981f2012a01bc38113422c246454031874200ac0d78031161500ae0068183029206ac04183a101561c0c1c48037228204ec040802b063a086478381db04f2180c1e84037810602ac0be82e5030a0e8401b8183035e0034003800501ae01446d48e0b1d26393414180db012248ec109803905661e5c34880091d8a0d1423f8ec90b6a3aea06bc183030a003410c914b01ae3c1a028c083015605f441787030356061402883a1006e060c0d7800d000e03c418480dd134209f402d80cf08d61b5c1fd84f91ef6175408b80051d8e393c74a8dab1c1a3af41fc81510072083406d90cb2475037625680072422037406786d5183103c604180ab074200dc052831c81af019c13c40ab835606140418051074200dc0c1817d035e00340d6810100b2035c0558f070f1e0c2c078807303e6042c64540ab801a060c0d7818502fa00dc04183a10356014402c80d7000e06b40fa8689122a09e459d90e9141a428c03380a3061602aa06bc101229626843fd810910aa035a028d005213647ec028410982120a0c4d941099b1635941788d7a819f18cca0a4083830a020c08480cf010600dc0be8185001a06b408e81f9043a036208ed14b0d16215413886a8819f020c0c18185035e06ac0d68109019e4fd42eb849908da322a084d09b218e0362067c0832296060c00681ad019e09c43458b5f01b1033e0418037030605f40c281af001a06ac0d680cf021224ea06bc20119164f3c18540cfa296322c067810100b20c2c3fd87f921fa035c1418201137a1a2c49440cf819e43f4187410b82721a3c0f882a109e613fc123811c81e3021c5c98067137e322a033c9150c7e019a051cb031455019e02d868903ee1c7c1f080a300ce03c42804109a18e4c6429084ad2845040e0a084291f19033e040876c8183151440d4037801a060c01b80830ff606b40d5817d0d9a036410e893b229627940ff81f926320db4015868b037e09c47e88cf300924b3c18f408381b206bc025818302fa06148028f93038a3f4451e814d027e017ca3640378306061400681ab006e47ec802909b018201465fa813a806f00340d7818502fa060c01b8059000e3abc7038d9d1ba6322c06d80910206111c89487950f6e014201bc3a10306061400681ab006e02040418ed3200a450418e8f4301831b343fd4083835e00dc0c28082806f061475793c3071205f44178183035e00346458447000e33cc7038d9d0122036c06087951fba00dc9648d56806f28f4955826d071e0aa43fd805b0d1e00da066c017011e1b7479c408f811e005c085859513120332047c2d90e060c6c18f896706920a640dc4017819e023c00b80d9056200f400682971e7103ee1a4834700e5033e16c8fff116603644ca8d4f0db219041a48073077e0ef2047cf39049609240788641077a0efc16c80cf021203ec0474109849609240788641077a0efc06780d30759033e1a480d88047190412582490459005e16c87030e764d6c79c83bd0c82092c00b815f097a008c06784e7082e14a494585830569005e20b82d90e060c6c18f8165044601cc0a9801701f614a458f810880bf017c1d08f6a80bf06bc006804b0742001c008814f00fe088c1a3806502aa017c829875c82ab0e844d382231de645ac97c91570e950196080822b0446030c0bd837713de0194516918924ca0d5c049414f82c20d2c0d783a100220034025874d066e053c0618155013a1bb4008874d038a2b1c58489d7030e18ac33b854b1d5e382c4e9866506a2179c7fe8a7d0be60e3a0aac1af02c200341a5814f01861bb40d6804b066e1fec4ce867916e61434288838b095a069a0a7c82f219e42740bf87fb13ca2d820a4c29b16c21fea0a3d1bd21090516364835a822b34b41788d3e8147091c0518755054102f611f8369022a3bcc369873b05b21b6c35682df05c2026405e4115822a036208bc9a5159e2b5a08ac23f240e09c44828368821b1fac835810d06d5042e165815f059207340698413083611bc9bf819e81eb148c29080d280d301a45c1854116f101a62a38543173100760858a2b00ee04545129209145200741e98068803b042c5158115144a48245148077003a01a6091867f0e723efc32d80f500d100760858a2b022a289433f83cf022e125432d8f99045200720a0cff707a619747c68443083245a208ac115022f051c03b411582160fac515410b80ee042c51281170aa215142a78a190096286c9c0905921c2)) (q (ReplayFast.packedGroup 6 0x24c43782c114f9018653c85510126416c53e405d83520fac025400181ae0b4c02680cf05ca04d40a680d7026201bc02590990e6a0f14000870b0a22128c12a80a300a31bfc1e9816703aa130a026c2e500ba0b942e2804d003203e409a86f126d6078c7d787fb03d6025a026c377009a01bc162404d86ee23ec47b864905ca04d437880f900a201749b5806104fe0a9c3fd823b0099017619c809680a3192439787090bde19a437885d91066317403287cd00f62344103857901d20cfc17384d100b901362f7936b273a3fac0f188b7053a221443d868f0c7229d200cc0cf009a17bc383866b0262036c00c8a1102021fec19c89d323de4dac29f855107aa078c40a80cc809b033c2f786f1020200663a680db029a284489d4013869a19243358707002a1a4447788f314d617bc00c801318ba2e6c1b980970162029402685b314d1004e376886f273a0cdc38385ef116a05443358f5927360fe49d1820903ca005400988d901d201441b980d88033192433586ed002a23cc47781e50ff617bc2cd87311136230c4689385065e1d042ec93f1054e11dc1a7853f0c4a4f9c2248a6080270ab41578163065e1bb4383866b0c963d6443793a3273622d49ce83f902a200644c887730fb20dec41281ed25120a8c00992a682c71bb4383866b113622647ac886f0eea4e6c45a939d1dce0bfa05cc24f02a602f454386ed137222f477d845714e502ce30d88cf06ee18847d68ee481571b143608ed4811b19943f08381047e20f405981af215a0e9c5f180b8804b009415487fa804b093c04680d901561a44012864b000e27444f09397044e2ba44f69427213a2b7c3fd8a6f027e2acc117839911a633bc6ab8d9d0fb644fa046c025011a0dcc012864b06fe2b7c3fd8a6f01ba17fc52c866b0de504fe3ab8ade81570094046cadf14de03745488a82804b02341a680ab04620aa40128abf0c96159c537813f152a0e4c18682e8811b02ac0128567157e2a54154864b011a22643ba80dd15063b9c015826f14b102ae0128abf234e02aa04fc02b1ffd021e300816280df17e4012c4a70ac21d8c7c881af0b1e164401280870569009604f92f7032a0094990402b82fa00ac2fc802b1f221c6c38e856112123cf40d783eb21b22fc453693c5284e01ba0bec30100571c74083802b029d05ee1d6817f16c100ae36d90f102b600aa037c06f075d05de4e889e10a52176c4c4415d9dce0072037cf05008d00ae015871b0db6159c037836b02f61b6c38d802b0ace01bc1b4864101b246e438e86d9030206340ae8177166e05f406e80cf0ff614444c0406f86fe040406e80cf0262033416886f100dd0576015871b0e0a433c4f48101006e037406780cd06721bc40ae417da06a41e20bdc76500561c6c01b80dd019e14442b3813106b20332037c73300dd00ae015871d020e1c7479e83eb154500ae0be871b0e3a1c1436d90f1005605ec50a8afd15f22bec37686490bde060c5739069219e0dcc57585f70e81060e2f7864927e610fc44288b70af222d20bdc71d154a1c6c38e8aa10e3a298c0be802b02f61c743fd8851154505ee376871d0db641a486783731372298c0978aa311860ce49e6402b8db61d940159109031a27a2015c6db21e21c7450d817b02fa1c6c38e8705154a1fec5508a6303d6040419c82d11dce271c4618b39005505f638e83c482f742741bf80170dba022c1d280d8826704cc56f417182c2012a0b7c38914e619bc54382370b52022456f80bd0c9a166439782d507260f7440486251e8e14cc55b405f8dfe017a0b1c67d0ca61bfc2dd8d4122964004a0b4161969602f2034c06917620e1c5d1415d8cda46a20adc1110095055e110826703b2215405341558836059403940499fa2012209fcfd1027d054e7e8946c808b3f4402240b19fa202c204bcfd1012d053e7e88b06829b3f443af41359fa205ea08ecfd118e1030e7e880c2822f3f44516410f9fa22c4a085cfd115e904267e88c0481ff3f44a4540f99fa22cca078cfd1177d03ae7e8892681bb3f4456e40db9fa229c206bcfd11509033e7e88ad2819b3f4454b40c19fa224aa05ecfd115c102ae7e88b34814f3f441c840a39fa22b2a04ec21d25690246293852501d9022e1bf80cc80d71bfc035408782b20662041c10f06261a9a040ca9915aa0f5c554407982b223f2037c4a30e16166c420861080d73ba458e80fe80cf1cc476690bd0f090186384806080cb19ac44b869480c317bc12e405f90de1fc45c2937501cd002e93c86a500160d1c4f68b1e80b7003405e40518c9201ba021c77b156d00ee8678661016100c609a8a6880571fd4199400f80620364018800d035a014400781c502922d7c8a5868b04e1003e02880310022003400393c3099e00ac0d581ad029200ec49d825300b6060402f92ab0116003c7248de31afe38044fc828301b6010c3dd400f9e6a003c98386031699017e12b90531a5e47f400782e5127a34b202dc00704ae052425d8d2920a6355c14181b70ff6019c909405180624f0c0288087035600344eb84cb035e012c02d87450ebe0f2c02f8b4a80b706bc018800d13ae06ac9e18051010e132c008804b010e0d2c330809c80a3061c00881af001a06ac0d6807301f6012c02880bd0cca1d24602806518e101460d681ab00e6088c015800d097613ec01dca2b00be) (q (ReplayFast.packedGroup 6 0x341538373011604bc3fd86790bfe1d4c46988d1119e1f7c3ba815d01ba050c11890410146194c02f80da80030004040c07502e10006032803700020e040ad400195ae1bb401c80810096158c383853f06e6022415b838900021fea044c53917062bfc32889ac8103024c03ec15b006d019601c80750a7e0a9c1b9866b009601f4049801511b6042c39d837f025e1d4c03688d3119e11dc23d8ffb0eea2fb406e8065019a050c42b8687014602fc1b1407d8cd614fc2b1807d0c924a241e5407d81ba03349f8810508f6234c051887b0bc63fda03ad3c300ea027c00a4075a786024c2b3800d00a600ac0258f0102ed014e9e1801480730034040807d00720afc42e848706e100e6029800d0102066401c809300fa0dc420b80750a51020601c807d001a02045f8896e810302040ac805380a601f203ac0750ded020600681970072020409d81130112024e1c08014811300e404489d122120052044c07d00720034294896e810303bc03e8039001a0afc069872d0d02122c4d7873680fb00e4083407581a2278201cc0390095014e006896e807300344b780090072012c00680f512dd013648f8f8d0289005600a838a80632b7c05e8649002a0e2c01086ed006228ac0a98233017226e43fd88c5118622f4442886f1df629cc17484ad1fbe2b540d28a99156e2a7c1a98acd0e02338a018c3890cca29cc38680310ff60adc049850d024900c6539870d01110056029807503ae01340298015099e236c56f807d15b600c4025851100ea199404980810ff5024e1c48ac70662191c566403180a6013403e801515b62b7c03a8389002202f401893810ff6133c46d808983ae02060b78acc80eb01d403ec04d002a02f456f86ed099e236c0298021058e01f45d980890ff62adc2518a730e6a0b54040867d0cb5020654c867b15aa02045ef408980a60ae403ec015009a05c203ac015009a2b6c56f80bd00a60084080811d25be230c03a80890cbe01ee02f8a7280eb013400a80bd0042040496f88c310de04ca030cff7053e033a00ac02100ea1fec030801500a60e5c38886791ec6233c026814d0c3604041c49338802b008403a87fb072e1c4433c8f63119e01340a6861b020201842b588d310f6014c15382c7071e19244dd85e70a3621ec33c86490d3226ec20283970fca0a2411b8735002a44848d9844b14de228496c401594d200545644001804204040de811700020422030c04b0042018429c860e80eb01340a68053004201d403d804b0a9202cc0808389038a43cc0c38eae80f701d4029823b0e220134010873516120ae4315838f0aa63db405988d102020e24563807b002a0b545598ac90946433203dca6f14d2199487f407580ea012c030804d161901d6029802116120e54388804d057215641c7814d0b46298432480310dda0caa032c0370033006406e405380420194029807500c201ec51d94250ff501ee0268a3c80eb014c032856b00420074119807501d6030401b810b00ee463c066841f0a7a11945c6886302d605b42ce859e80eb0194029801d00421c4402684cf231e1564328837904661cd44ef8753241e234c46786bb0d7a201c448835f0a6601da029c04d14e6013451580bd02a6019403a8adb15be1bb44dc88bd1df60084119805305d101d6010804d1456054c03a85e71fee022203ac0bd15be1bb44dc88c310de231443d87df099e236c1198651126624bc45a87270a2a144c539833b00ea1dcc157825f0c3101d605e8adf0dda26e445e8efb1186133c46d8233126624bc39a82d510fe116c55b84a302d605b416b406580960444030c04d0299014e026942500e90136029806100de012c296806f009a03fc559404d80a61924037804b1f72159c376870b0a2201343a088c310de0fb439240618cfe014c26780211ea207241b9837706f20364080819304b60072029c567019a01bc02585471f72033c030803708f604c420f805312d6469405140618ace03347dc80cf07ae19cc037804b0a8e037409885110946115446084770c51014e38a81c08087147c952402180ca00840308a8680430194025802114ea4e043fd867915061c1c06b86ed11f623dc82c8a7906ba29f41e0864d00862a042f987590fba4e0c4bc81470a9e084c15585a48087008453a80650241008654187070042035c032804b0086014c540402180ca01ec032804b00420fac543402181ae2a0c3769009117a3b34324806500961c1c335920f0a7e06bc03e858d090a008203ec0650096147c1c593ef14f101ee0258a8100c2014c54340658352035a029ca830e0e29e48968a75203a234c468886f1ff629e420f80d715061bb424a94250ff6019450b9365058e0b049bf86b514fa0f042f3805280cb035c3978651046246849cc8a7d114a29fa030c06f0095017605a8072809b013403b80010202075c018804b15160dcc3248a65155a1c342f981e907ba226a026c123006300c453a8a5f0e1a010c0378a86808729e4324800102020dcc80e855105e629f40eb807c806319241bc801d07d618ac021800102020dcc0eb803114e62b34386816f283a1fea018c0150aa200c2000c2e5026a00041bb804d14fe017407c866500c229d453c853907ca4384242905907163e8c53e854f06490186172813500020ddc02e80f90e0e1bc40d483e500c20e2c7b6855311a2) (ReplayFast.packedGroup 6 0x16a000c691000100e63488038801b0d0400640658d220192026c04d001902ae4be800c810f021c00640a985720032045c08b0019005e00b800c807700ec006402f805e0032001c00300190296266800c81431a444e7409fa5aa003204dc9e90019026648f800c812f09ac006409585ba0032048c6912645023e34889e0811b1a4435540858d2250fa041c65b0019020646f800c80fb509400640718fee0032037d3e300190116022800c80d71a448384069a5e20032031c67d0019017e32c800c80bb194c006405b8d22127a02bc49500190156246800c80a71ad400640518dda1bd452c402b813e00060158f010ff609f400090f107023ee47798f5f02f60e04014400180de00340278007000200a2027c2a9003901262a88996808b00bc810403d8702016a00bc37f002d00ee017941a806f08ac0aa4027895e039200dc0df0b950036536803b15b600345498049007a01142af803b006e18343fd8ad70dda1a5c467843907921dd400d83bd06e6009a024d381007901161c7803b80de00f2006c00d007a06bc0378043002a28941c0803380160eb200dc3812152002c046400d801a00f400d87fb0cee2ac42a880370ca22b5c944837906f600848678100803701bc56d400d801a00f42238ab100de011456d8ad7046219ec01b86511562107c3978ed90e0e4f8451d80ab138a233c1bd85991eea00ec00d88ab0a6d003601e84a70a3e12b42ad867b088e2b5c019813702720034253838e801b003402483c902f1012601b8adb020229b41cc82f48083003c1bf800b0d4900f65588123006d006e00d8b6e8077006c5a24027806e006c2184023835e010c00a401b8036008c77481cf03aa318a011c01b0072008c7748ff7044a0f4c03e882d098a149c5f4817503cd006e00d8ff71dd2089401386150d0e108c01c803d006e078439d803b00bd00f600d8ff71dd2089401383bb00e6057c028402780363fdc301840880373fdc00d802708360142013cee90036073c7fb822507a61bfc01381d50986057c02e8094804f3fdc77482250c2a006c0e7802300721bfc0348027008200f42e781ef0029009e7fb8ee9044a18542e283d30e36174c8a08569007a3aec75981270e4614a402a401b804600e47748ff7044a0f4c37f8b1d2692006c03480270c2a171402485691d763acc3919141187a0152024c71b0d0a01aa013cee91fee089401c8b7a80373ba47fb82250072008c5bd8ee91fee08941e98615004e006c0af8982804f3ba47fb822503b2009c1e9806b03ce02ec24b8f0c808b266c5d68b948083038c00a403d9dd2073c1e9824d16ce0ec201dca0106ee0de457640399dd207447fb822507a6197401c8c63098a1b7c25880ad083602bc7c6844301ee026c0398be90a4e3c9c37b40399dd207447fb82250dfe04a409580af0082040a011cee91fee08941e9865d0dfe00e401d82d903a21914204861517d2213450784192262008c1028315076202641b7403b807212b47748ff7044a0f4c37f803b099200f436d871f0c2a02144c18f23047e0e041b7403d87a612b437f803b0992016439d8ff720ce038c3538507010a0b7c03185cf018900ee39d905b095a3ba47fb822507a6197437f85210a462fa4039871f01c61a9c16f80d52126067406286a3016a1a1c8b19207191e0d940544039807600f47fb8ee90dfe0f4c01d804517d21c7c39c8038808b12b4264803d0e721c74041403d806e04040108a6d136a2b6a01dc03b03ae3ba47fb822507a61bfc30a8a0f062a00f201dc03b1dd2075c256871f10fa00f608780108077416c31e8141099e0f4c20483e70b8a34143918cf8807312b41e986ff18c622ec84640298072269c1de91b9005e002c2b3806f015e00a407e915b01021b9c3494029807246e44d380af077a00a41e48b9d25ad00e6029800a801b006c26286e90259002e06c803b007a059400590a916fa03b2005c02f008a036401e8227001a00ec01c82cd13a20594294800b284d011606c803d02ca089c0e6803b077a00e4017809109c60f2421e403d80760ef401c80d9005e003401e804b0b2a03f49cb90f122322bbc7c5403d895e00bc006856b131225bc07e8f1f01c900ee01c80d9001a005402183e5134201c415289c88073036401782bd056e00ec0108011021e054c01c866b13f6015c061403b877a269c834935b095e41ac3698f8b13ea052a01cc011004204d4087815306a20d3c219803a805f00340178039009e4702017c045007a00bc0068097011e034c09b93f701420db41638048811f00bc0474097808a00f4017800d032204dc069808f96fa0362022c045001a0eac01e802f01ea0b1c3f58049077a0ee42624045807a00341d580f5095a00bc3f58b26807b0b1c0479303002a027c15f800d278200f402782bb0ad22c9442e403d858e023c9818045002a027c15f82c9001a3e2c01e895106d1023e047802f0592003435b408f802a0dac7c58045805e005408680d8805f0b1c165800d01b2023c07d8097054a104400a84c525e2008400a8045005d025e006808f012e03d400a409781b2025c0068989018d025e006804f05621652049d2a50029022606c8039075d02061df85da80eb003c00a405f814e004201cc05f0072020400082bf058e01d43fd83970cf227ec02b814c80bf008401cc08100020afc16380390a7e)))) (q (q (ReplayFast.packedGroup 5 0x3a4c02c8b87067e376c05b801b1ac10016004801500460dcc01980010202001407881af0216236c2b5834d04fa004468b8eaf1c5a068c3de8813073a0e6c335875300b6234446784a30eea1f4c03980dc8017002400a80010026063c003800b073e023402340078ff6013c003402380524ce2010c00f0a72010c0254009801200cc016800f0086056a004c00900424f0c018860f0046048c016d3c3023e012c05e813101ba26ac00c88d10e3e21bc0a6800f0082040406d8089268e2e144d194270146179c28686ff212243f40508988804b009451340178bce04040048001017a1fec3f980da8023005c0d78015048a00b41b683731f0a1b4c42a853f0ad600042d780330022042c065818f24c200d4026839f24ea2df43ad800700be189c8ca806b003a16f4a1980f3134a2c0495f8d6280bf0274145404d875e0a44023403594e629bc9e380da805b06040014017a19e0052008c015048a1cec0018f85275a064436986db00b201e47c5400582162adc0988ab306ea2872001c0030ad614fc2ca818b0ac2147c008818d0abe00540198007260605a4017800b087a01b41cf837f057612f4424878100ea0f4c2c980051f2e02445f28bc316d60bec71093768023000c2ca8561054e005439d8033031a007400882a902921fec12289151eb6458c9bf92e300fe3b3c39084b680230a9c0228595012a0132001c55f000600b42ad818b0ad6038400882a7031a160c2c3853f00664dcc00e8b6d02920ab4154849709221fec1228915263a2e441d7800512762f9c09e906906e6016c4bd8de1006a03248e78da707f2368a001c02d0e76156c00882a7031a160c2c380a5008a005c1d6805f06ce4594262842d0396000c04f90c70291004623b856b0a7e05a4070855f0ab600b4019801100db236c085806d156e2a64554841f0cda142486940759b1e352c08d8e8e80e701443a0405f8fd62ef41d7403d805e4ce2009c02b0026002c99c40338056004c01e803280b72a941e28b431551004e1c48012805b161c2c1809280270e040044011805e001a004c101002a4f0c004855b009605840a68021136a053a004c015002201d40808373014e00849e1807b00be1fec11d82b7161205343158bed0cda22f476680090a3e16342488477092e00b45f7813700e6116404285810026168a004c04b0012022402d873680f7017c3fd80a9029a1bd4010812314ca41cc55b405f804209f44d088a9101e232446b80ad00be0534010827d134222a440788d71192202409f901723be01ec56640ad97da02f47d480da805b06544f3802d02321412008c011020200841bb80152786053202dcb7d284e) (ReplayFast.packedGroup 4 0x54019815b0006001400a80330039000e0008005002a011419b8003007a0dcc0d7808b00a216843288073118622f44378ecd000e2a6c5598f6d00121ca2003c0010006001400a803d06e606bc045865100e622f476688c310de011419b80510b4240740058aa51512001c394400b9d9a001400a80030946153c30f880500ce05a433c82cf09d1002654580078a1a02aa002c021001e001c5328005020200040198ab3143a3b9c1bd88c30fe221bc0b980e7170a2ab40e185e700ba3502003c81b00070004001800700d20052003c02b000700040018ad500c62adc01780830245000e56f86ed156e0004017812300fa00ec02b80830ff6179c04c937f1f1a0f04566864d0b6221dc43a934d14e5000600380030096002400a83b71f1223444228001061600cc0ad8077003203748998511223e0f54051802700723fdc1de883b002e01948cb4007801200540008171000706bc42c8009002a06bc001800586fe00a435240038012005400089df035e00cc2b5810100460dcc0028025000e0e7c04780110006055c0058059170e063c05b801b002637fc70a8db71c1e0ce400f4013834627043df8fdd0025006e08a8d4a80274b2495f8d6c801706bc0018009002a00cc08580010322002c01a401180120054019808f004a04042b58e2d10ba)) (q (ReplayFast.packedGroup 3 0x50c01b859508ee25ac06780db00de0b443f180a2801700040048045035e00bc2af80550156025c01b80528013000c06e8003000e02f406d8713000200241e281310016033420f901d11a62344437800d0ff6433c04d8081020206340c489a30a1a00fa006c003019a036c00380bd0e6200140a1800104fa4684051808700c1002e0018009078a0014000800c8013000c00380bd01b61c4c02580050002144400488d1108a21bc4d18101219e20bc098860d02d2128c899804907aa01c40664009800200bc0018007017a25dc24e80cd0cf23d743fd4007a78600ac00a4005800200cc00a8069000600cc0a64003800a) (q (ReplayFast.packedGroup 1 0x53400080090076002400081af01160114a1385e700060024098800b019a107c0d780010116040400380bd023e0f142a78045066e00f41b9802f000a) (ReplayFast.packedGroup 0 0x70006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32553 : (runProg 6 (evenMask 217) (s32553,get4 s32553 0) p32553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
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
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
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
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h46 h64 h78 h79 h91 h95 h96 h102 h106 h109 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32553 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3585,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z969 u91 91),Z4708,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1834 4),Z6030,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2693,(R (R Z7319 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨(R u68 Z170 68),Z3786,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1135,(R (R Z4822 u14 14) u78 78),Z1135,Z1135⟩,⟨(R Z2056 u38 38),(R (R Z6346 u64 64) u128 128),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 Z2835 117),(R (R Z7677 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4008 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1315,(R Z5170 u109 109),Z1315,Z1315⟩,⟨Z2236,Z6646,Z2236,Z2236⟩,(R u121 Z2981 121)⟩,⟨⟨(R u79 Z735 79),(R Z4302 u124 124),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u96 Z1528 96),(R Z5725 u109 109),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2479 u64 64),Z6969,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R (R Z4762 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1888 53),Z6114,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2729 53),(R (R Z7473 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3833,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1179 u95 95),(R (R Z4871 u14 14) u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2083,Z6410,Z2083,Z2083⟩,⟨Z2892,(R (R Z7762 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4036 u14 14) u78 78),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1340,Z5292,Z1340,Z1340⟩,⟨(R u106 Z2270 106),Z6717,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R (R Z3050 u91 91) u124 124)⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4406,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u96 Z1644 96),Z5796,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7020,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3415⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3701,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z4781 u14 14) u78 78) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6194,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u117 Z2751 117),(R (R Z7521 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3875,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1219 96),(R (R Z4887 u14 14) u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2182 106),(R (R Z6490 u64 64) u128 128),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2921 57),(R (R Z7841 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4134,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1415 u32 32),Z5401,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2402,Z6816,Z2402,Z2402⟩,(R Z3180 u64 64)⟩,⟨⟨Z859,Z4598,Z859,Z859⟩,⟨Z1712,Z5838,Z1712,Z1712⟩,⟨Z2610,Z7107,Z2610,Z2610⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3743,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1103,(R (R (R Z4802 u14 14) u78 78) u91 91),Z1103,Z1103⟩,⟨Z2011,Z6266,Z2011,Z2011⟩,⟨(R u117 (R u102 Z2787 102) 117),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z3980 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1280 121),(R (R Z4903 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,Z6562,Z2212,Z2212⟩,(R u121 Z2941 121)⟩,⟨⟨(R u68 Z589 68),Z4238,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1473,Z5535,Z1473,Z1473⟩,⟨(R u79 Z2437 79),(R (R Z6882 u64 64) u128 128),(R u79 Z2437 79),(R u79 Z2437 79)⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨Z916,Z4658,Z916,Z916⟩,⟨Z1799,Z5962,Z1799,Z1799⟩,⟨Z2662,(R (R Z7201 u64 64) u128 128),Z2662,Z2662⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3593,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),(R Z4726 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),Z6050,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2704,(R (R Z7387 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u68 Z174 68),Z3794,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1153,(R (R Z4850 u14 14) u78 78),Z1153,Z1153⟩,⟨(R u102 Z2060 102),Z6358,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u117 Z2845 117),(R (R Z7696 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4019 u14 14) u78 78) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1320,Z5185,Z1320,Z1320⟩,⟨Z2240,Z6662,Z2240,Z2240⟩,(R u57 Z3001 57)⟩,⟨⟨(R u79 Z742 79),Z4310,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 Z1537 96),Z5734,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2498,(R (R Z6981 u64 64) u128 128),Z2498,Z2498⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R (R Z4766 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1909 117),Z6142,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2738 117),Z7480,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z225,Z3840,Z225,Z225⟩,⟨Z1186,(R (R Z4875 u14 14) u78 78),Z1186,Z1186⟩,⟨(R u57 Z2102 57),Z6430,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2901,(R Z7782 u95 95),Z2901,Z2901⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4042 u14 14) u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1351,Z5301,Z1351,Z1351⟩,⟨(R Z2293 u124 124),(R (R Z6730 u64 64) u128 128),(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4418,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5810,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2560,(R (R Z7035 u64 64) u128 128),Z2560,Z2560⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3722,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z4785 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1979,Z6214,Z1979,Z1979⟩,⟨(R u53 Z2755 53),(R (R (R Z7538 u64 64) u95 95) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u79 Z316 79),Z3879,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u96 Z1226 96),(R (R (R Z4891 u14 14) u78 78) u124 124),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2186 106),(R Z6498 u95 95),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2929 57),(R (R Z7852 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4174,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1432 96),Z5408,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2407,Z6831,Z2407,Z2407⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z887,Z4618,Z887,Z887⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5843,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2634,(R (R Z7127 u64 64) u128 128),Z2634,Z2634⟩,Z3489⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3753,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1114,(R (R (R Z4807 u14 14) u78 78) u91 91),Z1114,Z1114⟩,⟨Z2021,Z6286,Z2021,Z2021⟩,⟨(R u53 Z2807 53),(R (R Z7632 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z3986 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1290,Z5072,Z1290,Z1290⟩,⟨Z2219,(R Z6578 u95 95),Z2219,Z2219⟩,(R u121 Z2945 121)⟩,⟨⟨Z599,Z4252,Z599,Z599⟩,⟨(R Z1495 u95 95),Z5568,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2448 u109 109),(R (R Z6900 u64 64) u128 128),(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3317⟩,⟨⟨Z928,Z4676,Z928,Z928⟩,⟨Z1813,Z5978,Z1813,Z1813⟩,⟨Z2667,(R (R Z7237 u64 64) u128 128),Z2667,Z2667⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3603,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z986 4),(R (R Z4751 u14 14) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),Z6082,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2715,Z7428,Z2715,Z2715⟩⟩,⟨⟨(R u1 Z186 1),Z3805,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1161,(R (R Z4854 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u102 Z2067 102),Z6374,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2859,(R (R Z7722 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4025 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1328,(R Z5260 u109 109),Z1328,Z1328⟩,⟨Z2248,Z6682,Z2248,Z2248⟩,(R u57 Z3011 57)⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4350 u91 91),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R Z1551 u78 78),Z5746,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6995,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3683,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),(R (R Z4770 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u102 Z1957 102),Z6162,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 Z2742 117),Z7499,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3859,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R Z1203 u32 32),(R (R (R Z4879 u14 14) u78 78) u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6450,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2908,(R (R (R Z7796 u64 64) u95 95) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4046 u14 14) u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1364,Z5308,Z1364,Z1364⟩,⟨(R u46 Z2302 46),(R (R Z6778 u64 64) u128 128),(R u46 Z2302 46),(R u46 Z2302 46)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u96 Z804 96),Z4528,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5819 u109 109),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2581,(R (R Z7052 u64 64) u128 128),Z2581,Z2581⟩,Z3428⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3729,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1082,(R (R Z4792 u14 14) u78 78),Z1082,Z1082⟩,⟨Z1986,(R (R Z6232 u64 64) u128 128),Z1986,Z1986⟩,⟨(R u53 Z2762 53),Z7567,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u79 Z327 79),Z3883,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u57 Z1239 57),(R (R (R Z4895 u14 14) u78 78) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2191,Z6522,Z2191,Z2191⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z566 4),Z4192,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1450,(R Z5424 u91 91),Z1450,Z1450⟩,⟨Z2415,(R (R Z6847 u64 64) u128 128),Z2415,Z2415⟩,Z3231⟩,⟨⟨Z899,(R Z4632 u109 109),Z899,Z899⟩,⟨(R u102 Z1750 102),Z5859,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2646,(R Z7142 u95 95),Z2646,Z2646⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3758,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1123,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1123,Z1123⟩,⟨Z2027,Z6310,Z2027,Z2027⟩,⟨(R u53 Z2817 53),Z7641,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1302,(R Z5101 u91 91),Z1302,Z1302⟩,⟨Z2223,(R (R (R Z6598 u64 64) u95 95) u128 128),Z2223,Z2223⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4282 u109 109),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1499 u95 95),(R Z5717 u109 109),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u46 Z2458 46),Z6936,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3325⟩,⟨⟨Z941,Z4686,Z941,Z941⟩,⟨Z1817,(R Z5994 u95 95),Z1817,Z1817⟩,⟨Z2675,(R (R Z7256 u64 64) u128 128),Z2675,Z2675⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z999 68),(R (R Z4757 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),(R (R Z6100 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2721 53),(R (R Z7452 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3827,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1174,(R (R Z4858 u14 14) u78 78),Z1174,Z1174⟩,⟨(R u102 Z2072 102),Z6394,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2883 u64 64),(R (R (R Z7740 u64 64) u95 95) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4031 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1336,Z5283,Z1336,Z1336⟩,⟨(R Z2266 u42 42),(R (R Z6706 u64 64) u128 128),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u57 Z3015 57)⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R Z4362 u91 91),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨Z1571,(R Z5792 u109 109),Z1571,Z1571⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7004 u95 95),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3386⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3691,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1039 53),(R (R Z4777 u14 14) u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u102 Z1969 102),Z6178,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u117 Z2747 117),Z7510,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z281,Z3866,Z281,Z281⟩,⟨Z1212,(R (R Z4883 u14 14) u78 78),Z1212,Z1212⟩,⟨(R u106 Z2166 106),Z6474,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2914 57),(R (R Z7826 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z532 79),Z4124,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1398,Z5368,Z1398,Z1398⟩,⟨(R u46 Z2351 46),Z6787,(R u46 Z2351 46),(R u46 Z2351 46)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z843 65),(R Z4543 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),(R Z5830 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,Z7083,Z2602,Z2602⟩,Z3445⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3737,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1093,(R (R (R Z4796 u14 14) u78 78) u124 124),Z1093,Z1093⟩,⟨Z2005,Z6246,Z2005,Z2005⟩,⟨(R u117 Z2783 117),Z7586,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z3895 u14 14) u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1268 121),(R (R Z4899 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,Z6542,Z2198,Z2198⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z581 68),Z4210,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1461,(R Z5490 u91 91),Z1461,Z1461⟩,⟨Z2433,Z6867,Z2433,Z2433⟩,(R Z3235 u64 64)⟩,⟨⟨Z911,(R Z4646 u109 109),Z911,Z911⟩,⟨Z1787,(R Z5867 u124 124),Z1787,Z1787⟩,⟨Z2658,(R (R Z7162 u64 64) u128 128),Z2658,Z2658⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3776,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1127,(R (R (R Z4818 u14 14) u78 78) u109 109),Z1127,Z1127⟩,⟨Z2035,Z6330,Z2035,Z2035⟩,⟨(R u53 Z2821 53),(R (R Z7651 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z3994 u14 14) u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1310,Z5160,Z1310,Z1310⟩,⟨Z2230,(R (R Z6628 u64 64) u128 128),Z2230,Z2230⟩,(R u121 Z2977 121)⟩,⟨⟨(R u79 Z639 79),Z4292,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1509,Z5721,Z1509,Z1509⟩,⟨(R u46 Z2465 46),Z6949,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3339⟩,⟨⟨(R Z964 u91 91),(R Z4698 u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1827 4),Z6018,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2681,(R (R Z7282 u64 64) u128 128),Z2681,Z2681⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3586,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,Z4714,Z970,Z970⟩,⟨(R u4 Z1836 4),Z6034,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2695,(R (R Z7342 u64 64) u128 128),Z2695,Z2695⟩⟩,⟨⟨(R u68 Z171 68),Z3787,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1137,(R (R (R Z4823 u14 14) u78 78) u124 124),Z1137,Z1137⟩,⟨(R u102 Z2057 102),(R (R Z6348 u64 64) u128 128),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u117 Z2836 117),(R (R Z7681 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4016 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1316,Z5173,Z1316,Z1316⟩,⟨Z2237,(R (R Z6650 u64 64) u128 128),Z2237,Z2237⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u79 Z736 79),(R Z4303 u124 124),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u96 Z1530 96),(R Z5728 u109 109),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2485,(R (R Z6970 u64 64) u128 128),Z2485,Z2485⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),(R (R Z4763 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6118,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u53 Z2732 53),Z7474,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3835,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1180 u95 95),(R (R Z4872 u14 14) u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u57 Z2095 57),(R Z6414 u95 95),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2895,(R (R Z7767 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4038 u14 14) u78 78) u124 124),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1346,Z5293,Z1346,Z1346⟩,⟨(R u106 Z2272 106),Z6719,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3072⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z4410 u124 124),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1646 96),Z5798,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7021 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3718,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z4782 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6198 u95 95),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u117 Z2752 117),Z7528,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z304,Z3876,Z304,Z304⟩,⟨Z1221,(R (R Z4888 u14 14) u78 78),Z1221,Z1221⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z6491 u64 64) u128 128),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 Z2922 57),(R (R Z7842 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4158 u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1419 u32 32),Z5403,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2403,Z6818,Z2403,Z2403⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z864,Z4606,Z864,Z864⟩,⟨(R (R Z1734 u38 38) u42 42),Z5839,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2611,Z7108,Z2611,Z2611⟩,Z3472⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3745,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1105,(R (R (R Z4804 u14 14) u78 78) u91 91),Z1105,Z1105⟩,⟨Z2012,Z6270,Z2012,Z2012⟩,⟨(R u117 Z2788 117),(R (R Z7622 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z3982 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1282 u91 91),(R Z5058 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2215,(R (R Z6565 u64 64) u128 128),Z2215,Z2215⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z590 68),(R Z4242 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1478,Z5552,Z1478,Z1478⟩,⟨(R u79 Z2445 79),(R (R Z6883 u64 64) u128 128),(R u79 Z2445 79),(R u79 Z2445 79)⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨Z917,Z4666,Z917,Z917⟩,⟨Z1802,Z5966,Z1802,Z1802⟩,⟨Z2663,(R (R Z7214 u64 64) u128 128),Z2663,Z2663⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3594,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z980 4),(R Z4727 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),Z6058,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2705,(R (R Z7396 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨Z175,Z3797,Z175,Z175⟩,⟨Z1155,(R (R (R Z4851 u14 14) u78 78) u109 109),Z1155,Z1155⟩,⟨Z2062,Z6362,Z2062,Z2062⟩,⟨(R u117 Z2846 117),(R Z7699 u95 95),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4020 u14 14) u78 78) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1322,(R Z5215 u91 91),Z1322,Z1322⟩,⟨Z2241,Z6666,Z2241,Z2241⟩,(R u57 Z3002 57)⟩,⟨⟨(R u79 Z744 79),(R Z4314 u91 91),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u96 Z1539 96),Z5736,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6989,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R (R Z4767 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1913 117),Z6146,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2739 117),(R (R Z7482 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3841,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1192,(R (R (R Z4876 u14 14) u78 78) u109 109),Z1192,Z1192⟩,⟨(R Z2105 u42 42),Z6438,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2904,(R (R (R Z7786 u64 64) u95 95) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4043 u14 14) u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1355,Z5302,Z1355,Z1355⟩,⟨(R u46 Z2296 46),Z6734,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3076⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4518,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5812,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2576,(R (R Z7036 u64 64) u128 128),Z2576,Z2576⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3725,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4788 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1981,Z6222,Z1981,Z1981⟩,⟨(R u53 Z2757 53),Z7550,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3880,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u96 Z1228 96),(R (R Z4892 u14 14) u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6506,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z561 4),(R Z4178 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5409 u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2409,(R (R Z6838 u64 64) u128 128),Z2409,Z2409⟩,(R Z3209 u110 110)⟩,⟨⟨Z888,Z4620,Z888,Z888⟩,⟨(R u102 Z1744 102),Z5845,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2635,(R Z7128 u95 95),Z2635,Z2635⟩,Z3491⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3754,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1116,(R (R (R Z4808 u14 14) u78 78) u91 91),Z1116,Z1116⟩,⟨Z2024,(R (R Z6290 u64 64) u128 128),Z2024,Z2024⟩,⟨(R u53 Z2808 53),Z7633,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z3987 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1296,Z5079,Z1296,Z1296⟩,⟨Z2220,(R Z6582 u95 95),Z2220,Z2220⟩,Z2946⟩,⟨⟨Z618,(R Z4254 u91 91),Z618,Z618⟩,⟨(R Z1496 u95 95),Z5571,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2454,(R (R Z6916 u64 64) u128 128),Z2454,Z2454⟩,Z3319⟩,⟨⟨Z935,Z4678,Z935,Z935⟩,⟨Z1814,Z5982,Z1814,Z1814⟩,⟨Z2668,Z7242,Z2668,Z2668⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3606,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z987 4),(R (R Z4752 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),Z6090,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2716 u124 124),(R (R Z7433 u64 64) u128 128),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u1 Z192 1),Z3806,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1162,(R (R Z4855 u14 14) u78 78),Z1162,Z1162⟩,⟨(R u102 Z2068 102),Z6378,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2878,(R (R Z7731 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4026 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1329,Z5261,Z1329,Z1329⟩,⟨Z2250,(R (R Z6686 u64 64) u128 128),Z2250,Z2250⟩,(R u57 Z3012 57)⟩,⟨⟨(R u79 Z753 79),(R Z4354 u91 91),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1564,Z5748,Z1564,Z1564⟩,⟨(R Z2505 u128 128),Z6996,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3382⟩⟩,⟨⟨⟨Z35,Z3686,Z35,Z35⟩,⟨(R u53 Z1032 53),(R (R Z4773 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u102 Z1962 102),(R (R Z6166 u64 64) u128 128),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u117 Z2743 117),Z7501,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u102 Z264 102),Z3860,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R Z1207 u32 32),(R (R (R (R Z4880 u14 14) u78 78) u109 109) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2123 121),(R Z6458 u95 95),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2909 u128 128),(R (R Z7816 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4047 u14 14) u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1365,Z5309,Z1365,Z1365⟩,⟨(R u46 Z2304 46),Z6781,(R u46 Z2304 46),(R u46 Z2304 46)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z811,Z4530,Z811,Z811⟩,⟨Z1659,(R Z5821 u109 109),Z1659,Z1659⟩,⟨Z2582,(R (R Z7067 u64 64) u128 128),Z2582,Z2582⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3732,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1087,(R (R Z4793 u14 14) u78 78),Z1087,Z1087⟩,⟨Z1995,Z6234,Z1995,Z1995⟩,⟨(R u117 Z2780 117),Z7576,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z330,Z3884,Z330,Z330⟩,⟨(R u57 Z1242 57),(R (R Z4896 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2193,Z6526,Z2193,Z2193⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z574 68),(R Z4194 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1453,(R (R Z5481 u91 91) u109 109),Z1453,Z1453⟩,⟨Z2418,(R Z6851 u95 95),Z2418,Z2418⟩,(R Z3232 u64 64)⟩,⟨⟨Z901,(R Z4634 u109 109),Z901,Z901⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5861 u124 124),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2647,(R (R (R Z7144 u64 64) u95 95) u128 128),Z2647,Z2647⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3762,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1124,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1124,Z1124⟩,⟨Z2028,Z6317,Z2028,Z2028⟩,⟨(R u53 Z2818 53),(R (R Z7642 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z3991 u14 14) u78 78) u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1303,Z5111,Z1303,Z1303⟩,⟨Z2224,(R (R (R Z6600 u64 64) u95 95) u128 128),Z2224,Z2224⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4286,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1500,Z5718,Z1500,Z1500⟩,⟨Z2459,(R Z6937 u95 95),Z2459,Z2459⟩,Z3327⟩,⟨⟨Z944,Z4690,Z944,Z944⟩,⟨Z1818,Z6002,Z1818,Z1818⟩,⟨Z2677,(R Z7259 u95 95),Z2677,Z2677⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),(R (R Z4759 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),Z6102,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2725 53),(R Z7455 u95 95),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3828,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1176 u95 95),(R (R (R Z4868 u14 14) u78 78) u109 109),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2073,(R (R Z6398 u64 64) u128 128),Z2073,Z2073⟩,⟨(R Z2884 u64 64),(R (R Z7747 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z436,(R (R Z4032 u14 14) u78 78),Z436,Z436⟩,⟨Z1337,(R Z5285 u109 109),Z1337,Z1337⟩,⟨Z2267,(R (R Z6710 u64 64) u128 128),Z2267,Z2267⟩,(R u121 Z3036 121)⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4366 u91 91),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5793 u109 109) u124 124),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7007 u95 95),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3390⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3692,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z4778 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6182,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u117 Z2748 117),(R (R Z7511 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z291,Z3868,Z291,Z291⟩,⟨(R u96 Z1213 96),(R (R Z4884 u14 14) u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2176 106),Z6482,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2916 57),(R (R Z7831 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4126,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1403,Z5371,Z1403,Z1403⟩,⟨(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),(R (R Z6792 u64 64) u128 128),(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z845 65),Z4546,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),(R Z5831 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2607,Z7093,Z2607,Z2607⟩,Z3446⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3739,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1095,(R (R Z4797 u14 14) u78 78),Z1095,Z1095⟩,⟨Z2007,Z6250,Z2007,Z2007⟩,⟨(R u117 Z2784 117),(R (R Z7587 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3963 u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1270 121),(R (R Z4900 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2200,Z6546,Z2200,Z2200⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z583 68),Z4220,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1469,(R Z5493 u91 91),Z1469,Z1469⟩,⟨(R u79 Z2434 79),(R (R Z6868 u64 64) u128 128),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3237⟩,⟨⟨Z913,Z4650,Z913,Z913⟩,⟨Z1788,Z5947,Z1788,Z1788⟩,⟨Z2659,(R (R Z7171 u64 64) u128 128),Z2659,Z2659⟩,Z3527⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3778,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1128,(R (R Z4819 u14 14) u78 78),Z1128,Z1128⟩,⟨Z2038,Z6338,Z2038,Z2038⟩,⟨(R u53 Z2822 53),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z3995 u14 14) u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1311,Z5161,Z1311,Z1311⟩,⟨Z2232,Z6630,Z2232,Z2232⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4294,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1518,(R Z5722 u124 124),Z1518,Z1518⟩,⟨(R u46 Z2467 46),Z6956,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3341⟩,⟨⟨Z966,(R Z4699 u124 124),Z966,Z966⟩,⟨(R u4 Z1828 4),Z6022,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2684,(R (R Z7291 u64 64) u128 128),Z2684,Z2684⟩,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),Z4718,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),Z6038,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2698,(R (R Z7361 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R u68 Z172 68),Z3789,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1146,(R (R Z4824 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u102 Z2058 102),Z6350,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u117 Z2843 117),(R (R Z7686 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4017 u14 14) u78 78) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1317,Z5174,Z1317,Z1317⟩,⟨Z2238,(R (R Z6652 u64 64) u128 128),Z2238,Z2238⟩,Z2999⟩,⟨⟨(R u79 Z738 79),Z4306,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1531,(R Z5730 u109 109),Z1531,Z1531⟩,⟨Z2487,Z6976,Z2487,Z2487⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),(R (R Z4764 u14 14) u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6126,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2736 53),Z7476,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3837,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1181 u95 95),(R (R (R Z4873 u14 14) u78 78) u124 124),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u57 Z2097 57),Z6422,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2897,(R (R Z7768 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R (R Z4040 u14 14) u78 78) u124 124),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1347,Z5296,Z1347,Z1347⟩,⟨(R u106 Z2279 106),Z6721,(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z4411 u124 124),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1649 96),Z5800,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7026 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3418⟩⟩,⟨⟨⟨Z88,Z3719,Z88,Z88⟩,⟨(R u117 Z1064 117),(R (R Z4783 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6206,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2753,(R (R Z7530 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R Z307 u15 15),Z3877,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u96 Z1222 96),(R (R Z4889 u14 14) u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z6492 u64 64) u128 128),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u57 Z2926 57),(R (R Z7847 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4162,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1420 u32 32),Z5404,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2404,Z6827,Z2404,Z2404⟩,(R Z3206 u128 128)⟩,⟨⟨Z882,(R Z4610 u124 124),Z882,Z882⟩,⟨(R Z1736 u42 42),Z5841,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2613,Z7115,Z2613,Z2613⟩,Z3475⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3746,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1110,(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),Z1110,Z1110⟩,⟨Z2013,Z6274,Z2013,Z2013⟩,⟨(R u117 (R u102 Z2789 102) 117),(R (R Z7626 u64 64) u128 128),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z3984 u14 14) u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1288,Z5059,Z1288,Z1288⟩,⟨Z2216,(R (R Z6568 u64 64) u128 128),Z2216,Z2216⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z592 68),Z4246,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1479,(R Z5559 u109 109),Z1479,Z1479⟩,⟨(R u79 Z2446 79),Z6898,(R u79 Z2446 79),(R u79 Z2446 79)⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨Z924,Z4670,Z924,Z924⟩,⟨Z1805,Z5970,Z1805,Z1805⟩,⟨Z2665,Z7221,Z2665,Z2665⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3595,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),(R Z4728 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),Z6074,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2713 u124 124),(R (R Z7397 u64 64) u128 128),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u1 Z176 1),Z3801,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1156,(R (R Z4852 u14 14) u78 78),Z1156,Z1156⟩,⟨Z2064,(R Z6366 u95 95),Z2064,Z2064⟩,⟨(R u117 Z2847 117),(R (R (R Z7704 u64 64) u95 95) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4021 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1325,(R Z5217 u91 91),Z1325,Z1325⟩,⟨Z2242,(R (R Z6670 u64 64) u128 128),Z2242,Z2242⟩,(R u57 Z3003 57)⟩,⟨⟨(R u79 Z746 79),(R Z4326 u91 91),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u96 Z1541 96),Z5737,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R Z2502 u110 110),Z6990,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1018,(R (R Z4768 u14 14) u78 78),Z1018,Z1018⟩,⟨(R u102 Z1951 102),Z6150,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u117 Z2740 117),(R (R Z7487 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3854,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1195,(R (R (R Z4877 u14 14) u78 78) u109 109),Z1195,Z1195⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6442,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z2906 u128 128),(R (R (R Z7790 u64 64) u95 95) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4044 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1358,Z5305,Z1358,Z1358⟩,⟨(R u46 Z2297 46),(R (R Z6747 u64 64) u128 128),(R u46 Z2297 46),(R u46 Z2297 46)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4522 u109 109),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5813,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2577,Z7038,Z2577,Z2577⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3726,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1070,(R (R Z4790 u14 14) u78 78),Z1070,Z1070⟩,⟨Z1982,Z6226,Z1982,Z1982⟩,⟨(R u53 Z2758 53),(R (R Z7565 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u79 Z322 79),Z3881,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1231,(R (R Z4893 u14 14) u78 78),Z1231,Z1231⟩,⟨(R (R u106 Z2188 106) u110 110),Z6510,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u4 Z563 4),Z4182,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1447,Z5410,Z1447,Z1447⟩,⟨Z2412,Z6843,Z2412,Z2412⟩,Z3211⟩,⟨⟨Z895,(R Z4622 u109 109),Z895,Z895⟩,⟨(R u106 Z1746 106),Z5849,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2639,Z7135,Z2639,Z2639⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3756,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1118,(R (R (R Z4809 u14 14) u78 78) u91 91),Z1118,Z1118⟩,⟨Z2025,Z6298,Z2025,Z2025⟩,⟨(R u53 Z2809 53),Z7635,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z3988 u14 14) u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1299,Z5084,Z1299,Z1299⟩,⟨Z2221,(R Z6594 u95 95),Z2221,Z2221⟩,(R u57 Z2947 57)⟩,⟨⟨Z619,Z4258,Z619,Z619⟩,⟨(R Z1497 u95 95),Z5572,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u46 Z2455 46),(R (R Z6931 u64 64) u128 128),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3321⟩,⟨⟨Z938,(R Z4682 u124 124),Z938,Z938⟩,⟨Z1815,Z5986,Z1815,Z1815⟩,⟨Z2670,(R (R Z7247 u64 64) u128 128),Z2670,Z2670⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3611,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),Z6094,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2717 u124 124),(R (R Z7443 u64 64) u128 128),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u1 Z193 1),Z3823,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1165,(R (R (R Z4856 u14 14) u78 78) u124 124),Z1165,Z1165⟩,⟨(R u102 Z2070 102),Z6382,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z2880 u64 64),(R (R Z7732 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4027 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1331,Z5266,Z1331,Z1331⟩,⟨Z2252,Z6702,Z2252,Z2252⟩,(R u57 Z3013 57)⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R (R Z4358 u91 91) u124 124),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨Z1566,Z5749,Z1566,Z1566⟩,⟨(R (R Z2506 u110 110) u128 128),Z6999,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3384⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3689,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1036 53),(R (R Z4775 u14 14) u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u102 Z1963 102),Z6170,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 Z2744 117),Z7502,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u102 Z270 102),Z3861,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R Z1208 u32 32),(R (R (R Z4881 u14 14) u78 78) u109 109),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2125 121),Z6466,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2910 u128 128),(R (R Z7817 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4048 u14 14) u78 78),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1367,(R Z5310 u124 124),Z1367,Z1367⟩,⟨Z2313,Z6783,Z2313,Z2313⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u1 Z814 1),Z4538,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R Z5822 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,Z7071,Z2585,Z2585⟩,Z3441⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3733,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,(R (R Z4794 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1998,Z6238,Z1998,Z1998⟩,⟨(R u117 Z2781 117),(R (R Z7577 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z334,Z3885,Z334,Z334⟩,⟨(R u57 Z1248 57),(R (R Z4897 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,(R (R Z6530 u64 64) u128 128),Z2194,Z2194⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z577 68),(R Z4196 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1455,(R (R Z5483 u91 91) u109 109),Z1455,Z1455⟩,⟨(R Z2423 u15 15),(R Z6853 u95 95),(R Z2423 u15 15),(R Z2423 u15 15)⟩,(R Z3233 u64 64)⟩,⟨⟨Z905,(R (R Z4638 u109 109) u124 124),Z905,Z905⟩,⟨Z1765,Z5864,Z1765,Z1765⟩,⟨Z2648,Z7156,Z2648,Z2648⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3763,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1125,(R (R Z4815 u14 14) u78 78),Z1125,Z1125⟩,⟨Z2029,Z6322,Z2029,Z2029⟩,⟨(R u53 Z2819 53),Z7649,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1305,Z5114,Z1305,Z1305⟩,⟨Z2225,Z6602,Z2225,Z2225⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4290,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1505,Z5719,Z1505,Z1505⟩,⟨Z2461,Z6940,Z2461,Z2461⟩,Z3331⟩,⟨⟨Z950,Z4692,Z950,Z950⟩,⟨(R u4 Z1822 4),Z6006,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2679,(R (R (R Z7264 u64 64) u95 95) u128 128),Z2679,Z2679⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z4760 u14 14) u78 78) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,Z6106,Z1871,Z1871⟩,⟨(R u53 Z2726 53),(R Z7456 u95 95),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3829,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1177 u95 95),(R (R Z4869 u14 14) u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2076,Z6402,Z2076,Z2076⟩,⟨(R Z2885 u64 64),(R (R Z7753 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z440,(R (R Z4034 u14 14) u78 78),Z440,Z440⟩,⟨Z1338,(R Z5290 u109 109),Z1338,Z1338⟩,⟨(R Z2268 u42 42),(R (R Z6712 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u121 Z3037 121)⟩,⟨⟨Z758,(R Z4368 u91 91),Z758,Z758⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z5794 u109 109),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3412⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3694,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z4779 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6186,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u117 Z2749 117),Z7512,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z297,Z3873,Z297,Z297⟩,⟨(R u96 Z1216 96),(R (R Z4885 u14 14) u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2177 106),Z6486,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2918 57),(R (R Z7832 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z546,Z4128,Z546,Z546⟩,⟨Z1404,(R Z5395 u109 109),Z1404,Z1404⟩,⟨(R u46 (R (R (R Z2374 u14 14) u38 38) u42 42) 46),Z6795,(R u46 (R (R (R Z2374 u14 14) u38 38) u42 42) 46),(R u46 (R (R (R Z2374 u14 14) u38 38) u42 42) 46)⟩,Z3158⟩,⟨⟨(R u65 Z849 65),Z4550,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),(R Z5833 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2608,(R (R Z7094 u64 64) u128 128),Z2608,Z2608⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3741,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1098,(R (R Z4798 u14 14) u78 78),Z1098,Z1098⟩,⟨Z2008,Z6254,Z2008,Z2008⟩,⟨(R u117 (R u102 Z2785 102) 117),(R (R Z7596 u64 64) u128 128),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3967,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z4901 u14 14) u78 78) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,Z6550,Z2207,Z2207⟩,(R u121 Z2939 121)⟩,⟨⟨(R u68 Z586 68),Z4230,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1470,(R Z5494 u91 91),Z1470,Z1470⟩,⟨Z2435,(R (R Z6873 u64 64) u128 128),Z2435,Z2435⟩,Z3254⟩,⟨⟨Z914,Z4652,Z914,Z914⟩,⟨Z1789,Z5954,Z1789,Z1789⟩,⟨Z2660,(R (R Z7172 u64 64) u128 128),Z2660,Z2660⟩,Z3530⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3780,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1129,(R (R Z4820 u14 14) u78 78),Z1129,Z1129⟩,⟨(R Z2052 u38 38),Z6342,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2833 117),(R (R Z7666 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z3996 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1312,(R Z5162 u124 124),Z1312,Z1312⟩,⟨Z2233,Z6634,Z2233,Z2233⟩,(R u121 Z2979 121)⟩,⟨⟨(R u79 Z732 79),Z4296,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5723,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u46 Z2469 46),Z6957,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3351⟩,⟨⟨(R Z967 u91 91),Z4702,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1831 4),(R (R Z6026 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2689,(R (R Z7292 u64 64) u128 128),Z2689,Z2689⟩,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3591,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z976 4),(R Z4722 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),Z6046,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2699,(R (R (R Z7369 u64 64) u95 95) u128 128),Z2699,Z2699⟩⟩,⟨⟨(R u68 Z173 68),Z3792,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1151,(R (R Z4825 u14 14) u78 78),Z1151,Z1151⟩,⟨(R u102 Z2059 102),Z6354,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u117 Z2844 117),(R (R Z7687 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4018 u14 14) u78 78) u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1319,Z5176,Z1319,Z1319⟩,⟨Z2239,Z6654,Z2239,Z2239⟩,(R u57 Z3000 57)⟩,⟨⟨(R u79 Z740 79),Z4308,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1533,(R Z5731 u109 109),Z1533,Z1533⟩,⟨Z2489,Z6980,Z2489,Z2489⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z4765 u14 14) u78 78) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6130,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2737 117),(R (R Z7478 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3839,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,(R (R Z4874 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u57 Z2100 57),Z6426,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2898,(R (R (R Z7781 u64 64) u95 95) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4041 u14 14) u78 78),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1349,Z5297,Z1349,Z1349⟩,⟨(R u106 Z2281 106),Z6725,(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4414,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5801,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7030 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3420⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3721,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1977,Z6210,Z1977,Z1977⟩,⟨(R u53 Z2754 53),(R Z7536 u95 95),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3878,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u96 Z1223 96),(R (R Z4890 u14 14) u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R u106 Z2185 106) u110 110),Z6494,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u57 Z2927 57),(R (R Z7848 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4166,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1431 96),(R Z5405 u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2406,(R (R Z6828 u64 64) u128 128),Z2406,Z2406⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z885,Z4614,Z885,Z885⟩,⟨(R (R Z1737 u38 38) u42 42),Z5842,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2623,(R (R Z7117 u64 64) u128 128),Z2623,Z2623⟩,Z3488⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3749,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1113,(R (R (R Z4806 u14 14) u78 78) u91 91),Z1113,Z1113⟩,⟨Z2014,Z6282,Z2014,Z2014⟩,⟨Z2806,(R (R Z7631 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z3985 u14 14) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1289,Z5064,Z1289,Z1289⟩,⟨Z2217,(R Z6574 u95 95),Z2217,Z2217⟩,(R u121 Z2944 121)⟩,⟨⟨Z595,Z4250,Z595,Z595⟩,⟨Z1481,Z5566,Z1481,Z1481⟩,⟨(R u79 Z2447 79),Z6899,(R u79 Z2447 79),(R u79 Z2447 79)⟩,(R Z3263 u95 95)⟩,⟨⟨Z926,Z4674,Z926,Z926⟩,⟨Z1808,Z5974,Z1808,Z1808⟩,⟨Z2666,(R (R Z7226 u64 64) u128 128),Z2666,Z2666⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3596,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),Z4730,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),Z6078,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2714 u124 124),(R (R Z7410 u64 64) u128 128),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u1 Z180 1),Z3803,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1158,(R (R Z4853 u14 14) u78 78),Z1158,Z1158⟩,⟨Z2066,Z6370,Z2066,Z2066⟩,⟨(R u117 Z2848 117),(R (R Z7717 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4024 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1326,Z5228,Z1326,Z1326⟩,⟨Z2247,Z6678,Z2247,Z2247⟩,(R u57 Z3010 57)⟩,⟨⟨(R u79 Z749 79),(R Z4346 u91 91),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1544,Z5745,Z1544,Z1544⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z6991 u64 64) u128 128),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R (R (R Z4769 u14 14) u78 78) u91 91),Z1023,Z1023⟩,⟨(R u102 Z1954 102),Z6158,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2741 117),(R (R Z7488 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z3858,(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨Z1198,(R (R (R Z4878 u14 14) u78 78) u109 109),Z1198,Z1198⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6446 u64 64) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z2907 u128 128),(R (R (R Z7795 u64 64) u95 95) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z493,(R (R Z4045 u14 14) u78 78),Z493,Z493⟩,⟨Z1363,Z5306,Z1363,Z1363⟩,⟨(R u46 Z2299 46),(R (R Z6763 u64 64) u128 128),(R u46 Z2299 46),(R u46 Z2299 46)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4526,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5814 u124 124),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2580,Z7042,Z2580,Z2580⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3727,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,(R (R (R Z4791 u14 14) u78 78) u109 109),Z1076,Z1076⟩,⟨Z1984,(R (R Z6230 u64 64) u128 128),Z1984,Z1984⟩,⟨(R u53 Z2760 53),(R (R Z7566 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z323,Z3882,Z323,Z323⟩,⟨Z1235,(R (R Z4894 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2189,Z6514,Z2189,Z2189⟩,(R u121 Z2932 121)⟩,⟨⟨(R u4 Z564 4),Z4190,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1449,(R Z5412 u124 124),Z1449,Z1449⟩,⟨Z2413,Z6845,Z2413,Z2413⟩,Z3230⟩,⟨⟨Z897,(R Z4626 u109 109),Z897,Z897⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5856,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2645,(R (R Z7136 u64 64) u128 128),Z2645,Z2645⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3757,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1119,(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),Z1119,Z1119⟩,⟨Z2026,Z6306,Z2026,Z2026⟩,⟨(R u53 Z2810 53),Z7640,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z3989 u14 14) u78 78) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1300,(R Z5088 u91 91),Z1300,Z1300⟩,⟨Z2222,(R (R (R Z6597 u64 64) u95 95) u128 128),Z2222,Z2222⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4272,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1498,Z5573,Z1498,Z1498⟩,⟨(R u46 Z2456 46),Z6934,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3323⟩,⟨⟨Z940,(R Z4683 u124 124),Z940,Z940⟩,⟨Z1816,Z5990,Z1816,Z1816⟩,⟨Z2671,(R Z7248 u95 95),Z2671,Z2671⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z990 4),(R (R Z4754 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),(R (R Z6098 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2718 u124 124),(R Z7444 u95 95),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u65 Z202 65),Z3826,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1167,(R (R Z4857 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u102 Z2071 102),Z6390,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2881 u64 64),(R Z7738 u95 95),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4028 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1335,Z5267,Z1335,Z1335⟩,⟨(R Z2264 u42 42),(R (R Z6705 u64 64) u128 128),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u57 Z3014 57)⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R (R Z4359 u91 91) u124 124),(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1568,(R Z5789 u109 109),Z1568,Z1568⟩,⟨Z2507,(R (R Z7000 u64 64) u128 128),Z2507,Z2507⟩,Z3385⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3690,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z4776 u14 14) u78 78) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u102 Z1966 102),Z6174,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u117 Z2745 117),Z7509,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3862,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u96 Z1210 96),(R (R (R Z4882 u14 14) u78 78) u109 109),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 Z2164 106),Z6470,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2911 u128 128),(R (R Z7822 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u79 Z526 79),Z4122,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1394,Z5336,Z1394,Z1394⟩,⟨Z2321,(R Z6784 u95 95),Z2321,Z2321⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z840 65),Z4540,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1677 1),(R Z5823 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2601,(R (R Z7081 u64 64) u128 128),Z2601,Z2601⟩,Z3443⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3735,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1090,(R (R Z4795 u14 14) u78 78),Z1090,Z1090⟩,⟨Z2001,Z6242,Z2001,Z2001⟩,⟨(R u117 (R u102 Z2782 102) 117),Z7582,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3886,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1250 57),(R (R (R Z4898 u14 14) u78 78) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2196,(R (R Z6532 u64 64) u128 128),Z2196,Z2196⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z580 68),Z4198,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1459,(R Z5488 u91 91),Z1459,Z1459⟩,⟨Z2432,(R (R (R Z6855 u64 64) u95 95) u128 128),Z2432,Z2432⟩,(R Z3234 u64 64)⟩,⟨⟨Z908,(R (R Z4639 u109 109) u124 124),Z908,Z908⟩,⟨Z1782,Z5865,Z1782,Z1782⟩,⟨Z2649,(R (R Z7157 u64 64) u128 128),Z2649,Z2649⟩,Z3503⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3775,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1126,(R (R Z4817 u14 14) u78 78),Z1126,Z1126⟩,⟨Z2030,Z6326,Z2030,Z2030⟩,⟨(R u53 Z2820 53),Z7650,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z3993 u14 14) u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1307,Z5146,Z1307,Z1307⟩,⟨Z2226,(R (R Z6626 u64 64) u128 128),Z2226,Z2226⟩,(R u57 Z2955 57)⟩,⟨⟨(R u79 Z637 79),Z4291,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1507,Z5720,Z1507,Z1507⟩,⟨Z2463,(R (R Z6945 u64 64) u128 128),Z2463,Z2463⟩,Z3337⟩,⟨⟨Z956,Z4694,Z956,Z956⟩,⟨(R u4 Z1825 4),Z6010,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2680,(R (R Z7277 u64 64) u128 128),Z2680,Z2680⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),(R (R Z4761 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1885 53),Z6110,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2728 53),(R (R (R Z7460 u64 64) u95 95) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3830,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1178,(R (R Z4870 u14 14) u78 78),Z1178,Z1178⟩,⟨Z2081,Z6406,Z2081,Z2081⟩,⟨Z2891,(R (R Z7758 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4035 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1339,(R Z5291 u109 109),Z1339,Z1339⟩,⟨(R u106 Z2269 106),Z6716,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u121 Z3039 121)⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4398,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1643 96),(R Z5795 u109 109),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7015 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3413⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3696,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z4780 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z1973 102),Z6190,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u117 Z2750 117),Z7514,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3874,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 Z1217 96),(R (R (R Z4886 u14 14) u78 78) u124 124),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2178 106),(R (R Z6489 u64 64) u128 128),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2920 57),(R (R Z7836 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4130 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1410,Z5398,Z1410,Z1410⟩,⟨Z2401,(R (R Z6805 u64 64) u128 128),Z2401,Z2401⟩,(R u46 Z3178 46)⟩,⟨⟨(R u65 Z851 65),(R Z4590 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,(R Z5837 u109 109),Z1706,Z1706⟩,⟨Z2609,(R (R Z7106 u64 64) u128 128),Z2609,Z2609⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3742,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1100,(R (R (R Z4799 u14 14) u78 78) u91 91),Z1100,Z1100⟩,⟨Z2010,(R Z6258 u95 95),Z2010,Z2010⟩,⟨(R u117 Z2786 117),(R Z7599 u95 95),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z3978 u14 14) u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z4902 u14 14) u78 78) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,Z6558,Z2210,Z2210⟩,(R u121 Z2940 121)⟩,⟨⟨(R u68 Z587 68),Z4234,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1472,(R Z5502 u91 91),Z1472,Z1472⟩,⟨(R u79 Z2436 79),(R (R Z6877 u64 64) u128 128),(R u79 Z2436 79),(R u79 Z2436 79)⟩,(R Z3258 u128 128)⟩,⟨⟨Z915,Z4656,Z915,Z915⟩,⟨Z1794,Z5958,Z1794,Z1794⟩,⟨Z2661,Z7191,Z2661,Z2661⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3784,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1134,(R (R Z4821 u14 14) u78 78),Z1134,Z1134⟩,⟨(R Z2053 u38 38),(R (R Z6345 u64 64) u128 128),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u117 Z2834 117),(R (R Z7672 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z387,(R (R Z4005 u14 14) u78 78),Z387,Z387⟩,⟨Z1313,(R Z5168 u109 109),Z1313,Z1313⟩,⟨Z2235,Z6642,Z2235,Z2235⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u79 Z733 79),Z4298,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u96 Z1527 96),Z5724,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2472,(R (R Z6958 u64 64) u128 128),Z2472,Z2472⟩,Z3352⟩,⟨⟨(R Z968 u91 91),Z4704,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1833 4),(R (R Z6028 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2690,(R (R Z7306 u64 64) u128 128),Z2690,Z2690⟩,Z3583⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32553 ok32553)
