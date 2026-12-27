import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s37428 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260687) (lf 1022424879364341808) (lf 90117)) (node (lf 123156108083344) (lf 1080959577006932014) (lf 990888685782564896) (lf 123156108083344)) (node (lf 98530627489893313900199942) (lf 1080958476085461022) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101305041) (lf 8855419042361449857082) (lf 15101305041) (lf 15101305041))) (node (node (lf 1646725) (lf 3260741) (lf 990874390789013516) (lf 1646725)) (node (lf 3959808043) (lf 123154228576340) (lf 1044953867785797694) (lf 3959808043)) (node (lf 130306960662733) (lf 1026940568519524382) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789404901) (lf 8486529207877977800782) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5436219409) (lf 3424627) (lf 828740400922951694) (lf 5436219409)) (node (lf 11216124826914795094032) (lf 102258473943068) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8855446076609906966728) (lf 8486529189186280128556) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175194319) (lf 1080987063925211232) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805780631) (lf 94567060045854) (lf 7674539171474529533974) (lf 10805780631)) (node (lf 1405189058262794264) (lf 963882476215304220) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 123709622509721) (lf 8043618184630142189620) (lf 123709622509721) (lf 123709622509721)) (node (lf 958549) (lf 1022407285433204758) (lf 958549) (lf 958549)))) (node (node (node (lf 1335429) (lf 3195163) (lf 114355853721662) (lf 1335429)) (node (lf 88255274414894044227608580) (lf 1035926879268028468) (lf 999913477223612448) (lf 88255274414894044227608580)) (node (lf 4899528773) (lf 1026919677798285342) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076773038304280644) (lf 9372026955618059157562) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11476770955) (lf 3244369) (lf 999895883695128588) (lf 11476770955)) (node (lf 26941055082509) (lf 1035945568885194757) (lf 127558248792168) (lf 26941055082509)) (node (lf 100949364581849158054887438) (lf 1144046255204073502) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 614443) (lf 119854821228628) (lf 614443) (lf 614443))) (node (node (lf 3422773267) (lf 3359103) (lf 8560262105793049591822) (lf 3422773267)) (node (lf 3959840787) (lf 927836086473162780) (lf 3959840787) (lf 3959840787)) (node (lf 14698569875) (lf 7896044228741662457902) (lf 14698569875) (lf 14698569875)) (node (lf 132507192074449) (lf 1022408384273760268) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 50031738740763) (lf 126450682544133) (lf 828744798969462806) (lf 50031738740763)) (node (lf 1126002723126591642) (lf 1144027563506122780) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 121510733439131) (lf 8855419039062914973748) (lf 121510733439131) (lf 121510733439131)) (node (lf 2089207) (lf 1022418280818081818) (lf 2089207) (lf 2089207)))) (node (node (node (lf 565253) (lf 3326245) (lf 1022431477910601798) (lf 565253)) (node (lf 10847144907794660253702) (lf 1080966172666970119) (lf 122056797044772) (lf 10847144907794660253702)) (node (lf 15638012101) (lf 927853678659469342) (lf 15638012101) (lf 15638012101)) (node (lf 57731273252903) (lf 981896877006602316) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552835723) (lf 3440987) (lf 5682272792713718054926) (lf 112711552835723)) (node (lf 1433647) (lf 1144034161180262490) (lf 1433647) (lf 1433647)) (node (lf 131406606491791) (lf 8043618180232095678508) (lf 131406606491791) (lf 131406606491791)) (node (lf 9224444023323630321834) (lf 8265123247394833252438) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 83418980732527781374738436) (lf 98964972404764) (lf 7674566191972782178324) (lf 83418980732527781374738436)) (node (lf 3825639461) (lf 981880382318559260) (lf 3825639461) (lf 3825639461)) (node (lf 119311441748167) (lf 9371873826633658515502) (lf 119311441748167) (lf 119311441748167)) (node (lf 958563) (lf 1022408384407977998) (lf 958563) (lf 958563))) (node (node (lf 1946378261) (lf 837764097616855084) (lf 8560262110191096102934) (lf 1946378261)) (node (lf 12416589985) (lf 1008926169741606940) (lf 12416589985) (lf 12416589985)) (node (lf 123710025195735) (lf 7896125300132025040954) (lf 123710025195735) (lf 123710025195735)) (node (lf 1720444884563640382) (lf 1022424878290599968) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 204807) (lf 3211577) (lf 16846143708) (lf 204807)) (node (lf 3825606697) (lf 112158239719429) (lf 990906279042613296) (lf 3825606697)) (node (lf 14698537163) (lf 117653516222494) (lf 14698537163) (lf 14698537163)) (node (lf 62129454243941) (lf 1080977167783460942) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 113811198697611) (lf 3424615) (lf 990876589946519566) (lf 113811198697611)) (node (lf 131403519221903) (lf 1080990363332509798) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192721) (lf 1026915279752036396) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906676909) (lf 8855446081551400173658) (lf 15906676909) (lf 15906676909))) (node (node (lf 118207768879251) (lf 123154362794012) (lf 999900282278576148) (lf 118207768879251)) (node (lf 12416606375) (lf 1080962874132037660) (lf 12416606375) (lf 12416606375)) (node (lf 9076770979996205891734) (lf 9371927869829187059758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023651) (lf 1022405086275698708) (lf 2023651) (lf 2023651))) (node (node (lf 10551681742394114621454) (lf 1144008872412823596) (lf 972862187813453850) (lf 10551681742394114621454)) (node (lf 55531042054213) (lf 126451891093532) (lf 55531042054213) (lf 55531042054213)) (node (lf 193520556769360) (lf 981886979388637242) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326211) (lf 1022431475628900388) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155655) (lf 3195157) (lf 124809335144496) (lf 155655)) (node (lf 3422855203) (lf 1144009971924451374) (lf 999900283083882528) (lf 3422855203)) (node (lf 118210990497987) (lf 95663149137950) (lf 118210990497987) (lf 118210990497987)) (node (lf 123709622460577) (lf 8486511182484352008250) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1384601) (lf 3211591) (lf 7969687071156861091852) (lf 1384601)) (node (lf 11611234443) (lf 126452897726548) (lf 990906280384790596) (lf 11611234443)) (node (lf 130306960629901) (lf 1144034160575987742) (lf 130306960629901) (lf 130306960629901)) (node (lf 8855486620552901755048) (lf 1080977168320561230) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14026940559) (lf 3424633) (lf 972855590743687182) (lf 14026940559)) (node (lf 11879702697) (lf 117653515780124) (lf 11879702697) (lf 11879702697)) (node (lf 8855446076609906933904) (lf 8855473077860397006892) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16040911023) (lf 9371981942711529554020) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416393365) (lf 98964972404766) (lf 6493974572352735019030) (lf 12416393365)) (node (lf 1515673) (lf 1035940071326973980) (lf 1515673) (lf 1515673)) (node (lf 119311374549144) (lf 837768494790950964) (lf 119311374549144) (lf 119311374549144)) (node (lf 7852433461) (lf 1022425977131155478) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1335431) (lf 3408159) (lf 124809065988158) (lf 1335431)) (node (lf 99517413531813) (lf 98964972961844) (lf 1044956070567280672) (lf 99517413531813)) (node (lf 5436416069) (lf 1144013269854748702) (lf 5436416069) (lf 5436416069)) (node (lf 130307766132933) (lf 927853681478058060) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 13624270987) (lf 3391829) (lf 122055186432012) (lf 13624270987)) (node (lf 97318390292621) (lf 1080981567373705302) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609573945547) (lf 783720898799976492) (lf 122609573945547) (lf 122609573945547)) (node (lf 2056429) (lf 1080987063388209236) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 3473791) (lf 7969669061156398088212) (lf 14161191059)) (node (lf 12148170915) (lf 1008900880973791260) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486623812) (lf 8486340039101441851438) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16175177961) (lf 1022424876948422668) (lf 16175177961) (lf 16175177961))) (node (node (lf 120409073868947) (lf 131948911771655) (lf 972859988790198294) (lf 120409073868947)) (node (lf 483373) (lf 125351037141020) (lf 483373) (lf 483373)) (node (lf 122610245001371) (lf 8486529193584326639668) (lf 122610245001371) (lf 122610245001371)) (node (lf 66528440295513) (lf 1022435873004388378) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1613957) (lf 3309863) (lf 1044959921408114758) (lf 1613957)) (node (lf 127005338427555) (lf 927853682350473292) (lf 6789194543922755797030) (lf 127005338427555)) (node (lf 8560262142083443769540) (lf 1080976068271767582) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 131407277777095) (lf 8855464088253328293964) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7527046280383705464964) (lf 3318163) (lf 6789077437138304417806) (lf 7527046280383705464964)) (node (lf 26941189316623) (lf 1035951068658057312) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297806) (lf 837764096744439852) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584194637) (lf 981902374564741206) (lf 7584194637) (lf 7584194637))) (node (node (lf 83572884127876) (lf 102258473926663) (lf 6493992585651732906004) (lf 83572884127876)) (node (lf 101716973740197) (lf 1080959575597105180) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 1080959575597416494) (lf 135804250415303) (lf 135804250415303)) (node (lf 974931) (lf 1022424877082640398) (lf 974931) (lf 974931))) (node (node (lf 2214830093) (lf 927836090298646572) (lf 720660606935629850) (lf 2214830093)) (node (lf 12349472928) (lf 119854821228572) (lf 12349472928) (lf 12349472928)) (node (lf 140202833862871) (lf 8486421110491804434490) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114783967) (lf 1022435873407041568) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 598033) (lf 3326265) (lf 7674485122781442850828) (lf 598033)) (node (lf 11879653543) (lf 963883579015348302) (lf 972878680487870520) (lf 11879653543)) (node (lf 1679437) (lf 126450682986526) (lf 1679437) (lf 1679437)) (node (lf 66528037642343) (lf 8412679181188222074958) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 927837190414786694) (lf 3359083) (lf 6789122473134578204686) (lf 927837190414786694)) (node (lf 1071953480082866342) (lf 1144040757645852679) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 101553901350691461164236816) (lf 8412679162496524402732) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584211047) (lf 8855464095949909688410) (lf 7584211047) (lf 7584211047))) (node (node (lf 1253401) (lf 131948911755269) (lf 122055723302932) (lf 1253401)) (node (lf 12013854871) (lf 927843783054671900) (lf 12013854871) (lf 12013854871)) (node (lf 53332287348821) (lf 8486529190285791756334) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056403) (lf 1022418280415428628) (lf 2056403) (lf 2056403))) (node (node (lf 18144022470681) (lf 837765197128482862) (lf 990900780007997466) (lf 18144022470681)) (node (lf 97926681115941660810297348) (lf 139646433427484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025212121) (lf 1080966172667183162) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178761) (lf 1044959919126413348) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286731) (lf 3326229) (lf 1022424879901212728) (lf 286731)) (node (lf 11476983971) (lf 927840488210939956) (lf 120957016981536) (lf 11476983971)) (node (lf 127008023044291) (lf 1035923578652311582) (lf 127008023044291) (lf 127008023044291)) (node (lf 827491) (lf 8486529196882861523002) (lf 827491) (lf 827491))) (node (node (lf 1138699) (lf 3342663) (lf 720652910354235404) (lf 1138699)) (node (lf 12550758563) (lf 8053751813) (lf 990906280519008326) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 1035953265466703902) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909421) (lf 1008923970718318676) (lf 909421) (lf 909421))) (node (node (lf 11879587985) (lf 3187075) (lf 990899679691046926) (lf 11879587985)) (node (lf 11879686289) (lf 126450682544156) (lf 11879686289) (lf 11879686289)) (node (lf 6107603027) (lf 1144008871808794668) (lf 6107603027) (lf 6107603027)) (node (lf 9372026984762097385646) (lf 9372026979807314968678) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14564139161) (lf 112159246352414) (lf 7969714098252183502870) (lf 14564139161)) (node (lf 4228341811) (lf 113255335444508) (lf 4228341811) (lf 4228341811)) (node (lf 190221619183690) (lf 8265069185507607035956) (lf 190221619183690) (lf 190221619183690)) (node (lf 8523817079) (lf 138003474464790) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597579) (lf 3244321) (lf 16846143550) (lf 1597579)) (node (lf 8412526037914533249156) (lf 918836583665713159) (lf 990888686051000356) (lf 8412526037914533249156)) (node (lf 7047094345) (lf 963872580610506782) (lf 7047094345) (lf 7047094345)) (node (lf 128108474179749) (lf 1026932871938080844) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1155085) (lf 3408215) (lf 990906276626694156) (lf 1155085)) (node (lf 130304007577741) (lf 1144031962157006934) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858267791) (lf 6862999537914772619308) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056431) (lf 1080989262411497556) (lf 2056431) (lf 2056431))) (node (node (lf 12013756563) (lf 139647037456389) (lf 6493947549655459119124) (lf 12013756563)) (node (lf 1466515) (lf 94566053412892) (lf 1466515) (lf 1466515)) (node (lf 12544308436063486509076) (lf 918829987132964910) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16175177905) (lf 124809334849548) (lf 16175177905) (lf 16175177905))) (node (node (lf 119859250946194) (lf 9060679710) (lf 990899680227917846) (lf 119859250946194)) (node (lf 434205) (lf 139646433132572) (lf 434205) (lf 434205)) (node (lf 9224362949183415074970) (lf 8855473082258443518004) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 13872496543863466033208) (lf 138003608715290) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 319495) (lf 3457327) (lf 124809469624400) (lf 319495)) (node (lf 1384489) (lf 981896874993221639) (lf 120957419634726) (lf 1384489)) (node (lf 6107553867) (lf 963883575726948382) (lf 6107553867) (lf 6107553867)) (node (lf 131407143297191) (lf 9371981929517390020684) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 25840603766799) (lf 3473761) (lf 990874390923231246) (lf 25840603766799)) (node (lf 91276186993368266130636814) (lf 1035953267547095140) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53331750412365) (lf 918828890037256236) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315693613) (lf 8486529212276024311894) (lf 7315693613) (lf 7315693613))) (node (node (lf 1237015) (lf 113254932381703) (lf 6789149498030877360148) (lf 1237015)) (node (lf 134702591025301) (lf 918833285130780700) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 8412679163596036030510) (lf 118211661586583) (lf 118211661586583)) (node (lf 679987) (lf 1022435872199081998) (lf 679987) (lf 679987))) (node (node (lf 34636831121435) (lf 1026915282100977708) (lf 999887088541499418) (lf 34636831121435)) (node (lf 13624713411) (lf 1080987063388209180) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612367) (lf 927843783457488954) (lf 140202699612367) (lf 140202699612367)) (node (lf 2089201) (lf 138003608764448) (lf 2089201) (lf 2089201)))) (node (node (node (lf 79791760605869320014184452) (lf 3522875) (lf 5903624713299868942348) (lf 79791760605869320014184452)) (node (lf 12416524453) (lf 1026933973798649934) (lf 999917876880801848) (lf 12416524453)) (node (lf 12249124496039062568972) (lf 981902372551442462) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129454227529) (lf 8265123242996786741326) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2214731791) (lf 3375473) (lf 990879888481452046) (lf 2214731791)) (node (lf 1071952929991475342) (lf 1144046255204073477) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 132505178595529) (lf 8265123224305089069100) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523735143) (lf 9371981937213971415130) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972893719) (lf 8053293061) (lf 999913476418306068) (lf 5972893719)) (node (lf 1107986675349635222) (lf 1008908577555300380) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526426865737) (lf 1035923579860729902) (lf 66526426865737) (lf 66526426865737)) (node (lf 1728691) (lf 972858890016981012) (lf 1728691) (lf 1728691))) (node (node (lf 53328528793617) (lf 927837189810274350) (lf 999917874867535898) (lf 53328528793617)) (node (lf 8412634141899923931268) (lf 918828887084204062) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101321433) (lf 8412679170193105797178) (lf 15101321433) (lf 15101321433)) (node (lf 3293449) (lf 1022424878693253158) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548899) (lf 3277079) (lf 124809335210040) (lf 548899)) (node (lf 55528894341157) (lf 963869285229969460) (lf 999906880153747488) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 927840484519739422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859779) (lf 8855473085556978401338) (lf 1859779) (lf 1859779))) (node (node (lf 1812062219) (lf 3440975) (lf 999887087601975308) (lf 1812062219)) (node (lf 26941055131685) (lf 139646433132551) (lf 8560262142076933308496) (lf 26941055131685)) (node (lf 44535523139655) (lf 1080990361923141662) (lf 44535523139655) (lf 44535523139655)) (node (lf 909411) (lf 117655797940308) (lf 909411) (lf 909411))) (node (node (lf 1543675923) (lf 3416479) (lf 990906276760911886) (lf 1543675923)) (node (lf 16174686353) (lf 783720896249823260) (lf 16174686353) (lf 16174686353)) (node (lf 14698602707) (lf 8855247898978539700270) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488510992464) (lf 1022399588180606988) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 50029725442067) (lf 119855827861534) (lf 999889287296352278) (lf 50029725442067)) (node (lf 137451504287914) (lf 1026933971449659420) (lf 137451504287914) (lf 137451504287914)) (node (lf 1558295504352788506) (lf 1144013269855010868) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 8523800663) (lf 1022405086678351898) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 1022435875822960708) (lf 7158066364012550996100)) (node (lf 56628003266595) (lf 963872583764852794) (lf 7674674287159932289060) (lf 56628003266595)) (node (lf 14564270279) (lf 1035930175722176542) (lf 14564270279) (lf 14564270279)) (node (lf 8707908163813707907236) (lf 8486466156383682871372) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 81000833945388945089052676) (lf 3211609) (lf 6124985643284297842702) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 1080983766262743130) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 113813078204559) (lf 8412526040109193527340) (lf 113813078204559) (lf 113813078204559)) (node (lf 1859755) (lf 1144040757645852756) (lf 1859755) (lf 1859755))) (node (node (lf 46731190509587) (lf 94560953008135) (lf 999883789603913748) (lf 46731190509587)) (node (lf 3825639475) (lf 918829986595848220) (lf 3825639475) (lf 3825639475)) (node (lf 12618104419557713788950) (lf 8412643134799017001006) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 132506789224625) (lf 1022399588314824718) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 18143888236565) (lf 139647037456414) (lf 990906277297782806) (lf 18143888236565)) (node (lf 69823216705583) (lf 1035945568885194780) (lf 69823216705583) (lf 69823216705583)) (node (lf 15034196186) (lf 9372026952319524274228) (lf 15034196186) (lf 15034196186)) (node (lf 2056379) (lf 1022413883174158368) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1368199) (lf 3309873) (lf 122060287008856) (lf 1368199)) (node (lf 7046766631) (lf 1026932871938015239) (lf 936845484885524528) (lf 7046766631)) (node (lf 13758980291) (lf 1035941170838618142) (lf 13758980291) (lf 13758980291)) (node (lf 8781695141208057757862) (lf 963883575726997582) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81604190059559036492267526) (lf 3424613) (lf 6125012664882062114830) (lf 81604190059559036492267526)) (node (lf 91277957943849737030778894) (lf 1080989262411497479) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192783) (lf 927836089292013612) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177957) (lf 9371981935014948159574) (lf 16175177957) (lf 16175177957))) (node (node (lf 84023517438318590189256710) (lf 117653515763719) (lf 999895884231999508) (lf 84023517438318590189256710)) (node (lf 1098979476296319124) (lf 981883680853491740) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804116066455) (lf 8265123225404600696878) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007267) (lf 124809469083662) (lf 2007267) (lf 2007267))) (node (node (lf 17044242358287) (lf 94566053412869) (lf 990888685379911706) (lf 17044242358287)) (node (lf 8338874188302428700867) (lf 1080989262411497500) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144037465621479630) (lf 8855364999165921312826) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162371) (lf 1022418281489170468) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1646727) (lf 3350935) (lf 990873291277369356) (lf 1646727)) (node (lf 15637881001) (lf 1144027563506122759) (lf 120960238354494) (lf 15637881001)) (node (lf 121509793849485) (lf 1080981565829988382) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528037642281) (lf 9371927887421373104206) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3288473613) (lf 3482023) (lf 990883187016384526) (lf 3288473613)) (node (lf 62125695672337) (lf 139647037456504) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085556937) (lf 8412724198492798189612) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735087) (lf 8486529217773582450784) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825475609) (lf 139646903238684) (lf 1044957169273602068) (lf 3825475609)) (node (lf 66524279119913) (lf 102262634922012) (lf 66524279119913) (lf 66524279119913)) (node (lf 103971162662587912732344344) (lf 7527109350565335220276) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121131109) (lf 124809469132820) (lf 8121131109) (lf 8121131109))) (node (node (lf 87046200935750735069642768) (lf 1026916381478387758) (lf 999889287967440928) (lf 87046200935750735069642768)) (node (lf 1630279) (lf 981879282806915102) (lf 1630279) (lf 1630279)) (node (lf 15101321377) (lf 9371909862027747311674) (lf 15101321377) (lf 15101321377)) (node (lf 3260685) (lf 124809335062566) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 155653) (lf 3293455) (lf 1022425978875985968) (lf 155653)) (node (lf 1335331) (lf 1080959575597105159) (lf 999895885037305888) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 94566053412894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890896033) (lf 981886981401952314) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1253521) (lf 3293509) (lf 999881590043754508) (lf 1253521)) (node (lf 11745468587) (lf 123151745449991) (lf 14899970110) (lf 11745468587)) (node (lf 121510062301325) (lf 1035947767908483102) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789404841) (lf 8855464089352839921742) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9731956877) (lf 3252619) (lf 999900281875922958) (lf 9731956877)) (node (lf 11216124826914660876304) (lf 112155286552604) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8265082710607389065360) (lf 8855464070661142249516) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175194287) (lf 9372026976508780085344) (lf 16175194287) (lf 16175194287))) (node (node (lf 12416393367) (lf 95660598870021) (lf 7969687076654419230742) (lf 12416393367)) (node (lf 11511308765289616048152) (lf 981896874993221660) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123159866687688) (lf 8264979113515059462196) (lf 123159866687688) (lf 123159866687688)) (node (lf 958517) (lf 1022408384944848918) (lf 958517) (lf 958517)))) (node (node (node (lf 1597573) (lf 3244315) (lf 124808529051710) (lf 1597573)) (node (lf 99517413499043) (lf 1035926879402246196) (lf 990910676015448096) (lf 99517413499043)) (node (lf 5436416071) (lf 1035926877187244062) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076773038304280612) (lf 1144016568390189114) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13624254603) (lf 3260753) (lf 7231952416195958210572) (lf 13624254603)) (node (lf 3288702989) (lf 1035945568885194759) (lf 3288702989) (lf 3288702989)) (node (lf 12322920481182758551566) (lf 139646433427486) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13355938164704931299370) (lf 1144034160575987796) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 10134659219) (lf 3383707) (lf 122060555796494) (lf 10134659219)) (node (lf 11289668610479358230546) (lf 94563637493788) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 981902380672499858) (lf 8043618181331607306286) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175194321) (lf 1022413881831981068) (lf 16175194321) (lf 16175194321))) (node (node (lf 50031738707979) (lf 126450682544135) (lf 990893083158052886) (lf 50031738707979)) (node (lf 3959857181) (lf 117653516222492) (lf 3959857181) (lf 3959857181)) (node (lf 121510733373595) (lf 9371927873127721943092) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577781975) (lf 1022424877887946778) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1155205) (lf 3162407) (lf 1022435875957178438) (lf 1155205)) (node (lf 11745435815) (lf 102262634921989) (lf 7674728330355460833316) (lf 11745435815)) (node (lf 14564335817) (lf 112155823800350) (lf 14564335817) (lf 14564335817)) (node (lf 108203214782563847118798918) (lf 8412724216084984234060) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112711552868493) (lf 3473755) (lf 5903633721598635327502) (lf 112711552868493)) (node (lf 26941189349415) (lf 1026943869269082208) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125297862) (lf 8264979109117012951084) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941613) (lf 8412697199984778100822) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840614172431630340) (lf 98959536390151) (lf 7969714097152671875092) (lf 83418980840614172431630340)) (node (lf 3825639445) (lf 1008901980485435420) (lf 3825639445) (lf 3825639445)) (node (lf 122610110881991) (lf 963865983540953134) (lf 122610110881991) (lf 122610110881991)) (node (lf 958547) (lf 1022413881966198798) (lf 958547) (lf 958547))) (node (node (lf 1946378253) (lf 918828890909671468) (lf 122060555862038) (lf 1946378253)) (node (lf 1515697) (lf 1026940568519524380) (lf 1515697) (lf 1515697)) (node (lf 123710025195727) (lf 8043699252721969889338) (lf 123710025195727) (lf 123710025195727)) (node (lf 210015244697662) (lf 1022425977802244128) (lf 210015244697662) (lf 210015244697662)))) (node (node (node (lf 335879) (lf 3227961) (lf 127558584336488) (lf 335879)) (node (lf 7046832169) (lf 112159112495180) (lf 999913478297354288) (lf 7046832169)) (node (lf 13893197963) (lf 119852807913502) (lf 13893197963) (lf 13893197963)) (node (lf 66527500755045) (lf 113257751412814) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 783705509597364358) (lf 3457383) (lf 999883789201260558) (lf 783705509597364358)) (node (lf 96218744414351) (lf 1080990363466727526) (lf 96218744414351) (lf 96218744414351)) (node (lf 101553310987325458780586000) (lf 1080958476085788716) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906480301) (lf 1008926171352268890) (lf 15906480301) (lf 15906480301))) (node (node (lf 14429659287) (lf 125351036682245) (lf 891794094777942036) (lf 14429659287)) (node (lf 12416606359) (lf 98964099989532) (lf 12416606359) (lf 12416606359)) (node (lf 9076798002144061472918) (lf 8486511175887282241582) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023635) (lf 1022407285298987028) (lf 2023635) (lf 2023635))) (node (node (lf 10551816850933027127310) (lf 810743599364210734) (lf 120956614328346) (lf 10551816850933027127310)) (node (lf 55531042086981) (lf 1144040757645852700) (lf 55531042086981) (lf 55531042086981)) (node (lf 193520556769312) (lf 1008908577555513402) (lf 193520556769312) (lf 193520556769312)) (node (lf 3416479) (lf 1022435873675477028) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286727) (lf 3227925) (lf 138003474677808) (lf 286727)) (node (lf 11208532131) (lf 837768495663366196) (lf 891800691847708704) (lf 11208532131)) (node (lf 118211393167559) (lf 963865983540641822) (lf 118211393167559) (lf 118211393167559)) (node (lf 15101272225) (lf 8855446063959214129210) (lf 15101272225) (lf 15101272225))) (node (node (lf 1646745) (lf 3227975) (lf 990876589812301836) (lf 1646745)) (node (lf 11745452195) (lf 131948912214021) (lf 8560226106682844512324) (lf 11745452195)) (node (lf 8707854109071898132676) (lf 1035951066443415582) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1049465172316979368) (lf 9372026966613175435342) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10805715085) (lf 3449251) (lf 120955809021966) (lf 10805715085)) (node (lf 11879702673) (lf 119852807471132) (lf 11879702673) (lf 11879702673)) (node (lf 8855446076609772716176) (lf 1035922480349102124) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114718415) (lf 9372026978707803340900) (lf 17114718415) (lf 17114718415))) (node (node (lf 14563877013) (lf 98965106622494) (lf 6789122477532624715798) (lf 14563877013)) (node (lf 12416622761) (lf 1080976068271767580) (lf 12416622761) (lf 12416622761)) (node (lf 1008925627905540248) (lf 9371783757939645825076) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16443547829) (lf 1022431474689376278) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597575) (lf 3490079) (lf 138003205521470) (lf 1597575)) (node (lf 125906229502117) (lf 1144013270325116980) (lf 1044957170078908448) (lf 125906229502117)) (node (lf 5973286981) (lf 918836583665713182) (lf 5973286981) (lf 5973286981)) (node (lf 130307766132901) (lf 963882476215369804) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11476885643) (lf 3424597) (lf 7969876222341210996748) (lf 11476885643)) (node (lf 95119232770189) (lf 117655797940229) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300559) (lf 8412499018511429255212) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941707) (lf 123153356161108) (lf 1941707) (lf 1941707))) (node (node (lf 10403111059) (lf 3506559) (lf 990874391325884436) (lf 10403111059)) (node (lf 12148170899) (lf 1026915279751708700) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486623764) (lf 8855274920576303972398) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 132507057856721) (lf 1022425976460066828) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 120409073868939) (lf 131950455947294) (lf 120956345892886) (lf 120409073868939)) (node (lf 483357) (lf 126450682986524) (lf 483357) (lf 483357)) (node (lf 9224371956933029675210) (lf 8855464075059188760628) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66527500640313) (lf 124809334964250) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1105927) (lf 3326247) (lf 972891875365814352) (lf 1105927)) (node (lf 15503515811) (lf 927853682484691020) (lf 990888686185218086) (lf 15503515811)) (node (lf 1663051) (lf 112158239719454) (lf 1663051) (lf 1663051)) (node (lf 131407277777063) (lf 1026932873280389196) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 918828891447050372) (lf 3375457) (lf 675618013592076302) (lf 918828891447050372)) (node (lf 34637904994319) (lf 1080987064931844192) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092566125265038) (lf 9371783753541599313964) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584194605) (lf 9371927891819419615318) (lf 7584194605) (lf 7584194605))) (node (node (lf 810731505810817156) (lf 102263641554972) (lf 738671706910261268) (lf 810731505810817156)) (node (lf 99517816152213) (lf 95665565057052) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 95665565368366) (lf 119311441649815) (lf 119311441649815)) (node (lf 974899) (lf 1022425976594284558) (lf 974899) (lf 974899))) (node (node (lf 1946329101) (lf 94566926155820) (lf 7674566195271317061658) (lf 1946329101)) (node (lf 1597507) (lf 1144034160575987740) (lf 1597507) (lf 1597507)) (node (lf 140202833862863) (lf 8855355991966666555450) (lf 140202833862863) (lf 140202833862863)) (node (lf 17114718431) (lf 124809335013408) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 335897) (lf 3359035) (lf 990869992742436876) (lf 335897)) (node (lf 12416524455) (lf 1008919575154917454) (lf 122058139222072) (lf 12416524455)) (node (lf 44535388872717) (lf 131948912214046) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500755017) (lf 8486466157483194499150) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 927837190347636870) (lf 3391851) (lf 720654009865863182) (lf 927837190347636870)) (node (lf 8781442908838841073806) (lf 1144040758250029158) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085573325) (lf 8855401020266358947884) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523751535) (lf 9371972930014716657754) (lf 8523751535) (lf 8523751535))) (node (node (lf 1677910037) (lf 131950321729564) (lf 7674728321559367811092) (lf 1677910037)) (node (lf 101167016493206) (lf 102260219002908) (lf 101167016493206) (lf 101167016493206)) (node (lf 66526426882133) (lf 8855464071760653877294) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056371) (lf 1022424877485293588) (lf 2056371) (lf 2056371))) (node (node (lf 18144022470673) (lf 837765192095219719) (lf 990906277566218266) (lf 18144022470673)) (node (lf 125907840311491) (lf 783720896249823262) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101321437) (lf 102262635135034) (lf 15101321437) (lf 15101321437)) (node (lf 3211529) (lf 1022413883576811558) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548875) (lf 3162391) (lf 1022425979412856888) (lf 548875)) (node (lf 12013887651) (lf 927840488345157684) (lf 122056528609312) (lf 12013887651)) (node (lf 127008023109831) (lf 1080959575597105182) (lf 127008023109831) (lf 127008023109831)) (node (lf 843875) (lf 8855464078357723643962) (lf 843875) (lf 843875))) (node (node (lf 1006739467) (lf 3457357) (lf 7674566187574735667212) (lf 1006739467)) (node (lf 12550758539) (lf 8926462036) (lf 999917877820325958) (lf 12550758539)) (node (lf 8707854107422429315212) (lf 1080989262411497502) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893027) (lf 1026938369496236116) (lf 893027) (lf 893027))) (node (node (lf 14027071633) (lf 3219847) (lf 999906878945787918) (lf 14027071633)) (node (lf 16174686381) (lf 131948911771676) (lf 16174686381) (lf 16174686381)) (node (lf 5704933443) (lf 6862999539014284247086) (lf 5704933443) (lf 5704933443)) (node (lf 1974385) (lf 1144040757646000230) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 113258757996574) (lf 990879889018322966) (lf 1269787)) (node (lf 4228341787) (lf 963883575726948380) (lf 4228341787) (lf 4228341787)) (node (lf 190221619183642) (lf 981883680853753908) (lf 190221619183642) (lf 190221619183642)) (node (lf 8121147495) (lf 124809469149206) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1335443) (lf 3277089) (lf 127558583386174) (lf 1335443)) (node (lf 8412526040113556504708) (lf 927843786745823290) (lf 999895885305741348) (lf 8412526040113556504708)) (node (lf 7047159881) (lf 981886979388424222) (lf 7047159881) (lf 7047159881)) (node (lf 134705543946405) (lf 1035940071327039564) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 42333143965709) (lf 3424599) (lf 990910674673270796) (lf 42333143965709)) (node (lf 130303739076749) (lf 1008926172358901850) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609573945487) (lf 7896017206044386557996) (lf 122609573945487) (lf 122609573945487)) (node (lf 1958091) (lf 125352379449428) (lf 1958091) (lf 1958091))) (node (node (lf 14161240211) (lf 9059942428) (lf 6789095454835348815892) (lf 14161240211)) (node (lf 12550824099) (lf 1144008871808172060) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 8412634127599762243630) (lf 1761367) (lf 1761367)) (node (lf 132507057660081) (lf 124809469067276) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 119859250946186) (lf 139646432690181) (lf 999906879482658838) (lf 119859250946186)) (node (lf 368669) (lf 981902372551442460) (lf 368669) (lf 368669)) (node (lf 9224371956382669815962) (lf 1035926878395613236) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872496542763149099064) (lf 1044959918455324698) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 581639) (lf 3506479) (lf 1044959922079203408) (lf 581639)) (node (lf 2751782949) (lf 1008918475643289676) (lf 990906278371524646) (lf 2751782949)) (node (lf 5302214667) (lf 981897974504865822) (lf 5302214667) (lf 5302214667)) (node (lf 135805189808295) (lf 1080976068808933452) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 43433863553039) (lf 3490145) (lf 999881590177972238) (lf 43433863553039)) (node (lf 91277957943850287122169894) (lf 1035953267681312868) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434573) (lf 927836086876094508) (lf 62127843434573) (lf 62127843434573)) (node (lf 893005) (lf 1026938370838528086) (lf 893005) (lf 893005))) (node (node (lf 47830836387863) (lf 113258757996572) (lf 747678906165018644) (lf 47830836387863)) (node (lf 134702322458773) (lf 927840484519739420) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 8855401021365870575662) (lf 135804653068487) (lf 135804653068487)) (node (lf 13651122103079349665842) (lf 120955809325070) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 18144022421519) (lf 1035922479140667399) (lf 747682204699901978) (lf 18144022421519)) (node (lf 14161584323) (lf 123153356161052) (lf 14161584323) (lf 14161584323)) (node (lf 140202699579599) (lf 8265069188806141919290) (lf 140202699579599) (lf 140202699579599)) (node (lf 2089185) (lf 1044959918857977888) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1187975) (lf 3244349) (lf 6124985642184786214924) (lf 1187975)) (node (lf 15637749925) (lf 1035941173053407310) (lf 122060556140600) (lf 15637749925)) (node (lf 12249124497688531337228) (lf 1008923970718318622) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129454227497) (lf 8412697195586731589710) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3288473615) (lf 3408241) (lf 999887087736193038) (lf 3288473615)) (node (lf 1450033) (lf 1144046255204073479) (lf 1450033) (lf 1450033)) (node (lf 132506252353743) (lf 8412697176895033917484) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449927759) (lf 1080983765390327898) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214797333) (lf 8053293063) (lf 990910675210141716) (lf 2214797333)) (node (lf 135252279607446) (lf 1026922976333217820) (lf 135252279607446) (lf 135252279607446)) (node (lf 66526426865689) (lf 9371981913024715604014) (lf 66526426865689) (lf 66526426865689)) (node (lf 9224480056518695862450) (lf 1022435872601735188) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 53328528777241) (lf 963865986695086126) (lf 122060555894810) (lf 53328528777241)) (node (lf 1026930679425286276) (lf 927836086473162782) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123710025179297) (lf 8486466146488078221370) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326217) (lf 1022425978204897318) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293463) (lf 124809469427768) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 981883683739484212) (lf 990900780410650656) (lf 88253503491431971867082756)) (node (lf 8486466157489772093574) (lf 98961684070430) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859747) (lf 1035930176930496570) (lf 1859747) (lf 1859747))) (node (node (lf 2885902347) (lf 3457359) (lf 990882087370522636) (lf 2885902347)) (node (lf 26941055131661) (lf 139647037456468) (lf 122060556337232) (lf 26941055131661)) (node (lf 44535523106831) (lf 126451891093534) (lf 44535523106831) (lf 44535523106831)) (node (lf 909387) (lf 1144031961552699476) (lf 909387) (lf 909387))) (node (node (lf 1812111379) (lf 3441021) (lf 999913476015652878) (lf 1812111379)) (node (lf 8855234388183685070992) (lf 810742494416699420) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430134467) (lf 7527109347266800336942) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510992432) (lf 1022401787203895308) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 50031738724379) (lf 123154362794014) (lf 999890386807996438) (lf 50031738724379)) (node (lf 137451504287898) (lf 1035941170838618140) (lf 137451504287898) (lf 137451504287898)) (node (lf 122610379350227) (lf 8265105214304626065460) (lf 122610379350227) (lf 122610379350227)) (node (lf 7986798679) (lf 1022407285701640218) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 106501) (lf 3227941) (lf 124809335308356) (lf 106501)) (node (lf 10846892702916925472774) (lf 981886982408585274) (lf 990893084097576996) (lf 10846892702916925472774)) (node (lf 15638012103) (lf 1080966172666970142) (lf 15638012103) (lf 15638012103)) (node (lf 9003056068993060733092) (lf 8855401037858544992332) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 81000834017446539126980612) (lf 3277145) (lf 666610814337318926) (lf 81000834017446539126980612)) (node (lf 1062946280693907596) (lf 1080983766396960858) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122609439694991) (lf 8855247897879028072492) (lf 122609439694991) (lf 122609439694991)) (node (lf 2056395) (lf 131949449314388) (lf 2056395) (lf 2056395))) (node (node (lf 46732801122323) (lf 95666437472284) (lf 6125039689778361270292) (lf 46732801122323)) (node (lf 31339638579237) (lf 927837185984806940) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511405016791359471638) (lf 8486430111093989425198) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16174948529) (lf 1022401787338113038) (lf 16174948529) (lf 16174948529))) (node (node (lf 18143888236557) (lf 783720902088310828) (lf 999913476552523798) (lf 18143888236557)) (node (lf 69823216705567) (lf 1080981565829988380) (lf 69823216705567) (lf 69823216705567)) (node (lf 123160135155916) (lf 1144013269855305780) (lf 123160135155916) (lf 123160135155916)) (node (lf 25502318700) (lf 1022418281220735008) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 1630343) (lf 3162419) (lf 124809469689944) (lf 1630343)) (node (lf 3288670245) (lf 1080976069681348684) (lf 120958090723376) (lf 3288670245)) (node (lf 14698520779) (lf 1080977167783411742) (lf 14698520779) (lf 14698520779)) (node (lf 9076843046387410583718) (lf 981897974504915022) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81605370651179753903570950) (lf 3457381) (lf 693632412101591054) (lf 81605370651179753903570950)) (node (lf 97318524510351) (lf 1080989263955099748) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750412305) (lf 963864884029325356) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175177933) (lf 1080981566367072342) (lf 16175177933) (lf 16175177933))) (node (node (lf 10256777027746147745798) (lf 117656804573212) (lf 828743699457835028) (lf 10256777027746147745798)) (node (lf 9002839869819446395028) (lf 1008905279020367900) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 8412697177994545545262) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007251) (lf 1044959917650018318) (lf 2007251) (lf 2007251))) (node (node (lf 34636696870935) (lf 94566926450732) (lf 999895884634652698) (lf 34636696870935)) (node (lf 1613893) (lf 125352379449372) (lf 1613893) (lf 1613893)) (node (lf 1144037465621446862) (lf 927843785873408058) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3195139) (lf 124805576114212) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1187973) (lf 3547567) (lf 999880490532110348) (lf 1187973)) (node (lf 1400875) (lf 1144027564110495822) (lf 122059749982270) (lf 1400875)) (node (lf 121510062301381) (lf 117655797940254) (lf 121510062301381) (lf 121510062301381)) (node (lf 108807456308923179341512744) (lf 8486511193479468286030) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5435957261) (lf 3506545) (lf 792711603903922190) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 94560953024540) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132505178579145) (lf 8855446056262632734764) (lf 132505178579145) (lf 132505178579145)) (node (lf 7449731119) (lf 8855464099248444571744) (lf 7449731119) (lf 7449731119))) (node (node (lf 5972959257) (lf 139646432673799) (lf 5903651740395191353366) (lf 5972959257)) (node (lf 66524279119897) (lf 1144016568389681180) (lf 66524279119897) (lf 66524279119897)) (node (lf 103972048106303450790821912) (lf 7600896326860307644468) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121131093) (lf 1044959918052671508) (lf 8121131093) (lf 8121131093))) (node (node (lf 10625756950164884619280) (lf 1026916379263352839) (lf 6494001599448057430048) (lf 10625756950164884619280)) (node (lf 56630687899719) (lf 1008900880973791262) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709890961617) (lf 8265123232001670463546) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293453) (lf 124809469280294) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 548869) (lf 3326223) (lf 1022431476434206768) (lf 548869)) (node (lf 2617548835) (lf 1080959577141149742) (lf 828750296527601696) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 1144008871808172062) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101304993) (lf 9371927876426256826426) (lf 15101304993) (lf 15101304993))) (node (node (lf 1384593) (lf 3342661) (lf 5903651734897633214476) (lf 1384593)) (node (lf 11611234467) (lf 123154362794068) (lf 127558247841854) (lf 11611234467)) (node (lf 130306155323533) (lf 1080983764853276702) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080992019110461640) (lf 1035941172046774350) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10805715087) (lf 3375481) (lf 891790796243058702) (lf 10805715087)) (node (lf 11879702701) (lf 113254932398108) (lf 11879702701) (lf 11879702701)) (node (lf 8855378520966094717072) (lf 1026915281094344748) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114718439) (lf 8855473108646722584676) (lf 17114718439) (lf 17114718439))) (node (node (lf 14563877015) (lf 95666437472286) (lf 990876590483390486) (lf 14563877015)) (node (lf 1515701) (lf 1008918473160097820) (lf 1515701) (lf 1515701)) (node (lf 1008925627905540248) (lf 8486340042399976734772) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852564565) (lf 1022413882503069718) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1138823) (lf 3277083) (lf 138002668585022) (lf 1138823)) (node (lf 125905692565667) (lf 1080962875541815348) (lf 999917875270189088) (lf 125905692565667)) (node (lf 5973286983) (lf 1080962874132037662) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076771388835266596) (lf 927853679062138956) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10403045515) (lf 3342673) (lf 990893082486964236) (lf 10403045515)) (node (lf 3020201997) (lf 1035945571099918422) (lf 3020201997) (lf 3020201997)) (node (lf 12322920481182758518798) (lf 6641611587432091074604) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1958125) (lf 1026943867054456916) (lf 1958125) (lf 1958125))) (node (node (lf 10403094675) (lf 3408255) (lf 1044957168870948878) (lf 10403094675)) (node (lf 1482931) (lf 963864884028997660) (lf 1482931) (lf 1482931)) (node (lf 48933972369477) (lf 8264979110216524578862) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194289) (lf 1022418279878557708) (lf 16175194289) (lf 16175194289))) (node (node (lf 85231410240267290920763402) (lf 126452897726494) (lf 999900282412793878) (lf 85231410240267290920763402)) (node (lf 483381) (lf 119852807913500) (lf 483381) (lf 483381)) (node (lf 122610245066955) (lf 8486511179185817124916) (lf 122610245066955) (lf 122610245066955)) (node (lf 2023655) (lf 1022425977399590938) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1220741) (lf 3211559) (lf 124809335324742) (lf 1220741)) (node (lf 15503532199) (lf 102263507845178) (lf 990906278237306916) (lf 15503532199)) (node (lf 15638077641) (lf 963882476215304222) (lf 15638077641) (lf 15638077641)) (node (lf 108203214782563847118798886) (lf 1008918474770874444) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 774698310208405636) (lf 3490139) (lf 6124994650483552600078) (lf 774698310208405636)) (node (lf 26941189349391) (lf 1026943869403299936) (lf 26941189349391) (lf 26941189349391)) (node (lf 8191291231262545068174) (lf 8412553061706957799468) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194661) (lf 8486484176279750525014) (lf 7584194661) (lf 7584194661))) (node (node (lf 83418980840616371656237060) (lf 98965106622492) (lf 990879888884105236) (lf 83418980840616371656237060)) (node (lf 31339638464533) (lf 1026916379263352860) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653084887) (lf 981880382318870574) (lf 135804653084887) (lf 135804653084887)) (node (lf 958515) (lf 1022418280012775438) (lf 958515) (lf 958515))) (node (node (lf 18143888187405) (lf 918828887084204039) (lf 1044957169407819798) (lf 18143888187405)) (node (lf 1515681) (lf 1035947767908483100) (lf 1515681) (lf 1515681)) (node (lf 140202833862875) (lf 8265060181606887161914) (lf 140202833862875) (lf 140202833862875)) (node (lf 210015244632126) (lf 1022431475360464928) (lf 210015244632126) (lf 210015244632126)))) (node (node (node (lf 204817) (lf 3277113) (lf 127558584352872) (lf 204817)) (node (lf 7046897705) (lf 1144026464598868044) (lf 990910677089189936) (lf 7046897705)) (node (lf 14698504387) (lf 123151745450014) (lf 14698504387) (lf 14698504387)) (node (lf 57731273498697) (lf 1144027563506171982) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 927820697673220230) (lf 3309929) (lf 6125039686479826386958) (lf 927820697673220230)) (node (lf 131403384938639) (lf 1144040757645852677) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553901283135817486237712) (lf 94566053740588) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1080994217999302828) (lf 9371954915616207143002) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 14429642899) (lf 125353386082332) (lf 936830091722735636) (lf 14429642899)) (node (lf 12416508055) (lf 1144013269854748700) (lf 12416508055) (lf 12416508055)) (node (lf 9076798001593970114710) (lf 8855446057362144362542) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023603) (lf 1022408384810631188) (lf 2023603) (lf 2023603))) (node (node (lf 10551816850382935736334) (lf 810743599498428462) (lf 122056125956122) (lf 10551816850382935736334)) (node (lf 97926090784102505085681668) (lf 131949449314332) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 193520556703776) (lf 1026922976333430842) (lf 193520556703776) (lf 193520556703776)) (node (lf 3514795) (lf 124809335046180) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548871) (lf 3277077) (lf 1044959919931719728) (lf 548871)) (node (lf 11476967587) (lf 918833288956182580) (lf 936836688792502304) (lf 11476967587)) (node (lf 118211393151171) (lf 981880382318559262) (lf 118211393151171) (lf 118211393151171)) (node (lf 15101206689) (lf 1008908579166224442) (lf 15101206689) (lf 15101206689))) (node (node (lf 1646761) (lf 3260743) (lf 999883789067042828) (lf 1646761)) (node (lf 12550791339) (lf 131948912214023) (lf 8560262135479863541828) (lf 12550791339)) (node (lf 8117504253868195217548) (lf 1080987063388209182) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080992019110232232) (lf 1144027563506466894) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11879456909) (lf 3473785) (lf 122055320649742) (lf 11879456909)) (node (lf 16174686383) (lf 123151745007644) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 1080958476622889004) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 1144039658134372452) (lf 17114718383) (lf 17114718383))) (node (node (lf 12416458905) (lf 102263507337246) (lf 720658407912374294) (lf 12416458905)) (node (lf 12416622745) (lf 112158239719452) (lf 12416622745) (lf 12416622745)) (node (lf 123159866572952) (lf 918833285667848244) (lf 123159866572952) (lf 123159866572952)) (node (lf 16443539636) (lf 1022435872735952918) (lf 16443539636) (lf 16443539636)))) (node (node (node (lf 1204363) (lf 3178785) (lf 14764761150) (lf 1204363)) (node (lf 6641602578041397330052) (lf 918836583665713157) (lf 7674593222366639472676) (lf 6641602578041397330052)) (node (lf 7047028805) (lf 927843783054671902) (lf 7047028805) (lf 7047028805)) (node (lf 134705812644037) (lf 981896874993287244) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 13624369291) (lf 3490133) (lf 990899679556829196) (lf 13624369291)) (node (lf 97318390243469) (lf 117656804851798) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609573945543) (lf 8486285994806401679404) (lf 122609573945543) (lf 122609573945543)) (node (lf 1941675) (lf 1144037459110920276) (lf 1941675) (lf 1941675))) (node (node (lf 12013723795) (lf 9059926021) (lf 999881590580625428) (lf 12013723795)) (node (lf 1532083) (lf 1035922479140667420) (lf 1532083) (lf 1532083)) (node (lf 102762974708232082422267924) (lf 837765196256067630) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507057856689) (lf 1022431474018287628) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 102264984453258) (lf 8053309445) (lf 122055857520662) (lf 102264984453258)) (node (lf 3557138461) (lf 131948912214044) (lf 3557138461) (lf 3557138461)) (node (lf 9224371956933029675162) (lf 1026919679140855860) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872496543863466164312) (lf 138003474497562) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 122887) (lf 3359023) (lf 1022435876628267088) (lf 122887)) (node (lf 15503581351) (lf 112159112200268) (lf 8560081975002093977638) (lf 15503581351)) (node (lf 5302231115) (lf 1144026463994478622) (lf 5302231115) (lf 5302231115)) (node (lf 135805324288199) (lf 8855473095452583051340) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 918828891648401540) (lf 3408225) (lf 7674521152677973508110) (lf 918828891648401540)) (node (lf 25841409253391) (lf 123154228772960) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092016033906830) (lf 7896125292435443646508) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 893029) (lf 8486511197877514797142) (lf 893029) (lf 893029))) (node (node (lf 98966046916740) (lf 112159246352412) (lf 7674584206371291693076) (lf 98966046916740)) (node (lf 101716973625493) (lf 1144009971319816220) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631495) (lf 1144009971320127534) (lf 122609976631495) (lf 122609976631495)) (node (lf 811091) (lf 936826794463068174) (lf 811091) (lf 811091))) (node (node (lf 18144022454295) (lf 1008900883457245228) (lf 7969714100451206758426) (lf 18144022454295)) (node (lf 4765294659) (lf 1026943867054456860) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099727) (lf 918836586618650682) (lf 122610245099727) (lf 122610245099727)) (node (lf 1148555360443678942) (lf 138003474546720) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 598041) (lf 3391803) (lf 999877191997177868) (lf 598041)) (node (lf 15637749927) (lf 1008919575289135182) (lf 990906279579484216) (lf 15637749927)) (node (lf 12249124497688531386436) (lf 8053751838) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 66527500754985) (lf 963883578008715342) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187857) (lf 3457387) (lf 7674566188674247294990) (lf 1187857)) (node (lf 1071953480082866318) (lf 131949449314309) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 132505178595533) (lf 963864886311043116) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584211023) (lf 8855473103149164445786) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214797335) (lf 131948911755271) (lf 999907978860085268) (lf 2214797335)) (node (lf 135252279705766) (lf 963872580610506780) (lf 135252279705766) (lf 135252279705766)) (node (lf 66526963769431) (lf 9371972905825460846638) (lf 66526963769431) (lf 66526963769431)) (node (lf 1859795) (lf 1022425976996937748) (lf 1859795) (lf 1859795))) (node (node (lf 53328528793629) (lf 918829990421299246) (lf 999913476820959258) (lf 53328528793629)) (node (lf 125907840344261) (lf 810742494416699422) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025212065) (lf 1144016568389894202) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227913) (lf 1022418281623388198) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286739) (lf 3211543) (lf 1022431476971077688) (lf 286739)) (node (lf 8338730055520019054755) (lf 98964972666932) (lf 1044923081460006944) (lf 8338730055520019054755)) (node (lf 7896134315035445444742) (lf 95665565057054) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876195) (lf 1026922977675739194) (lf 1876195) (lf 1876195))) (node (node (lf 1812045835) (lf 3359055) (lf 7969714092754625363980) (lf 1812045835)) (node (lf 6862972516324592599178) (lf 8053751815) (lf 122060556255302) (lf 6862972516324592599178)) (node (lf 8707854109071898083468) (lf 125352379449374) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 893003) (lf 1035945568885194836) (lf 893003) (lf 893003))) (node (node (lf 14027202705) (lf 3375485) (lf 990900779202691086) (lf 14027202705)) (node (lf 132503030833297) (lf 8053309468) (lf 132503030833297) (lf 132503030833297)) (node (lf 5704933395) (lf 8264952088618760306734) (lf 5704933395) (lf 5704933395)) (node (lf 62129856913489) (lf 1022395190134030348) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 32437673631771) (lf 9060384798) (lf 999887088273063958) (lf 32437673631771)) (node (lf 3959840795) (lf 981897974504865820) (lf 3959840795) (lf 3959840795)) (node (lf 190221619118106) (lf 1080962874132299828) (lf 190221619118106) (lf 190221619118106)) (node (lf 8121147479) (lf 138003608682518) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597587) (lf 3326241) (lf 1022425980218163268) (lf 1597587)) (node (lf 1368103) (lf 927843786880041018) (lf 8560081973902582349860) (lf 1368103)) (node (lf 13490512069) (lf 1008908577555300382) (lf 13490512069) (lf 13490512069)) (node (lf 9003074085041039229124) (lf 1080976068271833164) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 42334217805837) (lf 3490135) (lf 122060555780108) (lf 42334217805837)) (node (lf 792728653582860428) (lf 1026940570734198874) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131405666967695) (lf 8043591158634331406380) (lf 131405666967695) (lf 131405666967695)) (node (lf 1958059) (lf 1080990361923141716) (lf 1958059) (lf 1958059))) (node (node (lf 7748434236364146507923) (lf 94560953008133) (lf 7674539170375017906196) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 810743593928343580) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 927837186387722286) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175145169) (lf 1044959917515800588) (lf 16175145169) (lf 16175145169))) (node (node (lf 981886983751221386) (lf 139646903238686) (lf 990900779739562006) (lf 981886983751221386)) (node (lf 1423169371576303644) (lf 1008923970718318620) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 123709890977997) (lf 9371981916323250487348) (lf 123709890977997) (lf 123709890977997)) (node (lf 2089211) (lf 1022407286104293408) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1171591) (lf 3211569) (lf 120960775381080) (lf 1171591)) (node (lf 3288670247) (lf 1008918475777507404) (lf 990893084902883376) (lf 3288670247)) (node (lf 6107521091) (lf 1008919572671741982) (lf 6107521091) (lf 6107521091)) (node (lf 9076870068535266394310) (lf 9372026965513663807564) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 25840603750411) (lf 3514795) (lf 8559964868217642598414) (lf 25840603750411)) (node (lf 91277957880799342247591950) (lf 1080989262411497477) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 53331750412361) (lf 8412643133699505373228) (lf 53331750412361) (lf 53331750412361)) (node (lf 892973) (lf 8855473100950141190230) (lf 892973) (lf 892973))) (node (node (lf 47830836371475) (lf 9060384796) (lf 6789194534027151147028) (lf 47830836371475)) (node (lf 828761849185206420) (lf 98961684070428) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122609976533143) (lf 963865985822670894) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023669) (lf 124809334865934) (lf 2023669) (lf 2023669))) (node (node (lf 34636831121431) (lf 1080958477495304236) (lf 990883187821690906) (lf 34636831121431)) (node (lf 13624729795) (lf 1144037459110920220) (lf 13624729795) (lf 13624729795)) (node (lf 1008928926708973774) (lf 8412643141396086767674) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 1974497) (lf 1022408385884373028) (lf 1974497) (lf 1974497)))) (node (node (node (lf 1253511) (lf 3309885) (lf 6789068428839538032652) (lf 1253511)) (node (lf 12416589993) (lf 1080977169192976462) (lf 120959567183934) (lf 12416589993)) (node (lf 121510062301387) (lf 1026938369496236062) (lf 121510062301387) (lf 121510062301387)) (node (lf 66527500738633) (lf 8486484171881704013902) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5435957263) (lf 3441009) (lf 8560009904213916385294) (lf 5435957263)) (node (lf 62125695688749) (lf 1144046255808168048) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085573265) (lf 8855419034664868462636) (lf 123709085573265) (lf 123709085573265)) (node (lf 7449927727) (lf 9372026973210245202010) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825410069) (lf 9060679708) (lf 122060555845652) (lf 3825410069)) (node (lf 135251876954262) (lf 1035930175722176540) (lf 135251876954262) (lf 135251876954262)) (node (lf 66526963769417) (lf 1080959576134516782) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007157) (lf 124809334915092) (lf 2007157) (lf 2007157))) (node (node (lf 53328528777233) (lf 981880385204600878) (lf 1044956070164627482) (lf 53328528777233)) (node (lf 1026932878448541828) (lf 94563637493790) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15101321425) (lf 8855401027962940342330) (lf 15101321425) (lf 15101321425)) (node (lf 3195149) (lf 1022431475763118118) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138821) (lf 3326231) (lf 1044959920468590648) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 1008905281503756340) (lf 999907979665391648) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 963869282075574302) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 9371981919621785370682) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 3490127) (lf 999889286625263628) (lf 9597722763)) (node (lf 24741897609229) (lf 1008923973335646294) (lf 122060556402776) (lf 24741897609229)) (node (lf 12322920481182758551622) (lf 1144040757645852702) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 909355) (lf 1008926169741606996) (lf 909355) (lf 909355))) (node (node (lf 5570207763) (lf 3473789) (lf 990910674807488526) (lf 5570207763)) (node (lf 1466419) (lf 837764092583575580) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 7600896323561772761134) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510795824) (lf 1022405085738827788) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 50029859659795) (lf 125353251864606) (lf 792716001950433302) (lf 50029859659795)) (node (lf 137451504222362) (lf 1080977167783411740) (lf 137451504222362) (lf 137451504222362)) (node (lf 122610379350219) (lf 8855401024664405458996) (lf 122610379350219) (lf 122610379350219)) (node (lf 17114783975) (lf 1022408385213284378) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 172037) (lf 3260709) (lf 124809469526084) (lf 172037)) (node (lf 88859811084653856798556166) (lf 1080966172666970117) (lf 8560118002699601379364) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 102262634922014) (lf 14027399365) (lf 14027399365)) (node (lf 9003074083391570215076) (lf 963882478497087564) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017453136398098436) (lf 3359067) (lf 990873291411587086) (lf 81000834017453136398098436)) (node (lf 1062944631225090188) (lf 1144034160575987717) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122609439662223) (lf 810742498980167724) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056363) (lf 1144046255204073556) (lf 2056363) (lf 2056363))) (node (node (lf 46732801187861) (lf 95666571690012) (lf 6493974571253223391252) (lf 46732801187861)) (node (lf 31339638579221) (lf 95663149137948) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104419557713690646) (lf 8855364992568851546158) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8892402629997261095088) (lf 1022405085873045518) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214830107) (lf 810742499852582956) (lf 990910675344359446) (lf 2214830107)) (node (lf 69823216607263) (lf 117655797940252) (lf 69823216607263) (lf 69823216607263)) (node (lf 14832845004) (lf 7600977394952135344186) (lf 14832845004) (lf 14832845004)) (node (lf 2089087) (lf 124805307678752) (lf 2089087) (lf 2089087)))) (node (node (node (lf 57349) (lf 3309875) (lf 1044959922616074328) (lf 57349)) (node (lf 3825541157) (lf 1080976068271767559) (lf 122057602351152) (lf 3825541157)) (node (lf 13758980235) (lf 113257751363614) (lf 13758980235) (lf 13758980235)) (node (lf 9076870067985174806694) (lf 1008919572671791182) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81605370723245044590043142) (lf 3359079) (lf 7674539167076483022862) (lf 81605370723245044590043142)) (node (lf 97318524477583) (lf 1144039658134208517) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192781) (lf 981879282807242796) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177901) (lf 9372026971011221946454) (lf 16175177901) (lf 16175177901))) (node (node (lf 10256777031044749778950) (lf 119855827861532) (lf 7674674278363839266836) (lf 10256777031044749778950)) (node (lf 1098977826827436180) (lf 1026919677798285340) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8191327264458147414166) (lf 8855419035764380090414) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007219) (lf 1022399588717477908) (lf 2007219) (lf 2007219))) (node (node (lf 34636696870927) (lf 1144008872278605868) (lf 990893083426488346) (lf 34636696870927)) (node (lf 55531042021443) (lf 1144039658134208540) (lf 55531042021443) (lf 55531042021443)) (node (lf 1843297) (lf 9371873833230728282170) (lf 1843297) (lf 1843297)) (node (lf 3227907) (lf 1022424878559035428) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1253509) (lf 3195205) (lf 5682272791614206427148) (lf 1253509)) (node (lf 3154485291) (lf 117656804573268) (lf 120960775290942) (lf 3154485291)) (node (lf 130306155323589) (lf 1144031961552699422) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807751456828358694338600) (lf 8855446074954330406990) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3288604689) (lf 3359091) (lf 990888684574605326) (lf 3288604689)) (node (lf 91882494582086001678942224) (lf 95660598870044) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132506252353741) (lf 1008900882584829996) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194343) (lf 8855473106447699329120) (lf 16175194343) (lf 16175194343))) (node (node (lf 5973155865) (lf 139647037456412) (lf 6493947550754970746902) (lf 5973155865)) (node (lf 1405154423310975000) (lf 927853678659469340) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 103972048137830297584074776) (lf 837768492375031860) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121131061) (lf 1022401787874983958) (lf 8121131061) (lf 8121131061))) (node (node (lf 10625756950164750401552) (lf 1035923580733145134) (lf 999890387479085088) (lf 10625756950164750401552)) (node (lf 56630687883331) (lf 1026915279751708702) (lf 56630687883331) (lf 56630687883331)) (node (lf 15101305049) (lf 8412697184591615311930) (lf 15101305049) (lf 15101305049)) (node (lf 3162383) (lf 1044959919260631078) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 90119) (lf 3178773) (lf 1022435874480783408) (lf 90119)) (node (lf 2885984291) (lf 95666438078510) (lf 990893083829141536) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 837765192095219742) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15101272273) (lf 8412724206189379584058) (lf 15101272273) (lf 15101272273))) (node (node (lf 1646737) (lf 3162439) (lf 6789095450437302304780) (lf 1646737)) (node (lf 12550774955) (lf 125353251864660) (lf 7969930296323065118788) (lf 12550774955)) (node (lf 121509793800333) (lf 119854821228574) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080992019110461608) (lf 9371981930616901648462) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11879456911) (lf 3408249) (lf 936826793187852302) (lf 11879456911)) (node (lf 132503030849709) (lf 5637390364) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609906966672) (lf 9371972904725949218860) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16040911055) (lf 1035953266674679908) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805780629) (lf 95660598870023) (lf 999883789738131478) (lf 10805780629)) (node (lf 1515689) (lf 1026932871938015260) (lf 1515689) (lf 1515689)) (node (lf 123159866687640) (lf 8855274923874838855732) (lf 123159866687640) (lf 123159866687640)) (node (lf 7852564533) (lf 1022424877619511318) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1204359) (lf 3359007) (lf 118753900298302) (lf 1204359)) (node (lf 125906229436579) (lf 1080962875676033076) (lf 122060555943968) (lf 125906229436579)) (node (lf 7047028807) (lf 98964099989534) (lf 7047028807) (lf 7047028807)) (node (lf 134706081112293) (lf 7896134317226884448332) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 11476787339) (lf 3375445) (lf 120955674804236) (lf 11476787339)) (node (lf 97318390292645) (lf 1080981565829988359) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920480632667160590) (lf 6862972516317008347180) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1941731) (lf 1035951066443415636) (lf 1941731) (lf 1941731))) (node (node (lf 12013707411) (lf 3441023) (lf 5903633724897170210836) (lf 12013707411)) (node (lf 12550840499) (lf 981879282806915100) (lf 12550840499) (lf 12550840499)) (node (lf 48933972254741) (lf 8412553062806469427246) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507191877809) (lf 124803965501452) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 85232590957988797898440714) (lf 131948911771653) (lf 936831191234363414) (lf 85232590957988797898440714)) (node (lf 3959791645) (lf 123151745450012) (lf 3959791645) (lf 3959791645)) (node (lf 122610245066907) (lf 8855446060660679245876) (lf 122610245066907) (lf 122610245066907)) (node (lf 2023639) (lf 1022431474957811738) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1351813) (lf 3260711) (lf 124809469542470) (lf 1351813)) (node (lf 11745419427) (lf 1144016568860000314) (lf 990910676283883556) (lf 11745419427)) (node (lf 15638143177) (lf 981896874993221662) (lf 15638143177) (lf 15638143177)) (node (lf 108203214782563297027211302) (lf 8486529206778466173004) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 918813498284261508) (lf 3539291) (lf 6493929531958414721038) (lf 918813498284261508)) (node (lf 34637904994343) (lf 1035951068523839584) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781587041621250719886) (lf 8855274919476792344620) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 925805) (lf 8855419057754612645974) (lf 925805) (lf 925805))) (node (node (lf 810731505810817156) (lf 102258473926661) (lf 999887088138846228) (lf 810731505810817156)) (node (lf 3557072917) (lf 1035923578652311580) (lf 3557072917) (lf 3557072917)) (node (lf 122610110881943) (lf 1008901980485746734) (lf 122610110881943) (lf 122610110881943)) (node (lf 974947) (lf 124804099719182) (lf 974947) (lf 974947))) (node (node (lf 2214830101) (lf 927836090164428844) (lf 6493974574551758274586) (lf 2214830101)) (node (lf 1450145) (lf 1080983764853276700) (lf 1450145) (lf 1450145)) (node (lf 123710025162959) (lf 8412634134196832010298) (lf 123710025162959) (lf 123710025162959)) (node (lf 1720444884563640382) (lf 972865487086747680) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 335889) (lf 3309881) (lf 5903597691702104670220) (lf 335889)) (node (lf 11342766245) (lf 113258758045774) (lf 122060556075056) (lf 11342766245)) (node (lf 14698504331) (lf 125351037141022) (lf 14698504331) (lf 14698504331)) (node (lf 57731273498665) (lf 8265105228598277226574) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7600842263877932630150) (lf 3342697) (lf 6493974567954688507918) (lf 7600842263877932630150)) (node (lf 792729753094504590) (lf 1144040758115811430) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 101553901350691461298454544) (lf 1144008871808499756) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1957999) (lf 8486529214475047567450) (lf 1957999) (lf 1957999))) (node (node (lf 963853893275631750) (lf 126452897726492) (lf 120956211675156) (lf 963853893275631750)) (node (lf 16577405079) (lf 918836583665713180) (lf 16577405079) (lf 16577405079)) (node (lf 1777753) (lf 1008901982096457774) (lf 1777753) (lf 1777753)) (node (lf 2056419) (lf 1022413882368851988) (lf 2056419) (lf 2056419))) (node (node (lf 1318945) (lf 837765192095219717) (lf 990899680496353306) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 1144046255204073500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401054597152) (lf 1035930175722389562) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3383707) (lf 124809469263908) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155659) (lf 3293461) (lf 138001057824824) (lf 155659)) (node (lf 12013838499) (lf 918833289090400308) (lf 972865486348337184) (lf 12013838499)) (node (lf 127007486173379) (lf 1026916379263352862) (lf 127007486173379) (lf 127007486173379)) (node (lf 8302034753247350751392) (lf 9371954898024021098554) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7379454317793767374980) (lf 3293511) (lf 6125039685380314759180) (lf 7379454317793767374980)) (node (lf 11745452171) (lf 131950455947348) (lf 122060556238916) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 123153356161054) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080992018976014504) (lf 981902372551442516) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 14026940557) (lf 3506553) (lf 1044913185855356942) (lf 14026940557)) (node (lf 11879686313) (lf 125351036698652) (lf 11879686313) (lf 11879686313)) (node (lf 5839167571) (lf 9372026947921477763116) (lf 5839167571) (lf 5839167571)) (node (lf 16040714415) (lf 1080990362460094566) (lf 16040714415) (lf 16040714415))) (node (node (lf 14563942553) (lf 102263641554974) (lf 7674566193072293806102) (lf 14563942553)) (node (lf 1531963) (lf 1144026463994478620) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 9371864822732938641460) (lf 1794139) (lf 1794139)) (node (lf 2023543) (lf 124809334931478) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335435) (lf 3211553) (lf 16846127166) (lf 1335435)) (node (lf 8412490009117514285188) (lf 918836587491065914) (lf 6789194542823244169252) (lf 8412490009117514285188)) (node (lf 5973352521) (lf 102260219002910) (lf 5973352521) (lf 5973352521)) (node (lf 134705812644005) (lf 1008918473160163404) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7453250302387237781643) (lf 3359063) (lf 8560172032700990390284) (lf 7453250302387237781643)) (node (lf 130304007577765) (lf 1144031961552699399) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967751) (lf 783720901215895596) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958115) (lf 1035953265466703956) (lf 1958115) (lf 1958115))) (node (node (lf 14161207443) (lf 98964972404743) (lf 5903651739295679725588) (lf 14161207443)) (node (lf 1466531) (lf 1080958476085461020) (lf 1466531) (lf 1466531)) (node (lf 12544308434414017740820) (lf 9371783754641110941742) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16175177937) (lf 1022435872064864268) (lf 16175177937) (lf 16175177937))) (node (node (lf 119857170497674) (lf 8053309447) (lf 1044917583901868054) (lf 119857170497674)) (node (lf 434221) (lf 8053751836) (lf 434221) (lf 434221)) (node (lf 9224371956933029609626) (lf 9371972909123995729972) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872496543863466164280) (lf 124809469181978) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 188423) (lf 3408175) (lf 124809335406672) (lf 188423)) (node (lf 8486285992611741450374) (lf 963882479503720524) (lf 8560118003799113007142) (lf 8486285992611741450374)) (node (lf 6107537483) (lf 113255335444510) (lf 6107537483) (lf 6107537483)) (node (lf 128108608413863) (lf 1035940072535146572) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1171471) (lf 3440993) (lf 7969669057857863204878) (lf 1171471)) (node (lf 34637770711055) (lf 1144037459715145824) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 8412634126500250615852) (lf 1712209) (lf 1712209)) (node (lf 7315693645) (lf 8855446079352376918102) (lf 7315693645) (lf 7315693645))) (node (node (lf 98966248267908) (lf 113254932381701) (lf 990882087907393556) (lf 98966248267908)) (node (lf 134702591025317) (lf 837768490630152220) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976631447) (lf 8265105211006091182126) (lf 122609976631447) (lf 122609976631447)) (node (lf 811059) (lf 1022431474152505358) (lf 811059) (lf 811059))) (node (node (lf 18144022454287) (lf 1026915279751708679) (lf 990879889286758426) (lf 18144022454287)) (node (lf 13356277955) (lf 1035951066443415580) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612375) (lf 9371864826031473524794) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114734817) (lf 124809469231136) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 598057) (lf 3473723) (lf 5682263784414951669772) (lf 598057)) (node (lf 11879653541) (lf 1026933973664432206) (lf 990910677626060856) (lf 11879653541)) (node (lf 12249124497688531386380) (lf 139646433132574) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 66528037642341) (lf 9371909873022863589454) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1140973581) (lf 3285391) (lf 7969714093854136991758) (lf 1140973581)) (node (lf 1071953480082833550) (lf 131949449314311) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 123709085573321) (lf 9371909854331165917228) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584210991) (lf 1035947769116541018) (lf 7584210991) (lf 7584210991))) (node (node (lf 3825410071) (lf 131950455947292) (lf 990906277163565076) (lf 3825410071)) (node (lf 135252279705750) (lf 981886979388424220) (lf 135252279705750) (lf 135252279705750)) (node (lf 66526963769429) (lf 8855473078959908634670) (lf 66526963769429) (lf 66526963769429)) (node (lf 1859763) (lf 1022431474555158548) (lf 1859763) (lf 1859763))) (node (node (lf 53328528793625) (lf 927837189676056622) (lf 990910675612794906) (lf 53328528793625)) (node (lf 918844288368394372) (lf 837764092583575582) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025179345) (lf 8265105217603160948794) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260681) (lf 124805710331942) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548883) (lf 3227927) (lf 1022435875017654328) (lf 548883)) (node (lf 1351717) (lf 98965106884660) (lf 990899680899006496) (lf 1351717)) (node (lf 8486430125394151096454) (lf 837768490630152222) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892579) (lf 9371972912422530613306) (lf 1892579) (lf 1892579))) (node (node (lf 2885787659) (lf 3408207) (lf 990879888347234316) (lf 2885787659)) (node (lf 1417261) (lf 139646433132549) (lf 999917878491414608) (lf 1417261)) (node (lf 1695823) (lf 1144039658134208542) (lf 1695823) (lf 1695823)) (node (lf 892971) (lf 1080981565829988436) (lf 892971) (lf 892971))) (node (node (lf 1204243) (lf 3391869) (lf 999907978457432078) (lf 1204243)) (node (lf 16174686377) (lf 139646432690204) (lf 16174686377) (lf 16174686377)) (node (lf 6107619411) (lf 8486313017503677579310) (lf 6107619411) (lf 6107619411)) (node (lf 62129454063665) (lf 1022398488668962828) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 50029859676187) (lf 117656804573214) (lf 8560009908611962896406) (lf 50029859676187)) (node (lf 11584834533905444192282) (lf 1008919572671741980) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1558295504352788506) (lf 98964100251700) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 8523800679) (lf 1044959918186889238) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1597603) (lf 3178789) (lf 1022431477776384068) (lf 1597603)) (node (lf 56628003282983) (lf 102263507550266) (lf 828752495550857252) (lf 56628003282983)) (node (lf 14027399367) (lf 1026922976333217822) (lf 14027399367) (lf 14027399367)) (node (lf 9003074085041039229092) (lf 112158239785036) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 80999653353768227677749252) (lf 3178841) (lf 1044956069225103372) (lf 80999653353768227677749252)) (node (lf 1062946280693907620) (lf 1035947770123173978) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122609439695047) (lf 8264952087519248678956) (lf 122609439695047) (lf 122609439695047)) (node (lf 1859787) (lf 126451891093588) (lf 1859787) (lf 1859787))) (node (node (lf 1220629) (lf 94566925828124) (lf 990876590349172756) (lf 1220629)) (node (lf 1482805) (lf 837765192095219740) (lf 1482805) (lf 1482805)) (node (lf 12618104419557713788998) (lf 8265069182209072152622) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16175145137) (lf 1022398488803180558) (lf 16175145137) (lf 16175145137))) (node (node (lf 981886983751221386) (lf 139646432690183) (lf 999907978994302998) (lf 981886983751221386)) (node (lf 34638576082975) (lf 1026938369496236060) (lf 34638576082975) (lf 34638576082975)) (node (lf 123160135155916) (lf 1080962874669400116) (lf 123160135155916) (lf 123160135155916)) (node (lf 2056411) (lf 1022408385615937568) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1237127) (lf 3260721) (lf 124809335472216) (lf 1237127)) (node (lf 3825541159) (lf 1026932874152804428) (lf 8560118009296671146032) (lf 3825541159)) (node (lf 13893214411) (lf 1026933971449659422) (lf 13893214411) (lf 13893214411)) (node (lf 9076870068535266394278) (lf 1144026463994839116) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 43433863667727) (lf 3391845) (lf 5903651735997144842254) (lf 43433863667727)) (node (lf 91277957943850287122137102) (lf 1080989263820882020) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843434569) (lf 8855364991469339918380) (lf 62127843434569) (lf 62127843434569)) (node (lf 7315497005) (lf 1035945570093285462) (lf 7315497005) (lf 7315497005))) (node (node (lf 10256524826167014998022) (lf 117653515763717) (lf 990888684977258516) (lf 10256524826167014998022)) (node (lf 1098979476296319140) (lf 963869282075574300) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804653068439) (lf 9371909855430677545006) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056437) (lf 138003474399246) (lf 2056437) (lf 2056437))) (node (node (lf 34636831121423) (lf 1080958476085460999) (lf 792718200973688858) (lf 34636831121423)) (node (lf 14161600707) (lf 1035953265466703900) (lf 14161600707) (lf 14161600707)) (node (lf 1144037465621479638) (lf 8486430117691059191866) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 17047617760) (lf 1022413883442593828) (lf 17047617760) (lf 17047617760)))) (node (node (node (lf 1384583) (lf 3244351) (lf 666609714825691148) (lf 1384583)) (node (lf 15637815465) (lf 113258624122958) (lf 122059078811710) (lf 15637815465)) (node (lf 114912724082829) (lf 1035945568885194782) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500738601) (lf 981897976518230094) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2214731789) (lf 3457393) (lf 7674593210272011567118) (lf 2214731789)) (node (lf 62125695688721) (lf 139646433427463) (lf 62125695688721) (lf 62125695688721)) (node (lf 132505178595473) (lf 9371927868729675431980) (lf 132505178595473) (lf 132505178595473)) (node (lf 8523735119) (lf 1144034160576233562) (lf 8523735119) (lf 8523735119))) (node (node (lf 5972893717) (lf 139646432673797) (lf 1044956069761974292) (lf 5972893717)) (node (lf 1515577) (lf 1080966172666970140) (lf 1515577) (lf 1515577)) (node (lf 66526963769369) (lf 9372026949020989390894) (lf 66526963769369) (lf 66526963769369)) (node (lf 991349) (lf 138003474448404) (lf 991349) (lf 991349))) (node (node (lf 10625473221738958618640) (lf 1008901983103090734) (lf 990882088712699936) (lf 10625473221738958618640)) (node (lf 1026932878649892996) (lf 963864884028997662) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123710025113761) (lf 963872582892437562) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244301) (lf 1022435873809694758) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3162395) (lf 124807723647038) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 1026919680013271092) (lf 990906277968871456) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 981883680853491742) (lf 1646665) (lf 1646665)) (node (lf 57731139018789) (lf 1080966173204283450) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403029131) (lf 3178833) (lf 990888684440387596) (lf 10403029131)) (node (lf 3288703013) (lf 1026938371845161046) (lf 1044956074325377112) (lf 3288703013)) (node (lf 12322785372643846045710) (lf 131949449314334) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 811051) (lf 1080983764853276756) (lf 811051) (lf 811051))) (node (node (lf 1812127763) (lf 3506557) (lf 999917874062229518) (lf 1812127763)) (node (lf 3959857203) (lf 918828887084204060) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 837765193840148526) (lf 14698569923) (lf 14698569923)) (node (lf 16175194345) (lf 1022407284762116108) (lf 16175194345) (lf 16175194345))) (node (node (lf 50029859659787) (lf 125353386082334) (lf 999895884366217238) (lf 50029859659787)) (node (lf 1126002723126591642) (lf 113257751363612) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610379350171) (lf 8265123228703135580212) (lf 122610379350171) (lf 122610379350171)) (node (lf 17114783959) (lf 1022413882771505178) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 303109) (lf 3309861) (lf 1044959921273897028) (lf 303109)) (node (lf 10847144904496058220550) (lf 1080966174076698682) (lf 972867685371592740) (lf 10847144904496058220550)) (node (lf 14564270277) (lf 1144016568389681182) (lf 14564270277) (lf 14564270277)) (node (lf 1892455) (lf 8855419052257054507084) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743115) (lf 3391835) (lf 999880490666328078) (lf 95117487743115)) (node (lf 1062946280693858444) (lf 1144034160575987719) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 131405532684431) (lf 9371756731943835041836) (lf 131405532684431) (lf 131405532684431)) (node (lf 1663147) (lf 139646433427540) (lf 1663147) (lf 1663147))) (node (node (lf 83417800140907063963435012) (lf 98959536390149) (lf 720657308400746516) (lf 83417800140907063963435012)) (node (lf 3557187605) (lf 963865983540641820) (lf 3557187605) (lf 3557187605)) (node (lf 12618104419007622332438) (lf 927837188803641390) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 974965) (lf 1022407284896333838) (lf 974965) (lf 974965))) (node (node (lf 15944730714125) (lf 810742499986800684) (lf 999917874599100438) (lf 15944730714125)) (node (lf 1432213954964701214) (lf 1144031961552699420) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 15034196172) (lf 918836584202731578) (lf 15034196172) (lf 15034196172)) (node (lf 210015244697710) (lf 137999447212064) (lf 210015244697710) (lf 210015244697710)))) (node (node (node (lf 139271) (lf 3178809) (lf 15235530972) (lf 139271)) (node (lf 7046766629) (lf 1080976069815566412) (lf 7969930285327948841008) (lf 7046766629)) (node (lf 13893198019) (lf 1144027563506122782) (lf 13893198019) (lf 13893198019)) (node (lf 1908841) (lf 1035941170838667342) (lf 1908841) (lf 1908841))) (node (node (lf 113811198713999) (lf 3408231) (lf 7969687072256372719630) (lf 113811198713999)) (node (lf 131403519221927) (lf 1144039658134208519) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843418129) (lf 1008900880974118956) (lf 62127843418129) (lf 62127843418129)) (node (lf 15906676941) (lf 8486511200076538052698) (lf 15906676941) (lf 15906676941))) (node (node (lf 10268893331) (lf 123151744991237) (lf 990893083023835156) (lf 10268893331)) (node (lf 1098979476296204436) (lf 1035926877187244060) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9076798002144061571222) (lf 981880384332185646) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056439) (lf 1022401787740766228) (lf 2056439) (lf 2056439))) (node (node (lf 34636696838159) (lf 1144008871808172039) (lf 936833390257618970) (lf 34636696838159)) (node (lf 46734412161093) (lf 1080990361923141660) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332287299617) (lf 963872580610719802) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293443) (lf 1022425978070679588) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1384581) (lf 3227973) (lf 5903633720499123699724) (lf 1384581)) (node (lf 3959791659) (lf 123151745449989) (lf 122060286918718) (lf 3959791659)) (node (lf 114912724033677) (lf 1008926169741606942) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807751488355205353373736) (lf 1008919574282502222) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5436088337) (lf 3391859) (lf 999895883829346318) (lf 5436088337)) (node (lf 11216124826914795126800) (lf 98959536406556) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132505178579089) (lf 9371954890327439704108) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114734831) (lf 9371981940512506298464) (lf 17114734831) (lf 17114734831))) (node (node (lf 10268893333) (lf 94566925828126) (lf 693636810148102166) (lf 10268893333)) (node (lf 11511308765289616048152) (lf 112155823800348) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709622509769) (lf 7896044232040197341236) (lf 123709622509769) (lf 123709622509769)) (node (lf 958565) (lf 1022405086409916438) (lf 958565) (lf 958565))) (node (node (lf 15100813457) (lf 1035923580867362862) (lf 792721499508572192) (lf 15100813457)) (node (lf 56630687948871) (lf 1035922479140667422) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709890961569) (lf 8486484160886587736122) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244303) (lf 1022418282294476848) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p37428 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x246aa08c8b71027244440948ff923223fc3a9540f8a6a29a2a06c1f927ff4ffc40b48b9917220264898808a81732fc1d28ccaa8131fd43f55407906207f2401c8591192200aa02c11902b1500e02b805906e9240648589010ea5500641687fd92221ff29ffc90310611fd648987f4a7fb015c02c8370a7f70ea41d289bca7f3044c04753f78f6e16e29fac3db0a514fce453852a958b2b0c562808e8fdf01c43f788baa7e31fb448188a0a7df0c54047483b920620ea9f6c109011d06ce0c8808e836306cc01681b0a7d70c1c9f4c70305d94f9e959878127cb1a543dd53e386ea0db4095818302cd4f8612d821aa7bf4f1c2d886c10a42147c144828500714f760f685e4a5e7179445ed2f3117922ce48588b290f7235444e487190f621c29ebc30505d9238e47c88e2997b32f49eb8d88a7b723342f153d98e360bcc17453d787562d8a9eac5170b254f4e28b8590a7a306842ca53cf9232233244ac915124622529e6c77f0f754f2e3cb86f10f7d4f2608380e4a78f1adc3b685b0a78b0ffc3215373917e4dca9e1c0b507c611c29e0c55506e907960a881e4a77f459c0e39210a77b13b426352ab88ae122a1cfc7b925520e7c9558333066a4e0240fc911103d4eee41993b98fde01c2954c7b90d7e0a4414992a890c7240c43148679192219a9dbc5170a714ed6327868a8fcf1bac3f348ed8dd61efa351c8ed0d454ece36e93b188c24e529bec7b90ee20ccc19a937d0b654ebe28f80388fc71f8c48b53ad89a61c729b0c44f0da64d821cec7b9051a0e7299fc28d0d811f9e45f9373117a1efc3f3873f267d4eae49188bca6e716542c9869b26e54bb63dc81ab08ce4bb49d4c7b9052606ac1cf53a7810e022c10053a5919a17929d1c41325494e8637b87c4a73f035c87949218e024c5a469c0d7221922fe49089250fce1f8c48a88bf273d1f963f288d2a66701c49998382a73f16542c98695273b1d0c3dd539b8f021eea9ccc5690a714ade17983c88b0f1ee495b45838b06022c2c343a18f720e829cbc7b90d0d158e3dc87cc8abb158c3b1855ca72b1c04360539388c6117c01c53918f764ce49c7c7970de21f02323c6130c8d4e3630b870708261e8c32e538b88ae4d8a6cbc7811b2d4e2613682670c6d4e1e30b861b049d23a63f388e90d454e163518915124623a2462c7e511894bbe36992dda5de1eec48a87e7117a248496e52ef88a21bdc39f87430f7e4bbc2c85383923222fa9c0c46726f94dfe05681a926fb119401c537b850e4b229bcc45d08b200e2977d2ef117d32f6964828719794dde3308644a6eb4d4449353738e921efa9b8c6190c3600e29b7c7b9065a0e829b6c7990f7d4dae48e889391f2224a9b4c71b26cf245c48c88f2a6cb4ac447853638dc64c5a9b0c9250fc622fc49087e7122a1eec3a18590a6bf1bac3e0535d8dbe1b029adc32d258b1ee49625359922a4d4e3f39352a6af0a3417653558c2a1b8498b535392421efa99cd339124132f665e83b316c54d4648588e0a69f0a04169534d8d6a1ac41cc534b86260ada34bc6970d421c7416284a2a693143c29b53478d8e1eea9a2c6c726871efc9a0c9210fce4cfe48a87baa67b11442c852f1a5e222fa963c6b50d624b1a2ccc4510b314cee45e933992462452428c8f910a14cde14083b905b21f1c42888f912514cd607580e9005a020c0b3533390ca1fbe47787eea6630f3c20b464b80b2192c16f824e86bf011c133820b04610d561aa875d06bd4cbe4048913105d4cb628c85aca65703dc0fb41298252049c3b95329864e0e62993c7a702cd4c96192836e828f01141928331028d4a963d292a4a64710dc2578504a64301140c4808ea63f185c32886c0a63b082c117822d0f160d6298dc20b045d4c6602d83d508ae105225bc05905060a14127441b896e4a8c20d8419095a0f3c24552a3886a10dc24544b7896e4a8a98bc7b9050e1b0298ac191088e4c4e02c826b011d4c460928146a61f09841be530d824a06240a3530b85061b8c984c45b0d814c1e2a9854d0ee54c1621b84ad0a114c0e02d843b011d4c0606280c70dc60ada97fc4450e6a1a32062c043018920e648988388003004c003800100e210043f488879222221a97ec7510b2d4bee222808ea5f3048c0a652cd8f6e170c96652f78a1e15a429b52b58a321edc95a85b308ca105a435c92310d54bd63df92c30bc14bce49188caa5e31efc977c7e31249141e94d85018a02021c28352ed8ee216ca953d2a70b654bae26885e4a5d31ee4143839ca5cf0c9c1ae52e58ad2178231ac6150c694b8e40b89030ffd4b863d38772a5bf1edc22d85b0a5bb1bdc22887bf0e92164296dc79925ad4b663db92b4a5af1bdc3df52d583420e5a969c32d0ee54b0e95888caa55f4abc9618e18a5a30fac01c52cf8f6e14642e692cd88c216aa965c7b70a32173423085b2a55f4b2414392af1a114b263dc92c7865a0e62436c91910d94b161468398a5870eac5ef52c188821a3295fc8bd117e1f9c3f18915124a4af63dd92bb8d221efa95cc1a10502164c3a88396913f1ff4488889ea56f0cb41cd52b588c214642d948eb8d46249448c88eaa56714442c852b192462482957c3b317bd4ab63f2892aa55716c43b8839ea55316c4953c51f0a4200e2952c6170e12093432e52a387aa1072343c7a10f991a16342808d0d0d) (ReplayFast.packedGroup 6 0x1344a2ed45d123d4ace3bb8795291215ac95983f91182527c32a54ad8e0a1e74a55c65d0caa09b434752d9923e1eea205c08b0a324b64205857f0ab61574a54c12b264d529e3c0946ea94b0f9443c8070a94715ac29b48fd91fa1eb4a50c8d51209527e455865f0f5952762b487810a1e14dc3dd87e31161526e47188fca9330ddc1ab544f87c6513aa4bc0a501c552563f18906a92709e434454918ef2198c3d7548f84f21a32a46c56927b751e49ed548b8eee15bca3c89070f61522628b856b256614dc45988c0a90f21643f554858312052aa41c0a501d55206094814a86031fac42c8300a8ff198c9f1c6cf27c5513ea279300a8fb08ac1ab547b84ca095c44e48bd83da065c45e5479a7061f8c9f3547782b6204c3f05475814a0392a39c12b035951c63319284861713ac22b84c286130c2c184808e917b164c45e85e2a8df1b4c3dd546d8eee51ae369945b28d34cec3dd5467821203a2a32c56f0bc1518e0898200a8c3073c2f2545f8a86162aa2ec7e50bc1516e28b9459889e1642a2bc5b50b55515613b8688a8a70c44187808ea89f14a4a1ec8a5118150be3bd94258ade1eb2a0ec101282f1fac42c8302a80b170428c85aaa7c70f8c31053e18ada1eb29efc2770d194f1608380e8a66b09f435140d181a24cd2262c6b309894cde1e78418a66b1f643f0531d8ad61eb2980c44f25654ae601d941ca56b1edc9ef46978df61a5a953c3b72571248e02a944e92331854a1e4913866250ba488d40327c5242e3db92a69213011c98e490380864c0247ec79b278923e637c93368837016c20d48f780b64ad244ec613113923be027940491cf184ca0b48e58dba509246ec03f27c1236602b93348c431844310413f807a04fa321c6130c85087601f821c843f00fc10f421b807e086a1f3c04107cd0f9602083e487d301041f440bb807602ea05bc03b016d02e601d80b8817b00ec05e415b809e056a0acc04f02b10576027815c82af013c0ab4143807a050a06cc04d01b1036e02680da81bb013406e423d80a208f211fc051047d08ee028823a828b00f40a24221807e0882120c0510481050601e81408807014c201440580a61012200c0530801101e02984068c8b184c32248a9923222a246bc91911ad1d4e491875291ab248c46e48af924622ba413c923104d22064778880908f23bc423483d91de20f23fcc8ef0ff1215e4778856900323bc40048a391de228a446c8ef11191f7648187dc90ff240c43f48179206205a405c9031015222e481888a916b235445a48ad91aa22b2415c8d510551a8e47c86a2919323e447b48ab92162422452c90b1155221648588d890f321e4442489190f2239a43ec879114921d643c88908fe323243f8485d9192239242dc8c910e92166464885890932324424483f919220fa3edc9130fb5210e489887c9043244c410432392220c8a3ecc9110fb11fce48888428ea723f43a9432390b60c8a3f8c85d064501c63f980708fd71fc403847e98fd601c23f0c7e900e1006e3f0801a8fbf1f7c00d47dd8fba006a3edc7db003551461f186cf0f0a11c405882bd042e18929bbc6e90c264dda311c6110c451896308862487ab016c1ea544380aa510aa1ac61928694f2602a93c891c3185c470543189da50c29f5c28327d54c9e02b93268c9709a432553898c2a4e22998c05b26614cb63db932ca6531ee4994531b84ce4c6a986c04526194c460229310a5ff09e497f424f80b2093a20cc05b0831107602d841c882f016c20b441580b610523e6c7b50f991a1e3da8686845f011c11745af8f6e16ba2d6c7b70b5916ce3db85b28b571edc2d545b18f6e16c2065c0430195031e02180c6842b186c10a43d98c320f620a6c04502990526022814881cf015407340eb80aa03aa32ec6170cb94be602292f882cf015c0b340e980aa03a2071c05501c5039602a80e48193010c06440cd808603320a5c0450295053e022814e8c6f185431b463b8c2a18ea32dc6170cb5196630b86588caf185c32b46558c2e1952116c047045908c602382308467011c11943f180920fc21f7c04907dd0fd602483f487e701241f943f780920fda1ccc7b907310e6e3dc839a8c73185431c463d8c2a18f29e3c7b7278d4e1e02c93868fb31f6400d544f81c6029ca26c0a90d81512e038813f10121faaa24c59f03610f5e20c861907ae1dcaa23c773026a02baa22c6b905260a443b992ad8a36147401c40af8d721adc0579370913b1bc432247c78dee128c3e392ad11390f561ea8416a88702a4072544180b61572a1fc6f50f2e1f1aa1ec61b0d7208c415c543b889a13442515439a42e187c8fb5437a14e459c0e29210a86b10e421f83d8a86706e40e2908aa8631c0422b84c8a85f500c019812b049e0dd2a16d175038a42d28b2d1f9228e0d149045163a176459424d9162a2db45c485f849b22d950ae886927b093649da905d20b21d6126c9065429a39e464c0ec90f0a79f009401381ae922f4f3c48b54278086011ca1293fb14160ebc4e0542586260afaa11c451256550860df8f98913723e444d484d92462132a0fc2531ff95026a048070a83b01c4a0480bca8371c0c14682f091c31bf432b489991c2242c44c5419865a0db246dc8f911b5505e37886428fdb240c3f68070906b22940fc88791069505627393f1a7e201c2a09c8d91216)) (q (ReplayFast.packedGroup 6 0x1e84af756518f022cf2b27c65f05e61c6ab26c7a50ee556d637587910cde56d43e0564b856e0af418880c6a55713ac95554999252249c46d88ab0c461ebc10b949899531b1c65487bb07561e0468f5635ac6a24a2b24c5c10ab559161939644ac8f116c9d484930916043c0625645a5ce0d5c0c4814899531b1c3dd83b30f024dec654564384561b8415b48d791ae23caae5d5cb124d590633786232c7a1ebab1fc66f0c4158f646b8906a97352e4486563ba5621f02b1cc6c72736352c3bb87baac6f4dec58c563591921c6ab19c151264958c696187beac5f062c2c255118dc25442a9cc7b92a7156d69b2871882c300cc01681612b6958b6167823aac57106420a93192b1d58a6097812d0ee5589e04e8103018a031caec80e32c4b115c3879546802f005c007849b01b6100443a8804ac470a2c12496218e120ba2b0fc1ad2a12038a24ad6130fc1123635286b3091d122624a86ab091911e624484790d8120d607f883509c5587600b83e6ac3704fc1be8867101d58660c38148ac2f0b94aa3561581fe228427184972bb1584e3f9823b2c230b0407145498c9a152420c560f8d5a1afc2484721888a142c39587210d8158360e28140903b046c0dc8140899721d440e44c5898a132ab05c053009e46dab04c7050f990bf63f5885905f9581e08a850aac0b020c2c556038d4a1acc2485601ac0215bc2b68cdaac0333942b48cecaa8f1b8caa355ff811a021428453698d8e4da2afec4270fd957ee3d28709049a195aafcc6ab0d7e0ada3b2c477090a1b021b9c25d007e013c0b793b886d70dcc3b2836aabef05dc08c853502b557d625880e6abe704c43b955f182320502af7c3250ee557b6107823086a709cc019812906a61fee317823080df18c4347406d80da01a4037821b107e203c3fd957b827e003c05b401180da01a400880152af557ae0928148abd30d9c1b1877286d30da43b9557b816e55ec0a055e78c620fcaaf2c7a70abd578e04f80c6abc302ac0d755df8fe620daaeec3310071576e39a8508ab7f56fc3ff55d9813a040c07255d78ede1d841b855d58142043c06355d384de08c29b4d3690f755746138822eab9f074c0b695c1023e1ffc40b8158ab9b4ee4038881910ea056c00b8400ab9722ac3d755c98f2a15b429b55c78d221f02ae2c7531209570e08f8156ab83026406d55bf902e055aadec7a50cb956ee2179052ab73081411f467f8fd6217433f5265a402498693285df24c156deadb8dbb0f123afaadbc77b0efa3662adad2ad0abd56ce3cb938f26ea239aad8c7710abd4cde21a9336ab5f0fcc24755ad9156249aad5c205043556a6156822eab4f3dec1a38fe8ab4b1f1496185e4ab470fe429f55a18f720cb4970559f8316053a19ac33507415676aa8859f0b0d566e1fc84a4ab33143c295559782160332acac10501d1564e383824b0cb956464048814ab1f1c1c360558d813e06baac5c0a5035d562608180ccab0f1be43e0558583b243aaac1c32d06dd36766ce8bbaab032cbc1d78b60aaff15a42f1557d8d9e54f2abdc7f9101955e614683a0aaef113c238457ba77215eaabac7910f85148e0998523006206ba2bdc8bb0af555cea228398aae309341ba556f8256059aab6cdd909a2372aab5c8c7118a21c44959560aad3020c0a455678e0e1e8c2098654843308643c38622aacb0684a9f5563877a1f0aab0c3bb0f8a1f0c34e874b072d55761de955ca97714443c894baaabf1b343dd555d8df21f12aadc37706dd55660888200aaaf0cbc1275555876e0a0496a5553876e0a04463887125a955462f585b8aa9f0a0c15d554d85060bb2aa5c78b0ee555260f383c8aa8f0a0c3605545878a0dbaaa1c6cd0daa340aaa0c1972a7f14442c9553d87c61892a9dc22b06b954e61939445265154de22886fb094d54d69c986c0aa671e0ca37547d8f1651f2a98c7bb2a5f4ce43e1552da88a0e82a95c3ab17cd54a63d18772aa4f13aca92c457298b1c1ca6255238dbe54863c58634aa3f027401c551d8e1a1f32a8dc6d50f7554662b58538aa2f15ac29455158ad64edaa89c78b2a2308ac31b550f917e1f0a99ac6fb26695436149936eaa17197c32b4d9d87620ecc6ce94cd19d554261469328aa0f07340e891a8aa0b21cc405813eaa071ddc3c08ebaaa031d4c48a53bba77607daa7fc3a5184953f604680890b1953ee06b86fb287514f61fc853ca733143c9cc54f98eee51baa7bc6bf057553d6085848e9b0f0ec41d58d86a9e7115c2ea54f1810a02241004cbb87620ecc65d54ef810e0fc2a76d33b0b2953ae041850aa9d30c9c1ac51bfa37e074c88f54a38a1e528aa73c8090fd1539611594e38dc218f2a70c78128de4cec98054df8e1e1b02a6ec50f0a51536e1438398a9b30c9c3b954d7922e178a19ec8a511562404295833d0f615356218826529a74fc427253438f221ddc9a154d18fc61eea9e6c6cd2799533e05380eaa99b0a1c99454cb81420312a64c223056d531e28894baa8af116ca2b54c58826130aa61c7810f3215a4a60d4bd0bc54d0e95f85910d2a1a6c9a154bb8f0251e495f8591124a52eaa5fc56d0bc5222e44588a0a97b233446587e325624af2a5dc69b0f7d52e646d8620a96f197c1fc8654a96b197c2b387aca9671c2432a54b1841e08b2456c8ad123d52be08482eca93f0f3c20a5489a8de) (q (ReplayFast.packedGroup 6 0x4172b80c3852dc55bfe028804d1e815bf604e80e6adf7072478b42fd8e2e0bf27f5cfeb201a09547fe4feb84c609647f556c988725b22b7ccfcf2def41442ef905aadeb3dcc2ef8f6eade73f040dc8fa2ade30b247ad55b58d8a56d2b60c6150c2e5b02b77c187029d5bb675986611d6d38c671b8e330cc638c2b75c159282215e2b6ac12502995b06b6096d52dd319a43378bd6adcf36cc6d68db78cc236dab72c82d1026055ab71c6150c365aca77dd0190f56415a77ccefb1df219bc77e4efb8cc619a477d56e1805a031ab6fc61f1f815b760b68158adb703f4a0b4f8980a6013c7c456d9805a052a74acbab0cc62ea2749c6150c2e3a543318e92adaf1d843b686170c3215842af84ad082d5b5630a86172da72f7c3318bd8ada33f2cb67d04f0bbe415ab66c6150c3609cc11856cb8c2a18641f956c98c2e18642a1841885fb0b2417e494592822514047447b88f610f41f856c783020dba9fec7610ede4ff2b56c0452d595b163b0876f06dd5b0e7f48f7b068a4072b60c6150c2e5afe5ed8be50cc22f82b5ec189029d5aee30a861716c22d7c3308b5cad733cc40e28f74a90f521c17d56b786be0ba2b5ac10f0a055ace1388230ad63411c82d85351f255abe134824ead5b049404f9370ad5711442ca56a9813a031ab53c4450e725a9608a8508ad471bac3c887c0aa231e2ca8856a1826206da9dac43b27691fbe3f785789117222c271569f8fd6219c987569d8d4a1ab4176569b86be5a1cb4cc6e10c695a5e0c2854b087216229dac26d27695a561e783f28ab3118426445518aa215643b95327905e202409f4369a64e0da2b43c20b0459598e08680c4ab93145cae45661865a59463d2836e86670ccc1488398ac7f1b7c1f5863cac6f1b8c15e56318ef258faa7ac11329e9527639d83c8a84b15bc3c896310bc54ebe879919503be484a2e5c105292d158e39987270d810cfe2e58b492cc650945a68563167e1e6459e94c71682598c49d893d25da0cfc1cf81a925922cee35f8291275e16aa19fc5cb16921f542b18b3f0f325944a5e8b3d298e2d04b31838f168616fca6192e50ad211a422d84cf067e58dc96d87bf16761a44373949d098558de2b18b3f0f32249c459939903aa2bf219fc50f0f321f0ca988927124a1a4c36686d5114a22cc47f85290a5614dc21483cd07ce0cfc1da885b1105557e22d85b50b5d4df63b8937caa271afc14882931215509637f93968ac7172c5a485630faa2d0a9a9c45709da53125a3d35312092ce622d85aa8ac7158c59a83af2c6d158e5a58563169a172c5a496510f222d1c3f194f916721b6ca12865f2a26598449355138ac62d345a387e30f22594495e5425968e1f8c59e96512736557c36a8b452a262c625a3c7912ca2241c49287bf27961bdc5a38b3b2ace2cf432f94248ac7598c2e58b490dfe1e7c2b1545da8ba4e6ab31cb3d2d0e2d34b318b3f16961e44a638b410b9a2cec37b87bf124a1f8c9cd86d52c6d4f6e2b793daacc7598c2e596938faa2d22a4ec3f92939598e29996870bb6172c5a48701169a1e645a19651169615b4b3189250fc651bc59c84ed2d29598e2b687992ca21efc9e58691168e0cb43d29693123622cc45596630f5a0ddc32f853d86de19540a8853cad2b172c5a486db16965944493892511561f8c3d6865f0e7a0c4c58c86d52d274e6c59e56878b961f445a4567d8302059a954c7710b36169c95483a0ac731f4c5a6490f8f764cec99e45cbaca2243c5a0967d167e145c36396872c722d343d085caad231e542b6968f8f765a36a4a87ac8b9758e45a6890f1682114459d870b169659f459f87950d8e145cb2885cb168615b43dd891b116622acae487ad07f2197c3348655168d172e2288b3b0e16172c2b156878f764cec2c8567d921e2d04b1c8b4d2ca259f42e485d316862cec57e946189b2114437686c70f76247448a891f11364eac3f284a328c21652b3ed639169a1e7c9a6c32d269a1f32b39c6430f5a0fe42b3855a921f58e45a6890f0f1e2d2c3c98795168e59cc59f549b8b9e1f32487d67d29365a1c487568ba6e24b4ab43cb432c722d342e88b3b09b22cfcb4392e516795a1e46687e32ca24d1a487cb4b29362d0cb3e8b3f2c722d34b28856d2d0e2cec38584612d0a2d1c37486690f5a243448788e30fca190c2f0968987f2133c2615687a9362d0cb3e8b3f0ada58e45a6965111fa2d1cb42c79d2c1123f637686130cd223f2a4dd639169a1714b42949b16955a1637386e90f9a1e745a3549bacfa2cfcb1c8b4d0b8a526c59d96838e161a1aa4dc5c50d0e1b1cb288705168e184c334949b0f75235646a8914a937526c48e567dac722d343e9967cad0324744648718acfb58e45a6879f0b9e2d0cb3e84d9167659fe3858562acfb2d0cb288b3d0d8e1eec48f87e50bc215bc5a5537d8b66119c9be567b8a32156ab36d66d122959e620987a30ab5501e3f69406acef19bc3d656758d8e4d02b1cd6390f222d2ab1cc6eb0f7e24943f19638acc322acb3087acace7173cb045671849600e2969c7b925a559be49388ab0f5959b695893caacd717049965669849e0db2b33c461098558f6b1e8622accb1704a2b5663aca21ec2b30c56f1679597e3fb80b6acbb03e417d80b70fea2152b2dd63d0f5959663d694a10c85595e45588f4acab56b43e056538f6a) (ReplayFast.packedGroup 6 0x4a9412693c0836709d40d9587384de08b2c38c4450e7209dc347435183120d42c02c3ef300a0fcac37c42f02021f82c36c10f019918c6220863086a30d44bd7586b813a5764bfec70f01c55736387949687031eac1c0400380a614d4ae6800500065ff2c34c04f02e21fb2c33c22d2a4208bac32c2590c3e0876102821ca89b041c07397632899618e14782e5289959c602c9670b0c304242599474b0bf1aac264585d8e1e131ac2dc26502fa1fb2c2cc6dd0e79615e0869812b0ab041ca4b489f913e138a036c6b50d7e1332008c01100d9614e08784832bc561460e7975eb09f1a9435a82b6b09b042407352fb84ee4beac25c0ad01561b02c24c11504ee1ce418d5847895e105abf8c10f2fe161161948038b0871c0422b86db0d816106485983f835200e2c1ec6d3089e11b29fcc18127f153663dc94d8b0771b6c22b94312f1660e60838922b06f113423658358ade1ec43a48528b0674d9c38e579d864a0d5ab02c437082d56febce811f2b7d0bbe043960485cf0bbc35a82e69a771c2c38687051a7560c630986e911d160be2d785b10a32176ac16c70d051a0f1c1765827a23e14d488b580fb01e122a415c181304e059c29085aa8c4b247446d862483c720ac0f1582b8c32185404583f2b0530414a3a582783025dc4ab785b0b04b14642e785aa905720ac49558238ec60dbac10c3852649607e01880350a3e06b42d8581d8e261f5ac0dc75d06dd60661e3873cb02f035c1de9108b02b042cc09c09f018923f63cd856b11f960463de87d6a527447c94b849b2525603e37180c50911603637e8654b0174ac496d4dad823236b2af8c16b2be160262aa816691774ee445d857ca633131499b97c726321c1c26455f3826657cac03c093300d5fbe16797eeb00f03bc05c58058dbe18dac01c2ab0d81600600c821cafff0f34bdf57fd9032056abfdc20504755fe63b280c6afef010421493b8afeb10e4047579f81325e7a15fc03b01fe05b40e6804f057d5fce02994068b6f167c2db57f188fe031ab8bc10f2e2d5fbe3208240afdb06e40e681f8afd710e40c785430be61612bf4c4450dc25f9e395868eafcb0d14bb742bfa77220640ab42b5856a1ab415f57e382b65f862658404ac9b00cc12783312c9918c6318868aa64f4c9c0fe57df805a0312beec59f0b715f6e0df97c2afb311041f957d788761062beac22d2d3208c2be9c10b2fa3121c06357cf8322111c2c457cd8216031a997c13f265e07dabe5c10b01895f263aa836706b1552e192954aaf8f0f3c21a83eeaf8b11fc28157c3812a02e2be0c79f0ba65e32bdfc423080150360b681cd281a0562ac8c867103536b60b595911b595ef6b148166af7720bc0fe57b9813a040c06349b5937226d404757b7813e240abdac1252ed957f602995fcaf67007c013808eaf630074012808eaf5f04a40a4557b8fea55eabd6c083010e1632bd5c04f039a4eea254c5f709525ad2bd4c3d107e1529602983cd29490d261a48230af4f09e4345481d82e62072bd2c0a101461b02bd1c5472f2d5e8622181850a8e1612af3c4412bcd5a1e1339686af3f126c06d579d83b25702b9bc03d2e6d5e6e5b983a516b95e661e6864108055e5e0c2956eaf2b040c06257938086042c0475791895612d4360578f88420f3420083e510862222bc6c70b0f9912e625c84bf0d815e2e16d82e10d815e2608d8345027d02ee15080ba881f00dc207824eaf0f0224045864f0d195e1612b837caf0710ec32783d480df110403757818bda0802bbfc62f06bd5df60c2854702cd5dee02897798fd65dde433837caeeb212411f5773806e00cc1f9808b029522e60b6811f039a50340ab4141828222e42bc57718a9e04bc0b3576f84ba0df2bb6c18b02915dae127802f01c55da61298205043d5d9e25e9474ab2356440a04005911a4ee40028400aecb1b6c2495763814e0b6c07352fb822a4beabb0c2dd049e00bc073575f813203621a8c3512d7941be0e381bd20dd5d7658b8b0107722bf2badc1c9037a3c6abacc6b90c2a186cba380c7010a043411882b6aeaf14d47cb5755a052177c8115753837a5d3aba8c0a526e1573e07895ceae9f3ea42ef8fa6ae9b06f47d957478d725d1aba5c5df202d5c76b8e8fd9068e3da2ba4c0f11e9d5d1e15e95d305755d1638b8fc4ae873d840bb8fc89d5f19a47575741868605d409f571582d636b608c81569b5719847274da98c2a185c6d48dad0cd236aaa0fd715207e10a48294fd59faa507c7f4573f802a086ab9ec3472b555cee39b8684ae7305ec0b98f72ae6f4ee44068140ae6b040c04e80e2adcb5b940fb5733808e010c15e57238d721dbc30a861b0eb20aec15b96ad2e455cc60168148ae374ee43d5971aae5f06f47d0572d812a02dab95c1bd1f49574e30a861b2ba55ca60c5858cae4f05241ac5725ae3e0d62b91c35904615c863b0876f2e3f0dbcb73c17f024605226dbc6150c2e1eacb734db39b6e36cab8ec34306823d8ab8dc86506fd5c66a0b80531f855c5e24180c69fab097c12c8fd4ae2b10c42169036ae27071c0de8f5ea81305dca044145828a1fa2b88c0f701fe3cb2b87c7ed0fd21fdcabdc8092af505164048144ae1b2e243318b86ae17121c1fa4e939d263a62b7dc1c72df55c260128073018d5c1eb608fb2869b0d34b715705adc20522b81d0530bbe)))) (q (q (ReplayFast.packedGroup 6 0x1d249fa8634a89f1444a2748718a1e21c2cbbc3ff0a6d65d62879518848f62c4123937eb2e7091c174597188b61242cb7c1650a3a04d2cb6c56b263a65aeca785288f5322943c0861127c60f8c48087a90a51659e3b4876d308550c622b87010db6130ca18969532ce123aa22c7a7288965a6bca84c6b2cf030406180e2b2cb5e9406558f5922a4eacc6785111236229448e889331ea55daa90c6d92a41658e99d93cc89f3124427c8492b2c31adc3b9535d8c2a4d72195c3290655657e6b0824d1de165763838654b1e71e0428798f2b2b711842d7564f834206545e542498492593acacc61f07cd655e0b3836eb2ab10c43f65953837e425ab45c1a90b4e5a2aca8c3e3306d653e32f83db0c6965360ba852ab2971134351594983b2448aca3c6fb0d4565163d685252c61650e0dc852ab283197cafd593f80b2016c32e593d8d7e0ae24fcd92f13f1636637498d8b27702341275939971659945dd5937846a191ac9ac20b049d64ce37486690f261912c98c79f2cf564be3708638b25b64b43028601244164b694d860d244d64aea0081f89b0b3844a918d84b253046c09f5927807a010429759258cd21e4c3d759238dbe18e2c90cd1d1a42559c69458d5865a6352c79c61331e508561978214b23f11842e185aeb23b0a3c1458038b237134cc1b5919abe606b238ac3e30f0a184422786c911b6224c35193e30e2a11b2c18d83111e1645e3c98642b22b613c39e59138c261bcc351490992120d52c88c5190ee54c763bd931cb21f1e9432d58c18ef66302a8bc50f2a2d643637698fab2171c3c23086c0b2130f8cb185907813e06d2c82c24d06d9640e3d2824d06e162a6afd98a925494c763ca931cb20303fca0658ff8116022434758fd8d8a19bc38c58fb89a61c62c7cc6ed0cde1b141f184d32c62235e46b8718b1ef066c64458f5837e14bac79c79b120163c642888c905a61c6ca85c2352a1563be11a837706d9231e382879d0cad21c62b5852a8d3f2304463890110e21a7c1cb58ed82a20dc2c75c6ab0d7e0af2c6bc45731ad638e1e998e2b1d3011c02182b4b1cf1c3434358e5806200d40d655198f2a546227cc4f907e5638ea72951108820fbac70c457092154ee3c5953aa6131b6c98458df8f46238236bc6d70d4561fe904987f234963760c495eab1b70a1c19383a08b3314442cc53ad8dda4eb2c6cc6690e35635e27584c88c6f1e2c31b53978e164e5ac6ac3a10d6a4e5ac69d15723b206fc84f58d191921c72c67c511319d59063629640b19f113c2cb58cdaf4a031ac65d64b013e0af2c64c10d0199631e35286b309150f461e883f4a5a31bbc38d46378dbe18d49688636b18b5e94b3158c380e221f427158c18f2a15ac3d858bf80b6104401c58bd84d6093ac5dc10f302562e60c28166ac430934b1055718f4a55c2c4bd8970b5562de3348f08b16b14442cb58b385765ee4aa658b185d24f241785389a712093aa89d2c90d6a1a1aa50c7930dd219a432294a10f5d23f63bd88fca6fb544c9be83a0a5a3089c96858af865a0e7428c81ab0a3e24441238038b15b1e443cc8e98b1571b6c38084572862130cbca9695091d5c9e04f80caac8b0c9cb22812525ce57441ac5645864e5914117808904e25c9ac54c27908761a3aa64c2852991621e126988706ea0db401a98a78306059ac52c24d0f4a57ec1b6865f06ee1ebab27c70905d2593c32b58a38246059a10ac28b048e0852c50cbaf1c6e02d467253818d9a1dfc311432b8ee20cac9c085b2b13f119c01c589d84960852c4dc51f08ca16aac4cc45b26c553b622794ed2799625e3b686c0b12b065c9b958938e02170c26458918dba0a1c15b588fab965a8ac46c2790d1d58d637586c52d4619bcb1a53d98e1257ec126865f27b1622e3818283060e1b74174835f056d622614186dd0d81621e95295fb08761052490c6dd08c224820f1c6f901ae078c3e056658a325992c42c02f050a592aad6d5ad2d453abe3378eaeaf5705b4bd5552d8f7254b2ab9c7b92ae5000e2128002a94b1084a524b3b85262ceab91c6a72e4500160298004ac3705d4b0d54458f7251121ebc05b07ad61f63c5987c870305f41c0585b8866616aa6ec78129b956fe0ec95bea81b047ca06576f82da5dbabf7c2592fdd59369c3964c857f047c15f57ed82da5fb2bacc6a72eb1005e07a801682c301f40b0544f8f0a513a48cc6a7123124261338908ac131e7cb0453f980ae4fe2bcec3852f395e260ba9788af3f03d4bcf40bb81f202eabccc42d2f31552e30a954ab03f1194c0f44a988ee12a2b9ec2532e795d860839760ac1b05ccb0654918f265242205c5c3081518c613986308ff709cc3fd434984e20d22bd0c5ef2f4101be139806eab57094cad556318d8a58c2ba3c6a72e8d15262238548ab271e94ac955a984de56a2a3dc79728f5550e3639542913b1e5c44e48ef82d623ba473c79711cd2cde19f8b36b0d7040cc355795813a5e52c41c1872bd55d8e0839762ad2b10d4b4a56fd82065bf2c40c43f2d9553963c594e4a93f10d4a4f5331886a4cc298dc047263523ae30988eb271d61fe0e99102b08b0cacc22587d845653942439636828305dc0a0587b846a0db2aa7c3072a9d61e6192838528f9129e06b86fb077a1f04494885111360b6435084a6b0ef111c2c656098e0a58242aa865cb0eb) (q (ReplayFast.packedGroup 6 0x62949e58e7a9ac72f045ea879127ca52d43d3832d28061edc3bd937b29d2245470792b108c2173496792cb0f825a8c9c785bf035606a437c950b1aca4d4c6b1550ba7462b1c9579371337153a63dd86d5196e0ec45944e0f8f22246c48a88ab25624b5c3e0938f1c1d52d63d38da727cb2f0428c8bd50f6e1dec9f28b71296a0ec46c154b58f4e1e4419283852a960db47039985046a1b3448e891b11c622ac76f95311c120ef4c528d24a7cb0e949f283ab16b54f963d38bc10a321edcaa58bd50f221dec770c3bb2a621b341d58bcc9dbf198c44e4ecfaace52d4b3c4e0f8f2266a4c528e7a98ab369c3aa94e897ab079462a8bd51c1d3696132961a98ab079462a4d918dba0aea67fc30505765764aa64cf186261b749f5828333a9237e28788b31156546446f98c098e7198c10c4bc198e607945e0851126862f5263fc6f10c8d2f565ea937b076633fa5e0cbc126f60ecc6784c7383ca669c6398791298e3642639c1e5334e31561d58bd4979f4e0c3f193e5316920a66d28bce83cb1e840f288291b4e31fc3e8937b1ce23154382877b18e61b1c3dd891b33ae0ec46cd4c558f4231fc19685870352244462a8ec1a6b60ccc1274e7196520ebc5ad4da7a6f60cb41c2982106da5b9c4844c7f8b9e544a414c1e51052544c3d087d10ef617543858da70b0e064c63f4da7865a1e849ad92c90b0e5784489812b070e0dba63fcc7f0d8e1eec48d891533ae4eaca9f8ec098ff3b84767953f33ae230262ac089070e655a46fc1512ab520a60f28da72a261e843e8937b2f820cb43bd935b18e61b1c3dd89152756664c41488df1ce23154288999a91bf1c1437786c70f76247442889152756508c6788c7f04fa0bd406b93692a160b52414c77b18e61b1c3dd891527563b7ccee837728f20db446f88289b4f1e84c1093290b0e0594af04c739b4e0ebc67d41e583ca31cc766cd8307622dc26d2c77b1b4a3b3477ec13d10e131ce0f28b4387560e945ad41e58f4207943bd8c73168637bc28787950fa23bf4b19891a96871f441d58b42ab5f0984b4f4b438b060c943d099c117a22e5c5da8385304223f42b5836d179e09345a18b0d2a2b2364a8a4c73864a1e84ce087b50a32173cce1949b2a965a143e8838530421a94359836d02ca6094b4585bf31ca06b4017809f049e0234aff95ae83cb1f443bd8efd1236245445293ab03ca31cc6fd8d8316e2144409e852b0ad637bcbe099909b3f066ca9f4c738fa20794639877b1dfa24549d58d9f2aca66626c8c3ab178131cebe0877b1dfa24546c88d9e83cb1dec3d087d11dfa0c941c2982103ca0db40a8823518e53bf63dd99870d8e382a639c91b122a4eac77e870533ae3b04639953e9dfb246c459891d11c63bf4cc659878f761b1c1d58bd083cb1f443bd97c103ca382c363946933210796be083250f420e141b6823530421f443bd81e5046a1e843da98e7049a153caa59987075666b2cebc7950ad6143c45988ab0a6e52dc98e5995875232daa8ac3b701ae442273ec283060a58826c8ce7d074a364273ed3ab2845356699d953e991b246c9e641e58f4207943638c8d0f7624549d599d6991b37ec63f8e711ab20a041db86fb01ae0b64a68884e905308d4a1199331cf507967708e0b1cfa32346b29479304206841db80d710520792639cdef034231ca77ecefd326666547664efd9dfa3b3c3c995149dbf1b1c3bd87bb1236245445593ab324a3b7ca118e7a9b3f37ec1d28d9eaec309a4bb059df820a0392cebd9d73321677667883af1b3d676e134831ab3b3550c3dd59d7aa7e508c0d08c54b30f247448d891511c64eaccc3998d9dc264cc76f59878f42639ca9f998728460684cc655dd865e5772cead5d9057554f6367953cb3a71afc23284672e6600e2ce8c0cb2e4e028c2d859cf8f3e1dcace6c8a5123651bace5c08707dd5a2e28c85cf0b654ea619693a90b0e1e84b459512b39316fc96759c7adce1582ce2c047008a0d72ce1c70d293567062e8978ca9371e7ca4d59bf8dfe1a1aa9ec37707c61dec44288a52a7a4f8c10b87ab06aa04dc29858a382fe628a87dd1ff233a074c87d59bd8f4654b2978d2f1260166ee3409566aad70684ab58592b1eb0f8cc7a58b385061b7418398b2b3731b6c99f59b78e0213b439e59b5a79614dc70483f9254964769e3991d0b6166ce95896a2b3631e94470596989da65a4c7059af84ce093acd4c6f9335158eeb1d8914b35b4f345e659ab8f6e1c0c98559a98dee34da99fc703267d669e6fd94bb1c1d62263819888b34b10fc2c659a38abe157428d8416b34306ac0d49370b33f1ed4386930ab33b51a4a11543189da50c2ccdc5d30b26065c5cb59998b060e3c2dc8c7f03622c34639819b0ad647baccbc6810e7966562b58795276d664e6ac94231a6d66466fd94231ba5663e06b911eac6722ac459856b2c65647628f8521323a1b02b19d6333181638636d84ed31c158ce1bb96330a71663662a85d318e5661e45588b30ad61e54cc3598ba21646ac0e99210b31313b422b848eb30f4edcc60998182a26602721c7bb279a1b4c7215985a79a381acc1c235326566061bb9324b1a3136437698d0b2ef15accbb508583964212cbfc7050ca957163ca95c5263965f621f83f6b2f70124023863cb2f31e7c2ad53f5820a248a31ac77b114a22ac3d987b10cbe) (ReplayFast.packedGroup 6 0x53e2d01c5b9091568063e29479124967fe99c94a6b3fb116cb45552f8ef61b1ca97931cb3f7024c06c57ed887e012402a810703655d7e0e980f12fda5004baf54b9a922198ca5c59f9830e4c42677ccef2cca33dacfbc45709da122acfac0ff29a567ce39297a4b3e315b4a4459ef923a51baa6fc28d29bd67b637486428147028c0655989a7026566a0993cca67f1ee499f5957885a6562985c7b726154c263db9308b12713ccc49438184ca0e0200bc423002d058603a8160b13b1b64cab55298f6e54a2abec7852af931fe3cb8c7ea7c71b6ccc446d18f0a4f8a1a4c32f313908663688218841f083c1a4449580a21252a4cc77929310cf63be833caef700fcbbd59eb8cbe198c32a8f10b3d30214347542da85a489acbfc79d32fd679e27684c2b3cb1714a2b59e38c2e1bf439e97a50626598acf0d38327a514ee029804f0a75677645288ab179d234646893cc909b0a0442659d58cde6652cdcc3e3333566d6189873d2d6a0aeacd4c0830a05234633188d0b34f170428c8461259e59e42fd94c4b3371344c1b59998d8a595e33796772cae6652ccbc8cd0bc1665637684d90e3121ee3378bdc90a71c1432b997f046a0fe416c84a510f6214aacdd20f03a64422468d495285d213637784d901ae21342f0823511a2197444d959a909b035c2f082d9109a232a408c879102204facb5d96b285d4eb636493acb1fb1bb426c98fcb2631e8cc9859938cbe4e02cc8c3cf07e1663638084c6b30f136438e59858dd61c6236bc6f70dad65b62e680e4b2bb1edc30b87092615655e37e9996b29f52f42f04829920e24143f192b1105154d63809534add705c4b75512b838e44aaca5c65f30b162ae369994ab0fb11842e185b2ac7f61f4115969f051258fc1e198aaacef1de4b3b54258dee5092367c7790d9e188aaa6c70f2a99651e2b685e0b28b1c3c174593188261592c85c4d90bc162d615382af0d8161be38d871930de1eb2c55d84528f9549e2e395269a6f4ab49bc8d3700710fae36f937907d600e2978c3f90a75239e33488e687d70fac2454bcf8ef64bc21cac395179d54de06b9536b13f14443494ecd88ae3b32c12c13706a954a630b9528ad3f08aca728487056958ee37e87a30d021952a1ed33927991a66013969e8d2750f434986992c761eeaa74c6c70ef61eeca80891d1236236c45594e8af9b1bf4ceb57bfb17e1972438c77b10e14f5e38693d6ad3f01d40a5565b84ea4c82b21c083063554063089501279958ce20683d8ab8f06341005519860a5462a94c5192a51571601981acaab7221cbdf54b7889a1c64a5b849ca65b14642d9955b265909261458248aab7116c2df554b8b9e5a12a97d4d1120d5486aec9861092154661419642aa17173cc9854e98ef619bcca254b58cde596cb18427f84fe1b5e22686d6a8ff1deca3f543d91fe2404492891b10514ffe3348642a6db1bac9b653f389da62aa9f2c77b0a1e57129a9c7a532b94bc6287996ca47f027cbe65029915622943bd8531329e1eb2813c6eb1dfb1e443df4ee187725a8a766c70109da65a4b4a848a9cf71bf43d299d68ea71e543a9452d8ad6143c3bd88a5115614b4ca7931c9c871464ad04e0fb09606b23a9c77b0a1e15ac3a993f29c0f1be49784d9b8a5650f42c84d838cde18443c8877b1252249c46d88ab328a24026b2c1cf2775353e0b280389a2b4c6c1b54cc3864a0e141b64c35a9361accc124bfbb1de64925eac6fb089a23a25dac8c316871144ca3415da7fe05724e6c6b5057507960f28b0d139a2ca65a18ecc939b27340f28bd516522dc45da83370ad6143c3c8877b123a246c48a88e3114a22cc45592b10a5214acc60931d25b60f6c21681750cbe09941be885f110e204cb8a853b079a5e6420199331dbe382ca908e06965327340f28bd516520cdc2b5850f0f221dec48d88a5116622acc60931d04ca14ac0ba837d10be204cb8a8538976b0ecc6614b2987524f341d58b29179927364e68def07562ed25e0c7712bba11942d94829ab8e1eea0f2c9cd17aa1dec0f28bc117f60ef49bd94e91236245445288ab256220a419f8d4f1dfa3452414c32d0f221decc5293cb10512fee5e081e517aa1e443bd937b2a5e53a25e0c1e5067753341968da7070a542499487550f4a0ccc1cd96450d5a0d649c496e706d507965ea8c3503ca0eec76641e597aa1dec3c889cd186a2fec2b5850f03ca160c5e087b7204e40a493f87c30fae176c49389250e02118445988ab12021f8ca8c98c1263a0c740a883770cbe237c1b587550f4a0cecc4486dd0626616436084ed050a4e247214c3597aa27343c8877b1b060eec1de8def1a4a143c2b58c351ac9360e5ea87910ef654bc6b2c7bb0daa3594661ccc3330935963dd86d51dc20eac594d8791651330ec3c8cc2986b246c48a88b3256266d219dd687247e0ceccca8d8297f737bc1d28d9a939b273461a8b0d961a4dec1d98bfa9ac71be43df4d37b17e0fac1ec4c738ef615cc1bd87b0986b27345614ac7b136627c2d54ac3961a0eac61a49cd8f4e2f545e0877b27ca0cb4a0194b51ac60ef469b92cf0b7e4deca74891d11b6273419f83b11a29273696581a903564e8c6b2861526e2273450e8ac3158e1b546394d65851a1e9c28c87b725a6642c36f878c9a6f0ef419687910ef64deca74891b122a22ac95892d71a6e))) (q (ReplayFast.packedGroup 6 0x51e446685e127b6079c4278511066e1dd43aa939b27ce1a4436388c1114a14ac0e3817310e61f44cec8c931cfa0e146618d6b079208d41db8ade872f15bc3498397119624549cd86c72b5e178a1cbd3ab072d1156288947927ce54fc9808591119a246c22a85e1114a14a42958429023605cc40883e6872f15bc00286930e0a1e2c3ba875d0eaa57941cd87d1299a064ccec953f1236247cad799d70fca178426c83973382526c73443979d865f0473943218ade246c48a88a5115621ac1cb87510e960c84295942f1b4a1ec256ed8cf2676529a486c75d0eaa641247ed5712d2e4a92349c78b0676385a169c539123500163c5833b1ada0cec169878b000a1f540f28e17279615bc3c983370eea24a4493892b11c6229445587e5285e1ec4336866b0a6e4d3c43f453780a6014463f400585a61f5c349833b11fa1e2c3ba87550a6e00144868f0a800b1e2c3ba8755000a0ee4709890d998608d446a453785a623f437a879306761e2c3ba8755121a241c48288e30fc64ac429b87c1077223ae3dd86c71c2514de78599831985001637a87930f160cdc3ba875b0f82249c49288b30fc6529c00285371c25001637a87930f8224a446488e30d8e19a4c9999250f5a56cc38d8719263a08dc2b8857305860bdc98788eb10ca1264002469386761e2c3498f091bf91a4e3ba878b11fa0b4c19d869329163c143ea8add03c9522e37a87930c261444363866911aa386c3dd93692a5e014411b8573123a246c16188e311922d0c35188a51156190c38c8455324e556cc374f059e163c14709534f807a01042984d6d9ada3842784c3ab17853c161dc948a8d2714447848e110f221be41dc8693072b0e543e04add866e1e4ca638adc95bf0bcc9a74add95be2b74782453787561e4c5c3966528ae2edc2e1850f0ad614dc1ff8b98a9171e4cc4f938f072b0e5449242d385a64ade3e981e49e0b1e4c2b7948b28f22334483942f0cda19ac43fc5e30bc205e407f977885a70b4c43f878b0fa25522169c8fd10fe0a042b7878b0eea1d5436386ef1c364e6c48e891f19860e1442887e5046a178c0f392b705a60edc648487f8ade1dd4782887f1c36579461c487f8ade1e2c43f95e58f161dd43e894cd29ae6762782c56f0f161dd47828e1b2b5d572e0f68b72ab5f1e2c3e88bd903da324a782cc9103da2f5a758d3290d6a1f3243fc7d11c2521cea7085112a364f9c1da88c110e62294405887f0a5614a409f84292c392b56a4a94a691fb2b540f287d311fa2b540f2878b0eea1d547848cc3046a1f5446a8f0a8147028c2d94d698db64cfa69cc5b525bd23f669c8ad503ca1e2c6b494bb11fa54243ba87591c224e4436386d30daa384c6e387031e0923f63c594bb2aea24943f183a90756529c3ac87571d622e1c5e18b2b2cca66acb128bb717b223f45cc4eb18f162f5a6b4cd391ad23ac4a848c389d631e2c6b6c3ab17ad35a669c8ad503ca54243c587750eaa330c11a88d51ad21f546494d69877635463ea8e129a732b540f2878b0eb635a43c894c72796356c493892511661f8ca538d3328ae59942e18d511a72143ccbb4ad58f162b547588d691ada1e2c3ba93cb124a1f8ca8d8cab26f64bae69383ab16893ac656a878b1d624baca848e179c2e0eac5ee52eb8eea15bc70d878b2a124bac709954987562f62975c3851b0a0c34aa44f059bfa4c2c6624eb18f163c246c281e70f220e1475892af061a0f22758c7751d5f1b1c3dd8e81922a4ac44764ad58ade1e2c3ba875515aa35a4c7387d130423c140a886c70f76246c48f88b30fca65d42f08ed109b2174c7404e1b8f261b1c334968e95ab1e2c3ba875d0eaa0e143e8836d046a23546b5878b0fa21dd43ae8755070a0db411a88d515aa2b643c9856f066e386c46689070bc61784a1787b102f203fc335866d2ef1386e3ba87590fc651e4a5399d91dd2667c72448d58d8e64cc46a87ba92134dec4844e1988625de229cc7750eaa22cc455853933021ec2704c37706e137fe3c895cb204d37ce37686ef1a81379e08095ae9b933ac475d86631d6934a675796ec9873379c5ba8e091a52387461c8d851c3507860a881e09b0b1e042b78791298130e65ba8e09342e30e2694cb751c1230e43e88e19342e2dd47048de70d8e4e6c48f87e51c3615bc2f14b7596ea375c6f99a090f3234a46e48d851bcd375e6948dc92cca37fc6f39a092976386a694cde7294e24549d58d29260237fa694d2eb34124bacd038de7294e24549589a1b1bae4b3c2fe92cb0b82146461c87d50c02386c70c96a3077a34a438795e4b43b0294a395a1b8fa6387496b87911c35681e6f992eb1bce529c48a92b134121e644769a06b43310e420c52eb9bce529c48f87e5123622cc3698781187238249758df325ca55fc26e8e191c361e54cba81d50fa254c470e52eb9c12379ca53891f0fca30e49759a1783da2dd2975ce09342e4bac6eb5a1788d26722af2c559014a06b409595e4b42b11842e885aab42702940d65a1186263642d07c30104c2098c3d754698da61d2439f946928b1543e3c19460a5b322fc9b9950f0f8a231439f869125b1683626892e4b417136436385e1122e1eead04c7d31c39361670d8d85340f1f5470c4d858ad61e0428786c70f76246c45288ab0a5614a498e9677027a0f6c32f8d84b40b1f8c9e65359a6b2) (q (ReplayFast.packedGroup 6 0x1d5464f8c5d0fa6323c0f099c1190d078600286cd18da4e6c48f87e5122a4eac48d88a50a220cdc3ba97c118f654fc2b4948d25ca650c29584e11a65026e04b88f90136327c0f08c870eb6679464780050d9a31b49e6891d119266543308c9b0e0a526c13f8c7a83c3026c4fd8c6c813700143668775135a3aec38a809b135a387c04b88f90eb66794a848f0117ca35d40f680d71d7623e404b875b33ca3c040028755279a245448f88270fca55fc2f18edb0ace173ccfe855f032607824d6c09b000a1b3404b88f90eea1d6c19d8deb135a679470684d92736247c3f293dd16f126b6366999d1c05026e04d88f9135a0014577828101361b3430883ab1ace2ed4a114d67812e23e43ad8bd333ca2f22577c09b000a1b3404b88f90eea1d6c3ac89ad333a2bbc38687d31dc64c2c1d48cfc95df359ccf28d5e8137026c429c3ab175d026e24b80050d9a23e43ba8755013619cc376946109b24e6c48e891f113623243f299950bc2197c330856715de035c1db8281094a214c1fc8eef2a163b5a577caef1ada35c4aa58d549adb1d743aa99c3310e3b5a577cd5f2bf63bba38ad99d1de519ce1d58be484ff13649cd891725c9026e00286cd2736247c3f292e52afe13640f68be4812f23e43aa809b18da38dc38a8ea1338238dc731844d1d76134c3768005012e352c06b84a3340a225a04bcebb000a1dd416095091bd626b422684d30dda1b34308946f123a247c44988c9315609fc3f2846f275a665404b93dd0ce6597238acc6d1d7623e43ba87151cc651844d6c7d31d551c5647c877528de24549d5945b2f823a62236c7d311f1026e47c80050eea026c38a846d15de26b46b5c7d31dc52bbe36687d31c8a39fc1f1946f15db4dacc8d49ad91f21f4c4d7446d8e2a026c00286cd11f21d549cd891d1236236c44988c9114a26b423699c10d9a4e6c48f87e5123a232471484d9332a4b943308e3d2a96393a236c5dd000a0f8c26e957d337211cc236821701621a6c38e82f3054226bc15a8cd8935f1d6c33849ad8d9a39041f186d13372197c3308e771dde559c764856929b91c5604d80050d9a3bcc14e891d112623e43e98f011ca600143ad85dd33723a24338c5bf34290a769e680048137001436683370eea144404d8aed15de394c1f193011186230446d8893114a55f4368983d2aee14bc294843304be03ec0bb81cb054a5c3a04dc511000a1b343ba99631ad626bc4d68c4b07c62b746b693cd123a246c46d88930e2a2294abe86d1307a55dc04d852f0a5219cc33884df053a502405b4d6d8326066c61e83b331b6300a6b5d54126022e326adc4d927b923e644888f91c4535666ac939a9aa318445a1891d279934ce08d8c0f82e64cba5ecc71907b6133cd0149fb800a14443668775121d22461d58be890d30eac5e9484d87562e7a002c0050f161d546d38e1507562f6a1cbc797298d0016002878b072e23e46f2467ba75621ac9534397800a1e2c1cb4645923622ac48e88e30f261dd43ae87550c8a63bc3d7439787562ea2002c3970f2200141cac6c71d024e6a002c67b072e1e441ca81e5298e00143c587750eb221a437e8891294e546c4268d5b1a6632acc4c92ea91231dd41cb8791072a07942b7891b11561ec4a1788a5269e247c3f2867b0f160cdc44889fb121b09942b785e1086221fa448c3970f220e540f2891b115650bc32f95fb000921a63c894c71ad63ba4434891b11566504a174869a94e6764cae8e488cf70e5c37c839503ca15bc3c880050c7e0cdc3ba8d850f7e52f449389250bc222ac3f1942f0f624e6c132843102f21b1c33d837d112221a21cac395122a4ac442683970f162f64486884d0f162f64607833b1a4d303e42683970f160eec6074bd9872a245495883970f22358a56fc7750eb63b3a486d6a30faa35aa27cc4610b650e561ca94a70f1613e466783b3170d13e63c58005072e1e44a6384f9109a1d6ca2b96650b862f6419d890c89f333cc1d98bc2872b21341cb87910f161dd427c94cd072a0eac3dd86c71aa10e565b98b4517861be41dc8395313d13e619d84f891f31d546d344f9a94e1e2c6b686e30f1600141cb884d294e35b4b32875b28ae170c48685b525be116cc0f84f9013e06b409588f8921b1dd43aa8dd51be2243437e88ea91f31e443ae875507562c3c5a28b99176e0ef406b8adf11f2630411a8e089adb371c1d58b8697b30e5c3c8878b0eba1d541d48cab17fa335467480d72aba23e4493823511660e14c76997495bf1dd4414490da5b6675c493484d800a1a4e1c2890c872f0e5c0f287d30d25204621d82730d1d1d2e3ba87552566675c34a845592361eea1cbc0050d261c143c5875508aa1d2c1cb85d10ba63b0cceb891b0fa24e6c3638ee8872f1d2c22a8397000a1a4c3c58811109a213e1d58b0e909b1e2c0028693072e11543a587050eaa21342e7884f1cd2675c3e8891b1d0621ce363939a909b15bc40885dd0e0a1d743aa8e730baa61d43e88d5b1dd20edc426484f8e961e2c0028693072e115440887550b9e15bc382884f0bc617840f684d90fa22f62427c8cf33ae0eac5db48118ade1c143aa8dfd0b9e37c461b99d7119e572c2f1475188b616ca3a5c6932d0a00122c8c48f0b7d1156288856f066e1dd49ed85911236245445293ab0a5611540dc953e8b231e2c00286930ade) (ReplayFast.packedGroup 6 0x136494b4a518eea025c2b780051ad6246c452934f123e1f9448a93ab0e0a0cec19b875533ae178c2f081ed03e207bc71d8e450cea19bc33b8a5129a6508c3e88e3e94a32944ab28a309c8b15bc6b5891b114a4d3c48f87e51156247446d86cd285e18849c087b30e920f8412e852b10fe0024b0d4e3bad0a389e2e785d11c4e13643e88e3a9c8319bc37782f526d1245e48b93cc9c53164c2ca851708a238acbe08e249c4707b4a5f4df18f2237c26f3cde70e35385e2b58e0987c6529c45694dc9be356b4b3b4dd58cc659626d2cbb506f9367ec848d83a826529a6bac15125e135c633798fa9adb1f545d64bb58cee09749c04b75aeee206a4d0c6070c1648824c3d4f91c491fc62b781e48fbf1fc43ef4539a87a4f2a0f0c097134207844c381e50eaa14e45da8da716e934fe20684c2976b4f2c5da8926869f1bf4c6f8655046a0d3a634d2b125ad14e63aa869318d2369c04b8005134207844c381e50f224f3448d89150a724ac43df86f70df23484cd38d1c98d3261c04b8791298e07840f28005279a245495890270faa268419d8e0097a71d6c3aa9648976b22ac9a88097000a1d743aa8edf31de524256fc5c715bd27ee23098929343025c0f0898703ca00141d58bb507220eec4d089fa976b025c3c880050d9a1dd4a9849fb8faa2c4a4d1c5710ae6379a29cc0970ad6143c29c49a19b06409a4c3c775000a025c4c383ab13421e44366953093430eec5834987812e001419d89a1130e37a24d0d43d204d261e19d81e10faa378a4c1c3b307522daa253d509067d078619d81e0869f0fe425341e183c20014a1e80970f224f2c3df87c32aba4b5c34886e7077630e404b8755069e1a4c68f434f869e11ce48d939a869f30e445599d7285e197cafd992083c3025c3c8834f13f61efc239869103c230ba239c0970f221efc34886f908e607860f0939a88e74d6c604434f88e624943f180050d9a0d3a486c7b10cea1f1633b887e88e7025c3c887bf0d2207841a7d39b07562c1a0f0c0970f221efc37c83370eea246c48f88ab0fca0d3c34989831812261c0f0434f923e1f9448d88ab27961e4463489a1134607862b7942f121a1ec204bc09707560cec2398dea812f025c00286cd069e2ebc9cd891525620cec23993cb03c21f1437c8b4a904f1e645de4473800a1b349cd8915256211ca04bc33b012e2de2239c827069d025e1d480970e0600143668baf2736247444988db0eb21d5c1868b310dba6224141844b2bf20aeca288217171a4e0423b994a869f35c45da80050d9a2f4c75f8d6d123a224c2398e8d3372395c69f8d11122a4eaca118ef7012e1b7418994c90eb266ac37e984f069e08a4127875d0eaa0db26b8cbb5000a1b345e98ebf1ada247444984731d1a66e472b8d3f1a2224549d594231dee2fa43ac989911230eac7114473812e2ed469f8d110eb21c04239938b1122388a239c0970e0235b448e889311b62ed469f8d111d7e00143668e5707c655f436882170cbe0c4cc2c88e5099e02c42394d6d976a3afc0028d6b8d9a4e6a6b3c5692b3134fe5da83b317d133463aa878b0db61d643ab984309da115c6688701198634fcb4a93b527c6631439e4d3f8eaa330c10884c7014e369c14a4cd18e020c3439e8cc3276a0b8c2634bd399a22f4c1d5833b1c1933f667e83b317a534ce08695e299a31f5404b4c9f882664c4a62959302ca4e4a647c28116851a7e34f8596982b50c49f94bb58fa2025a429c50f10a52bbe494955c935b14441f1852e90a715a429440978eaa025c4298da71bd5214e04b8852909b17743eb4097812e26b2413d3cb187a30e4aae86931a5907861dd83b919361a4c60a4097812e209c375800503c250f43e241e1909a0014a1e81e1012e321caae83bb1abe4d6c701484d812e209c002884d15da2bbc64783ab07662ed4a668cd12cca33b2647cbbd2cca2e32576c6c507c62bb4a534bb59bee59946e64aef909a0014a1e92da909b1bac42689fb924a1f8c14e484d800a4f2c3df8799109a3a1473696651c52529c48e88db0da2197cafd8d3f2aba3172426c75b08c2170c2d9819313f6669c5de83ab109927ee9e58005279a0cec48a8b75193621acab04827853a24549588c9f012e4f2caae8826935b604404b41e1812e0784c08446d8f32531a0f0c46d03c2025c4d688f9067637ac1cb8c38935b21343cc94c7067637aa47cc7070f161d6c3aa85c72cf2104c2bf94aa909b0cec6fb48279e1e1a4c6ba446d90a600149e689152756025c288956b08d91c561dc87c488db367c58a41e1812e00140f08097000a1444366846d25ba025cab58c5c88db0014366809725ba0cec6ed41e19cc61b3496e409b8dd61f1204bc09b03c223e404b87d31cfd078604b81e1000a1d7438a846d1d5614449e689152756164c0c981a10736383238ac09711f235ac47c84e18eaa670204bc09b000a025c47c878b0eea1d743aa84e11cc63a249e68915275621346ed9509299a4ca41cd8d3f19b21ab435a81930dde0bd43e693690cbe1984a9f8e851cee65fc2cf96952c8d13860f088f9000a1d743aa84e133825f047508e990a2e4f3448a93ab0b26064c0d0839b1bd513860f084e1000a4f3448a93ab0a22164c0d081932a821d741cd8b7889c300149e6891f0fca23e40f0875533825f04764957f03da2f220f0c09b11f2))))) (q (q (q (ReplayFast.packedGroup 6 0x25c48d88ab263a24549d583f703c20cdc3c988d10f5a0794292950104122b9434d86e915e6328476e96651dea165c0cf81a1033a1f7a572c097024219123a5c0050d9a04843ba891d11b618841f09381123622ac46488e307a20fdc0f08097066e39543a58e510f261ba49bb94910f5a1c6c38c82530ae60404bbd48d18f26234256ec20d052926b6366999c91c31e4cb3943f78eea001404b81210faa1fc40f286cd2736247448d88db114a22ac9c0942f0f66085c3a4837707ed1ea636699590c411b4636d84fd08e1166674394231de111c622d85b509150fdec12852a87a3360c368427b9236529a0f4c6e90c89048604b80050cde078409081e91caa198c7888ebd29c23bd4366865f294e385c48e8edd1126559c74599b907a20792090c1e10eea001404b827b03d204843a594ed0eea001404b81e104f607a4090874b29c21844366844f279a24741fb875d032611c46f6819b17610fde00281e90eea025c0f0827b02421d2c9e6891527565384227865f1cca559c9e98e9a824319dc3318675066e39445748ae51d720f8c28886cd294e2b7448e891b31ea236c44988a50f5260f4abb89ad0a52048407d8177289509ee0f480050d9a025c33181e104f639447788eb90faa3bfc3f8939b1c12247476c889333726724743427b8faa1d5432f81e90e96238400286cd03c2025c3c583f71d5a53e448e88930b323994268999b0c3e09ec36e872f263616fc9224599812e07a43a581e11d5a53e448f87e5123622ac54c8a97000a19dc33a865f066e1dd4ab38e9b0f2a15b443f87b084f7025c0f4874b03c253e448f87e5122a1e2c3aa86fd0cbe1954b4a88e1000a1b3430885bf176209ec673931b016a1664856861f213516663ac875732c909ee75686fd0626616426784370bc215b474d95671cca66d413d828317aa35321fbc1e90e96025c00286cd03ca4e6c48d877511560f8c452953d306907ae35f848a83d307a400286cd012e198c337865f03c218443aa81eb07ee4abc75e8ef51e0635ac48e891b122a22cc9d594230b323a2ccf5956707f2572476e43f78db607ac0f480050d9a025c331865f03c21dd43ac875707ee3bc475c87f10a224e6c48d8915114a4eac294942307b63a1c38084ed30864f8c39e82a919a10fde36d81eb03d2001436680970cee198c33a865f03c20cdc3ac87570eaa1bf447083f7157e3a8c55e8ee50fe24e6ccaf95fb070a247c62287e51d96559c73c8c890bb2035c43f927122065eb449143f78f161d5432f86fd0caa5a541fc88e1000a1b340f080970eea1d743ab8af10fe214449cd891b122a22949d5886b0a56508c09b83f72bf60e1462f8d4112124a9c6ee4af19d5a57ec9e68d4d123a246c44d88b32b923a6cab38e652a6e31ba0f5c7d503d6025c002866f03c23104687809703c20014337865f2bf635dc9bd8e2105022bc2620c1e1012e0014337865f03d657ec6bb827d15e3078404b80050cde197c75e95fb1aee07a477a86cd188a35446208edc8b331c1c3848e8b1aee11442cc8c8f266a064c71098db1a1d17cea118e8a88e3636cabc8ce7266a35320f5c005012e198c0f0866f08e107a604b80050cc619bc0f081e903d611c63ea8f1083d707ac00280970cc607840f48eff17c607b464e41eb812e00140f0866303d23ae436681eb1b4e3bfa0f5c097000a19bc0f0866303d23c4436d8eb908b61dd4b3284fd0b6a3b64245856b0a1e0f6c29488a5191907a600286cd012e19bc32f81e10eb61d5423886550e0e1c2437e8e8b1aee3af40f481eb0fae515cb3285b51942520c76e80d70ad643c42f9911c83d734e471341e9812e001433781e10eaa197c23886550dfa1d6c0f48d3903d507a604b80050cde07843aa865f08e2195437e81e903d7311c5f341e983c2025c002866f0eaa197c23886550dfa2bcc5788ebd0e1235dc3838e8b0d4a116c23486770cea1d6ca2b96650b6a54846508edd01ae15ac5f385dd03d207ac88e87ed0bde228427491189c4f3c0c6d3c7f129ae4e6a238c097000a19bc0f0847117ce1d541d58da71c41311e04b81e1000a19bc78181ed19413106ab38e8a8a2b1e54a5144718f165a5422d865f0eae1b6c23881e1000a133c27e85151d5a31bc5d88917922e4f7228ac0050d9a025c0f287f128b911c6cf1848e87ef1b6c27699e327c50f462ee844d000a0f8c23486cd012e0cdc3ba93cd31f2385c48e891b11b6224c45286d12afa51fc23899510cbe085c07d83d107ee159c2fe860b0a5214c4a1c8515038a05cc99343f7889a078462385c1000a0f8c23880b118824f0c1fb4c478faa3b721fbc1e10eb61d543ea8edd1a1e157c15a96e707860d521e8c1e10f161d6cb4a83d107ea0fdca1a875517a63b74c068ed8988b025c169c0050a1e1e542b582d32799310ed02890698831f545f34a51adce60823a5c1e10ce20cec6e783ab171d19c63388c4314a219c400286cd012e5a143828775333a1d2c62085d3188929463aa8005012e19c43e981e50fe235ac48d88b3123e1f94c10968502a265d42f08e27188d19c604b8671256e19c43e98e2e8ce30cec0028a511b7e19c471693cd034224549d58e288ce3294404b80050d9a552c71587950ada19c42e88e252cae1f4471a4671812e2944aa58e2b0ada17742c1875b1c7619c47124e3b8bba125c3e88e350a02) (ReplayFast.packedGroup 6 0x1f446f4444b8242165c0f087d11d510a760f081210eaa0824ce08e9e84131f4409041e183c20a741048097000a19bc366833b02421dd43aa9691279a377c48e8671119266546e841e1853a082404b80050cde1b3409087750eb21d5c3aa85f32d224f3448e891b122a232445593ab332a112c3388c61034253b42c98e2b0e92639cb1281e08897025c14e80050cde1b342f993cd123a2324cca89152756246c455812104121c343ac8757189e06849e894ed0b26112c712874931ce551c0f0d677075207822f9c3a90d361a8c14e81210412025c002866f0d9a4f3448e88c9332a17ca351c29d0412025c002866f02421dd43ac87950ada0f74ccc890719a6396c3f1999f130d1a6e14e8097000a19bc3ba869b18860f7234dc7550242082433887590eae336c74796250fbd19c62e9951c8be7396cce18e58853b165c19d8de3053a0fde1d48cde853b001404b866f279a247446d9381042e0a742cb812104121c343ba87590eae5894aa38e5d0dda4da417995f8853b165c717833b1bc6025c00286cd279a247448a88c927560f4472e87df1d3a319422793d08413025c2cb80050d9a0cec3088775053a17cc1048e9d1bc639746a382810dde0fdc71793cd089e4e121fbc4570dde19bc36693cd1c82247466f88db11921b8c5ec963084131dd400280970676165c2f9866f0d9a04841048dd12d225f046ef42098eea001404b833b0b2e0a742f9866f0d9a04841fb93cd123a246c48a88db11c6232445593ab2c620f7434d871909ba34c43388e332f1e08221fbc3f7000a025c19d8597053a17cc33786cd0c221b8c2dc93cd123a245446d88c9275658c41ed869b0e32133c245844b08ae1a8c1408d3487ef00149e68775000a025c19d85970be619bc0908755123622ac1ee874b1a6a0fdcbc6474b9c82334cbe08cda8d371a6c3778d4527a230222f9c66f0d9a17cc37ac7e11bc50a7604b80050cde165c36686f50e960a7448e88c9332a1f861d58ba68be717cccca474b812e001433785970d9a1d2c23487df1cba34d44c384dd0dde5a023efc597135e04823ecd3cd042e247446d93808e97165c3ec874b1cb91f6627081208e971bd4090874b0ba21ece1d58b908e97025c002866f02421dd43aa93cd123a246c46d88e3115658c41ee978f2f1a5a1469a82091cbd1bd604b80050cde165c366833b02421d546f185f3332a67046e845f3b40a23ca2f3c3ab174916660d08451191e21bc46192fd2aa9165e3e981208a4b1e541ff86f31ba911c69e6891f0fca246c45586cd0f2a5a442b6890c87ef350c2e98d3483c358042e98cd2824304840f08bb107560ecc6f6937b19cd0f763ca93e087a31bb46b842998fc651ba10ac43b082d08263c986f50c85081e36e954e833f0404c61419d8d8a665426c88f511f6221445587e50c42188c3d985e707c209740f781f12ef1048600293cd000a1b341fb812103c2025c19b8775123a246c48a891f11b622ac9d587e52702188498e803f07c21d2c0ce819f15e617cc78187f10f662ed443f419f812e067c3a4819d0e96048448d88ab263a24549d583f7040e1f5c37681e10eb60824b3294570b8639ba104c6ef0dda1a6c0f082090b2e085414c8c5f2a4e327214cc69b0b2e064c37781e103421f7ca938d73073a387210ac1e118fa355c0d0935b1bf108260f083dd1d95081e04b891d1192048400286cd041266540f2871b0e32040446d938104b6067c3a4819d0e961dd431083e107b600fc48d88ab263a24549d588a510a20784308833708a60854bfb87e10fd621943f9883f040e23a422883d11b4a025c09083f703c21e2c3ba875d0f66149c14c43d1800a1b340908719099e0784b3284711db20f443718cee87a3078404b80050eea39045724299892e0f442cc420784b60a64103821a87a31c6c12d833719120f446b080d705ea086cad5833b040e38141db82d887a30b04c549903049a0904b739150842b2abcb3287d88413025c0cf8749033a048448d88ab263a229448e88c911b60fdc00283370eea114c10a86cd0e361c64080938104b618841f0803f07a21fb445084e30ade08243d944538ae665343d943dd83c2599477888f91cf108560f08ae9155e29e447c87d684131b3438d871902024e0412d8af10c41067e0ce874b000a1b340908775123a236c31083dd07c24e0401f8097123622ac98e88c9122a0f440f08611066e1eb43d7942f0fe215cc2928bb52a0208240cf821526d21c640808c4108a6138c56f88a1155e1fb2229c7ad0ae61fc498e8ae708a659945574c418d9a1c645da800915e35fdc4328da495bf138c56f88a12a4e2ba43f64ae78f5a15cc9d584530fb3508c55f44538e32040401f986f0fd61f6441f845304360a644744adf89c629e49f8419f812e246c455877502421eb43f8819d0e964c7448a93ab07ee078476e8f112cca2b7c0cf421587ee247446d80050d9a04843ba8621033a025c48d88ab0f5a14943f885670e964e0410b931d122a4eac2f986ef07ee078410a8ed915cb1a4c6ab42158dde1bb437381e12cca08543ef8c5e842b07843ad875511f2115c2e384eb15d62b9c6b984c30992157c10a840d01c2353a3efc6ed0d3607846f98e7926b6165c0d08ddc8be7078476e8f112cca23e40cfc5f31de906763a580050d9a04843ba891d11b618841ee9381007e)) (q (ReplayFast.packedGroup 6 0x38fe71f940a9c831ae4353934a9c7f0ebc1d48d8a9c77021c27d80c69c6b5254a484e339e3a3ee41508fb49c5b0aec1174e299efa3cec0e98f989c4f09b41274e25a8423d8270fc4470d25387613493869c13021c04286929bf304e46da8df90ec21ae43b786a70eb20dbc1ab82b725f25c7465f83b316c933be1868cee9bf31d843b786151c1237e2706d3872bad37ce02386b90d4e0aec114810f011d37b623f83f09bbb185430d804704de4fbc1174dbb8c2e18642a584189b6b1d843b78317061a4e1c1b64d83adbe3ed2298c7570b790c8e1a28fe2827304e429886150c2e1a146c187d720ba360c2fe9062827314c430a86171be637741ed813906ee0e1434283232d7a3dec1e281c71fa50c8e36386150c2e2fa45f18bdd0eee52e209cce091bba37cc29886150c2e186c30c97d92d964074045808d2b6e05f40a782312d863dec7f48ded1b6a36bc5b28dbb04ba04e43c988d506fa53a410283ab0646217a704c76f0eb238226eec76f0eb237741c28e0986b25b9c1c296c49bbb37cc6ee87610ede1854b718df986be0db26f9cd830a61377635c86150d4e185c3428fe91bba0f0c964900d056e0a7ca054ddda07e37746f6c7610ede3664b6192f906dd37763b0876f0a4e3dec97c96bd06dd3756820903508d63caa6d3cf670a4e400210ac6170c3208526d2c6e90efe4da26c1c6171b0619bc3308f129b07185430b98b71e1935ce3b0876f05ba0db26b8c26f045d355e7e997451f71354698d95d69a9f3f9430f903a9a9b1adc30a86a70c3210f46a3c49107e93516b57836c9a8304acba84749820a0bb2298c6b9259254ac7104513ade23ff21bcc8ab114a14ac29887490a260f9c3d8884306f21fa269dc4430a1134e622286929a6b2fa45ee866317c534c600299c52a7134366518ca10cd2327267ecbe317d219a45f34cef8e064d5a673c44327d9336e36392dc99a74f2c9ba8c7e99a307942f94c8d806e092c20b4c598d4a617a623c3af13752a060f28a80988b0204621c3af07662512620c7f10f613026aee92e097cb145c9a14bd98da61ddc334968128dd2ed694d912309364a525a1c4eb09892ce63bb8e1a95e3146459c47df88c21f7a574c4d115ca665a573d3cb18712b969c187e328b21d0ca37458580f201d42c24adf8e02016c02a845727792abe37b8efc954f01d403c858c95471c143ce993e9543074c90d849b243d2a36915864124392a2e9bd8d0e94f3015c02d8564935f1b8c95549ada6f65c9a4c3d78b124524362cf85d683c70ef40f14909818e033436e97a491f7016cbfa48f988ae11fc1e784c691d3043408a960e9147429c0e5916690ff5a2c359949a8d3b1d345a142d7826206ba168c2d70d3a0b42434c275063519ce3398e1f17ca0ecc434486fb3fe4b6a435c7992b0d21a69bd8d0c9023038ca4b950c9017073c88647df8e1613323eec26f06351f169c7937511391e2e21b84188eaf1edccb085b28c434f1c3db85ad0b62118423284670bb65774310474b849656f2351c2f527591a6e2e998e68d27185c30a868a8be717cc4348e0c8cef09cc1174675865a00141c283568ce308bc1ab46218f421dca2f9d37b19f90cd60a696d50669165e958935e8a77636c193953b31ba51f2292c09f007111c63db991088970ba4184816307120daa190c00506ae0d441ae42d38cba204432b429d864a00141c2972483c343bc0ef9190812f07b4abf406190161f74030813e800b025c00282d303c1082628787950ad61b346b5891d1236247c46d88a5116622ac3f28471269e14ec98e87c53181067622b99e68243314c0f68b94800b025c0f080050b2e0792002c1210fa206742ee829d08960c842c1809703c215bc00283370eea1d743aa86cd1ad6247448d891f11b622943f28471269e0e1466198210bc6628c0f689091c8a19bc33b8aa71aa637d443f83b724d1067614e844b0642078404b800504121a4c46881e10242025c00283370eea1d5476a8ec515462a84ce0819d1cd50c86090809703c215bc00283370eea1d546b5891f0fca0c84b4285e303da391432f997f0aaa6082190c005012e07846b5891f0fca247446488d10d9a0484be0856f066e1dd43aa85f30a4a1a1c35986ff1d6230e4310968b03260c8469d99d51add0c861db83208c4339d4cea8eec8a4b173c2f08e7509b214922f9d9c31cea6754292c7d11dd9112e3aa8005012e04840f0829d08961b346b588d1123a232429287d133aa31e4aa58c988a4b001404b81e11ad6247c3f2875502420a74225856f0bc213643e88c848897112c63897c118a5112ece0844b2a963142190c28107560c82238c3e10cea18820cec56f0cde0672225c8d118b10a760f080050eea26b414e81e1012e001419b87750ade1444452852907c214aca2793cd27b651e448a8173119a4eaca32953f01fe650c08d813f101a228c272866f1c890a760f08005123635aa0f0c29d03c2165c19d8121012e001419b87750eaa08247548de915162a349e68915275621ac635847127a24a9c74b84511a9219c4730429d83c2048414e87d11d3d0a7609087d10be607840908097000a1e2c635829d1d2e526c2e799c30e0a35243428eb5076e51c214ec75503c21d741c2836f18d60a7473085f3012e112c2cb80050eea14cc2b685830a4a3ad434995151a9117ce0f0833b0242) (q (ReplayFast.packedGroup 6 0x24c8088175277201447f880090126404430a821506be3f741a28942883f107c21784231b7640e210ac3372c35056e044822e81d303a47d1811b012640440ba815b027e203c433821506f908ee04a80f9016d056e0498343202103a604990110686024c09b876f0eb203a4794815b1fba0d6cba382a51635056e0ad8fc101d23ca411d8093202208540ba803d0c2a185c30d87ff2d9a08cc1af903f052e3fc4abd80510fd22d7c3328b5c8fff024c3b781370eb20d6211dc0f9078e40020adc15b01e2216210ac6150c2e09441328261207e400439c84450d11056e049901102ea34e40499011106220cc42b815b1fba08ec19b82148477024c80881371d5a40041308175007a185430b861b0c325b34119835f046240fc14b8ff1011a57f417d90350592105c2588f48842b024c808813702b63f74756900104c220c4431817506f9056e418886302ea5f92049c61702b608ec0499001078a3f040b982151bba20c43ff92ff207d377607e8d3983ee407c0eb8859a07a61847a4481b892e10023ffc0932002098c1e28fc101fa05cc762803d1a721fb2049c0931bba085611d815b038a3ca4074d8532075024e11d80e91012185430d80931e52010c04f95a91fba0d1c1e08fc102e604fc08b811926e2015c7c3409381d21fd43ff82151e92024c05b82971c9e0a947ee42158ffe085407488591fba0f047e08173054a55ea3ffc0f71bb908ee11d8fc101d21fd47d187ff1e5206fc40d83c12001206e07c881b2e5908ee7d1817304751ffe7d187ff0782400472b823b823603a440481c10475395e0c6815b021e010c074883902ee05ac81c8f8708864c4c9fc8ff104e23f7414f973c8fff3e8c08d80e910123f04b798173047704fc10ac3372dc60d1c7ee415b81d220e401e9037042a056c7f882ff0ffe40041e28fc102e6407c12a8051058e08ec180481b8c2a186c14b82a12ba23f723ffcddd10363d2472b8f29012603a441c815b1fe20bfc0288215206e1fd401e81731d2e07147ee980704a61fb441887ff1d32075c80f4e9981b613440fc4e578c361854ad48fdd02b63fc4074883910120d1cb9e82972cc6027c7d1811b038204fc0b98ddd87823f0240dc0e91072056c7f882ff1012015442c8fdd07823f040b9881b008602749b88117068e071c09f481b82b63fc4074883905fe21647ee881b1e51216602a827501d21fd430a861b008e5b8c11795a9066e0a5c79481cb2af65cb40b58fa31a823e1a40dc2a52e790bfe81b86150c36040407a80fb20023d2479495a91d323f7414b973c82b7085481b826b270e056c08080f520020b747a44215883e37720adc15b06ca3e1c0b5901f1d8a00f49dc88192e2a07541e28fc082b709ac9c382c1203e0d947c386150c36056c40d881910b2200417f900105ba3d240ef99fb01ba3ca424b849b2b5240d47ee821504be40fa17fc26b270e0b0430a86170c36096c1318fdd207e08bc34282970e260bfa0add01f06ca3e1c13593870d5e1ae476a971520020bb40ea81db04b6098c81e8fc11f463f7481f81052ece011c81a93152bee40e2074c03d0d5e1ae440a80e904d60d9476a8ec5270e3e1c69c901f20025c54176816b023207540ed815b207a3f047d18533020a6184bb39037206a0404afb87e92072098cbe7903e9a73185c30c841f1bba34e481f8427206a105c256903c9a7309e469c4ddd8c2a185cbd3941e8477185430b87130e2e1a1481f40e99fe23b5c81e901f108a185430b80e900d605cc0bb8fc120725facbbe9035005a08ec81f84472f4d08eebf786411e920904082961081d3407c422803d0c2a186c6ee8ed91d8640fc72b8ecf01d208147ee80472dc609c411794cd04763d2407980ef1db508ee02b86170c3235047d183931872190481a84bd0aaa1072074d62d047e08ec7a48641058203a425e90349d87377480f818300ae014442282791dbe3f74102962d04763d2416082c701c6400400e809d2f623ca420f8ec30fd13b7e13c86150c36011c0478d39083e40dc3f480fb02023b6e79495a920013b6612a825920023aac81f4ddd8306015c30a8617010e3b64129825504b23f74800903f1bba524a76cc0ed010e014430a86170fd2395cbd3903e9daf1d843b783749dab09d49c3836505ba407c7c38f4903be5c52767c05104b21fa2762c051009e3fc41b28f869d8703ec07790371e92015497d4ebb8cc640fa72bc41f1cae109c6ddcdbb20693ab63b7875906b2574a755c6150c2e5cea754c41f1ca2507a74cc09d2cc53a5e7278297039202da747d01d06823fa2746c0f101fa3d0a745c6630cc219ca742ce85039a073c79c4e898c2a185c3ea86849d0f5d547de4e859efe076479e4e7f808a186c30c80a5024a00e273bc6c70d9a3c2a73ad64f31ee2c5a739ce611b160eac5b24e618762397e1d28b7a9cab39545994e599cb23f0a72dce5b086610c48264e5bab76417223dc6150c3211ea72ccfb70c823f4a312c6cd0efe18949e64e57885a10cc81c4df38c2e186420c85cd082d0c5635386b92e661abc047831530b237cc15b4d839b063f4a6d3cda7200d332e72a8b330756332a72ac3a907662dea729c4471ca1389671281c503763d7a728c2770d25393e30a861b1ae137e614f8fb8827337e435c8139070a4b2471f41399bf204e435c86a7070a0c4c722d6e3056d) (ReplayFast.packedGroup 6 0x10f430b84972662186430a97d90cc2377673696c08cc3414c24d9048819f185c24b93311f86126c76d40af8f5202bc0498e830126185430c97d9019e1abc35b8ec5098e412430a8617173637745cc40af8f52033c04986af0d6e185430b83f9015e3b6c64c8e83098e414c5cd8b990cc239b45ce4edf8c2a18641fa904f08d2121cc038f2c9db3185430b8ed89db73a0c7e24ed98e725152057c3f90f52033c35786b7099e131c05780930c2a1864bec8617173618545cc8fd31bbb198c5cf40af8d6e0fe435780cf099e131c3d48093015e377482f982b02163b562fc82009bbb121c64c8b7d0c0a133c5cb8e6d09ba2e72057c0930f521adc1fc86af019e133c26380af1bba620476a8e5728913b563b0876d0ab63aecb588b929bbb1adc3538d4d892237b2057c09307f21adc35780cf099e131c4a98049015e37743b080cf0eda1d644a9876f00921d9ca2381812d9662045c880871a9a5e042ad8b9320b615a43028b969bbb0fe43b0876d3102048c2b08b932d623774761d0570a6a3e3a6ddc50f0a5d1ea604987a91b7639ac7e58e998c2a1864b854e6b9f32070c78e4dbb8f52033c04986af0d6e36ec735988108f63b142638ed91d325b2cb7393a70bba17b4b588e691d853a6676a8e989db33b14c4087610eda156c6eec5ed1bb93b560e081c31e2d3b1630a96949d33024c73596cb010e022cbc08fae9cdb1abc35398189b7739b46dd80929cdb024c30a86192e16417a6f6c6150c320fd2648c6150c3210f46f647a999223a643d480931d2e417a3d4c0930f5239ae6a696ca8f53033c04986af0d6e185c23d84c926621ea4734d0510936411a3d4c0933102185c998876d0ec2156c75d96b10c2e39ac30a8e691cda1de433187a89d8718147334ebb830255ba74ccc911f9d3a5e30a8619013e121ca7797d085fb015c09582fc9d0710f4b654e7f831e0802648c0931b76324272bc6b90ede0e626eed3a72d9536eeb6585f9274d34e608582009933185430c97d899233f2c645c59f2aa1257e09296cb0116052210fc619012618541fa4093a076087c049490d8ec21db402b805b0ac11d2608f81588c4b0154a8f45398d6e1a9c2c840938126322c09c86150c2e40ec3128be10a722f6a312d03d0e92167c7d18c91037a3f02292c4830b7d024e69c90350e9240f40498f6b121a1494b94976d010e160c016996c8a4b34e481a890d01263dac645903d0ec21db481c86250966176c2b0852525f1189681c8d39206a243402a80931ed61abc3538c990c4a40fc224873d0f56041cb2d90108c4b32447e090370bbe03fc69c9035084a05ec48680530c2a185cb9d90011b762f344af940704b618926ddc05501263dac73f81bd1f4534e66488fc10e9240f435786a71be65b2421d8437207240fc81b85df10ce1eac39e83c3202124366488fc11e9203c46458749207a024c7b58d39092e1734c518f8702da56fc7d1890d207534e61fc8c8b207a024c7b585db1a7240dc6dd8f8725f2151c81c85258a4a0e148084dbb81263dac3b0876d02a215846b9c4432e5134e6645903d0bb614cc6488fc10e92126c0498f6b20765b9c2cf8f872b9e3e8a64ccc8b0fad32463a4903d01263dac35786b70c2a1a9c30b818704024e9ca788111022604146f9868b200240dc7a484c7206a40fc39e871709364abc7458e82991740f43a485cf0c2e18642e8841d206a024c7b598a31f0e185480f8d731f8207546dd8d391922322c63b87790ada1e54a5a87d1193134e630b903d0e92173c2e88619083a40d480f80931ed6628c7c38d731f8207546dd86151bba31d43318d39207d377630b8619083a40d46dd80931ed6628c7c386150a6a0ffc81c8c570316162c3318447207d36ee64d8c7b07fe31726b9d03d0e92173c0498f6b31460dfa69cc7d10d09219e30a86171df1218e091937090b3185430b970c90af5cc40624847908e219241ec33725f11d262dc903a8a4b185430b87ab207e107e39a868486ff1d843b7954486b7120cc3642ff805a5862175c0892bd5085602a8e7e81d3185c30c878a812740f4175821501d2024cb7997dd20750bae81d821f8bd640f2049c0930c0a40ea049c21f01261d843b794f106da1abc35c93870e921d843b796c70401087e1e3821501d2071c7e042158126404409b826104ba40047568fdc81d3024cb6280e9206e024c8088175026e00f43b786170eb2015c20f821510ca203417f883d1e9201343f4883905d63f741ad83452f1204fc7d18117002a086c10f82fd1e520a848008b5f06fe3aac75d42fd8c361864021852485d703a481b82ff007a107c049901102ea20f47a4804d0fd21fd410a880d00ae04dc35786b90c2a1a9c30d8619008e3ab480082fd066e04fc08b800f023600e47d1809f1e5202dc14b8677263640fc39e8ff105d61c5c1648b4885fb024c09b8ead200201348088175007a185430d835f2d9a08cc7f8903f052e0bf241ec215101a015c049901102ea20f47ee80471a823e8c08d8343027d20f610a880d107a4004074903705fe107c02b8093202205d401e83452f1204fc7d18009002a35043f4804310723ca4150821a907b024c80881371d5a3f74bc48fa31ae6615217fc10101fe40041e38fc0842b03a481b883d042a040407a82ff20023d247f887ff84d2199616e9386842b00f40749037083e)))) (q (q (ReplayFast.packedGroup 6 0x3cac0298f2f0ec21db42b08f190a6a2aac45d43238ec21dbc191826304ca097c7ff8fd92e3e3ab2191d01d04c209748068fe92e423ab209fc323015e355c049812308f6396c09f895f015e03dc01d80930c2a5a54bf9904892bf02bc04981c503763dec4af8fb2827f02bc049813f177207140dd8f6912be3e825dcc093024611ec09f8323015e03dc01d8d571cb63b14bf99012827f0c8c05780f70076355c049812308f6396c30a8619027e37b47b996cb07ea5a540458469208657acafe8fa90fee06ec5dc4ded815e03dc01d81c9192136ce7b795eb1f4d32463d58c91015d04fe19180af01ee00ec6ab8093024611ec72d81c51d8a04fc3d58c9192e6501a09fc13f20850c8e0578d570126048c23d8e5b0c2a5c0c64896f51b66405c09f9695208504fe13280af038a03dc01d809300a657f43fb803b0fd2202430a861b0c325b2c1fa808d08d202e495c800f052e04fc11783229b6702bc049812308f65c0c64896f5038a03dc01d8d570092177c80a82651932351c82095fd0fee3b7cb658f4f00f23504b624d479d8a024a64cc0af038a024c091847b01ee5d3c64c8ec52081326604a803b0c2a1864afe87f71dae02e2648c0af01ee00ec6ab8093024611ec30a86192d960fd4b4a808b08d257acba78095037602e43fb8c912bfa410c2ef904099230ae4132974a8247024c7418122977302e4c0380951ea208547d4426b8d5e1ae430b861b04d6093c9898115295d218e1a68fd51fbe14d41b28f80906b3c7c1a68f248247024c30a86190d4e048c35b8d468573099412f9015069a3f82091c0af0126324409180ff209d048e15c812320c5144e189873c8247144c30a80930eda048cb4a80af2e72324415c8e5b2d9e1d8482b8f75208a00f402988351f560bf42b08ec310c520d630a809302465a5482280531eea00f482b8c91209e144c6f68469015e5ce415c8e5b2d9e326441a8f552c2a57f4c2d825920320d947fc4835839e20d2431c6150c2e2ee44318bb699333e3c761940c8a27048c28980ae91733eac0dc8f7490c7199c33188ba8a27071c7ba41239c4a57ac0578ee50d4e144c1a6809319220ae472d80af2d9e1abc091873d1cda218cb738db290c71abc353809319221cf4086834d015e326445c8fd510c60274bca830701c5218e79f88631e8122e63ff836511723ce2736cfb31f523e6c0bd803f04be218c7ce87ff1e760134a034863807e218a091c2b902465c1a431c051280d048e289834d0126324415c80af2d9e5b04091484980ae218a091c0931922396c05780490c36186482e8e6d02f6015c0918c99007202747ad45138126324415c8e5b015e5b3c02486150c2e186c30c8d571dc63bcc77c8edb2d82015c0918fb3007202747ad884919320b04ad4900d335e144a77cc09319221abc3b786150d4e186c3ac873d2b520d5a779c0af1dcb06f47d54ee39c4a053a76dd7072d8239b605780930c2e3e5c332940d0a664cda712d82b012537760e7979e9b6f03f407b8f229b6705ec0b68f8c9b63014c0288ff29b533b0c8224d5782f635360bc90169933013405780930c2e073c42481f9058220b441987fd2b82125c9988867277200fc7f0979f1fbd219e12893871fa921260e7992b30a120f607f9748906b126c41a46719d4e198c75246659f66414c7cb990101774174bab9048815f024c05d80af0cca60ac08286af0d6e1854100860d0bf219c4b4a84c28ce31adc35395d91a99199605d80af0572024c332847b1cd9199630283c5078e1d6435c876f0c2a1a9c30d86190cca5c2cb6596ef0576023433846658ede1d641ac883d2e3a12543328f7a907b185430d87a9a9e208c2332d00d0d721a9c15b8fe92f2a0a7c79a81cb1635125630b8da90f523a2c3378db0815f0ae405d80af012612547aa988108f63d4479b8f5b0d5e1dbc3538759078e0f141ac873d1e8a0d0c6db44959eaa3d6c30a861908f65c2cc418f151e76070c6ee42b99932024a05dc0af0126185430c8f3d2fb23a0c7e986651f6a097c01f805500923f1421882b931023f2424a8fb910ce040405d883b30d23dfc0919371013a38cc1b28fb7107a56aa05dc2151f321fdc7e586150c325c2c1fa8f1d08d2025405d449585723f1402a80490c36186424a80fb1e3a027401c81230fd70f0cb6244958cca1ffc15c8fb700a23f4c7e284311f6a097c01f84950fd621247db8fd304be1854b4a8e592b711256c408fc902e25b9c7bf42b99fa63f142188f611b663c7407d82b9092a05d40bb8fbb2fda3f2224ac6651f6a1ffc7db820500a23f4c12f803f0c2a18643f487f5092a3e6476b97da892b1ffc7db8107014a125215ccfc51b663c7407d8f611fa610c43328fb504be00fc02a80490d5e1ae43538fb91aae1cf471982b913ae38946a08f7f02d6505a76bc46907e9389678e8e25165d3b3e3ff8ed69b675ee42438fca90cf3eec7e987ab10cd19967e986651f7609947418fc50862185430d861931023f240be87ab10ce3ab4ad48e4f042a3c7414b83f52d2a3e6407d84691f86070c02992b890cf1abc3538d570e7a19ca332cfd31d063f1430a861b04e25b8c1a6822f066e3d84c408fc902ee3f2c33284872f71199601e829708621ae43538f1d057603ec0e5957b1d9e19947db47a98c2e36cc6d440cf90ce17ca057c0930f5202bc06780932d96) (q (ReplayFast.packedGroup 6 0x3c5405c87ff1e6a3c840d18f2b079a190415c8f1906463c6c08f81cd03fa0afc20284cb2db90afe0d18f2b0a6614d47998f2f0bde110cb1741fd824603dc15c8f1900d25c440788f1501261ffc79080b91e6a068c795864106463c6c0e681fd00020f3402a80ed1e2e0afc29a8f2f088606ca191d8611e650afebf088ee857303dc09180932e2202e479a80f11e2a1ffc79081a31e5619040fe80551a820ae20fec0010c2a185c02381fd15a10ae609180f7012603c478a87ff1e425c4405c8f3503463cac32086b90ede185c78d83a118720e4c79341fd8c3e3c7a091c09301fe1ae43b786150c361d6402195a9024620f47f08055013a1ffc7fa81fd057e3e9c1d082b910920d747b79023068e0e4c0e88c16857f186c30a95a91fc25ab47b7973d052e615a15cc12301263b3c41e41fd81fe048c30d80930c2a56a47f0883d0ffe3fd4102809d03f9087eb09883683fb20dc03380ed2c2507e641c886106f9048e30d80930c2a56a407880010172048c7ad8f3f0c3e07e40fe8f51043e3d1c15c82fd06ca3cec7a281d10f56325215ccf471ea23d2c3b0876d0c2a3ce42b0853503aa31d210fc0f1024607f40fc8f4b0002024c05c8f5b0c361854ad48f3f0c3e3d0432083c31ea23d6c30a86171e8a1eac78341fd81e2048c0fc8f4b0002024c05c8f5b0c361854ad48f3f0c3e010c07686170886087c0fe8f410c822b4c0d9421f81e2048cbd08f5883fb01640d941f981e2048c09f84ad1eb106ce0d996c4834712c409f41238246614cc30905e824702740498123279104fe30b86192c09048e02a8043013a4dc408b80930172186c30a95a9092e12cc258876f0eb21d843b6875701261ffc02f800100821ae430a86171ff63f9c7d7904720ca08141e6861f0c825e6477388890fb60e840d18e108173111476c40af879a1002049c0fd01fe3a346db9005013a5c5c804406b84a2098c12f821e807f185430b841e8003024cc4080930c2a1864bec80af0c2a185c30d800104a202e4035905d007e098c12c90071fee56a4b7d81f9049d01ae04981230c2a1864b85806a817b185430d8feb2b523f52035c001017a096405c813f0126048c23d80af03fa3fd42ef806a83fb02bc05c8001017a097c09f825104c6087cb7d806706ca07f210fc6b90c2a1a9c30d8e2d1fad07f630b861b049e0b0405787ff03f23d8c78f8fdb1f023cfc0ea99fb25c65c520fcc6150c3608bc10396c080d707f4035806704a2185430d8f651e423f547c181c52dc608bc19b82972af620bc0fc81d51fdd07f6035806704a2185430d83651eca3c847ea96e3045e0cdc14b81c503f902f605c800100d6019c128813f0126048c23d80af0c2a186cb818f7b017a5b8c1178337052e071c1918f3503fb55ecbdd40bd80ce02bc0498fd510ce3fa4160825b06ca40cc8068f9703aa1ffcb8a8f5b10325d7c4008fb333f63a5c79a40b9800204fc049812308f602bc30a86192e160d340c496951faa57ac1b2803f01725c0c79a895f0cc902e61a68fd506ca019c12f82b91e3e218c7c08f9b0bbe06eca06403fa0ba097c7f14001827e024c091847b1cb602bc30a86190002413401f970b03123cbcaf58fa9057e5b9c7c6403f8002351c821803f015e024c091847b209a03fc82e86150c325ce47b9803d2bfa20c41fa848703fa3cba01fc0930c2a5a5409f8377064600fc0008f2f015e024c091847b209a03fc72d8ded043e11a4b6580b91f520afc41a8f8d0fee1fb4b7397388173024c091847b1cb600041918f2f027e0ddc01f8ded043e11a4057904d01fe185430d808b011a57acb9c96f50fd207143fa80bd052e08bc1528fe28003024c091847b015e355c0578001027e024c091847b1cb6351c6f68bb902f6185430c84e3007a1fa403887f5101221d41fa8093024611ec6a380af0bbe4104b7b85dd02f601243b0876d08d2121c79681c5193202e4c03859f001e004c7a7960d00aa35042b4856110361752271c0af0002177c09f8093024611ec72d8d471bda05ec1bb86150c325bd4b85818907ea36cc01f8f2d08d21fa43fa88348003024c30a86191dae024c091847b015e355c091809308f6396c09f8bb91a8e00046f680af02f60ddc7128e6d007e138c3f480710fea21f441a84e91eda63747d244e988f63a0c0c48db32bd613a438b83c31f3d3a0e24b8f6f1ebe13a424d87171e6e3d9c083947489c737b4057817b06ee00fc038887d09c539b674c80929c4b048c049847b1cb604fc5dc8d471bda02bc0bd86150c3200f403887ed10fa20c40fe970b09c7024c23d8f2d09d21c5c1e18f2283fb02bc0e281fc800337b4057817b06ee024c23d80490c2a1864b6583f500f2022c2439711007e1fa403887f510fa138c8208f2d106a36cc7d381c50172601c0008f4f0a6a35047c5483583765f0a01fc03d007e00ec41a8f169bdb36c41b28f88992306e46484d5781da20f4b88809d2fa12ee604986152d2a02bc049812308f6414c07f970302f6396c30a86192092014c1918f350076257c3f480710fea21f4b6583f5010e11a405c980709c602447ad849701c90c8e0498e99024504fe04981230c2a1864191813f17725c2c79a4c9182365cda5dcc09302460c8c09f80af1aae11ec72d86150c320fd4b4a84871e5e3cb479287ab0bbe03fc5dc96e71e2e00f4b7d8c909773) (ReplayFast.packedGroup 6 0x582c02f821100ba194c127405f809a434c0058085010e01448cd960b1f2a3e4c25c8c8d049e4c7c05480ea80bb0134869800b020e467c8d681092376040c841808500a2466cb058f930d6a1afc1088687049e193c8e2873d055e280c57983b93042290498b89d72d0e0a848cc400b809a434c028919b2c163e547c983d507ea12fc491400980ba00340058009000e017c1a381cb00c2597a157c2af0e2e467a1fac0e7006200bc05380a9263e64ec20b43d5809a434c028919b2c163e547c982e330c612e4072437faf0657ec1ea42af8e26013486980512336582c7ca8f93020e09a416e831b07ea0dfc25b871300a2466c134804d21a6041c16e831b1f263e54b0583f506fe029c157919900961944329944d3042103c1e191a506de0d0449795dc87eb1c4c028919b009a434c16e8269020e0c6c1fa83c3234911b621b841f896214121fac2b1210601348698297000e017c03183f510761fdc05b81c9078e4652157c2a7055e0dfa1fac0512336582c0058f951f260a5c20f837f054e0fd220fc297055e0fd68cc834104350dfe16e84b92ec21944a26437b8e2e10c41804379810a0224b6c80c48647567c00297ae857f07340b696e4847b33445d3418d857e2da41bd8b770e0200145a78775047a24940c687e30cbe0ebca378b1d16ce1b742768512847b08f45bd8b790f220c8c5b682bf16d21efc9e586f918724e8c59b418d831a2dc411e8b7b16f21e441bc437b831a2dc411e8b7b16f21e44375837f187219a41bd437f86462db415f8b692ace197c11e8b7b0dd606345b88b790f220dee3df8379924e22aca178b6a864706345b883230ad22daa191c23d16f61e6415f8b690eea0de45bb936d124e22ac5bc87ad0cd230e4383832286f32de4389823d16f61e640c68b71057e00145a7894712921dd41bc8c392796249c492892b11561f8c3f287ad0f6219b4335837b16d651bc97299f51b090de615f8b690e020c8e11e8b7b0f321d545b599d71236249c95d939a857f06345b882bf16da2de42b6837f06462ddc1bc8c3886ff06345b8823d16f62de4557892b0fca0afc5b684d925ca2daa1bcc77516f208f45bd82bf16da1e640c68b710ada2abc49388ab0f5a197c3d8837711661d743aa86fd0a790afe15f8b78869f0aa4a6542bf857e0c8c61c818d16e208f45bd87750eaa1e445578927125622ac3f287ad0cbe57ec59b8b01069e642c5bb4323831a2dc411e8b7b000a2d3c4a389490eea1e5c5bc8aaf124e24ac45587e50f621eb41bd86630cd62dac6c294890bc203fc1a18378857f2de40c687f116d50ae6ab38c38847b06345b887d116ee08f45b78b6b05722da426c94232756232ca328b7885732de40c68b6b0fa22ddc3ba87550fe21b1c70d939b1872246cbc6870b0ba6675c5b6423d96d613845b4818d16f21fc43e88b7716e21dd4d05418d831a1f4c5bd421f8fa22dda0c6cb7916d61e44074821f16d206345b687752cca669c5b38dd728de1bc43ea8b770cd2191210fc18d16da1e443ba94c716de59945b3946f036731a448a418d8ad6143c0c68791000a2d3c3ba875d0eb61d542368b6f28ae2d9ca37891b122a22cc455833d2562630498e861325b60ddc32f8c3916d24d4c6ba836e831b1e443ae8755031a2db4a638b6f0b862da496b88df124d06363c885c101d3531c5b740d38b7e1d442dc4015812600541bf8f7e802b5b141e28014803740240798f54802b0054049876d0ede185430d82b9031a024c15c8f99023e005410f80931f32005402180ed0c2a186c0598f3d01e602647dc95a901723ed4069801b00b603a421b81b303f9034e30d86152b5200041ed80b91b063e640598e851c3a0e744278c36803700040498fc3079a3f4c02f806700823edc72c820500361f6c43a88452f32034c11e42b98126005415f82b91f890afe04980f502023cf47678fb88573614c7e5413f895a04fa10fc02d2e2e3f2a0c6cfc501ea040479e8fb9013a02ccbca95a9026a0a5c0c680931f6a1ffc7db820500ce03b419b821f2b550636b5e96c48167010c30d86190c4900560c680f905720afc19181fd01d200548018f8501f2401c29a80931f7203b40d180f901de3d0c076800107b63d9c6d38ba3037e02cc7cf978f092e51d200ad6c5031a03bc04980150ffe0f0479e4015ad8a0c8c05c82bf03fa03a4049806500d2019c00083f507823f247db8e591f860f3429a84052fc6223c00a977487eb5b1404983c11efd07f63b0876d03fa1582191c18d01f203ec0498fc50246401215fc18d057e03ec0498fc501f20f1c80242bf857203b473f84430572063407c80ef012603b479e8fb9057e12cc39d8508857f024c7e742b9831a024c15c82bf0c1217ec7e542bf81f6024c3058fc48573063407d80930ec21db415c85610abe171c09f85f91f890ae60c6809305720afc1fa841f06463dfc3018f8e883f3f24301905687eb00041ed86b70d4e180424943238bba03e4077809300ca01a400086150c2e183479e8fb91f8602e43ff83cd0a6a39642028e391da2221c1f188b70af10afe0c680fb01263f1482785ed20a10ae60c680ef01f6185c30c80e9083a3d3c25e905083fb10dcb6b41a3830e08020c6c0931e3a3ccc0c681a30bda3cc20c6c18d2d89068e0498f1d01da0802091c3c12d89024e034800101ee03c404981232e22))) (q (ReplayFast.packedGroup 6 0x20400f84690a0a18f413f8021008e01fc0229533123a226c464849d0e320fe432f82c332fe093c4fe864124590116024827f008e490c022834722d50b0e08180470092197c30f89f8803b007440d86c2803b1b2413f87830f76134c36486fb089a01ec040881b003e11a4282863d003a040c073802100fe247448a889b11921c7438c865f058a12847a683f917aa65fc161824f21ed0b1626986c905960b148108bd48e5b1b8c3fb466b8d7e123a31ec63d04fe0ec44bc46458f064d1a00fc63d003e19143f48a468c8b007c9bd863d106209fa239c1af0b0d007ebe0870b003e0f0c23944cb83ae077c8c44473b1d219ac13f401f8f42007c03e816704fe206c081802100fe0dbc1b5875d065a093c26583a5148a28dc51c99d708e509fe40d8a250206278c31e8a2b00f6007404087d30e5a287407189890c8a142450884d901ae518413f911b1436173c50c46458c7a28ac3e98a1d0e5a28a440d8a250d8e01f400f80812f8228642c581670ada20dc3ce99c1143651b4b488a0d0cbe1a24322483793120074081807b01c628a440d8a2500fe0204510868d0cd24a0489081df238109fe31e8a2b0fa6287440d8a250d8e09fc50a48358f425062335c3af0cd5206e021804711ca206c3e8863d10630ebc4ee481b8c7a1f44515465395022b3229ec6530a791f6e19683748cdb0014b2946538cde198c57044f38e0213cc2e196668ca3168c0da463d8206194c32887db0c7a26ec33683af13c518f6328866d0c791a260238049324518f640d83af0d12194c31e96752aba262240dc6890ca618f4b3a86530ca21f6caae897e8ca31944030881b27f6270240dc6530c7a1a2437586e30d8e010c0238049056a63ac179848f099e60cc9a347f7b27a123a31ec7750f021dfc31e8a868fb7010c02382872c6d194e3ed866d0ca51f6e329807d00f601fc04087db26f6310c49b47db8ca601f403d807f01021f6c9bd8c4313791f6e32987f70fb60ef41d6937b12fd1f6e344881b0fb62a4cb3a96a28fb71f6c34494a7122a4ac404d481b8eee1e0454947f78ca619b4081865313c64dec62346538206194c4f48061074a278a329c0610ca61fa61d283ab1281194e32987e9077a26323f6c13d10e11fa63448a37294e245495896a31489194e51783a50ca51d4603e807b00fe3112344c6890ea201844e58a15074a4dec51b475180c21a241d78a148e5b1ddc3c18a288d131a2403087510e5a1e4451483a5148a4dec1d789da8ea324943f194a70ea21f6e0308a0d074a0ebc517937b13851d4649587e5124a1f8c03087810086011c02486db284e4b2447286bf091e133c27e951b19a251944ed472d8e5a358c08180430092281c4f693e3155e27ba396cd63294e24549d5891b114a11a40308103140e278c49d813d10e227cc4c28103127601ec00e989525ae038c4fa89ef259e1184c4985be8e57416419e46c3944a0e9451f937b075e2752344c6c30d122752361c04707520ebc51f867514491a269bd8a3f075625aa336c045008e0014973463d808e012436f863c8ccb1bac38d410382064d6c328c0610ca1040e3329509020626f4335c3b1126d199608189c100c24fea329c061141919461d783a91415191650f866f144918a602794768c4b2abc99c94f88bdf0e7419693a3049a1e94488453d8cd22b42274cab90cde2ad2271c2a3246513862b687950f61132e36186cd0d8e65ec56b44bf83a2073c883447d83b2465223dd1c92b0a4632236c6c704fd107e8a29953239d103e1ff934887eb1e74ceb43d58eee5a421bfcad526390abe3f88e1a85431e9c002832508e1040e18298e881bf182c8f74061800a0c94ce2405f80b2015435f86b305e1017630f980132ad002e028804d2c16466c869800b00c2017c84180df00ba1b6c36f931b020646648e28063233e0a844eb89cf055e187c8dd847d2365018e08399da80bb002cb0580630db201741bf91bb00a2466c06f800b00c61b6498d919900be420c23589c514b20a8430f919f0e5a47121bfc0512336037c00580630db24c6c8cc805f2106582c21b87330e5666448cf91c523660a8430f89ce80c70134869960b00c646ec121c10908d9018e03191c5055e090a031c06301be017c8418061001601348698051233609b4314862b2366466423589c50542467c083831a8487037c02f908313ae297405a896c80c7037c02f908300a2466cb05931b020646648e282af15b2297430f8063332246ca06fc05f2106002c028919b2c161b8c36e86e10206471406f843700c646ec1578a5c81bf002c37086dd0dc60134869960b332246cc06f91bb0212107a06fd60b00a2466c00586dd0dc2040c8e286e300be420c157846b14b9017e030800b009a434c028919b2c165bf425891bb01be1b8c15986dd0dc2466408191c5055e017c56c410384da10ec327868881bf0134bca90d280c710dc21a91bb08d646ca030c0512336090c126804d21a60b748cf82c1000e018c760806101be420cb2e81cb038644b48c381253425037e028919b009a434c16e919f00c25ee4028919b049a639c00580530dc6277c66989d280c3002c02690d300a2466c14b829f05464664841931b0dbe562202fc61f00bb46cc21a99908017013486980512336582c7ca8f930016021c02e82e305ca037c1bf86c080bb002c04280512336) (q (ReplayFast.packedGroup 6 0x40c068805b00aa13142eb8461098e1c1c5528237acea4db20aac1030096034402d8055098a175c23084c70e0e1cfc0aa88ed124a1f8c4398a8882ab05543c08a8482ab055439f804b11da24943f180d110e629f20aac73f00b6015408184c5009623b449587e5124e03442eb80d50e8a01d4039820102aa016c02b81ed2436464c29a85e282ab63cc4aa40d580b6015423084c70e02265c4d5936d124a1f8c439899481a3012c08192cf01a203544c8899928d24d849e587bf134a1b9c0aa40d58056034403c83ef01aa040c967823900ea01cc02a805704024f3cb84894d0fee50a411b91eb08d6422a166c94d29f225d211cc07500e6015402b81ed04024f3ca14423780aa015c0e681e3839e434206ac0d10206012c52a805500b6035402f985c82ab1e8cc9f40d5a59e2acc02c89f701aa4e3456440d58f2e381c54240d18206016c02a8457098e1c1cc2e8adf259e012c0688abb135628149578a8f077a50fc49293832a8225ba068c0d1133226941cb899481a3034406a8ab713fe2a24aae8925270655044b340d5a79624943f1887300ea01cc02a805704024f3c0f1895481a3266c55989f715922a141de8511287e24949c18593032e2582025c10300964b3c1f8404b89b61acc02a805b020604ec0258a6509161c043838ab115d62bd4567807500ee01e457c92c10b1619a42b6929e8097040c26d870715d61c0457a870f141224c44dc8acf09ba0b349678ab100b60164025805500ae46e492992912232054c0aa8239046e0fec1fe80d501a10b3608184db0e022bd43648acf09ba1c1c575870f14121b9c02a805b00b22b0422792532522446432082cd30621c6226dc05500b6040c263846107e326e4567807500e6015402b8201279e25f40f1c1ed285104ee35286ab098d040e09d8a7b137201d402a807915f22a6c2c687f10206447209dc13b109e00ac03c84db03c6267c433899107e213444ca83e32511078e09d883103c6116c40d41e383c6213c26d807500e60154100894d03da040c878488d83ae077c8c748679062116c09d881b80e60094015807907e6603a0f1c84f09b6134402a81e289b704ec4c984db14e11fde02a8057242e44440e991b089b750f426d413b903604ec50983b112a5136e02d955d279629cc95289f082772234433884f103620c402a87f70bb604ec0f1c103223104ee28c861500ea01cc02d807700f2136409d8a0f144e4b7cb1d8a170326288c3c08797279624943f1951b137e66ac4a289e503da078a09dc13b0762253209dc07500e6009c01286df32e2052c1d880c50a324b7c0c984d509b2136c299861500b60164025805500ae24b44aa896f2c7666ac4b3893d0f2e035c0f190d121f242f40f78237027651da446c81b13160ec44994867909e206c02a84d12232040c4c5878328de24549588aaf1361206e40d8867146a0eac4a948679062219c30a82a08207016c02a8057111a126c08191b4911b016c02a80572372040e0ef81029037213c03a807300b60154446881b14962644100894d03da237c90d849b21e1206e30a883100aa015c44c89930542176c40d48df80ea01cc02a8057237244640e98201243d2266427888d00ea01cc02d805500ae13448dc911904025c24550921f21620724499488d906201cc01286df32e214ec06248678bb61fda431c17b02f21ec2427ccd1150920c62ec8830907b46dc24d91ba9077015402b883783ae075486948318fee015402b89931037448c8e181df2505200602d8055244243cc24d921c8fef016c02a8bb48fd313ac18584c530d6580a3a8c87326724db2396d66331391b9600e8291307d1b0e26084bb0d811a260e097408ca7194c3f885f30ad231ea329cc6518c215b4636464383065dc4af4423b8546070c11d4401a74e162a06dc7330dc9004e400888d01b6004c200463d8962039229ec3cb07dd13a6c3680c705625e92250c087010a1a32191c7950dda0ffc334864311321272162c36b2aae0dba161c7910f2e3bba13fc7770f023a820acc7770f06365a081d2752216126c93c408183160c8a03fc01d334211c203ec6ed1192226c26994b680f70b2c164925080c343f487c82c72215012626e945b2756232cca34047821257d2022c17102de49ba021c17102b1008e26e84d31ba50076030801c80431a9435a82bc803f439c16791fa803b01ec040801f103618f43e985090092010c00e802114b61234244827f0d0e0e94ace8a3e8043008403d8081003e206c31e87d30a12007413f8043008e012437680230be6298c3c186c709b21eec48e88c90e3a0ebc179872d13b5008e010807b0102007c40d863d0fa6142400e810300fa011c024807f0d8e011432f866f004627b45298a5709b218e42c68a4d0dc21fc418d89c305ea497a011c63d0fa6008436380450cde197c13f877d00f6020400f881b0a1201f40218023009201fc2468689158a14f4cbf8415133a526ca3084e8808b09fc3be80210c7a1f4c3dd891d119266543294021803e206c00e827f020627bc53a8a4914ee1e0c377802126d20bd44e3937b074a28ca010c65f0cde1a24537401d8c7a007c13f881b0206011c024801d13de29d43c186d30dde1f4c5358a7709ba51bc3a8891d138e232438c865f0cde64bc537401d803a040c13f8c470206206c00e8a0109a61bb4369844d00f6) (ReplayFast.packedGroup 6 0x434a55bd1d108fa43ca55ac56d3415225626c86ed08a2127444a9346956710f42854869821a21a2470c66911c12a8600286170f4a57ba54dc99f26c52a4e1418a8f8c2a1b843604a89824a563245dc43304ca1eac45d4a87841a08b2542c6b70d5e131a540c02d01c529f605280ab05d929de01e970e890f121caf14a75821e10f4be24a73888a576a538c1150e7211142824a6f8256629a535d6292cf9298e2888a018ef6280223ec1cf08f9297e044964294bb0bcc33248ff87fe23fc458934894b748448b381b923c529660a89429039a074c8704a579cea30fa52acaff16ca2d4c4188b3494a7115c526c707098d291602b805906d5287e02c826d011d1e260e581c9228d13d68b490a90396287a277c4f509de023a3c2c7850f1236ba271c4e3053e0a9485044e389c6427250fd1692482287c52247c781ae1f1a519ca332122072c89f4a33838e28ca524c4dd09a22e72523cbd1170a134c5cb4a45868e2c6a521c2a50c3e01fa4e8c087011a0c6a011c0232ada382a011c0231b8a13646de49c1944630e233fd7b12f6606d233ad18703a6438a27ec61f085a19fa122cbef077a329a117cd13077a305a03fc07f198a0eac595407f80fe34143be833b197101fe68284fd1a0e2cac526892500fe1f8c1d899d91972091433a8333045d1b461dd81a125b10ca6194822e89fb13f43e98cf889fb1f44682877733b2247446495431a0613f467497c119aa66543348d010e0a526c5fe946119e513f63e88d050eee676448d88ab1166340c2b683dd1672197c680997f0f3a0fe4ae49a0b19e6670466a44f38a32265203fc925270601fc6798a4717f901fe5fe8d01124a1f8c49388ab148a33e403f8ce929f2333c2da84f31a0619a498e8ce089e727440688a4519f201fc6748d0108b61b4436d84fd092235a499b8cab2e6a13cc1de8cd507fe035c882407f865a1e9c5fe8a43124a4e0c3f18a4913a25994667946f0eea01fc4e04a4d94862ff2522ca4312561f945224a4999e6291ec4a8b2a948b0cb44e88b2b03da0ec42f18cb90ada4b2400289df19d1290eaae93cb19560bc46804a3f845e0d5a51cc77b188128de3bc88851156188c3d7821706ee0d5a51ac19703da4bcc2ca4a33a27e072483b4a2fa276072483945ef8a86160a178c709051a09341ce85ef316202941784a2b811653aa514c56d07ba19a406a4a2781ee06ec15f4a25821e0aacbd297f88afb05c42be94110085288e28c85cd13f9035607f87b10f5a218ca6a405f851a0e7402f80d494430c941ab437b84c60dea50fd0a9054a490250ecbe1173e2ef49d18b4a94375a543f44a1982fa5de250bc13706ee0d62500c56f32d5089e11393888d075e940644245848a1a0ccd84721888a142a231c7a50e0e64fc9c684132ace092c13689fd0ed226f423194c5099a111408480a712461c8436f97e693fb559c9c6826d0496104c3d28707327e27f42ad993102ca06144d88a010999285617a92d088b311641ec4a13819603340169568942300ec02090af21461eac8554a0f813e06b2506c43d0a09282e086831a93b30ffc88b427b8f022764452827a93b3010401e8dba92e3282c4ec937b14860eac4b84a0b876625c2503c38507912816a7c889529f5280e0ed816f13165644987426b823e076c0d2401d803a09aa424c01d1091280600e8ce691f7007447d49ff803a3022310c01d0c41112e00e844a93fb007464f49f9803a54d24fbc01d1a6d27d600e97be87d700741f549f3803a4df24f8c01d2c7d27be00e95dc93db007456349e9803a66f24f2c01d1781278e00e991c93bf0074a2249dd803a4ea24edc01d317d18de00e863693af0074c57432b803a0caa4eac01d27f1274e00e9670939f0074c2249cb803a61024e3c01d1675271600e92fa9387007495449c1803a54b24dfc01d2ae526f600e92ac861300741844919803a24624ddc01d28a526e600e92b4873f00741cf49b1803a4e4a4d5c01d26fd267e00e9378933b00749b8490b803a242a4cdc01d260500e600e8038811f007404749998f721edc0d8499785760a2414381ac932b1ed4ce749918dee1e643df92c3341926363868705049d262e0b7815684131dec10448df800a237a200c18f08010afe08f82be80bb097c02e4989864e34c21e8c6c507a126163c0999c91331c0444c46e581561b924bfc7b929bd25e60c0820092d70604bc0495f8ef6545a46ac77711a91a2608d86888c7b042431e40af884202ba031c2dd00c500261528008929b094cbfd49418f42608228dc51b2c651f7e2e887de927b0cc4cb7493b800a536249bc0052f390d5e002835686bb00141ae478d800a1e32005c04f00151fee00287fa92630c4cc48492f800a5262496c28319fd237e192972491a70014b22489988ae65a2433c6db1d99214e3d29886909f1c04c1d4359800a0d62418c3bd11a5206e35599d28fef1de4b20473f8f6e625a26dc791311d000e0b8800287fb0104a5243fb8d92646a1f8c28327ad091e002977e84730ecc0aac3af16c9040e1ba836d025e629a06ac01d03561acc230824681a30074cd093c68097015402d8103098a04ec02580d10bae1184263985d0e021c1c06a81551596281455492af077a50fc4938925114a1f8c11c8781151d08e6a378a5f09160f6c4298a8e82ab055402582392cea4f2a11cc04b02aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cee01795c49e730ef46954d779c4232841db8d769e6f510cbc54f2f85c24f123f3c6c70fcd38be91391c303a6448a55bc6eb0dd23272529c41314a527962f981e51c5d19d62d9846713c911f623e8675156d3cb699685b89e433c847e84f2b82565632794c51925bd3c9e4f7836e9e4b04ac5dc4a158eee4da2081c771020511f60c9847c8ca302b432846cb8d962852762c6c7332930260858c089c8f391c65c4bb98f42560a28dc1871a71094e0b98bb8843b094c10e419d8e020672133c2671d89117e22f851a9e471bbcc7844538ef6114a157c77b055d0dee080837a97b31ba45ec49f1800a27c24f1c7b713c527d63d189f49e4340c40e88fb0899743ec26590c703aa439a673c22d30092e166738b751709200e3b8836e85f7044c28440dd81e6037440182fa99731adc35784c895a7159421cc439082d235e5698cb88c47235c3114dafa53642d4235928e9b5736bc6d54665a6be4d9433249afaf7226bcbca4f0d9e1a47aa78dc6a50d5a0ba2680d22b1a02480a78ccf1901fe03f49314f19a40604049104f17a2ae1c5c8bb4f1581fe03c488d4f13a3e606f49134edb9db645140de91369db7071c76d4f11a2b245e438b91709de705e40b691a29ddf3bcc77787171c0d3c3e0de8fac9e1b476438b91f4937729144dd4f0bb0ae36ca784d15f0682453a0a3c14706dd3b9e85e906b037e4382108c02f0422240a76bd2e929964dba725c109292d36ae6d58e4a98135b84b0c4a0d88fe28325f8cc0924550e9e5f883a7185531169018c45233d3b0e761920295730004a038ab908424102716c6e11c593b3622d94f29d432fb41d48c169d0b3b5c8aa8341229138a67428e289d1b0154b13809d13393a0e37182ba868b0d14564407b80f6460486e81df23bd01ee741807b21993a0e0ee81d9234d29667468e82930f12ec4c3450b8886142a20fcea1083d078e7668a5903c650a203dc1db220d018603d80611dce496a783c1bd21c13c168c981df21e13c0e906918f03b6472a780d1ff03b6471a777ceef2401302660491248cd71ab43354e8d837a3a326bacd7521793bfe35386b709153be635386b709250ca61ac832906a93bce90f81c921613bbe0e4909e9dcf0b3c9254ee3864a0d6276fd68729620db24cec76f0eda267276dc1c1239d273e4e783589db31f4c2c14ed7868e0d0c9174ed185520ac498f4ecf810e020c2c44ecd94b24612762c20b13193b0e8cf81cd23b5333e69d848e997332e4667922f04be495a750d433226e06ec83c46618cc23d6a74ccb01158f0e9457f4ac1958e2b04842912e9b130eac6c44e97830a3382746c1c921153a0e84b81c3239d39b65bc83a516c5396e8c9921103b6473a03dc07b00c1391eb648a849c730b1c16590e49c6705e49994e2d805e08c215ec6a70d720af2712c913141d386e15482b10d81384635386b90575381e91481c9216d375ec0780c69b7748a40e391769b6f1aaca7b49cd8d4a27326d9cdb71b6645126dbc1c9038e41e26d9c1cb212d36be33786691c8d369e3898da6948f1c4c5238a4909b22df26d3d6e92d7d365e14194ce9aeb07148354d638d8a1de4b1e96769aaf26c42634d478566600a6a0c3a517dd34de0e791ec998b33141a183412299331691c834722b92aeebea95ed19890d861b087730d722aea698c1d503a6441a683cd0703a207348ce4d07a3ae07548be4d058cde342a681c9b1098532e66678cb89a031c5c9104cff9b0638cc03f4cf980020ad4791900d14863f5a673d0f519ce465a679c43928bd33a622b84c699cf077c90a4abb85da4e1a23dcabb08f507ae35681ea99c31e84162485b8682216a4cec1351339335620a997e911b433444691a6995703fc21894069573010407f8caa88f711ec55c90d703be45ea668c1cd03aa4792667c26304b60984569923c99732b4c65c4cc58c361dca569c2512d362b4a65cc25d04ca48d2655c429280d327e14f807e991b013c6464c99a20207548644c918d5a0a2c1419866991b01348614145807a051263ac265140531a68c181d523c12aee55c8abb03ae07548604c6598ca31d46344c47988e43b263ac0fb01ea419a634d09301de43b2632c0f701fe03c48344c47911a4832622c1d321fd310e223858a9883276c1ec4bc182e62f0221ac05b086a023a61bc43300164ee2604c1d323892ff64e7803904160d725eac1d322592f460e99082978305dc0b59190977305b40bd9128970b075486a4b7583a6075c8d74a0388665c6a003c7f5000e02da440c2c7059642e240ec11f14050f9636d99f6801b05cc40e8c91101a003444083e48a9710e42a58b3b830a162a595c76b0ebe0dba57cc5dd0f6e16e483043c187820d5cad482ad005e5f2a57ac7b50f6e175a579c6a70d6e123a570d0950386473256cd0990386474256bc00506961dca56acad524aa096c91d4ad584ba09849184ad395a62b541318255249d2b56569924904b2495a569c25704ca09849264ad186860d1c91b41f78eca032206cc1f72802036249cc93907522522566c18511f52b2e132995490b70974bb7885f10c2204c41c973f02ad203e0e099290726203c42d83b4959305ac5ba971493bf0cb44ef4ac7839241ba562c7a30ac12b060e081c320e12aee8bf91c903a6436a55ccab903ba07440ed90c2957311ec0e781cd219511f655b847d039a) (ReplayFast.packedGroup 6 0x4bc2c391f320c257a41c9818c84773c4cc51926723e6489c830917524e603f408d86890686203460787f9039e08ec8919627216923be63a911c906703846aa92831e26396c8f983930b0e2c0227bd4cb0ec90e2e8e881db232906d607f82be81c303841c581b489e35b9c6d9438b825613da0dac8ef1aaa3e140da838b09e113de0d8838dabc24b221c5d30d071a1f5a0dac0e111de35547c281b5216a00ec941838b0a02470c913929d0e6a1cec0b681d5039203dc99592a124ce20cc1318c36836b049404f98bb036a5334b6a44f1a93a1f5a1c5c38b293a28acaf5438ba61a1f5c1c584f109ee4c82477cd5517fa36cc85a91c3244e4a748ba816d25060754995882d105e204c40488ef0ad257c25fecd551f0a13f423f889917fa4a0a27fc4ff1f41355607085d69a971cec3eb4d4386261f5a63ad1190bbe43c2122c24524452ff68ba928f244e4a748e1852703aa36b256ecb7707522cba4f1c2ad079106fe52381be92731e047db4899a44e071c8ba48818eaa606a433cb6d0e5b0ea4592472988b6118428047239cc20eac6c545ad9b0e2d842d2c3a516ed13f608795e281c303843eb44c7810e67a225ec6691871106e4408d7688330014af7439f83aa075c867429582fa31d211cc2390ade15a46aa42399a9615b46a1413b93a2581a070c7b701c210647c289c30bb604ec11c86db083665c211cc0e108323e144e1813b073e0a5407084191f0a270c09d848b097a2ccc19d8238897b1be425e8f9b077a2c2458a879926b112f658183bd1f35122e9ad833e883303841cf81a91fae271c964429586763e5209dc6dd062624842ed8f8081c313f4070845b0db665c409d92df0ec6148414a85ad0f6e1174391841888bb67ccb314419af2a106220dc6db0e02219c44c97a50e5a106a14ac0e102764b7c28f85210ec61dc422d86db0e4613f424599710f6e0c4c7d189b90186030422e984f007208947b997731db60a5209dc7b709fa038436d99711f0a589c22d84bd30ae04ea25ec7b709fa038436d99711f0a589c22d8313027509160e3917282771b6c24598e50bb61c047a184c72fb2627420d40e18276091432680e112723b6a070c4fd1f0a04ec122864d0e060c343db981f1de6176c3ad87630b4a14844f183c90db21ca4b4e8f1b06ee0d4432180e1097a2ff472d94b31eda3e72326c7033165091609d84fd048a3b6c326893994262962326cf851f46176a122c13b09fa19347798763053a091472a464d86263f04bdc8419940e0a567368fd51f5e36142b7926123de44747cd839305962cda09dc4fd1f0a1edc2d4813b061a6224b9382951b6663741e442959f0a16a43db9889061a0b0414a830d140d0a5672a893903265b547368f3f1c7e36142b7926122e63dbc01e817305460dec58f837f164904ee27e8f850c9a5c9c6bf8f951b6657ac092808b010604ec2ed421395ba0a5410983568277169c3db870131ca383ca4b813b154210626bfce551f362646bae882987760ef459b4245848a3e6a326c4fd1f0a0c4c414864d07920e141d583b11b1626446bf464d8dba16a43db870130b2639470781251b665ee426397d70c9a62743c695f2905313f47c285db06261b743db870130966164c728e0f0cbe04ac09289cf1cda3a647ea81590f223ebc2b7942f1b0a46f40ea88288e471c0c4f145ad9db65b9cc10814c89fb13f427d84ff1f490e361c6838b1f2513f626787b70e463e9c27e8fd7313616bc2d684670eb61d8c71d97af1f823b6c7de4fd79f4e176a7e0c6dd062636dc4e689b89f7b3cfc4e78e3f8f023ef471f47239f4e13f4af584cf0f6e3f5cc4d872f0e46612c71d8db31f82273e1c289ce9c7738ecb5a4fd79f4e13f4af587b70b5252742678f392baa36cc1c28fc19f823f567308b649f8305647d78fbd9cda3ede3c8856f329d3ebe5aa83a516d53ea621e843707b13e9e27b84f11f4b1cec7d083c89f471c0423086dd13713e861c48387011d32c61d98cb09f3b38fc73687770f221ebc5a389070d2253425a7c3a9075e2d3a122cf9d045e0ebc1224f9d874a0ea41dd8bec9f3749f493c85df24212d1e3c88b470f5d3e063db85ab1f0a1acc7c095f89f2f5d6404f97469f2b5b54b938db29afb13b407349919afa35ec4c88d789de716c42d684610bb50116779804523253e167c292269f2713fc27d808e89fb022ccd4425f84be13f27c3c28500713e1694d85df25393e065128db69eff04947074f7d8f6e4eca7b9c22306413dbe859972723dd3db65878b150cc62c427b3d0f303be465279cc7231ecd35d636e939498273ebc7e781cf1eb129266ba90f088bb1b8c07396fd051211747b641bf94922e2a0ddc1bb228e42640df91d09103304c1dd8f3885930b2416382cb21b10b2686d82c923a5124e4409153059242ea0ddc493227206ec83d4493838a06e484641eb8db61afc14981eb092613fc0624f6d89221c8c3604f6ba38665248f94f678e5e1b020fbc10f03ed3d960ee81df23093d6e22384430e79396e7ad8e5a9ebf3d7c0ea81d322153d7e8d581d721a13d6e7ad81d5039a478a7add18503a246aa0cec19d2b123d3638084cc9e9303f407b90a09e8f44ec163913e88430004216842120913d1602a805b0989366e2888d9a982730ec1dc8c129e871b6ccdb4f41881a067279fcb6b07522c8a0aac1551665)) (q (ReplayFast.packedGroup 6 0x4e9c17d879f0f6a53c4346836f0eba1dbc7ef84ac94ff174caec872f021625e428d93a705f61e7c53f836f06d6092c3b88ac5200a12b253fd5d90e5e53c4670472f87e20bb414797ca895b06c4162c5b914fd03362ec8045078a0f1c9d394f10fae033416289790aaa2754082998d1b6e32c2162d4f10b726384658864d056a684410682310f4e66ec16240cd8bb21f5c3808045078a0f1c0858979095a1cbc39a81fd09da03343b498cc895b042c4bc851b0bb21c04a7881b10b7233fc74688f7095a565c48498592d9a390267fcf7703823eb2256ca531fe90e8ebad8cfe825330941d18c3a808b06c42dc8a590b7206c476d92f92d7a400c0a6814f2b3e022c04181290fae174c7158045079104a601680c70dc600d43e883130bb20f947a184ed2d96579cbec862d095a0adc35e812899d3030cafc93051bad216e802836a869f0d3c2dd4045abb206c423d8cb11652361c6bd8297055a13649369245243e46e4022885a895b1c043af87610aa6589c6748908819b3a643808f43019a031c36e9859005e00b405081fd095a27e43af8560a0471e44b2a87b0945f28bc0e5908ea04345a40e29212a03f4be4b6a959f029e022c33550178f4e3c9a80ac4d91af5404e30b87a31fbd401e08690069c7738ec0e181cb226538ee83a81c1210d1d563aa8e3aa02340440e481bd20f9404683f81c322f5401e1a798cca00b193c7134d899af61c8c37b8b4707623622801c14f029a020cbef5001a2ea072c85a4ff7878a36ca47bd3eb29964fa2472c6dd322919ae28c855d0abe1e8c47b463191ca6844318866a9feb1e9c1624bc1ad9a351a129c25317813c5e35b8bd495070ad46584a7f9b0e3c340e08f1722dd26be24498c7135e635a3f7c5f303ca29fc54187ee868b45cc9379247068a46f271bc1091fed2f065e08e3702e2449a7f9cff51fe64a6421692869ff718cc3c64dad9b5a193c2504fe39fc6471a7fac42f1fe93fde25884789feb10a4218928c9fe710ac219928a9a033c440e38d0088c7185c2314ff1ad7a0f227f7c2c90382124a568cad122960d048ad4fe3838244f2108c20b04213f867f081bd038e44d27f0d1cb038245023f7c42f0fdd05860a7814d2b3e058223cc4370a110d3e086834f08f13f7e0c394809edb3db4a11440f8f36103a7eec669268e4d9c76243d587ba0f54483869533c13f6e32f83f932fe30e27ecc77733e13f5e13297789f8315b459c4fbda562409a7dbc7910eee3aba7d7c3ab1bed3e9e3be8fa58f223aba7d1c3b10756344a658c3b1075632c27cec1b92179188e36286229f2f1b8c66882ba9f2b015402d8f4c9f035b546d94f73a6f632d61d88cb49edf0c74a6d4cbba6f632ea681c4ef1a0523a6474831a997f1ddc9a34cb5876632fa659c3b1076632ca43ec3b3076232d2273c87d09cd3db6462892b155d358e3378d629ecb5f5c2624f5f8eee1eb278dc7910f3237da781c7810eee37aa710d2a51e0655c23a9c7912b0d0c7e18f8752915b22b44af4dfd87563882654c9250fc632a2660ccc1045637f2789c8ad10e11d4e09e87529bcb1e043bf8de49af70ec41d58d7a9e0b0ec41d58d809e070544ad1489f81ea227cae04ef3b17a0dd203ec6c900f93a863d2824d198522e645c8fca9d332b7cb844e71afaa0ada71fc45b2ec91e263c49099038e41ea71ec5b91db52b261328ac897ab1edc35586b308b663321c5c38b17aa484a71dca451e4d38de1298bc122851a2601e94e70d111fee10687fa9b5b10ecbc38a1e95e700041ed8af288b329141b78f270ee21162634cc691b5938ae04580830a11377e6f5856d1bbd30de61b8f029b5b38ac2b78e3c83b336b488591ab03b2478a6d6cf6521c2076c868473f8e7e473490781db2321207e6d68d7f03b6434a403ca9305065ada0d3c11b0d120e4c403881f034d35c61068d708deb1bd490786f5239a07748774dad83ba35fa114c2291d41362e0eb81dd239d0e2e5ea838a9aff44348f281d9235935de8f991c303b64a0a6aac4c32b9a13121cfc441143d07861cf81e099a32be423c480b99a207444054cd1a3ca075c8714bd597aa33448c34721822a1ce43904d41939a616265bc6ad0d6a1cf2634c56d0ad238da61bcc3703a207348d34c37a3be07548c04bd583a207348d64833821a386c341480d8ac6140239fd50718d11bd637a91e1039e442237ac1d103ae437a114c3af1a81056e5ea90be81a3038406885d720bd034607093c701a2056c37a822907ed1bd600083db1df220cc59442298d4e1ae43b78f97319632dc1a6972082b7038435c86b70d4e1abc39f93c70bb600041ed822902b63bfcc5d8ef882b74f1c3b7876d0c2a186cce886f51b663e54c6e95eb02b60d5a37ac80d20ad08a600083db04520f943eb4229a78e1f5c7cb86b90d4e632c11486af34220c4c27e95e30e7a021c34940e18dea038419d937b186e39c26a5c28734212f4684c8bd120d9345688691ad03a6484a65bc38506b11bd607085f303ca1bd2497c66f125d31d61c283252dce0d6261bc3b1076632da1fbc5f303ca0fda5fecf5f1e0a662a515c385044628824e7c3851a2a2882419c09f141e639409289ce87ef0fdc6f1480d847615bc27bc569177908ee5d7856d1745060e08784f730d904be598856d164903866aa8f851a9603846aa8f13106608ec0c1928302ce) (q (ReplayFast.packedGroup 6 0x1edc09680d11db61674050859b0dba0e1c11781b911ca678cc2c96e30e02176c49e993501861e9c1c48387041a10d47fd86430ac108361c4820f28060dd47d09809089106e60228061025a034476d87b70b3a028425d86dd07120e1c38f82b7047212dc0619735133666347d18d7b041a06e49054239808a1edc096806101a23b6c2ce80a1045e5cd425d859b04223fbc7d1421186ca193c108422f87120e1ccd28cf30472176c3d38547045e2394c06820f326a0dd2107c75d2d32083a117c38930ed030e06185be83730b240dc849281431b74b8b80a11c8a3ce2106c2c909260b1c16581b921c903466588061070e04b402280d10ba257643e587c90fa2173c50780270b3e16a41f88e25041a0914177822e848b027caf18fa11bae1b8c22092a332fd0836087930514e61952068c7d700c20e241c3812d141e04ac0988027008a169c2cf85a931ca1edc106824530265c9c36d97ad01a217343d383750ac2092c06e4245825a283c013806107120e1c106812b026201142d3859f0f6e1b7412280d10b9a1e9c67883750ac2244c125c64f33c509160968a0f004e01841c48387041a04c4022837719e608e42ed8cf10f4e3894a94980d0eea197c6c442398b9a1c046219858845f2ca47d18d7b045e194c122422f83da035c878420d9f2613f2096c0612d7a0f147fb9449158101ee391822f1f45018602287b700c2173c2e8820d079253c49d38239025a042caec89790f921f2c397807b2f96565c01884151c1a3384bd286df295901ee08589790ba2173c085820100ea576428d93a705f653c43db8e0d06de2f546a3875d0ee218841258d87165235ec26c807b198a309c6108c1d0412306a125ca8f29c60284be9412d808a01842e883c90472173c3db834f0b3a1f243e58cb1056a201c15a93a705f653c422c824b2cfa04b401a8cd4849733841b5836f049665fc3ae949f2fa9116615a868f0c5601bc2c8412d830204b21a7c04500c20f242e7820d0f9232c46db85b11056200a155c4830a01083602280610ba2173c3db98e50b520f249d38ebb082a08e43e487cb30520834cbf8cb129e20fc4670420da74e53c479d98e50d1a1a3c551865d19620fc41068a8f015627ba11cc7d100c108465628a4d0bb5018603087d6841b5944127406187924e9ca788459008a1edc030820d021625e473f82011d1a01d411c82ab0b3a166c1a7959729961b6c47b84a90422176a254c7b7331a37ccc21434f8dba0114030820d0792042c10080750556166c22c82390f6e25e47468e7f29e20d3c2ed88f7042308441b543f387620eac60b42118422093ccf1864f15890d3e0228061041a0f24085820100ea0aac2ce845904721edc4bc8e8d274e1c04cc698591be662247be828510b50aae3db93c717aa60bc2d8870112121b6ccb389b9299508e6085820100ea4e9ca7887b7095208e41ad971709061b74017802d01425ad44fc82b70c2a08c211cc7b7278e60bc38084ed121108366588061079253c40228db70dba273415a9a11041a08c411c8d41313a18c42df804b137108e61e4820703ce133c3918b291f461be4ad2822f87720ec411740618c66283c0988027079260540858e7f12f248fc79d80450b4e16a4c7293a729e21edcb9180610556351c6ba86fd0471018602285a90f6e0f243199815141e009ca7897233112589c36e810b013e167cc7293a7056e0d3c6eb8fa300c20fccc4e84b6869f0f24c728633013e48fc0858979141e009c1a746338c6632c21a7c4ed069d18ce02285a70b520f24a7887b70dba2464c4486331a82265c15a9a110ff604acb26836a8c670f2402287b729e2246436e85a70b3e6394a318075132e0ad4019802d04621cd43aa8e3f09da18cc4ff85da8eab0f249d394f113aa63941f787552d31228e2c180d0895b6274256471f8e3e2f0225dcfe3037a071c89844ad8f1a54a222cd6ef0791100630b87b708c2563a1a7d0170bb50d160928a0e8473105c2ed856104721d84cd540cd819a30f2162c11103450ace57081c9037a422211cc24f0f4e0dc206ed2a3082d03360cd8c868183042cae34045808a175c2ea8af50f960334a7883c70182037408284bb19625d1c15a880701c638b449140dd836203341e280c1008a17542eb87c9078e0acc71d8cb10802125c0d8829707e216e44518ee731a60b2c5948261047203740ee91ee8567061c0ecd2f9028d030606683c5078e01142eb87cb0fa22bd4085897901825b14be5810b2b2e146c10081832f4a1b7cc7f84ac818303341e393a729e203043ac861b0d4e1ae434996cb1ce10306066851b0362011457a810b12f23a341e283c70802175c3e587c90fa216e406098cd03b20acc1a240c18a3606c457a810b12f23a342ea8ecd0182351c16288f919d211621a2cad50ca60d12162c0c10216080403a8f26819b06c406685b914b1033606680450bae1f2c57a81b115063b6c162834e950703341e180450bae1f2c97c8cb114ff5b141b4c2b1021a2bd4c668ecd1c350b162dc88b8825b059c019812d2cd103360d88ff11c79011602280cd048f5eb473f40cd808a0f141e380cd0f6a1f442e987cb14fe0b140c0854f0aaa33fc30b960932fe05941b48247150533fe97c93a705f653c434684ac858b4e9c2e982fb0f3e1ed40d88cff06de0dac3ae877120262b146d682c499ff) (ReplayFast.packedGroup 6 0x4d2059c64f06b1003630280b32dce17ac006820f1d1241943ea96c0816700343b0876d0c2e18642f5855f01660d7c10a8cb9083a5ac405e84b3172502f62f580b3001a02f41af86190c2e1db43b0855f042a32e420e96b10c2a63746a8876f06ae32ca1afc5eb15e614c205ec0bd057902ce2f5800d1d121fac10786af0d4e1cf4b609064801b0034b7387eb001a5ab42f580b30d721a9c15b80bd869a5b12059c76d0ec2157c30b86192f2a38a465c841d2d622fdc1d98b08801b1d843b6876f0c2a186c3ac80b305fa12a42f587570b7a11a400682f32b520d741e1971d0faa23e2006c2fd095210a400083db0d5e1dbc35387590c8602f41ac8e890e7a235c00640bd8c860bf421480010d5e1a9c1b2835f0e7a02f4006d6c120ba3f4c7bd800d1f650d7e1b282fd0d5e1adc35c86150c2e5e9c21d84c305d25bf460987fa81671d843b780b307860dba059c76d0ec202cc2f5855f013e005431085dd000201041ed876f0ece185430b861b0eb23a241b0835911ae1254118835f011a12b41eb8fcf0c663de224ac00107b61dbc1ac875911ae1a9c357873d002a01043b086b90ece185c481971d010e12541eb8fd31ef63e24319c1c715710d86059809f070a1d84357876d0d721dbc3b386a70eb25b8c15b89032f2a02141b08374826b185430b8dc881671d843b6876f0c2e18642548135016638a42f5855f1972107431945318eda1d843b787590a61244e1308a189213000430a90651e66290c7f342599212099412c8fec9213407412b8ffc91f3185430b8b5d16be5aec6d28b6091d717f4472c5f120bd051612e814490ef1ae435382b700020f6c30a900920c63f946a78c9e90b700040208fcb1c664062424c29f05463c7a415c17302da3d72401c173280d1ffe492892b0fc61f942f099ac82f305cc0bc8f688ff712cc58247c98c561ffc6d8453986ae14e23aad9891799197632e8fbb04c23ee232ed74f2dce0afc3aa417f84ae09547ff40bf88520004020974f2f561d54424817f013a02fc4cd865d0c5635923aacf8b0bbe3e32397c0932dea5d3c08d81d1181d0036293800c8e3f3ed46c18df900fd153e15e80010c2a153a34cc07900e6140a338c0931f7203e478e465d9e7a3d3c2ef8f508c9f00041ed86a70c3609c4c33464381263f140808fb88c675ac458446318b6a5c1225bc4b71a9a3f22315c053009a3d2a214c001085210ac8264621ae725d0a0fdc1d303f516a67728fca8b3b3e7c0de8fb88b375ee47234591875637949e688ea8a9f3ed478e8a431fa514e697c96c489e300041ed853889771db43b082fd0abe5be435786b709865ac4aec84b31ccd050e2938142896f05f40bd8fba80bb20e4421805c896739a47ac44ad80a2013c7c144a9ae263e640e08f6089075d6c735444985de011400284490f725b9c3218c5488930bbc241849308920bbc02280052dce190c77144938256283a241c4832dce2b02241d44909e111662f981e50ce105260138075029111263db85b9086b3c3c7e64415a64a28841b587a5335d0efe0d895e126510da63208aa4869f4f1423d42ef808a0bbc17dc313061a089e4e783850db200144e78a2130420dac3d2822685df281c02242d785ae0bf4b7388b881a31abc35380d085af5b9c0dc42c980f201dc34942538f4e10642a7932484972a8434640439032010a11cc7771fb9084657a824a83d75b9c4a041178d6a1af43568f7e81a3151c11c4045808a395c06840e18116022434640d18592011406880e126f66052070c0d1008a1ee4b13937b01c21f5c96497dd008a0ccc068809f3026020c0f587bd262201ccc5d9727071e5eb412982112bc2045c9df8bfd077e21dc40b81572256464a108c1a913ba0fac3c641eb825655bc096c5cf035d0386068804526f662ecc0998572e4e027c3dc96270fa21b6c042937b258e4b241e4873d01c2167c2ec85d714a604b2070c6bf066601cc0428087065a07acbd680e113be1e9c4de862d0d1608449e095bc81a30344164c58700890b1632985cf0b710ace4e682b51b6e4d54118424b8bae4ec42ed42459a0e3c048c442399eb62cea117c4b328cd083eb7d8f1d03963d82106cef306dd02b605685a9035d06e6b5c8fca825b4d6c96487a712265782068d7dd1f02034402287d7025a172cc1480a5258a174416b412da9e2011419987d7078a60b409692c9106a2ee40dc80ab200a3aec095950b035d06e641a8bb9049e3aec2aa997e825b01143eb982d078a0ccc09640d19f020f1c7c0804501a24d6c02283c529e20ccc964832d018202ac65b8ebb0256155c0d7836d095a389a0cdc3b107662fb2096d4f12f460302068c0451f020f1419994f1274e2754c308cef01830dacb30824e80c3066c61e4045996201841e180c125f2011418980d10fae173c3e58a7e81a30184188830501820b14068959f07864be4159814d0d3200d401680e308f6405c32940d1adaa0302061d10f16ea4852060c061078e011406080d101423b6c2e887d10185034603087d7062632c2060c061008a02843db85a90b3e615c15682a906260f0c6a185cf0f960da454786172e3a5cec24a8dba81432b042cf8db280c3018409680c12d7a04b402280a10ba21f440688edb01870aac7f08d87202a2ca2050ccb10fae034402287b71db6167405087031526622a050c061008a)))) (q (q (ReplayFast.packedGroup 6 0x28fa00ec00700221a9c35782c900121cf430a861b06be0512004c007121a0044164807500e6016c02c805500ae01dc03c86b90c2e002400e8045265201ac0678e291cb22692035c59f0cfd0076003861712b625d44b38fc112c1004630086af000e015435b805b0bd613343b6876114f20b2402b86150c2e17f4b588aad153e2a94534800d8cc61982004c90d0592016c02b86150c2e2aa456d8ae31d1602ea003c007003a00340bc83c31b69001e003800d0022061ca31800902450046003806b069a0034008861b0d4e00041ed80090d720aecc33808d2e521854119833704a24c6c00e85b9096e19c435b876d0b660854b7f80010082419480d8a0320b501ae00486b90d4e0aec008801d121100460088009801a001c3b6801d2d5a034a003c007078e1ae430a86a700120aec03580b319f221243b780b306ba1ae412e8399196101ae0048011807e048a004c01d001a1d8435786a703b2051c003810b003a00343b686b90ede0f141ac96cd2f6e034a003c009041e003400e800700221dbc30a861700d63ab41ac971d057a2d745af8b631636198c152998880d70f0c003401180020f6c3b086af0d6e1db430b8e5301723944b7c8af3087617cc0f28ea713ca156c2618dd51d220ffc72e4009800e185430d95a91d561dbc1ae800107b6185c004985706b612a475483c32e3a2d745af8b631286198c05f4009801a0074003831302f1001e00080410d721854353811104b20aec1078671016604d467c884900fe0024216806b053e187c3898f1f1ec60c0c0b98855000e5b6a004c84900023fa47bd8f352b4e096c004817314ee0f84008425d8c2a01fc30b8b1b16622cb433195a684b3044400e800d0ec21abc35381d9028f1cf40a341798ec21abc0a3c7cd0fad044601f811102472bcc00685be822300fc00e800d0eda185430b811104e61a2c223843b0976034a088ce09003a00343b0876d0d721dbc3ac97b70eae16e205fcfd3203a3fa47bd8fb3012605e412e8688803b007405f811112d6048a05fc361003a0c540a3800d017e0adc1808e4f1ae604fc3e483012ba60cdc25b84210002010439d96c1060a3f4c80e8e1d01260964bbc430185e61cec1804361803a003435c876f0c2a186c02282b706ae56a4241839928910c560a3801d001a185430d82b7062a0d7ead484f0862b1dbc29c43018ede0d5cb608e8f11f10ade1e1801c854b0a9479a4147828e003400e80d105e61dbc39d83c306b23ab4b8e88f883b300342924147801a007405f814507863ab20a2c00107b6507c068876f0c2a185c1ae83c32e3a250c5ad8b6316ba2d7c6c1866311a2024c0bc8f7b1fd2051480e40d18ede185430d8045041e56a41ae40bf9d56007600e8761017e061c068811312d60f140a340d183b2007405f800d0d5e1a9c068873d0fae0f1415b81870ec21adc57985bb2d16628c0a342b7817e0f14085896b2d890a7e30a861700fe3a2c6828d0883b3007405f8615078a1ae43b781870ec21a9c30d829f057619dc1ab81d8853f0f140c38761021625ac0a340bf803a003435786a7017e160cb9485b90b9e3d6c3eb40bf879202fc00e800d0d721854353861706ee0d3415b8135053e0d6c67c884900fe0c045988b2d1c6a4f32180c6b90d4e0adc30a800107b65f741d1429f803a003435786b90ede1a9c39e839901a2033cb60970307ed034600696ad01a104d635c86a7056e00041ed86150e3d033eba69753019d02fe00e800d0ede185430d803f0852190c09a84b7053e02fc33b8538817f12dc32186170c2a1a1432f800d1c223904b56821704e61d5432e86150c2e1a2c21d82970c8610a434287130002010405f97191f710a7e30b86150d0a1c4c00080410ede186c02283570cee09cc14b868b2e4610ec2ce829f00a6505c130972f1f750a7eb958fc2826b00fc006813509e1069e61c83a9165904d630a86172f4e1ae404386a7003a0d3415b818910ad034657985b6803b04d400e818f001a1abc35380d11eb6069ca31873c834f53c434940d1826a007400686150c2e1a1414f80b31c22042c73f40b38ede185430d80b3046500761e4800d026a069cb6484210ace1abc35381911bda0b147ad873d01a200747f583010c9e5b8c13883148603005435386af0e7a133c389800100821ae43b7861506ba0adc022835b0ffe153c67c882b06024eecaae87d102710b16b80829f8d721dbc353835d056e0114b60900d1fd2569c14f8b1a834f04d4223869304da003430b86150d0a0344bd395d6826b0b1409a800d00020f6c35786b70ede1a9c2df85b92fba53d42c783c512d60d644ce80450122069c39e87d11e8607f42ed41a7ad823dec819901d034e3eca162c3c9001a04d4bee84a90b7e1abc35382c50e7a13ec27f42c5afba1f5cb60905d1fa63ecc81981d1058904d600681350ede185430b83c506b20114b66823d2e3a2d545b1835f16b904d601f800d0d721dbc30a86170b7e5f7457983a1095208f409a83592d9a5e6c736971d16aa0d7e4688b5e826b00fc254823d026a1ae43b783a10c42185c30a86850cbe186c1bb97a7010e10ec3e881391d0e0d7c33b96e3052e0cdc407872f1f310d7e35786b90ede185435386170c360d7415b89032f3639b4bca802d0efe2d1c6ab86f10dee2e6a09ad6f51ec1003630085fd001902f630a86171a52) (q (ReplayFast.packedGroup 6 0x16ca035c00113e62b04bdc865f07920ddc08181232d3a01ac173824d09422f52035c5b30eb61dc43b1801d046a214c03586e7025256dc6518ca129423272094c1290ce61ddc5a3412982b24d1c48e891b11c622ac44e8c9b0f221eba091c41b023631342698c5e823703640ac8dfe8207040c088cc29074a30fa081c0d90eee1e44094967526bd037606e880b23a2077487940dd9016484a06cc3ab187903461c28ee2819f2c545848b0306fe2c1a05fcdad06e102f600087b70b661aac35f846508ce2f54b2589ef098e18bc3b940bb97d22efc5c7837f176102e60008e42816740848544093924a1f8c9a386450f022d52047c6eb0dee2e72046c2b1319101ae00087b732ca5e9498b806b310a6464485407188023d92035c0011a8e6592026c16d03f5010627589ae807f064c40f400d8ec6003200ec7630205006e1538d70802b4d84a3488ec802303c406c400d8a42275a004c3c31375001e7858eda8003000400882470011000600390570012000402083db0ede185400e8ef9007e418c00696ef2dce0cdc00a8f8f009e0a541e08877069a4062006c00720c600041ed8ef91dfe11a482b80090d6e1a9c30b86191eea0034293817707ca0374822873b01a2006c04e99de807f00041ed800701750076003905700120004020803f20c60134b7796e7066e00547c7804f052a0072026c00720c6000482b80091eea0034293806b009a3cc4235904f0e760f1477d8e1131410136003906320ae00047ba8177001a10ac004923f2f723eac7aa804d00e21cec1e2900900364064131868880e30024acb86af0d4e144a01fc00700121d8401f8f7514a25bba01fc00700e23cc4000808d08d600fc827408d800e415c000852700e23cc40e58b7e80e3185c30a86850e26000400390570856002402095972f72302414b83131eaa006c7ba9009009a05dca0b8261003b0f1480c40118012001c00083db1d12418c475801d1dfe17dc008401d80020024003801d1e62023c03880070012620c7d581c30119023e0039057001200047ba852700d601c6235860d209d00760048c09001a00040039057085617740048c09247e3dd49e38fab0a4e046c0e08141174a2ebc5f287cf0271002600e807500f200242c680b2803b001c7e5809300e2002400083db0b065eb4a7e8533017202fc04784431dfe002430b8615000e53f470f906308b2413c00080bd003a21641f184d108d62e642cd8f30817f00040038e1f20c610b40208169031606440c28f7520323e3c08c82650c5102f600e80010c2a033c5c6401d80125eb4003801d1f9502e60038071001253f470f90631f96024c00083db0c2e186405e80b908d23bfc7c984fb07ca05a40c884172032411413283fc817301c405f8009000e53f470f90632f5a3f2c05c801d803a5ed408840bf800e01c400494fd1c3e418c30b8615000210b4bd683db0ec21db43b387591d6e3acc6a7866715760cdc54a80071f96024c5d780bf003902e630a86171d2901c600083db000e01c477c84690012185c30a80b908b25b447e59057012605ec82f813f208a03442b485270fe23dd4b5681112dce07f45de4111800e3b92068c007000202f41fe873b04c64022046c859171901c605c80710119033e1f18bda80e3001c00486170c2a02e422c96d120ae417c09f80010ec21db403885690a4e1fc41f18f75338e3b4a038c001000e002430b861501721164b688fcb20ae417c09f9045079a014c0bd8093085a010405e873b2012098c038887510f20fa406785330af6198c20240cf8172001c00486170c2a1164b68905720be04fc7498da90ada0b5c5d7408d800e002430b861508b25b447e5905720be04fc822805302f6024c000842d00821d843b6808d00d636ac634873b0a4e1fc42b090091eea097c13192f91fca0cdc05fc34d10b502e605c800720c502e6003800107b602e405dc03f1dfd02e601f8009000e5b444f284290c2e185430c8fcb20ae413c049817b01725f5c21d93b50a663944bd38ff902fe1fba05cc007000200242f981e51f96415c0bd904508d63cc43b0876d01723a442bc8561116e0bf444387fd1f565ffc6ee84972bb23d5205cc0090be6079400380010c2a3a942358f310ef236a417e93c728d63a72059c90d0592016c02c8057000e185c8318ff9208a36a41b4408d8c2e18546d58e491d163932004c00711ca0022035c6150c2e38c2004c7d50011007600388b92bc606e2008c00720bd00260038fcb20ae024c0068011000e185c30a868520c60024b604011800e185c30a868520c6000402086b70eda18649e39405259a0854c6e96d5083a18ac80c83370529003630b86150d0a001c000905720c63dd429380bc8013001c7e585a903922a2479840078012001c1e293fc8013001c00880090592016c02b87610eda185430b8a790b0a5ac45568a9f154a198c8324009801a001c01280092e2e0072006c0070c2a185c4ba896512ce00343bb93cd0f26198c2b3968c803b001c03a807300ee01e435c876f09060e64035400d921a0b2402d80570c2a185c4ad897512ca259c33180ba8013004400382c900f21abc3b786a700125ca4006804506b2034439e82c4801b015402d8a850592185430b897512ca259c00689528013001c1648075004e01dc35786a700121cf400e814b0ede185430d83130786) (ReplayFast.packedGroup 6 0x578c0b9987f17e231940f482650f562bdc09a420f989a328c63e8c6f1e26529a0fdd87f03f62fc208dc001012617ac2de811b027f0a8480f411b803a024c2f5813f023507ee3d581e9a37e489209fd6e707165b9c7f981252bd65b54c6e808302d20cdcaf1817330fe2fc46328265001604d45089778826b0e0c43293b915222aac13d8a60823704dc2de80e1024a57acb6a85a30106046c6aa83f9027e1ddc9a3891d11c6239c0b985590d6a1c1c994813482e70294b0f413f80e2312c6368e81294d046e19d811a81c30004b7381370f6e27cc070811b30fa1d8c1a89324823702ec48a92b1023604fc1d58c30827f2454958891b114a21c496d8c4e823731ec96d8c5c817705cc9a3409381a2024c2de87d30bba02ec3398be717162d84a81879128de245495880bf023614643d38b130abe558c96b816502c62d245ce870f2596117c2058559014a00e418481ad052265ca08dcbad0ce6540c5c5946f123622ac639896d12d2046c5dd850f0ad6630419e826503f502fe2e18aaf173902ee04985bd0fa617742f580bf16ca04e405d85190f4e157cb3d8e5f00022fa44f98e43035604fc67e81e917c502ee09c891b11562ec44bb897b17d202ec5df86790f2a143c2b58c73067a07ee8258cab1f8d02fe2de801d012617ac05f81d9827206e67de8914819f04e448a92b12d462644afd80cf26da0eec5b640cf819e19a45884191846a235205fc139122a4ac448e88e316c61bac9b68bbd0a321e9c2af967b017e0e945bc40bf80020fe43d3851913e60cb496981ab0f1a04fc0c88be106da1e5cc9b409381a2024c2f585bd0f1202fc2d640a387623092049c001014616f400e85eb0fa6024c150872300020a843d3832d1c864dec3c6819106da5a1c31c86ad259105fe65188d51939024e0bc80d102fe024c094417f994630a463e8c6f187e04f42b58f71063d05e619d8f72825305e45604123a5624db2051c0010b7a00742f581230a321e9cb3d82a10abe0fe409481b92bf64d6c0fd83bb187207640bf80a283b30eec141830503b207f60ac934683b31e5c48e891511c64ac463f88e725ae08d4ca28dda837316f428c87a70abe59ec0dc81d883f728ccbdc849301b9076600082a102b214643d3855f02ca59ec1fc93470756247448a88e32562076461c8411028e05fc2d941d98f2e239cab18d2c837300041fc82a10f4e27cc1968e43017e06ac3ba878d146604fc0c8836d046a0ef49a3891d11c631fc1d88d1683234dec1c392c9066608b435686388253048c09485bc8147028c5604129800214643d3855f2cf60a8409483f2831719bccc441478d66119c4e98656826b0eac61c412980020a841fc89f31c864dec0d58775027e04a448e93468253238c09488e7026904fe0b2833313b504d661183ad17fd048e068810302b24d1c48a92b107564db48138df6820705649a3891525624dec9b68cb281c305649a38915256201c447640bf935a27ca049c7891a66340200ec5bd003a17ac08180e10fa6197c08d85eb0b7a1edc05d813502460004002865f2dce16f43db832b0126118405f84f88127046c035809302824b5a081d6e70a32157c2ae87a308761a34175866a81c31f4c00e85eb0b7a1edc09f80e10676040c091c5a12bd60224045824a817f1d8cbd78351011602243468707017e130a081c13f2dce197c081838b0245040eb73865f028e0e2c0814147adce0e2c0a3417387563c0a0a3c001000a1edc0b987632f5e63fca72814682e7197c2d980710dd61efc49488c9028e36dc3638a5c828f01c437587bf124a1f8c1d983a7294e2fd209fd6e70cbe053c0a696d52d7a020c019802d0a42242c27c944308fa040c09189f307920bcc09f40e19426539426398ff0c61024e0498b92817b000415d83052899024e5cf8b9106fe2df200ec7d3017a16f400e85c1000216f428c818b01c210ec6d687a70542157c0958173035a02ac05281472cf219242258a551cc2023c4c88191012616920c8c7c10f2239b20c5c0010a3216cc23384650d7e4b2c3db87a7127a19d44ff967b0072062c317843b0692105a070c55b0aba1e8c07094a8828b4d9cc8640bd8b7a00742e081730a321e9cb3d855f02ca02f40a2817f0ce902f6000843b0f6e523caf4988d0c92189c70780bc83171e34a94868482ff1e9c2af84930f1105e6bdc80dc817b2b0405e996482e714644f992ed0352168c199803907b210ec4ed8147a91e4f7c1e441458f4e0db46d6967a803b034400e4141924a1f8c09cd3470f021ddc5d7401d8cbe00743e9811b017604d6375806b01261efa08dc67317162eb41bf8bba80d71e44413401d8bd61f4c06885bd0f6e00742d085a3023604d43c481411f46361c39183bd00d504d609a83c904ee04e20a0d5e32e4e128426387091525046e32f8103024616f408d82f304ee0f0c09c813f8dd6285406c413983524dec199935b0182297c0b3411b8cbe048c08185bd0b4616841e48377023604d697681a906660cb401c83d91b5a10ec48887a5291d04a661383ad1805048e6518c4d18fa0dfc63741038ce631e4635837f189101c63c8879918f500762de8ac12f72007423084f90992316428f86b500e1007656097b91fc2037400e406b82b24d1c1d589151e36165a00ec0010b7a2b043db806b31920ac408682ad200e2f54c42864b003a))) (q (ReplayFast.packedGroup 6 0x42a8425b8002589a128c0012c5507f6000961683b30004aa3419f800219b20ccc00106a505fe00095a0827b00043b241238002248a08dc001260d02ee00086c0810f00043b940718d8e661200ec01d00e2021c3e985b517961f545e481d9178d021e3e9811b00e2007405d85eb02461444043956b26862de2091c7d5017617740918b1681772ec45d787d50175046e3ea85eb00e200742ee811b027a046c2888086827b144409194c728f24d0c3cb892517c25574178833e824714443c0846912ee25ec5f48be70d8e4d1c48e891b122a238c46488a5116622ac9d592b128462e84091952519fa2f8c22986e932662ce4c6c819f0e31048e091856b32ea4f540e6922482372ec45d780bb9f6e2eb2043cb1726862c52038c7d300e1014645586c70f021ba4c6c88d516726494334825500a215c40cc871880e300742da813d00e21f5408d8c8480e31f5400e8087027a01c40fe80bb02fd07f60bf892527061f8c0fe8c5b284631aa05dc9250fc602ec1d983ab0b5a16444f88cc68333040450c4071803a01c4043813d0bba14cc128952704b606620fec33b03f9096e3c8879719350666a63825b117e06f40e08199244a48848a3842f2dd65b9c8ca425ba79623b475a42518b8e05fc49287e328f231ac65f8c6c82ff05fc363902725ba31720bfc673155e316a09ec08700e200742da87d504e609fc3ea827302fe1e9c09e8915256255749e5825b04a2093473e8cc3196105fe139817f122a4ac4aae93cb04a20bc412dcd5d204e357a128c2c311da3bb20bfd347279a0ec41d98ee91b4214ec67a413da79a0ecc1d58f05198224da043c01d04a201c42da85eb0faa097448e891b10a22324455817f1d463bdc77a825b1cf2322477b8ea304a2021c6d1813d0f4e058412f8e05036239d489c425f8dda4dec1968cf704be3bc41788d6101ae1b2c17a827d0cbe0b54788823507860db212fcbfb11a9096e3638abf157a11a42ee84972a4e3bc4374866916722354c6c87190ae6067a0bfc01d0faa01c412d817f04a2097448a93ab18de508c62f417f84a21f5412e891b1156229448e88c908d2177424b9527136626dc6518c6f194232746868ab702fe14443638b3931b21c64229819f84aa15c40cf425b84a21f5412e89152756065ca9f825a84bb0ecc9a387bb0762343c73b89f11b71096e12884690bba2a5c54c8ebf1d7a1b1c9a3891d1236245446488ab27565aac73295271d721ba43348b3911aa6494c6c8719085e05f412b819e810f0cec1d58e0480e300742f585b50faa021c12d827f04ba32146438c6318e201c49a3856b12362294455895f0fda4c74b3b83db183e197ca918c8084bb09743398e9f1d8e15ac12f81b11c0206548f8425fa6f60cec43e425d84fe097a12dc27304b60972139c15b02d219ca043c251010e3a8c7658ef71dea15ac3ca934712362294455895f0fda4c74b3b83db1b46197ca918eea810f09440438ca318fa31bc650952f268e19bc48d8c97114a22ac36f87ed179e00146144087832e021c3398ebd1dba15ac8f883b3151606c2043c251268e24549d5808684bf4d1c48a92b1204e4db4764425d8ce62f9463c425b82d201c4a638c6117ca31b2128c7770f023afa0b4c1970fcd021e0cb953f27aa3a6a00ec7d3003a16f4be38251003a021c2de81692f8e0f6c2f587d500d603840bc89152562096c035846109861b9c3df425b811e1efc494892511261f8c12d80e12735096e5bf8bad07f62e420b4d7c702d22efc128c5c104a105a65d88781171e0f6c0b48be882f31eec09c950282d367344af40e18d8e1b4c5c540878fa60074be385bd0bd609442f587d504b60074be385bd010e0f6c12f80d90eee03840b4891b122a22949588179098a09ccbdc85a1158105e6557825c82d34d1ca378c4881c31f540bc80e102d109cebe3846109f26394ce58d5484bf31346518c6f18fa22b4a53425d989e257c628425b810e4dec19d819a842b000410a425987560ecc6644233864a6292043c7d5010d04a6018803708ca242a081c7ab30fd021e00e81030bd608cc043812884a31e9cb3d4087b1ca0fbc04395e30f11092e09594a92cf6059a119d6e7071605e6c7295eb01160fba081c01d0b7a040c19d8cba82070004be38179042a0cec081421597a6390a107c1d7234104fe1d9813e83f72d3c58e83a5163505ce5b683a516ad056e3c88777257e62520a7d9ff25ad00763ea801c827f0eac5f74123a04e2efa08dcc871f6e3222067c19714ad02fe0ad914681274f1400081071e6d00762de8093023600745c580bf0fa62f9a05fc00116262eb43398137294e246c48a88a5256221c405f8bbb0542039200ec001019e046c04996e7026e00742de85eb0fa62fa45c78bb1162e04e46cf80e5123a246c5ee800511c6229431d887106962efc23895290aba1e3c67e8be307f267b2067c001003a024c08d85bd0bd604fc09b85bd029e039419d87bd0272033c48a81231779053e58a8b09160e3c4c09c411b8126007408d85bd0bd619ccb73816901ca0e2c09295eb31ba020c0b981fa81cb5b9c0a7814d2daa020c016852109f2039423e4169800219cc09b8c6b1892529c48d88a510e204fc63c41358dd24ffa08dc001012617ac2de813f0236007404985eb2dce04dc7f987d3041e0e2c09295eb2daa63740418169066e) (q (ReplayFast.packedGroup 6 0x1dc03c83750cb50fbe02b80551c5d0bbe55382ef00f201d41f796650b110fbe03a8073004e009402a8057035e11f4305820085df01d4039805b00aa0bbc1f782010c1217fc2628bb514950bbe17783ef804a01cc28142ef804a01cc0638075005601e410086090bfe0fbc6d741c78faa071a166c08106b1071e03a8073040215e49e782ef038e016c02a870108c213320e3c1c7059a15e40258027004a06b41d98d4b130110ae02d8057243a46549128801281d071e02582ef02920b344c9889900960bbc0a4857900b60154c298801038e45b2166c2ef059a15e4025805500ae38bc2d18f950a4213c4c2984d114da299c0f694c3085629a2290c073004a16d4281c0c709e305240e2c04b00aa015c5e880bf038a4eba177c7d50096015c17742d580aa015c5fe42cd8af21f44025807500e6009c012807700f213c45678573018e29940d693cf136a07b4166859f0a42425c16a80b513c10b363e884f1159e012c03a807700e601e44da81ed0af24f3c2b98a6500aa015c71785a31f2a29ec28182cc8ae71f4456f8a7b009613c4567857900ea01cc013802500aa01dc03c81ad279e26d422d81ed069a282406b90f30b3e43c2278c7d10af201d40398059004e009402a807700f206b49e789b513f629ec2b9941b065a2bac50480d700aa015ca018bfd0f4e167c2788ab08af3161c2bc805500ae11ea2bcc04b0756263a2b1c05b00ae49dc8d6853524fd13c602d805513b1134602a80571a2a20ec40044c7abbe2532252c1df285510ae2ee807500f2163427842cd89a24882025c93300aa015c02582cd1a2a20ec7b3404b80ea01cc76a842b00961f5c499805500ae11ec9e7842b12fa012c4b785c30be217d42e0895312ea14c44ad9027124e22cc4aa85150ad6126c0f09108859b0f14522404b885625f43ea804b00ea01cc013802500aa015c499820108fa06b46778465077a3452025c579009601d403982cd12ba12944ad85c10401129602581e7085625f4252896129862552252c5f900950b36215897d0f2e531c4aa404b9266016c02c804b0ac6259a025c05500ae11ec3ea842b12fa4f2c49287e31252226c42886f1004e009402a81ad279e02b42cf804b099e0b344a98521069a119406b83bd098e1294350873505b2190488742cd95be0b322bcc9670ae7016c02c85638dfa56f2215c07700f210ac4a5807500e6015c4a083a5128910ae19687a128051036376998685234b2c0d581a908c217343db87010db202ec1a886e5052210342158e4b1e9915863c8966f2d4513beab3938d04da1e8c383993f2b2627f4124851d0b02340a214d567271a09b4278816309de10a2064c10f01911546c7194e48a9f233448380d525c90a163718285017514e632f992089ef1fc427b44c78dee035c26343538f6a1c341f88283125a0d4cc73410382062fc2298cc471a622232293c0a706a5149608281a28a431a640254513a3a2071c0e49139211a5b9c12d847c88c7173c76c424d961a2b0a124d3a308c505963d393d9049a4a943848249051e10444fa89ef02ca55c21bac3750f4a1a3227fc16d2b8513ee15a89cd1b6e201a0ecd7b903b25e5217fc2ff33bd13e641e90d281df03dc07790f289d305f445d44c984fa0bd479141fb996207ea235c78109d107962f981e5099102be211846b111602ba221c5ed088513ce00289df265113c602b944089d311446cd44c9974e1f846f1937b0766337a263c4a311362bba25dc7a1338112e6364990c896f03c407f84a2896715a40da44adaaea5f3449344a98f2224bcb514495803a183a241cb81092a33341d5848283d707ac068449587662e02241d37b1b8111c609b8ee288cf0edc1de8b7a836b23143f288b527aa178c2f081b5276d119659b83a9074a2c6459a845f94560344b73845288b31f4c22c8b3f169a2cdc3ea8b4926da24a41d483a511b62c6459a893730f2085c5a293810cde2d2a22cd6392d262bf459b83bb08b22d042108b3c88b32cdc150845888bb0c94a3e4459874a2cd2229c3850829112eade868a841728841058414889301ac5df879517d10a261448f86803f38e400f401381ea126c00944478eee5a3a221c5e9003910b62ac84c50e0e6862185cb432ffa0c2a215c9b11a7e00e2214c707298a59e4209874b0a3a26c219ec33d123510863759a00883b57ec5e242b98cbe19a415c441b9b7e37342b58dc080c3065c0304419814a613200ec6010039102ecd988f0880b4d0496b4401977a2e345d7886f173d094e1de87c6800300041294211800208421ffc00127e9045e000811687fb000422443f780023e5a1f2c00110650f86000880c87af000466843c180022b5a1d6c00108b9060e0008182874f000420c43a38002383a0fbc00103ed0e1e00097bc870700044c3437f8002351a1b8c00115350da60008a6a86c30004279435f800228921aec0010d050d6e00084e886a700043614351800225fa1a6c0011ad10d2e00098b4867f0004af4432b80022652150c001054102060008080864300044ff431f800211c218ac00106410c0e000933e86030004cd542fd8002612a175c00130710b5e000930885ab000449042c980020d42162c00130850b0e000884e857b000449d42b780025e92152c0012f210a7e000978a84ff0004af9427b80025eba139c0010971097e000856284bb) (ReplayFast.packedGroup 6 0x34ba202c4050faa3492209d511194d101620287d11a5d10166968791080a348ca638d1e880b34b43c88413124e249445587e31a3e34b43bb8d6b285e546c693865f194e544420244139a5a2abc68e8a2315cd1046654936c880b3e8c23241c78356071a1fdc50f0c261e6c47f43df94721ec43be8b548477079427b823a82c7058c004404b8096484a1d3c27f141d0e5e192800531465f241c342cd8f4e0e9a147c38519860dac3d398a2829f0a3c19d814e851f36341d88b7e829f36fc1d58b7e828305042f38de082830cec6c9937b075e337209cd8d1123903863d08cc2811f104c2e384ef08521572039c2cd0ace01cc3ea87d317d22f9c04786c72cca2ce45f184ef0a81023e3ea8073011e1ee416685670bba2fa45f3897712f62e3c36394a7167224745f1889311921e8c27780811742134c1fd990d275a113423783df0cf203e430385f10c16141490f880322dd01ce3ea808f051e0864b3285c102720b342c0857f0ace01cc2fe92ce80e703843c8877b028201cc2028b9c8283241c48287e32562529c96b8b7c80e71e443bd87ad0cd201cc5cd814f171101ce3bd87910f5a197c3d1814108ca01cca5987092c4610ac2088a7d035200e20a0c7910282558a147c28f02721e44166877b011e1ee42b38bc7072e1ec43d683770cd22f143d1808118aa2d649bd8421875e2c9a1cbcbc71f7a2412147c2cd297604e61668533043204e4b328bc90faa19cca638cdb08421e5c1de8a1c82730864166808f171a529c48a92b1065a55749e5846511fa2f82047c561072e1f54277808f0ce62de45cf86c7074a32f415092dd1791023e16687d5072e13bc2b0808f051e39f43e9856702721e443c08991298e408c5b78bc706ee0e946f88b5908ba2f0a09cc5610f220a3c1cb8e7d08b21f5416685330432558c49287e3294e04e4c9c4561872e1f543e984ef059a2dec5f386c70a820a841d28b648a832e844c28bca851f1f4c1478e5489930ea4599428f8faa2b741cb84ef059a15842bf8581051e11643e987a30d8e07ec15080d10432264404089852aba1ac459384c912510a3e03992a511fa58842a084110eba1dac14783208ac32c841d48b6889df171c27743978faa0e5a281c12b00710e5e2818be11cda0b343e982a117d20e5c5e44503859a1dec2818bdf16ee1e4c3e98be70ac203849c88573877608622b0c7d317ce5994a638bc68a07159c2818b391871140e16685030fa62f8c3c88561298e2f122b0c2a1074a2d7a281c56716710b3616687d317610b365d787910ace140c3bb8561164615cc3d687b106ee1f545d68669075e260c5d58b55064a1ee43d182cc8ae7241495883af07521d4c5aa84a716d515865d785030ace35b43bb8df10ac214865d4865f2a222d541d2937b16d5140e10c83bd077611949ad8b6a89df104c27742919e92480c07c909884971ad43568109024508ce125842a84330a4458b8503122a4ac410c8b13204e2c5210cc291162e086423286f90a0624549588efd162908662b98b112bf615cc588852115f6140c48d88ab123a236c1488b170cbe1a0458a8b0f0eee1e4410c823315fd15ce1488b172cda140a2b1c25b09f51486281891525620a4458b93cb16224dec58085211cfa1192290c6f90e2914262f585058c0218142fe84948083286c02045038a0a2bfc1d283af0a062c02282c50530f22bec1d4833b1601141658786cd27362c1a281d37b15f50a46148937b03d62bec1d78afe85232c043e88b1305222c1a27cc66f0d9d13ce0028325063d0f563bb83d48967160c7c2429185221f4c12642918f4221cc48a891f27560a44582846d28462c2458582a1158d0a46bc697c10ba22c245858b150f2a12ca012c02505210596012816489e3009427944d1804a262224ac0250929110e012844285130094144401d804a0072266c0250ce904a60128128898b009445144a5804a3e821b8c02506e111ce01286e486430094190442b804a27ca1f7c02513ed0fae01283ea86eb009440d430b804a27b2184c02513d10bbe01289de85ab009431b400d804a00320e3c025139507160129792835b00944e34149804a271209ac025138501e601289be80eb00944de4073804a0c2202dc02513550166012899e80af00944854039804a00e202ac27f077d012e93f85df24f500ae2b68795036900a63748669026a5a2438c4027946e23d2012c02500960ecc4c083ab26f6263a012c07500e6009c100802500aa015c23d93cf0b3e0b52013c0250bd60b542fc8025804a009c7a2807500e6015402b820108fa05241f79853038900960138f4500b601cc012830b018e052430681c4804f01cc03c81c7004e142403a804b0402016c02b82ef0aba10ac0f68a9d00b229b2013c02900f2071c03985050056016452580250096031c177802700aa015c01f856306ea461c84181ad016a4dec4e4437585de016c02a81df304d0166177805b00aa015c94984f90a6a445c0ef8562805701e40e380730052141402d805705de157402a8a4f14d22aa427c84d3094a446a014c05700aa00940138029035e00ac02c8077a30e438c0ef8d7e80b3012c0cb8195147500ae012802708e600a6a2b87710ec6557c0138025035a16d41f780730eb6052422d81c7005200ac03b807900b21a3430683c529b6603c1ac8ce680b3071c02d805900ae))))) (q (q (q (ReplayFast.packedGroup 6 0x10ce1e28a5886db100414784328387070c1b6443394b25bbc200441d8ec609ea208c1c32165100620081c1038641e2200d1370396422a1f1c5f723e50f7615296fc87a3095c102834103f223721b6d081213e422c853881d21490d6e0c1835b055204f2009c42300250cd6bdc97950dc611dc15482a5053e5bf214dd785108e2532115d76304bd03f668a825b215101f60f5804480e301f411586c900e215045d8407186da03f411592ef17920a6c232833500e2197c334841c853708ac07e836d25de2f2414d833591e61f8ca53814085374bbc1e880710d462f0c32f8b272a224dec5ac83a516dd08ae07e836d066a08ac14d83dd1252249446487e307a201c4a53852087bb1e4437687be85372abc494892511921f8ca538b23075e3cfc35184a716a908ae19a871300fa03f422686ed06da1b242348baf0802529c57681450fae247448a8bdb0cbe224c44d88c9256260dc237871d07b601cc1158b3105361b5c3a392d684571bb4b4c822b17a50cd603e8bb101fa1bb4389807d06da529c48e844d1136051410c84a301ae0cd4232422b87f2127203ec07d08d214242df41458d920514a53407d8fa601f407e8baf294e24549d585f308da508c5e48c35177901f607e836d00fa1dec3e9823d0fe2522203ec77717b251bc5d5891d0f3a1c1403e41b9abf62d7a07ecb9f06da11a4389822b0a022e5ca7c8915123e4eac3f281b9328e17942f080fd03ce159c5ca85bb0432113c2ca81d11f3506e65cf836d17b22e6c0dc9685174106e65cf81b929f108ae5cf87d317421e443bb836d0d920f745b4841108ca0f8ccc288f511561ebc1d2837716a60ea45108325146e2c841158b9888232e7c1b683a907720e9459095b516a661e45cc43e38cbe19a4afd8b9a87bb4dec590833b075e2d4a07ec951129e2e4c2e085cf172e2e8410c80fd2562026c9e5955d07762e6c23282f116d10db6269836d174211a43e98a4686db134c1b684d303722e7a1b6d4a717210cd632f95fb19f9033e5ee80cf17950c060da891e85330cd45dd80270fa22efa0b9c6f908c9009e4338027177605cc5b68bbd053211941dc8753124a1f8c1d28b5730f24f345db429986020db20b9cb6d0e5a009c5dd848302e619342324173977a2db41dc8173176e1dfc3a98299124905ce5b683a9074a2c94c3c8b56804f05cc5b680270e590db63c88bb3298e2e8a19acb6d066a2efc1d281eb16ad0cd61d483a5164a009c5ab4323876e11440d085990e9a1d043a3874f0d3d0b16362892e804f2ef43de8449064a61e45db86c5058a19bc01342c58d8e0cdc37587bd12ae25645de84490cde24dc038871b042e04046b187f7085e244a07ecfb709ba1b2437588cb11e224542f085e50e3a1c64a53843302f603f4131857a850f180c00e40cf8b1e0a1c16280cf03620c8c02285b923e50c8e3ea83dc858b3f54143c3350d9a0db41ee861d0f0a0c8c162828707c50b163dc8511058a243c5d043e382aa0cd61ee861d0b1e32d43ea85b9008a0a1c498833506661ea444c43dd87c60f749bd8e6087c70f741d8815487bb36e45b28c2906da5504462891f10e50db61ee8d98864710441b683e30a220c8c3c3845d1186230446d88a52afa0d1c297445da6020db222cccb502a910162e3840488230f74191440589de59e21eec3b117610db619183b1171d0c8e6cc94e11b1d07d61b594a906d9073e3e981f5039e37bc3cf870d0d361f442f98dd31c161ddc1ee99ee839f1f440fa8323039e13742028df729f2247c3f293dd16d910163cf8411039e1374191869b080a376c701844d146a2de2202c79f0d36073c26e83230e1a53e448e891f07ba1f949ee8b68839f0c8c0fa87d308d20b046fa8a41147a1a6cce18673004614046ec8e010eee53e4574946915ca24542ba8577112e233448393ab0bca5aac0f381f1032612fc0e881cf341e30dca1d92590de60b74b048c38864730ec19199c3080910462e7951c880b07d4618432383ea30c4619869b187a30b457288f308b907d63e981f50be607d43e8867309ba30f45bc89171c2a0964370835283eb1f443e9946d0646093461d8c330ada11640fa43238fa651b43868323080a10445b88b7716de15b422cc5d11672104eb428c3888231e543bb86d328de247448f88e311921f947118e0b1bf617442309685005230e2202c7d308090c8e3bb87d30e1a11a424b844d1fb2008c705832318721e7403e99ee880b07d46e943dd8d92232403e84bd321907d6a7c891f0fca11a42b685dd0bc21f4401141f388ca104c2088d251a5a1ddc22c8337080a34842b6879513d6279c2f185e103e607d4282891b11561ec41ee82651c31141620881e71a5a1ddc22c840529f24d1c9e683b31a3634ac6938ca707fa0c4ccdf969f0989104e2088d251a5a1ddc22c84051a42233c46688ab0fc60f749e683b30cbe104c69344599a260ec423244299cf630e2208c4110faa34aa208c40508ca34842088428880b14cc69684051a561b1c22c8d251a3e4e6c157891b122a22ac95885051a5e1e445578539285d141669684051a56347c22c8d25055e30e42b7877709ee682c68e44f78ba6092222ec777112a08e47ed8ec488b3347c2028d2b08521bac69687910eee531c69196650b82146468d94a7123a246c48a88e311564ac496b87a71a3a23844e044298fa6) (ReplayFast.packedGroup 6 0x19c14b801901de43cc84c80f32406052415691f90312090c90498710c3a07e4110427385be0432121c019043743cc07983c324050066101801905220274b8b9226818f04f4063401984063f4410d86e300320a94b5380a78346489a00cc20302920a5c14180a72ec60a9c023849723f248740c4801884373f44101873902920a5c5388243092e12d4255921d069647e40c4821b0506006600c806500ce0e241be9208843729c413b97e90549080e03292211e320eb407d909904060b0416e91fd04360ab48fc83a324120d0414d421b875a488407d97952131080e78c827701da080c39b831a84073c641e1922101f642641d696fd1e320aa47e882b104e6487415691f9052e125c032806724120d041be801980d2019c42f8861110e20e410d95ab040600648fe84030c7e389a0c4c3470682451c0c49208876b03cc87982f30522027478c83b52fe248621dad1fd01e643cc1798291076a0f5c14b979487af48ac2639864876b47f41639212875b3c5491080f521e50e8e1e18f18873f0ddc238439b85420a62072d6ef01c90e0e2ac878b0fbd0dee61d80d71bb10db60f691d0837f06fc11e4113aa121f541b68113299a25e4113436d870a52721abc21908ca4b242334329876232f217dc04504310946b3285c304a10a2e48d89272579094623087b70b6a1b7caaf945725561fa427584913136027c09983ed04a20fac98c828b2e690b5645388a52562246c95e420b86b2315419481310db2082a159cee301a90a563d395b106dd092e19982b284270a0c15d86a909f507a61a183472475049e6d396d30ce5040e28487d681774c34a428127073500ee1998f3a80371f540f283c70faa0ff4189801b000e1cec57c8f8504965ed452c401b8076006c1e3835f0f1100ee18c83132996632401d83c706be1f5439283d70499006e01d801b0626066a00dc01b31460bea00dc3c706be006c2848f2c80370f1cbda801d27ee0f1cbda801d024a00ec186831307861c9439b873105fa066c05d832726520d5c00d82d50b7d02ee17e82130ca202ea01dc3c706be0c341b6985506f65b9cbda81e90626615c2848383066e040c0f68c8d213200ec1e187370e7661fc5f88c650529040e1e381e90be60f1c1e1873702050e0e1b6837b2dce049498683170e4a1cc4060820a86f70db41e3831306be615c1e3878886db0f1c1af80dd0a120c3418c80e3278a029c38085bf05ae16e21afc44307f90d6e1d280d4864754141da42ff824a0d144cb42ed882247ba131d59b235104d609a82bc836b0c8c232409987522de2008c09902f60042015c02b123d05ce2b681b481ab03545ac817316a60a1c5b28cbd1eda2d520dcc7d5047905ce06a8b59050e2d940dc8cbd1dfa2f945ab8173050e2d949e593a316bd06e649280d516b251e45aa40d585da098c11e8cbd0eee0a1c5b287910366125c49f894305fe2d5c2b694bd0bc2178c06a93cb0f7e1a4422386f90cbe06e206ac777124e035449242ff85da098c11e8cbd0eee0a1c5b287910366125c49f894314462d7c37882ff27964bd4a5e8927124a178c06ac8ab0fc653e406a42ff84c608f465e856f16a90bb665e8777050e3e945b2426384c606cc5aa8cbd0eee0a1c5b2893f128616d45a894a7123a246c47188ab0faa2d843a88b570a3210145af8b39324a2f64a3d857109be2862131c2630faa2d82131c1b316aa4b3c5ab82870ea22d920d9cb5305da2d5c0d99665047a0a1c5b28cbd155e098c5aa41b3997a0a1c5b28b530f2206cc5a894a716a90bb65a982ed16aa0a1c5b28cbd155e15ac49388b3081e39ec5af42ed850e2d945a98b6100e22d44176966516ae4b6c49287e3197e32f2176cb6116a608f45aa84d9050e2d9449c8cbc850f2d541438b570fa61f4411e8b61197a11b44398b53055e246c38583f516bd0a1ebe08b530fa61f4411e8b61197a1ddc5aa87f13415098e49287e327361a543c08927115624a444d85dd0dee24fc4a187910fe2361449c942f07be218c25b84d51fad06e60dc846484ab147c1ec424b8e620eb2105c9990745071e0018f06829713040a541778eb61072086c10d06b503c602d81c6809b03c4026414382ee050a0edc6bd049507360e684fe83871dc426641a38bf60a1a0c1c7931451052e083838281f30d7c0c140c186664d6c06040df90f62fa2066d169039642a2030c0cd00c2065470140b587e60862057c0031f5a10d43dc8f570d7a1ac41e3902f20160bb40ee82cb0726301a001c003015e3eb412d40af80065e5497480af04b61d7c8178f913042076c1f940af8006096c0e096e71eed00d649b838513c5000e0e1840114b202bc0c38003005a0a3c0a540038386037c8ec840114b202bc8ea91e3058e5b9c8c28255211603e408281a333be125c00191eb2c325b9c8c2803502de0f148ee4035806a013c01d8fad016a0dec217842323ea47bc8f485490101000e24b86090962000c8f740b581f21774027803b290e02d4c6183e323d5037e1e38a58815f04140c396e7015e0b74071802f005a114c0a540af820a068c84580df00765b9c8c28105030e068c8ec80f90c1a47ac2ee804f02e210bc1058a1f073e10ec8f391e90a6a02bc24b82fe841747ac8ec91f51e1a098c1bd94150582125caca4003800647a20e1c40114b25b9cb77833708660db40e182dd0415)) (q (ReplayFast.packedGroup 6 0x5e0f48f08802b14248f940138b82172406480130362005400b85c1002606c44cc81930192046a00bcc87033a322200ac5c1002606c44cc81930192171c08d8c528027005c06485f50bf217c42e485c7088617042ee800321e2487c91191cf085e004c8c985552436126c00a8c528027005c2fc84430bea487c2f89223085e000c87880f5239e02bc06485330bba05c4009811f0e92486c2be88190aa6153476d82c9240e1eac1b9922923ee06641e0814c802f03242fc85f1088614cc2ee81bd038e3b6c8f796e702f646140ae804c8027004c00b80428193110c0d180c90005068e06485f9088617040f181a32dce07e2064c5c103624d6c06441f783c65b9c76d40c98bf2171c22185c1019207dc0d1c1fd17fa5b9c0d141fda1e2078c87096e71f3907de22185c7019217e40fb96e717f907de2e38443019217e42e081f903ee2ff20fccd8b14b507de7958db2815f266405741d98e4a1cc417e41cf8006078a0d1cf2b1491005607a849b2f3e227c62f8805002a139a0cecaaf07660ec44928bf9183e1f8c29d93cd1901046e2e485c7117e06749b987e72796231448f83b107664f340e7811b18322abc194411b800a0c9c08d81a2839f171c62b8aaf1929068e29d8bff2c7630020cecc5f08a21654462891f07620ecc9e68c29180a14ec64b41898a2e1ddc3ca856d268e22f41804149a68e2474464889b0d8e136448786970d3904f65be80711739014e3c98a38809f014c027853e8277103c214410d834219ec48a93470e861d14aa9859280cb01948c590e903be481207cc19706d903be375840b0e310236b3585c1018a023202bc07117190036006805f0b5500b6019802d04fe015a073c3b10431036606c937b0676300c06dc3af1979036606c82188193520c00140c784de3b7a062c771065e04c418540a7807201d4620409da236177c88f408d8f4e0c7a03bc1cf03e500fe01f807680d34974033d0ff03ae480a032cc9903a6083a02ed8a301a1011e01e816b290d00660538019075a3f4412d4019818e0314046806523fa029c00c80ed1fa2011c35286b507ba43cc079920304d20ab402e98852646093c9a980da80bb029c06280470d4a3f4406386b507ba43cc0799203055a47e403291fd0d660a5c00c922b00d2019c234847f2432187c02e8221108221e41f383cb079a487421b8ed1308d01761a083c32411011e06380c5052e01948fe80a7003248ac034806701da3f44086920301e643cc04e97b9008e039cbf88469090a11dc142921d092e486407c83cd23f2655c02e861f1106222441f8403044218fc1a098bd2411031e062806523fa029c7e88283018e43cc07982732405031e172813d2f710316046806523fa029c7e880c521e603cc901826904e6282a062d795014d023603291fd014e03b47e8873b240603cc879809d011a03240fb8d7c811b1cec90180f321e601948fe80a71fa25ee423b84ed03fa5bf2032c06521e602341679212811b031403290f301e6480c05380ed018e023415687dc811b031c062806521e603cc90180a7003248ac07691f9129a211441c808d2432187cc329769052e0cdc18d886906f24592046d1f9129a212c43a88451072031c03290f301e6480c053847f011a03b40538a0d092e10f423f91f900ca43cc0799203003201a47e880ef26464874546853d080503be1ae83e5052e5ea430e821c818f019487980f30e76480a062c06521e603cc90180a71fa2031c3998727060e0adc06240c78276482407782c1099e019c07680c70e1e09043f9885f029248944d08d3a829300641c0922a8277019410d40fb83460aaa077c065003218fc5468437018e12bc20b803121e603cc9018305018b029c07680c4818f019487980f32406029c7e8810c80cb019400c8a8d014e027431e4065814e027411a801900ca3f44077813b2412031cb7e80470956196407d920302920a5c1bf83d123f10526b7e84ab013a011c0ce92af05f20bdc65640c781de029c04e80ed1fa2031c07780a71fa21afc0ec413b9fa2029c19a920301de08d409d847f027a5cd400c814904e232420a4c019076a47e209dc0ed2d52029a07dc0a71fa20cd2077c0a71fa21a9435a84b507ba1c0c06dc0db0556489a06dc4cf3259029e84c80fb2442029c0a487d70032426407780fb2442036c0a48e37027647f454688c72d061e84a8e841923a24ba49098393187104ee84c80ef01f648840a48e370522006407687d705ba09a4cbf976a81b7426407d922105221cec84c80ef01b603ec91084ab0a0211d491340dba13203ec91080ef052200640768fd101b604ec0c4831b14be27440318e3704ea09bcaff91fd243a48248fc8497151a081400c922b00d2019c11f884b0fe621d442f8407070214cc2c59224831313b4115413b81b6426407d9221052204ec0a4c291213203ec39d922081b7426407d922101de0a4400c922b00d2019c0768fd105ba0b6c14f91fd04be38dc90e8a8d02920f842858ab3092e489490c80db2f320f3430e8889111e210c42e83e90fe219f20a4d09901f64884240922680333f441018445003205240c49099052203bcc24873904ee5a9c39082e105b612ac9ae868e831300647e8820302920624c2496a70e1e04320c4c0190312480a0fbc09d05ca0b8c0fb418981e65e548794149814e080a00cc20300ca) (q (ReplayFast.packedGroup 6 0x146028807782022dda028c07716e61b34189805080ef1e445b594c716de1ddc3718297031a01dc5b4828b0f6e22accee942f0532197c2e682c31e8501de2ee87f10f221ddc5579425124e0b54455863520522804431811d06860c8a028c5dd16d61fc43c8939b088e245432f92b11e862abc5b440278f22009c06a80d1026e0c943638051000a0ea40d38b23124e24bca63807f164e1b7c296839a80e31e9400287b704f5014601380d500a201c409d83a9163e24dcc3c821703162e1a028c6c7004e035438980770752014414c8179123a246c46d88a511560234591814f126e61e410b84f917510236192817c80a301dc363802701aa00143898179122a4ac40288325011a2ec40d3c0db1dc23a84232408d86c21a6c10c8141021a1192028c02701aa0c9403b86c70e2605e448a92b1123a232446d891b004e02340ed81e301b6069c4bb805083c710143eb41db804e0234452877701aa14343b48763324e014418a8217034e559c32f9381204e332c0e3d87917b9069e06d8be2811b07ac06a40778d8e009c06a8005064a2d9c5b594a71b3e247448d8b7311922294455817d05320ae4046832b00ee15443658b1c82fb21c450b98c0811b2dec3c886eb115625244a387770572111c9b4998513461eba013c3a5004e30e40468e6102031e441ca8b6a811b1c140468b6902021f4c10c823d2a1e526c5b7410196d20a6407480ef8fa608f2074c46d16d502363e984f705321e7438286451236675c5b54027874a009c3e9808c804f0e9419b8e61004e2daa046c2af16d5009e38980d5074a06343c986690c261df43de87d7020603bc19c93e5004e023407440ef8cd237fa06dc7910e261b1c06d80ef071e0e940d380d530f20c940938a3717ad03be49385732d45036e363877708aa19a436386eb0f221ddc4429351115664ccc8b85371ebe649412b842502fa0ddc06d8573075203bc1d283d1020203549c08a19064a24d4a3e896281b719a436387910ae6199204bc5d1272d023e9bd809919ca026459886c7195e4e6c3c089152562036404b85f30fa634441de93a126da4e4466c819d011e342a04bc6c72736247c3f289152562557404b8d11033a5f046ad8cd881330a5c06d833b04b202620cec19d177906d609a85230b0d068e3d08eb0833f1424c8f419d9f5e06741d98cec833b53341944199875630e411c8c2c83270eac10c418385260bbc1f7878c82e315b406c416582e2520c1d0415b8542067c2ed40df8d9a2fa43eb937b16f6037c3c9844917c60a840478ea117962e840da821881bf2f9c0b284650c3a037c5f483370d9a1dfc4bd89771d4224dc1928be3042e28dc374815a82cb187406f8be9066e1b343bf897b12ee1bbc49b8325042e28dc0adcd630fee188c47a817d085e379a09dc1991b9e05946e58dcd1856056c241813b032630e40c186811b8e18440a787a50f22143c98e93e5095a241418e83bd115e38840f941938332373c9e5892711564c740a741838332373c0b281831b9504ee0cc8dcf1856056c24181651b96373432f813b1872060e3d295fb03e60ef4256814e827705946e5813b0332373c0ad84831b9a1ddc3c88a2d14624f2c49388ab0faa37142b68193030653020c9cdc50332373c61593cb12561f949ee8b668277056c24181991b9e373496d8927116605946e5814f083604ea0adc15b0542064c6bc415b9b8637340cc8dcf16ce056c6154165829e06646e781650ea2120a0b2c7810332373c9a389152562247446486eb0d8e30acaae93cb02ca07ca0ccc1991b9a06742418c2b0346370c3e881891b95068e0ce8483097636f40a7846d034506766e6819d03471f446e5419d8fa61ddc0ce8dc318563714a3097c11b7906766e687d11b961ddc9a3891b1156247447185cf0a321e7cce181f30dde238420941998fa637120c9c3b116cd05960b28c3880471f4c0f287d308c2116c0118c2f185a30ac3c094890fe20362011c46108b6008c0a78dd100ee28146f540238fa61c4c394846108b6008c439891d123e226c3f285e10bca4b943f881930b9e37da0c9c46108b64a6c2d18ddb1b9a34dc376943a82f73ec42894171851a533a0aec0b32dce34520a6d08303be41b2091c1b1077e049462a411b811e0922075d0eb220e177c88440bd9db60e9c6d940a995820862017c38b2dce034479080dd04b600bc3d086872a265e3479789cd03f500be2c381fb1e42037412d838b2dce2b0401780d501521ab435a828302460bac04183c906c602f41d2818c815339cc0fd8f2101ba096c1c596e7158200bcd0885ad01d6041c18280e315020d5c054811b096a1f5c24a80733171046e17981fb151e5e6cb1a8e6c81d707ecd0885ad1ce603541e4821305760ad44e6837706ce0d941ab86e105a639b4093877d09b502f635686b50d7e0a0c0ed82eb09860f2412e8367070d00be06e95d90b0e00bc05e83c9070a07ec6cb9a10817b0c349e2402f805e02f4182858707165b9c06881fa805f161c1c580dd1e4200bc1e4838503f502f606e95d90716519c46c87d70a12125452c8072805f57646cb811b017a1b84017830505d20d941e4402fabb203ac9e2802f07920ad41c296b28237576479789cc81eb061c28d95591b2100d6111805d070a105406882070a3600d2064c8d929060e2a026c0dd141e1e22021c04501a9) (ReplayFast.packedGroup 6 0x1f344e6802100620c4435986a50fa6012421c8565030a002406f97c10fa65b9c2df8db300b101263e981e50f3e1f34be0968532f2012423c93310371008605b87b5012a1e7c3e689cd00420c3c3c6827f017e021c19295ec817f1dc428c94db036d02deb4280950f3e1f3438689cd07860c3c01086b3044a02dc74b8075061e0c4400488fb286a140c2b240b780ea1e7c04a855f32f204ac01c840902c50256cdf8095005e63540c98c3a812b00bc343870d0e1602dc04a8377005e0404b4280d90fa60934363891d1192665448d88ab0eee13843348c77182221fc0a48c82816f00bc36387d3049a0f24179870b0202103447987e3012b4d1c3bb80d881271c2c1c14091807662f2031c333003609a44c6837111d24b2202cc7d3037e141a024c01b078e3e142ad811508f1006e3ea873b03ca006c10c830d08ca0c4c1e38059009266fc0178f85009616e4233833b0129012602496e70122018c2dc40918626006c1e383c30fa20acc77184c50f4e031c00b40638f6e0124b73805900360864186846506260c5c1e385bf0b3e1b6c04986f504761f442ab83c30e4a0b5c2c3846700c6237c5434049803608641868319078e024464585b90b7e012423d87b70db6149c071409180b2079400d8219061a119418b83c71f360f0c3e8818a80b3006c10c830d078e160c02c8547012216e45fe98551cb502462a285470fa2006c10c830d08ca0c4c18b87b70b9a020402483c300761c94105818b30e6018a02cc01b03ca0864189830d062e0c641e3802f15f25ed4c2a81d900760f0c392820b01aa61cc04880170256061456685b90b7e00e402c818c815304ac0998b2b06d62204b26409588b20ef4025859f1f350246c3f8343017d0216a7f8c3a80c72b441aa80d480673ea4b52402da74e53c401981812dce08040e28105005a4a0c800912323e6077410c4033a74e00b401982471aee018c329929c80c75a14be0879f334500ce0168033005a000c1e283c7048e1f5c031851b021623dc76b808522ce07048f140859dc601ea031c0031ed60bb414a8652806735dc10c402d9e5a16e4215802701a61d6c3b487630b7e116c0168129078e018c0858033053a32c2031cf2d0b72034c3ad87690ec60da42df845b2b8e069a019c2891d050066069876904b63cb41c598a30375003e0078019005e520cb4197351022041c9bd808507924b2419d8a8708b2051c3c4882909e900662c38811020e5cd4084808529060f241bb937b25924e5c19d92c70d5a2a1c2718beb180a2fb460186f90f061e445a387bf0cbe249c39e88ab0fae1ec42b38494801f071c019802f2e6a003c00c92132132474456c9195012a0e4c08f826b1046209440b87f913165cb49048297070a08a2007d735005e02a400790110431003eb9a800f211a42a40e68393037a047c40a82bf104203b40d2809101c5003e0b681c901ee289c995882d105e204c3fa8157001e02dc14b82a30452476c147822700c500ce0e397352906684c09280330f12009a019c33100661e9c08d820c838f5cd4d0e802f2dce02a2081c7130205070e23d944917f9052e1788be08127052c04941b9891a16fa0d3c5b30386608a0c6d9a504a9062e060846682df072c896416b82de05ac8b041899aa635bc69e83fb1a9105e617792c8828f02ec0fd41278f4a195204ccbe911224dec04c8d1080bf017c181411d843201f603e86868203040419d8c1926f60ebc5f94101832630b201bc6bf006600dc1a4862f028d03a607480ef8dd603643bb8791268903a606c879105423214a638c6a81bf10fc667408da7061f8c9ce933c804f009c14c4049878e0d3a014ce550e26037a013c0290092009c299808d0faa00d4739408d809200a4013808d01bf037c0e3408d809239cc014c029004e117c03fc35b004500d601a8936805301fc0138283060a1e6402480231cfa023411e80e90faa1c3c17482350f860e9449480d511b6546449b8127042e4e0401440e980460124013807f011a08f473e8305074a0354a8c838519e2049c34283c90bf24a12046c5330bba0e9406a8937006a1f5a03fc573004501461d48b30804f008c028807f011a2cbc0138b30811b0ea4011407f8faa01de2998049089208ec02881fb01a204dc79f850f0f020b5429540519caa012601181eb06b500a65ee87c517ad008e0118b79005201dc5bd4023804606e2014c0ef004701445bd821f00a22dec03f802309762dba011c02316f201fc0288b7b04321b1c04685dd268e24740148189053100a646488e30e16174c27b8c390f2600a2011cb7900fe01445bd85dd0046115c5b78b670092137414c8bd909ee30e203fc07f16f102363c08b6a80ff2da43bb807f16de0864a30808d16ed01fe03f8299011a03a45bb408d80a21f445bd407f8eee01445bd85dd16d61fc4d058b770dfe526a028cb6b0f020234a638b6f00fe0a6411b850f0ad252f416a92e505162ddc29484cf11660f6c97b83f9020204ec36d845b00a2123c58e97952a36663448a980b16d104065b5807f053202343c0828b11664e64a6186d32a62075410c407f96f22dac3c0807f16d21894557813b124a01443f1951b163901fe03f8b6b011a531c5b785190f6e17740c687010b9a4b2c96785bf0db63d0417e832080ff01fc046c79116f101460288b7880ff2dac3c08eaf16ed)))) (q (q (ReplayFast.packedGroup 6 0x197c08d811f08a2225425185953416012c1fc801132fe066208fcc1f19063a84606411b85ea052460f8bf92a22320205ac11f006602d402d811b0202093411c80d8823f0cdc17d968482370cdc17d9682822b1ddca8d891b114a22ac295839f0f6103be0c980ee81eb0ea45fa40ef81de017c19b824d01ea30bc150878118621e642b4850f05160b542958c3d116622ac9cc8a39159250ba07ac33b00bd02ae96785cd004a02ac2df409981325442077c05f049a0cec0c98c3301a230f4077934317ca006c2868c31059a1ac435e8219027e02bc07a85bb022a0fda05ac3a51871017e05a821926f6066a00bc713002d008602f802080131c4c00440e98e2603a201ac035004103d607a80208227044c010411586be0082012c0250041006e00d8020821308440104107844e008207dc71301f504161fe802081ef23dc01040edb01a0082075d98d0041039e65b802081c71c4c39440dfa7d20082069cf43004103263898a5e818f0d3401040c38e26128205fd9bb004102dec4e80208157305401040a3b0b20082037c71300dd0276389868c81331a0401040978e06008204ac7010041023e37f8020811b1bf401040858dba008203ec6db004101de36c802080c71c4c388405b8fa2008202ac7d5004100ce3e880178b0e1e843e9935b002e1194a8987b9008a001409a8054802f544c00b83330b0e01f402d81a9035600e428f80970fa600cc1e182c130aa01dc1e3804508c6167c10c823d11de035c09e8063106901f61c6801707863c9203bc7a10346161c09a812280572e14061401780564dec3e994f12a26161c19983c50fa6620c62a8045045a0354645801680b31364025c08d274900ae3d0802b2699010e02582cb013a43ca015c05906661e843ed802b0582010cb4298bd1771010e3e587d30239007e00f81d503ae0b1c862402b8056544c23d8c8b17f900ae010804305ea1f4c16087a100ee023c2c387a10f72520c2e885d32b1604c4099827f29b60af43ba8045047a2c9c592802b268d01de1c5978d2905010e3e982c10f4201dc0218085012a132c12294830ba2174cac58ed9026204cc15e804500f902563e98086810b010c3e98085010f53c41e280c0810b010c03b82c10f423b0c622967f2905010e03b82c100860214196939702ca01a2042c04300b101f611e87a102ca67042dc822f24c901661e492c90b0e29bc055812b0259010eb7387d3274e53c40c083c5038a0ccc02c8c55045a544c742804280ef008410c80770fa6093436387a101b201143bb978d0f7604e408040778f420af40d184d103690166a66824a809f1f4c04c40498ed205da010c021019237a419d937b1b2a0ebc67140218042213402440218ce600840f583a507560a1a010c02100b201242ee87f1009e1e0403b85cf00fa5a0c6ec407d8f3e173ca8e81f30bba125ca4480d7027667f4a418023223e07b412390f280ef016402485dd0fe2013c7008511117a2dda010c0490bba160c02c87f1009e1e8403b951d2d0a5a0c93f807d03e63764010998e80fb01242ee87f10f020edc1c8818880ef0164062804f00b21e8402485dd0b061e046fa80771152359c09b80d10b5901de3ca85dd0fe222c44668907273217842f198c102a2074c26781e703aa0ddc39f80eb24fa0dbc052859f2d41016602485dd00b24dec19d80772a26173c0228bc7173a2cbc36a898480ef4dec03b8ceb07662eea03bc0490bba1fc402c858300ee0cec9bd87810a1e1e54a89959d008a415459781b3067a546a03bc5b90baa4a7202cc0490bba1e04b4180972f820cec9bd8045178e2cbc5dd802b2a35013e02485dd009e31e433980e7184a082419d838501c2250464996e730f20d5403b826700f9013e0278c850542039c612404f809217743c0804f0202508c462891f0ce61fc4a8d846b180204dc068937b0109013e4d389a900921e0424b97c118f219cc0b8946b291a51e43ca854e809301240438bc700b2368404a80b7009e1e643c080c70ce5021e04a80bf016d01661928095016e013c3cc808700920cec33994c71c020eec3e18927114a22ac0be404f812a028c02480b7017e3b1a024c0950092013c05b878100b21e64069846505aa0cec33987ed1a31034e9ad8048818f0b543f6405980b2012602780c703e6025405b80a30f02009c1d98cc70b5a3a84c3c8c391c261b34024404f809e03261c780c7814603161d58026809f028c0278d9d1be901660518d9c809f025404380b70df20ef402c850f10d61e64494892710a222cc455804f0a1219cc2b599750a2a630498e815102a60fe41bb865f084e099406280c7147a37641bd840f1872643c11a82d905a21a8413e941d04a5031e02c8509010e025405b83bd05820cb40638165106217c4c0b40c58b86656c96680c53045031e3c08b9d076640b466b8f6f120101062da8251008102fe28893430ce502de5f380b7067637f205bcbe7076236e2051c0a3016e4dec65d9580816f16b4051c7a7053902563e98058810f086404383ab1875021e19d80a280b308f41d5805926f6382a02cccfb076608f2024d66d0f7500c628492ce80435654064400980620254be080090f3e0084b429513092663945694031812a00243cf80210abe04aca898a0e80431dc428e851929b6641a004c0090ee2536c28c81b101290026b4297c10f3e) (q (ReplayFast.packedGroup 6 0x12e2017c14f0dd662b43df8929124a23243f184b9197e398a00ec65f0d8e1e043dd891b122a22ac958800d0b8200749b690270339007600685c10b8a0064027931d09060514737400d803a002400680033106034200ec00303520cb428481ad0731003600682a10012000c0d480b90f4e146400c878d005e125410a801d3136501418580372c0900be00682a10012000c0d5966526f6032c3d381610a1250b4039400d803200bc00195d9001a009cd09812501d100362848003003200bc0069482805f017c2848e2f3146000c0959797003a626c0178473259100be0018027141e50b200cc7d300aa067c2e1810331364b343b8801931060f1401d835901e2002200cc5c300820154081989b033e4b343b1801900621edc017803f092a10b47679496807f1dc4c4d84fd285a009c2398398805f017c04096e7092a392c00f401980aa170c08192cd001a1d8c14e8008802b1f4c02f8019002a07940d086c70eee51846ac87b280331f4c00a814100321fc40f2814110e6247c3f281210bc5006600a81410ef61f4c3f89a0b03c9005600c805f002e06c400185d30b9217cc017801507562f2200ac05f002a04341d5805708ca1b8c1a9402f8d8e380c0118ddb03da016200cc05f0d8e005c0ce87d30be6006428b802700c222f46ac83ab1bbd006600b80c51c0500561d58050800700bc00c805f0c1601ec00a8009070a0a54013803f0a12000a03dcc750b0e0022016c33b004d0066016801900be16e491391f303a24a0a023c5bb015d00563dc805f26de0e7435686b5002a0ffc01f4019808e10ac00c4047808e00b42d985190f6e017cb73842b01ba009a00cc047005a017c23e85b30a3216bc00c8026808f00b40238014809b0a840044047808e10ac0044047808e057c3db96e7127a0e5a023d6e708b610ac00482a102ce009cb3e80831e2e16fc20f403d83c2098a00fcd15106e3d9a00ac38b00bd002e1d883b319490026005807f01ca0022005c009078e00544cc81fb003e002c2b185ca803f002400a98e51e7606c44cc8ebb0256124c28c828906ea0c2c077850929e1002e0fd8009078e0054cfc807f078a63940d8800b1af6553400f94f1007a01ec06680a9141d00f6b4297c10125007e00483c703f601fc0058d7b2a9a0054cfc81b10fa6010403d923f0199002e0fd829700120f1c00a99f900fe0f1402f800b003e03349359169221a46b492e810b04c203cc06b92831f46011cc2980f709ae49ea00fc00b03f60a5c03f8009078a0f1c00a99f900be007c8cf91a521a644b40b7817504c20b2c079803d029a3e8ca4391c30216614c07b84d72375007e02f81df02d642fc87f910303960d0c08c9123029a4c3c2848d390216121c430818f222620240a1911e8013021400a98e5036201fc02f808f03f601343e980092d0a2ca40f6801f060a61547d18093273e35ea00fc07f00be0054047804d0fa62ca40f69685010a07ec004899907924c345379203012a3e8c0488f47003e072c07e401f80be0b1c00f825b145d0256026801503f626642b183f0809b01fc00a808f03f602140d8804d07924c3405e981d020616ac9df92cd0d561acc496807a809b01fc00a808f03f60c14c2a807b2daa266402f804d0f1204ac05880fc811f01fc04780150362167c1e180e30142001c507830f060a02a2047c0150362167c4cc807f00be0f249868ff70926096c0e1408580fe03d400a8085012a025ca41808f00fe017c7398d7b10623e8a042c07f01ea00544cc807f00be07ec042801b05fa0bfca398055165207b4909878904b63d9a047c07f0fa6023c022868681df273407782b481eb015402240ef951e08c205ec1b113321d6c3b185a1017903a6284942c81c75b5400ac07f002a038a072c5f90089038e03f80e300aa011403f805f01ca03bc0bd40e380fe03a40718f0500be03d43e98b29008a03e207ac07f01d2038c782805f02d239ca074c07f002b0054022802c802b07fc1e381fb0bf2005407a8f1701d103d66db80e8802b01fc00a80ef80be06540cb83b11b0103a628485ae81c701fc07280e30fa60112071c0e500fe038c52c84430089038e07287b700fe017c12d80e3088607da071c0ef01d239cc375807f00be2ca40f680e3202a0774ad240ef8f6e096c072807f00be03bc594844303f903be07487b704b601fc02f81ed202a43b407d81fc81d3039403f85c30089038e072807f00be07b42ee85db202a14648e580fb01c616c2072c07f00be039407440dd81ba017c12d8019083d03a63db805f0376096c06e40e1836200be017805e81b3015411e40b58542009a02fc05f0fa602d202fc05f01b2040419d8791066e034409b80ef01d2038465f891d1236245447188a5256221c49af8c3107720a3ccc1811e81df015405a40e1867630bc19280e118ce61e407a40e18f220b1447640b5816a03bc07081018676064c61f40e1816a03bc61483af180a4dec08840b5849a016c06c80b5023619a40708101183a0f5408e8c1e8203016c08d80d9049a5f0411c810081c3046c02d80d90322038208dc0b502360474094894105420172094cc232a96307208ec7a13382040402d80d90eee2ad4126411b82360404385811c823f30746058ea118ed046e02d80d90eee00cc9a3891527562474464889b016a0934363849709b21bb4c7e840d1d8a) (ReplayFast.packedGroup 6 0x17c0028009070a07acc0e8026801f0024150800f303a04141e385db00ba034401a83ab08c2061c292946300e203ac61c83f919a608d41738106801f607400482a1006a332a003c0070011002e18280630695001e02f80058b0e001c00580870f72001c000833b0016011400f825b000a5b54059400b8676002c1e2930d0002001428493be8017001c19d937b000a59841b5800b00aa14240078017002a09b4008401780021ee412d96d5286d005668a84cb005617d438b853080230004061809d3026022c9889436801f0dac13480c08017000419d99f926f6605400285f90199001e9bd833b065a001c0c0812b1d7600041e281f52d0e67e4c0a800525925784018804509e9001e003937b0016604c7958083006255ba005d6e7000200142849436800f4d6c003833b26f6001472598bb000201140ae40078676000402296e726b64dec0028a332e6a615cc0980692f5a002a002c05f002e001c19d8005001e005400f400fa5920a4c35f858706660cb49bd801726b604ac01087a70022029c00783c30045004619992c90526161c0958039079e006a007d35b002e4dec2c38021066604ac96482930792003c0028067000e01d401c833b0d7e0f642a58409094a002c087801080170794021800b000100860108a6f004d006e9648005001e01b419982930b0e04ac01c92c7002e001c01983d3004a00a4c0e801b01ce0f2413c862d08820d9422540298b0e4dec00b935b0f7205e419f8021004f006c1e44025802e001c53a8010801f0cec0038014800b4d6c00b80070066607419d8005001d005e96482930d7e4b1c2c3832d06660f14003935b06760004a7880c101520604a54956f2bc207d403c8ec113b6029c093862d008a060ccbe8232800f4d6c00b80070006000402f800d00660f149bd812308b20ef40054017802e017c003801f26b6003a00bc0070006017c006812b002e06ba011cd450791008653780212add001e19d937b0a1217e49ad80010026161c01192f914de001c1e440238002008c05d931101120302011c05f1b665cd45fe402181920f2200bc09f014a004200ac04500010046000801f2dce1e22002c0f50003000406c8011004e4dec00a801103ce009c19d8011000a01ac06a8159075e04bca6040158022009c24580010036001402f955d0792249c45580150022009c1bb833b01aa05641d78b2509c22cc200ac01126f6009a008c0050022005c00a8022802f4dec008800500be13c406a8021004a119437c83bd3402005a012c0050f2e1e440a54021800a531c00bc3af1645004600080d900be001400085dd002213c49bd832d01aa056400b8077075e2c9c5988b23004a00843c8828b0fe224e40b28b2108ca22acc0b87b1099e20c41de959f0bde0d0c8b1401780224dec27880170f1a02e200bc42101a90046000800500be177400d87bd0012008c15083bb03622f2400195750bb224a449288db0fc60ea4a7c8b27170624dcc3c80d3042e664c5e140058002016c00b8be90eee00bc5f1802900224dec599951b122a247c9d5802d000a2f2c0008bb1019e508c05f8ba0800b000400d8005064a044c1998309016e234a016c23d17d22f2c5df844902e5004601184c9001200bc5f1800101322f7436693cd00121844008865f0059004648f87e5122a4eac48e889b005e2f8c01387a3004600a411e8001011a005c5e5801b0146559c07684cf17420fe4228804b191e16542f0849f27a20042017cbe9005e2f74014823d11a22ec2017c02f02aa000403b802f16661b545f487930eee005c5e5800500aa08f43dd891b114a22ac5318bb0805f4dec004987926f6002431f8bdd1a6a00b63ec8936802f00b400b8be90002006c5d885bf0fe201f422d802f1742034c32f8037009a0d44055403797d2009c224937b088e1b54599402f805a005c5f48bb10fe21ddc24b802f004e2efc224858326f6143c59981152a36176c06a872b123500be01680170b7e116c5f48bb10fe21ddc11e800100361464026937b018e2ccc23286d52a3609f437d891d1236247c47188ab0fca1784267832d0f4e05fc3c680b717c61e4cc89805309320ddcc3d8646805b00b401892cf047a2e845d8878117d21fc40179489171d00be016803117622fa43f88781259e2e8411e8519000201f422d8f2915e2548402f802f00024dec0638b3308ca1b54a8d80d7123a247c7a9911d266a1f942a185e109324452017c15b001100b6000801b12f625dc0138bbf00be4dec5f4844916661ddc36a8029047a15b4223951b0cbe246c48f88ab0fca1ec42f185e103ce07bc0f884cf08622b2c07388a10966176c084849700ee13945ee8e17176100a60008054802f110c00640158da2017a000c0290002005c01180150002005c013879f09e600da014c001002e5f040134001806e00b401b80010676008a000d81d00e600dc2ee805f0a660e3c014802f0776000c2fc85f5013624a4471803b08ca0e143d38ea11986000406d8be112e208d4815900f1f7e40944b9889d01fe13a201dc6c7006e0e3c01482810776026c492886d07520a84192803b25aa2c9c5e4987909522f0a01dc037071e00a41dd809b124a1f8c3a29346806f002400b80d526f60ebc22c8fa7166100c62e0800c805f002405a81b0803b003432f85c10b8a006400e814f005e3afc7328cbf26ce))) (q (ReplayFast.packedGroup 2 0xe14c0e80df0829002e0048007067607ac0074009800e0cec00285f9000600340d84005800a0cec004800d01c1002600287d30676017c1c280550a1224dc06880130bea17c402e800913320d1409281b1342602b42d38019154200447778e07001600f403287ab04b100460378489003900260e7805e800b) (q (ReplayFast.packedGroup 1 0x3440c3833b03d6002428d9463001606c400185d700920b3435486bb008e16e4248400b8012001c00280d12dce14940f5833b0016000c79d8117078e) (ReplayFast.packedGroup 0 0x8007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37428 : (runProg 6 (evenMask 217) (s37428,get4 s37428 0) p37428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h30 h46 h47 h62 h64 h78 h79 h91 h95 h96 h106 h124 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s37428 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3386,Z6462,(R u1 Z4 1)⟩,⟨(R (R Z806 u78 78) u79 79),Z4238,(R Z7430 u46 46),(R (R Z806 u78 78) u79 79)⟩,⟨Z1787,(R Z4917 u79 79),Z1787,Z1787⟩,⟨(R u128 Z2494 128),Z5562,(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨(R u68 Z167 68),Z3637,(R Z6760 u46 46),(R u68 Z167 68)⟩,⟨(R u53 Z1038 53),(R Z4562 u106 106),(R Z7789 u95 95),(R u53 Z1038 53)⟩,⟨Z1964,(R Z5030 u79 79),Z1964,Z1964⟩,⟨Z2693,Z5738,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z353 4),Z3837,(R Z6983 u95 95),(R u4 Z353 4)⟩,⟨(R Z1207 u32 32),(R (R Z4737 u78 78) u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2077,Z5178,Z2077,Z2077⟩,⟨(R u117 Z2835 117),(R Z5847 u124 124),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4052 u79 79),Z7182,(R u68 Z577 68)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z4840 u78 78),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2275,Z5332,Z2275,Z2275⟩,⟨(R u62 (R u57 Z2952 57) 62),Z6178,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3443,(R Z6577 u95 95),(R u65 Z22 65)⟩,⟨Z890,Z4294,(R Z7476 u47 47),Z890⟩,⟨(R u4 Z1822 4),(R Z4946 u79 79),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2581,Z5583,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z207 65),Z3691,(R Z6826 u47 47),(R u65 Z207 65)⟩,⟨Z1088,Z4601,(R (R Z7849 u46 46) u47 47),Z1088⟩,⟨Z2000,(R Z5053 u79 79),Z2000,Z2000⟩,⟨(R u53 Z2735 53),(R (R Z5765 u106 106) u124 124),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z404 1),Z3880,Z7029,(R u1 Z404 1)⟩,⟨(R u57 Z1254 57),(R Z4757 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2128 121),Z5226,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2891,Z5978,Z2891,Z2891⟩⟩,⟨⟨Z615,(R Z4101 u79 79),(R Z7239 u95 95),Z615⟩,⟨(R Z1499 u95 95),(R Z4858 u78 78),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2328,Z5393,Z2328,Z2328⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6250,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3496,Z6630,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z942 u27 27),Z4407,(R (R Z7536 u47 47) u95 95),(R Z942 u27 27)⟩,⟨(R u68 Z1860 68),(R Z4991 u79 79),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2623,(R Z5684 u124 124),Z2623,Z2623⟩⟩,⟨⟨Z264,Z3737,Z6901,Z264⟩,⟨Z1129,Z4648,Z1129,Z1129⟩,⟨Z2023,Z5107,Z2023,Z2023⟩,⟨(R u117 Z2752 117),Z5789,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z462,(R Z3986 u78 78),Z7076,Z462⟩,⟨(R u30 Z1299 30),(R Z4776 u78 78),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2217,Z5267,Z2217,Z2217⟩,⟨(R u57 Z2916 57),Z6050,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u30 Z658 30),Z4134,Z7285,(R u30 Z658 30)⟩,⟨(R u96 Z1649 96),(R Z4876 u78 78),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2428,Z5523,Z2428,Z2428⟩,⟨(R (R Z3233 u61 61) u64 64),Z6318,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3582,(R (R Z6692 u46 46) u47 47),(R u4 Z145 4)⟩,⟨(R u4 Z987 4),(R Z4501 u124 124),(R Z7674 u46 46),(R u4 Z987 4)⟩,⟨(R u117 Z1911 117),(R (R Z5012 u79 79) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2667,(R Z5713 u106 106),Z2667,Z2667⟩⟩,⟨⟨Z323,Z3787,(R Z6928 u46 46),Z323⟩,⟨Z1165,Z4694,Z1165,Z1165⟩,⟨Z2050,(R Z5151 u106 106),Z2050,Z2050⟩,⟨(R u117 Z2786 117),Z5819,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z523,(R Z4024 u78 78),(R Z7125 u47 47),Z523⟩,⟨(R u91 Z1369 91),(R Z4795 u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2239,Z5291,Z2239,Z2239⟩,⟨(R u121 Z2936 121),Z6110,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z727 u47 47),Z4188,(R Z7365 u95 95),(R Z727 u47 47)⟩,⟨Z1726,(R (R Z4895 u78 78) u124 124),Z1726,Z1726⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5543 u106 106),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3327,Z6378,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3413,(R Z6478 u46 46),(R u1 Z9 1)⟩,⟨(R u1 Z819 1),Z4252,(R Z7441 u47 47),(R u1 Z819 1)⟩,⟨Z1793,(R (R Z4927 u79 79) u106 106),Z1793,Z1793⟩,⟨Z2498,Z5567,Z2498,Z2498⟩⟩,⟨⟨(R u68 Z171 68),Z3644,Z6774,(R u68 Z171 68)⟩,⟨(R u117 Z1059 117),(R Z4572 u106 106),(R Z7804 u46 46),(R u117 Z1059 117)⟩,⟨Z1970,(R Z5035 u79 79),Z1970,Z1970⟩,⟨Z2715,(R Z5747 u124 124),Z2715,Z2715⟩⟩,⟨⟨(R u68 Z367 68),Z3860,(R Z7004 u95 95),(R u68 Z367 68)⟩,⟨(R u96 Z1213 96),(R (R Z4742 u78 78) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2081,Z5183,Z2081,Z2081⟩,⟨(R u117 Z2845 117),Z5856,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4058 u79 79),Z7190,(R u68 Z586 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z4844 u78 78),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5337 u124 124),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z2956 57),Z6206,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3462,(R Z6582 u95 95),(R u65 Z26 65)⟩,⟨Z901,(R Z4302 u124 124),(R Z7484 u46 46),Z901⟩,⟨(R u4 Z1831 4),(R Z4951 u79 79),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2598,(R Z5660 u124 124),Z2598,Z2598⟩⟩,⟨⟨(R u65 Z214 65),Z3708,(R (R Z6853 u47 47) u95 95),(R u65 Z214 65)⟩,⟨Z1105,Z4608,Z1105,Z1105⟩,⟨Z2005,(R Z5063 u106 106),Z2005,Z2005⟩,⟨(R u117 Z2739 117),(R Z5770 u106 106),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3884,Z7048,(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),(R Z4761 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2157 u46 46),Z5230,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u128 Z2896 128),Z5998,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z644,(R Z4107 u79 79),(R Z7260 u95 95),Z644⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z4862 u78 78) u106 106),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2336,Z5403,Z2336,Z2336⟩,⟨Z3060,Z6274,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3505,Z6646,(R u68 (R u65 Z65 65) 68)⟩,⟨Z956,Z4470,Z7567,Z956⟩,⟨Z1865,(R Z4998 u79 79),Z1865,Z1865⟩,⟨Z2645,Z5694,Z2645,Z2645⟩⟩,⟨⟨Z277,Z3756,Z6906,Z277⟩,⟨Z1135,Z4656,Z1135,Z1135⟩,⟨Z2027,(R Z5112 u124 124),Z2027,Z2027⟩,⟨(R u53 Z2756 53),(R Z5793 u124 124),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z3995 u78 78),Z7083,(R (R Z488 u78 78) u106 106)⟩,⟨Z1316,(R Z4780 u78 78),Z1316,Z1316⟩,⟨Z2223,(R Z5273 u106 106),Z2223,Z2223⟩,⟨(R u57 Z2921 57),Z6070,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u30 Z666 30),Z4148,(R Z7298 u95 95),(R u30 Z666 30)⟩,⟨(R u96 (R (R Z1653 u94 94) u95 95) 96),(R (R Z4880 u78 78) u124 124),(R u96 (R (R Z1653 u94 94) u95 95) 96),(R u96 (R (R Z1653 u94 94) u95 95) 96)⟩,⟨Z2433,Z5527,Z2433,Z2433⟩,⟨(R u128 Z3243 128),Z6330,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3587,Z6725,(R u4 Z154 4)⟩,⟨(R u68 Z1002 68),Z4520,(R Z7700 u95 95),(R u68 Z1002 68)⟩,⟨Z1924,(R (R Z5016 u79 79) u106 106),Z1924,Z1924⟩,⟨Z2671,Z5719,Z2671,Z2671⟩⟩,⟨⟨(R Z332 u79 79),Z3801,Z6935,(R Z332 u79 79)⟩,⟨(R Z1177 u95 95),Z4707,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2056,Z5159,Z2056,Z2056⟩,⟨(R u53 Z2807 53),Z5824,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z546,(R Z4033 u78 78),(R (R Z7142 u47 47) u95 95),Z546⟩,⟨(R u91 Z1381 91),(R Z4815 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2243,Z5298,Z2243,Z2243⟩,⟨(R u121 Z2940 121),Z6126,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z759,Z4198,(R Z7379 u46 46),Z759⟩,⟨Z1736,(R (R Z4902 u78 78) u124 124),Z1736,Z1736⟩,⟨Z2481,(R Z5547 u106 106),Z2481,Z2481⟩,⟨Z3351,Z6394,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3420,Z6502,(R u1 Z13 1)⟩,⟨(R u65 Z849 65),Z4270,(R (R Z7457 u46 46) u95 95),(R u65 Z849 65)⟩,⟨Z1805,(R Z4932 u79 79),Z1805,Z1805⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5572,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z175,Z3651,(R Z6784 u95 95),Z175⟩,⟨(R u117 Z1067 117),(R (R Z4577 u106 106) u124 124),(R Z7819 u46 46),(R u117 Z1067 117)⟩,⟨Z1974,(R Z5042 u79 79),Z1974,Z1974⟩,⟨(R u53 Z2721 53),(R Z5754 u106 106),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3866,(R Z7012 u46 46),(R u68 Z377 68)⟩,⟨(R u96 Z1222 96),(R (R Z4746 u78 78) u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2089 57),(R Z5191 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2857,Z5865,Z2857,Z2857⟩⟩,⟨⟨(R u68 Z592 68),(R Z4076 u79 79),Z7197,(R u68 Z592 68)⟩,⟨(R u30 Z1448 30),(R (R Z4849 u78 78) u106 106),(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z5366,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨(R u57 Z3000 57),(R Z6220 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3471,(R (R Z6592 u47 47) u95 95),(R u65 Z30 65)⟩,⟨Z914,Z4375,(R Z7508 u46 46),Z914⟩,⟨(R u4 Z1837 4),(R Z4970 u79 79),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2602,(R Z5666 u106 106),Z2602,Z2602⟩⟩,⟨⟨Z228,Z3718,(R Z6870 u46 46),Z228⟩,⟨Z1118,Z4620,Z1118,Z1118⟩,⟨Z2010,Z5074,Z2010,Z2010⟩,⟨(R u117 Z2743 117),(R Z5775 u106 106),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3970,Z7056,(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4765 u78 78) u124 124),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2162 u46 46),(R Z5248 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u128 Z2900 128),(R Z6014 u46 46),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4112 u79 79) u124 124),(R Z7268 u46 46),(R (R Z648 u78 78) u79 79)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z4867 u78 78) u106 106),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2346,Z5408,Z2346,Z2346⟩,⟨(R Z3075 u64 64),(R Z6284 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3540,(R Z6662 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨Z970,Z4483,(R (R Z7601 u46 46) u95 95),Z970⟩,⟨(R u53 Z1885 53),(R Z5003 u79 79),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2658,Z5701,Z2658,Z2658⟩⟩,⟨⟨Z289,Z3761,(R Z6913 u46 46),Z289⟩,⟨Z1150,Z4674,Z1150,Z1150⟩,⟨Z2032,(R Z5135 u124 124),Z2032,Z2032⟩,⟨(R u53 Z2760 53),Z5802,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z493,(R Z4007 u78 78),Z7096,Z493⟩,⟨Z1330,(R Z4787 u78 78),Z1330,Z1330⟩,⟨Z2230,Z5279,Z2230,Z2230⟩,⟨(R u57 Z2928 57),Z6082,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z708,Z4168,(R Z7304 u47 47),Z708⟩,⟨(R u65 Z1692 65),(R Z4885 u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2441,(R Z5532 u106 106),Z2441,Z2441⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z6340 u47 47),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3596,Z6733,(R u4 Z158 4)⟩,⟨(R u68 Z1010 68),Z4532,(R Z7724 u47 47),(R u68 Z1010 68)⟩,⟨(R Z1949 u46 46),(R Z5021 u79 79),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2678,Z5725,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z339 4),Z3826,(R Z6942 u46 46),(R u4 Z339 4)⟩,⟨(R Z1181 u95 95),Z4717,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2062,Z5165,Z2062,Z2062⟩,⟨(R u53 Z2817 53),Z5831,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4037 u78 78) u124 124),(R Z7160 u47 47),(R u4 Z555 4)⟩,⟨(R u91 Z1391 91),(R Z4819 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2256,(R Z5304 u124 124),Z2256,Z2256⟩,⟨(R u121 Z2944 121),Z6149,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z767,Z4212,(R Z7389 u47 47),Z767⟩,⟨Z1761,(R Z4909 u79 79),Z1761,Z1761⟩,⟨(R u128 Z2486 128),Z5553,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3357,Z6418,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3427,(R Z6518 u46 46),(R u1 Z17 1)⟩,⟨Z882,Z4278,(R Z7465 u47 47),Z882⟩,⟨Z1815,(R Z4941 u79 79),Z1815,Z1815⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5577,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),Z3683,(R Z6790 u47 47),(R u1 Z186 1)⟩,⟨Z1077,(R Z4587 u106 106),Z7835,Z1077⟩,⟨Z1978,(R Z5047 u79 79),Z1978,Z1978⟩,⟨(R u53 Z2726 53),(R (R Z5758 u106 106) u124 124),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3875,(R Z7023 u46 46),(R u1 Z389 1)⟩,⟨(R u96 Z1228 96),(R Z4751 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2121 121),Z5204,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2880 u64 64),Z5962,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z606,(R Z4092 u79 79),(R Z7212 u47 47),Z606⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z4853 u78 78),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z5381 u106 106),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R u57 Z3011 57),Z6234,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,Z6610,(R u65 Z34 65)⟩,⟨Z930,Z4386,Z7516,Z930⟩,⟨(R u68 Z1853 68),(R Z4974 u79 79),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2609,Z5675,Z2609,Z2609⟩⟩,⟨⟨Z250,Z3726,Z6888,Z250⟩,⟨Z1125,Z4634,Z1125,Z1125⟩,⟨Z2016,Z5082,Z2016,Z2016⟩,⟨(R u117 Z2748 117),(R Z5782 u106 106),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z447,(R Z3979 u78 78),(R Z7065 u47 47),Z447⟩,⟨(R u30 Z1289 30),(R Z4772 u78 78),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨(R Z2212 u47 47),Z5262,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2904,Z6034,Z2904,Z2904⟩⟩,⟨⟨Z653,(R Z4120 u79 79),(R Z7279 u46 46),Z653⟩,⟨Z1568,(R Z4871 u78 78),Z1568,Z1568⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),Z5414,(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6302,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3550,(R Z6677 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z980 4),Z4491,(R Z7654 u95 95),(R u4 Z980 4)⟩,⟨(R u117 Z1903 117),(R Z5007 u79 79),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2662,(R Z5708 u106 106),Z2662,Z2662⟩⟩,⟨⟨Z302,Z3778,Z6919,Z302⟩,⟨Z1155,Z4679,Z1155,Z1155⟩,⟨Z2038,(R Z5145 u124 124),Z2038,Z2038⟩,⟨(R u117 Z2780 117),Z5810,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z515,(R Z4015 u78 78),(R Z7115 u47 47),Z515⟩,⟨(R Z1337 u94 94),(R Z4791 u78 78),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2235,Z5285,Z2235,Z2235⟩,⟨(R u121 Z2932 121),(R Z6090 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z716,(R Z4177 u124 124),(R Z7339 u46 46),Z716⟩,⟨Z1706,(R Z4890 u78 78),Z1706,Z1706⟩,⟨(R Z2451 u79 79),Z5538,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3317,Z6358,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3613,(R Z6744 u46 46),(R u68 Z163 68)⟩,⟨(R u68 Z1016 68),Z4551,(R (R Z7783 u46 46) u95 95),(R u68 Z1016 68)⟩,⟨Z1959,(R Z5025 u79 79),Z1959,Z1959⟩,⟨Z2684,Z5731,Z2684,Z2684⟩⟩,⟨⟨(R u4 Z346 4),Z3830,(R Z6967 u46 46),(R u4 Z346 4)⟩,⟨Z1198,(R Z4728 u124 124),Z1198,Z1198⟩,⟨Z2067,Z5172,Z2067,Z2067⟩,⟨(R u53 Z2821 53),Z5838,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4046 u78 78),(R Z7170 u47 47),(R u4 Z563 4)⟩,⟨Z1409,(R (R Z4823 u78 78) u124 124),Z1409,Z1409⟩,⟨Z2264,Z5328,Z2264,Z2264⟩,⟨(R u57 Z2948 57),(R Z6158 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z780,Z4230,(R Z7408 u47 47),Z780⟩,⟨Z1765,(R Z4913 u79 79),Z1765,Z1765⟩,⟨(R u128 Z2490 128),Z5558,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3376,(R Z6434 u46 46),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3388,Z6466,(R u1 Z5 1)⟩,⟨Z811,Z4239,(R Z7431 u47 47),Z811⟩,⟨Z1788,(R (R Z4918 u79 79) u124 124),Z1788,Z1788⟩,⟨Z2495,(R Z5563 u124 124),Z2495,Z2495⟩⟩,⟨⟨(R u68 Z168 68),Z3639,(R Z6761 u47 47),(R u68 Z168 68)⟩,⟨(R u117 Z1053 117),(R Z4563 u106 106),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u117 Z1053 117)⟩,⟨Z1965,(R Z5031 u79 79),Z1965,Z1965⟩,⟨Z2699,Z5739,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z361 68),Z3854,(R Z6989 u47 47),(R u68 Z361 68)⟩,⟨(R Z1208 u32 32),(R (R Z4739 u78 78) u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2078,Z5179,Z2078,Z2078⟩,⟨(R u117 Z2836 117),Z5849,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4053 u79 79),Z7183,(R u68 Z580 68)⟩,⟨(R Z1420 u32 32),(R Z4841 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2289 u106 106) u124 124),Z5333,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u62 (R u57 Z2953 57) 62),Z6182,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3445,(R Z6578 u95 95),(R u65 Z23 65)⟩,⟨Z895,Z4296,(R Z7479 u46 46),Z895⟩,⟨(R u4 Z1825 4),(R Z4947 u79 79),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2582,(R Z5585 u124 124),Z2582,Z2582⟩⟩,⟨⟨(R u65 Z208 65),Z3692,Z6831,(R u65 Z208 65)⟩,⟨(R u30 Z1090 30),Z4603,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2001 u47 47),(R (R Z5055 u79 79) u124 124),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z5767 u106 106),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),Z3881,(R (R Z7031 u46 46) u47 47),(R u65 Z415 65)⟩,⟨(R Z1256 u27 27),(R (R Z4758 u78 78) u106 106),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R Z2131 u106 106),Z5227,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u128 Z2893 128),Z5982,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z619,(R Z4103 u79 79),(R Z7244 u46 46),Z619⟩,⟨(R u30 Z1506 30),(R (R Z4859 u78 78) u106 106),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2330,Z5396,Z2330,Z2330⟩,⟨(R u121 Z3039 121),Z6262,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3498,Z6634,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z948 91),(R Z4409 u124 124),Z7540,(R u91 Z948 91)⟩,⟨(R u68 Z1862 68),(R (R Z4992 u79 79) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2634,Z5687,Z2634,Z2634⟩⟩,⟨⟨Z270,Z3738,Z6902,Z270⟩,⟨Z1130,Z4650,Z1130,Z1130⟩,⟨Z2024,Z5108,Z2024,Z2024⟩,⟨Z2753,Z5790,Z2753,Z2753⟩⟩,⟨⟨Z464,(R Z3987 u78 78),Z7077,Z464⟩,⟨(R u30 Z1300 30),(R Z4777 u78 78),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2220,(R Z5268 u106 106),Z2220,Z2220⟩,⟨(R u57 Z2917 57),Z6054,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u30 Z660 30),Z4142,(R (R Z7287 u46 46) u47 47),(R u30 Z660 30)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z4877 u78 78),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2429,Z5524,Z2429,Z2429⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6322,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3583,(R Z6694 u46 46),(R u4 Z146 4)⟩,⟨(R u4 Z989 4),(R Z4502 u124 124),(R Z7675 u47 47),(R u4 Z989 4)⟩,⟨(R u117 Z1913 117),(R (R Z5013 u79 79) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2668,(R (R Z5714 u106 106) u124 124),Z2668,Z2668⟩⟩,⟨⟨(R Z328 u79 79),Z3789,(R Z6929 u47 47),(R Z328 u79 79)⟩,⟨Z1167,Z4696,Z1167,Z1167⟩,⟨Z2052,(R Z5153 u106 106),Z2052,Z2052⟩,⟨(R u117 Z2789 117),(R Z5820 u124 124),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4025 u78 78),(R Z7138 u95 95),(R u91 Z529 91)⟩,⟨(R u91 Z1370 91),(R (R Z4796 u78 78) u124 124),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2240,Z5293,Z2240,Z2240⟩,⟨(R u121 Z2937 121),Z6114,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z729 u47 47),Z4190,(R (R Z7366 u46 46) u95 95),(R Z729 u47 47)⟩,⟨Z1729,(R Z4897 u78 78),Z1729,Z1729⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z5544 u106 106),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3331,Z6382,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3415,(R Z6480 u46 46),(R u1 Z10 1)⟩,⟨(R u65 Z840 65),Z4258,(R Z7454 u95 95),(R u65 Z840 65)⟩,⟨Z1796,(R Z4928 u79 79),Z1796,Z1796⟩,⟨(R u128 Z2499 128),Z5568,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u68 Z172 68),Z3645,(R Z6775 u46 46),(R u68 Z172 68)⟩,⟨(R u117 Z1062 117),(R Z4573 u106 106),Z7806,(R u117 Z1062 117)⟩,⟨Z1971,(R Z5037 u79 79),Z1971,Z1971⟩,⟨(R Z2716 u124 124),Z5749,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z371 68),Z3861,(R (R Z7005 u46 46) u95 95),(R u68 Z371 68)⟩,⟨(R u96 Z1216 96),(R (R Z4743 u78 78) u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2082,(R Z5184 u124 124),Z2082,Z2082⟩,⟨(R u117 Z2846 117),Z5859,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4060 u79 79),Z7191,(R u68 Z587 68)⟩,⟨(R u96 Z1431 96),(R Z4845 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2293 u124 124),Z5339,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 Z2981 121),Z6210,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3465,(R Z6584 u95 95),(R u65 Z27 65)⟩,⟨Z908,Z4310,(R Z7486 u47 47),Z908⟩,⟨(R u4 Z1833 4),(R Z4967 u79 79),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2599,(R Z5663 u106 106),Z2599,Z2599⟩⟩,⟨⟨(R u65 Z218 65),Z3710,Z6858,(R u65 Z218 65)⟩,⟨Z1108,(R Z4609 u124 124),Z1108,Z1108⟩,⟨Z2007,Z5067,Z2007,Z2007⟩,⟨(R u117 Z2740 117),(R (R Z5771 u106 106) u124 124),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3885,(R Z7049 u46 46),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),(R Z4762 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2159 u46 46),Z5231,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2897,Z6002,Z2897,Z2897⟩⟩,⟨⟨Z645,(R Z4108 u79 79),(R (R Z7261 u46 46) u95 95),Z645⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z4863 u78 78) u106 106),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2342,Z5404,Z2342,Z2342⟩,⟨Z3072,(R Z6278 u46 46),Z3072,Z3072⟩⟩⟩,⟨⟨⟨Z88,Z3506,Z6653,Z88⟩,⟨(R u91 Z958 91),Z4472,(R Z7574 u46 46),(R u91 Z958 91)⟩,⟨Z1871,(R (R Z4999 u79 79) u124 124),Z1871,Z1871⟩,⟨Z2646,(R Z5695 u124 124),Z2646,Z2646⟩⟩,⟨⟨(R Z279 u78 78),Z3758,(R Z6908 u95 95),(R Z279 u78 78)⟩,⟨Z1137,Z4660,Z1137,Z1137⟩,⟨Z2028,Z5114,Z2028,Z2028⟩,⟨(R u53 Z2757 53),Z5795,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z3996 u78 78),(R Z7086 u95 95),(R Z490 u106 106)⟩,⟨Z1322,(R (R Z4781 u78 78) u124 124),Z1322,Z1322⟩,⟨Z2224,(R (R Z5274 u106 106) u124 124),Z2224,Z2224⟩,⟨(R u57 Z2922 57),Z6074,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u30 Z669 30),(R Z4150 u106 106),Z7301,(R u30 Z669 30)⟩,⟨Z1659,(R Z4882 u78 78),Z1659,Z1659⟩,⟨Z2435,Z5528,Z2435,Z2435⟩,⟨(R u128 Z3245 128),(R Z6334 u46 46),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3589,(R Z6727 u46 46),(R u4 Z155 4)⟩,⟨(R u68 Z1004 68),Z4526,(R (R Z7702 u47 47) u95 95),(R u68 Z1004 68)⟩,⟨Z1937,(R (R Z5017 u79 79) u106 106),Z1937,Z1937⟩,⟨Z2674,Z5720,Z2674,Z2674⟩⟩,⟨⟨(R Z333 u79 79),Z3803,(R Z6937 u95 95),(R Z333 u79 79)⟩,⟨Z1178,Z4708,Z1178,Z1178⟩,⟨Z2058,Z5161,Z2058,Z2058⟩,⟨(R u53 Z2808 53),Z5827,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4034 u78 78),Z7146,(R u4 Z548 4)⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R Z4816 u78 78) u106 106),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2245,Z5299,Z2245,Z2245⟩,⟨(R u121 Z2941 121),Z6138,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z760,Z4199,(R Z7384 u46 46),Z760⟩,⟨Z1744,(R Z4904 u79 79),Z1744,Z1744⟩,⟨(R u128 Z2483 128),(R (R Z5548 u106 106) u124 124),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3352,Z6402,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3422,Z6506,(R u1 Z14 1)⟩,⟨(R u65 Z854 65),Z4272,(R (R Z7458 u47 47) u95 95),(R u65 Z854 65)⟩,⟨Z1808,(R Z4933 u79 79),Z1808,Z1808⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5573,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z176 1),Z3675,Z6787,(R u1 Z176 1)⟩,⟨(R u117 Z1069 117),(R (R Z4578 u106 106) u124 124),(R Z7824 u47 47),(R u117 Z1069 117)⟩,⟨Z1975,(R Z5043 u79 79),Z1975,Z1975⟩,⟨(R u53 Z2722 53),(R Z5755 u106 106),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3868,(R Z7013 u47 47),(R u68 Z378 68)⟩,⟨(R u96 Z1223 96),(R (R Z4747 u78 78) u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2091 57),Z5194,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2859,(R Z5867 u124 124),Z2859,Z2859⟩⟩,⟨⟨Z599,(R Z4080 u79 79),(R Z7198 u46 46),Z599⟩,⟨(R u30 Z1450 30),(R Z4850 u78 78),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z5374 u106 106),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨(R u57 Z3001 57),(R Z6222 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3472,(R Z6594 u95 95),(R u65 Z31 65)⟩,⟨Z915,Z4378,(R Z7509 u47 47),Z915⟩,⟨(R u4 Z1838 4),(R Z4971 u79 79),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2606,(R Z5667 u106 106),Z2606,Z2606⟩⟩,⟨⟨Z243,Z3719,(R Z6874 u46 46),Z243⟩,⟨Z1121,Z4624,Z1121,Z1121⟩,⟨Z2012,Z5079,Z2012,Z2012⟩,⟨(R u117 Z2744 117),(R (R Z5776 u106 106) u124 124),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3976 u78 78) u79 79),Z7057,(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R Z4767 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z5252,Z2189,Z2189⟩,⟨Z2901,(R Z6018 u47 47),Z2901,Z2901⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4117 u79 79),(R Z7269 u47 47),(R (R Z649 u78 78) u79 79)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z4868 u78 78),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2347,(R Z5409 u124 124),Z2347,Z2347⟩,⟨(R Z3078 u64 64),Z6286,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3542,Z6666,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z973 4),Z4486,(R Z7619 u46 46),(R u4 Z973 4)⟩,⟨(R u53 Z1887 53),(R Z5004 u79 79),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2659,(R Z5702 u124 124),Z2659,Z2659⟩⟩,⟨⟨Z291,Z3762,(R Z6914 u47 47),Z291⟩,⟨Z1151,Z4676,Z1151,Z1151⟩,⟨Z2033,(R Z5138 u106 106),Z2033,Z2033⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z5804 u124 124),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨Z500,(R Z4008 u78 78),(R Z7098 u95 95),Z500⟩,⟨Z1334,(R Z4788 u78 78),Z1334,Z1334⟩,⟨Z2232,Z5281,Z2232,Z2232⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z6085 u46 46),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z710,Z4171,(R Z7323 u95 95),Z710⟩,⟨(R u65 Z1694 65),(R (R Z4886 u78 78) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2444,Z5535,Z2444,Z2444⟩,⟨(R u128 (R u96 Z3300 96) 128),Z6342,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3601,Z6735,(R u68 Z160 68)⟩,⟨(R u68 Z1012 68),Z4536,(R (R Z7727 u46 46) u47 47),(R u68 Z1012 68)⟩,⟨(R Z1950 u46 46),(R Z5022 u79 79),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2679,Z5726,Z2679,Z2679⟩⟩,⟨⟨(R u4 Z340 4),Z3827,(R Z6943 u47 47),(R u4 Z340 4)⟩,⟨Z1182,Z4719,Z1182,Z1182⟩,⟨Z2064,Z5166,Z2064,Z2064⟩,⟨(R u53 Z2818 53),(R Z5832 u124 124),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4039 u78 78) u124 124),(R Z7163 u46 46),(R u4 Z557 4)⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z4820 u78 78),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2258,Z5306,Z2258,Z2258⟩,⟨(R u121 Z2945 121),Z6150,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z771,Z4218,(R (R Z7392 u46 46) u47 47),Z771⟩,⟨(R Z1762 u106 106),(R Z4910 u79 79),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2487,Z5554,Z2487,Z2487⟩,⟨Z3359,Z6422,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3428,(R Z6522 u47 47),(R u1 Z18 1)⟩,⟨Z885,Z4282,(R Z7470 u46 46),Z885⟩,⟨Z1816,(R (R Z4942 u79 79) u106 106),Z1816,Z1816⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5578 u124 124),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z192 1),Z3684,(R Z6802 u46 46),(R u1 Z192 1)⟩,⟨Z1079,(R Z4588 u106 106),(R (R Z7837 u46 46) u47 47),Z1079⟩,⟨Z1984,(R (R Z5048 u79 79) u124 124),Z1984,Z1984⟩,⟨(R u53 Z2728 53),(R Z5760 u106 106),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3876,(R Z7024 u47 47),(R u1 Z392 1)⟩,⟨Z1231,(R Z4752 u78 78),Z1231,Z1231⟩,⟨(R u121 Z2123 121),Z5223,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2881 u64 64),Z5966,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z609,(R Z4096 u79 79),(R Z7224 u47 47),Z609⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z4854 u78 78),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2322,Z5383,Z2322,Z2322⟩,⟨(R u57 Z3013 57),Z6238,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3491,(R Z6614 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z938 u27 27),Z4392,(R Z7518 u46 46),(R Z938 u27 27)⟩,⟨(R u68 Z1854 68),(R Z4975 u79 79),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2610,Z5676,Z2610,Z2610⟩⟩,⟨⟨Z251,Z3729,(R Z6892 u95 95),Z251⟩,⟨(R Z1126 u94 94),Z4636,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2018,Z5084,Z2018,Z2018⟩,⟨(R u117 Z2749 117),(R (R Z5783 u106 106) u124 124),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z450,(R Z3982 u78 78),Z7069,Z450⟩,⟨Z1290,(R Z4773 u78 78),Z1290,Z1290⟩,⟨Z2213,Z5263,Z2213,Z2213⟩,⟨(R u128 Z2905 128),Z6038,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z654,Z4122,(R Z7280 u47 47),Z654⟩,⟨Z1569,(R Z4872 u78 78),Z1569,Z1569⟩,⟨(R (R Z2398 u78 78) u126 126),(R Z5416 u124 124),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z6306,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3553,(R Z6678 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z982 4),Z4498,(R (R Z7656 u46 46) u95 95),(R u4 Z982 4)⟩,⟨(R u117 Z1905 117),(R Z5008 u79 79),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2663,(R Z5709 u106 106),Z2663,Z2663⟩⟩,⟨⟨Z303,Z3780,(R Z6923 u95 95),Z303⟩,⟨Z1158,Z4680,Z1158,Z1158⟩,⟨Z2039,(R Z5148 u106 106),Z2039,Z2039⟩,⟨(R u117 Z2782 117),(R Z5811 u124 124),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4016 u78 78),(R Z7119 u95 95),(R Z517 u27 27)⟩,⟨Z1338,(R Z4792 u78 78),Z1338,Z1338⟩,⟨Z2236,Z5286,Z2236,Z2236⟩,⟨(R u121 Z2933 121),Z6094,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z717,(R Z4178 u124 124),(R Z7340 u47 47),Z717⟩,⟨Z1712,(R (R Z4891 u78 78) u124 124),Z1712,Z1712⟩,⟨(R Z2452 u79 79),(R Z5539 u124 124),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3319,(R Z6366 u95 95),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3620,(R Z6745 u47 47),(R u68 Z164 68)⟩,⟨Z1023,Z4552,(R (R Z7784 u47 47) u95 95),Z1023⟩,⟨Z1961,(R (R Z5026 u79 79) u124 124),Z1961,Z1961⟩,⟨Z2689,Z5733,Z2689,Z2689⟩⟩,⟨⟨(R u4 Z347 4),Z3831,(R Z6973 u95 95),(R u4 Z347 4)⟩,⟨(R Z1203 u32 32),(R (R Z4733 u78 78) u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2068,Z5174,Z2068,Z2068⟩,⟨(R u53 Z2822 53),Z5839,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4047 u78 78),Z7173,(R u4 Z564 4)⟩,⟨Z1410,(R Z4825 u78 78),Z1410,Z1410⟩,⟨Z2266,Z5329,Z2266,Z2266⟩,⟨(R u57 Z2949 57),Z6162,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z783 u32 32),Z4231,Z7411,(R Z783 u32 32)⟩,⟨Z1773,(R Z4914 u79 79),Z1773,Z1773⟩,⟨Z2491,Z5559,Z2491,Z2491⟩,⟨Z3378,(R Z6438 u47 47),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3390,Z6470,(R u1 Z7 1)⟩,⟨(R u1 Z814 1),Z4240,(R Z7435 u95 95),(R u1 Z814 1)⟩,⟨Z1789,(R Z4920 u79 79),Z1789,Z1789⟩,⟨(R u128 Z2496 128),Z5565,(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨(R u68 Z169 68),Z3641,Z6764,(R u68 Z169 68)⟩,⟨(R u117 Z1056 117),(R Z4564 u106 106),(R (R Z7794 u47 47) u95 95),(R u117 Z1056 117)⟩,⟨Z1966,(R Z5032 u79 79),Z1966,Z1966⟩,⟨(R Z2713 u124 124),(R Z5744 u124 124),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u68 Z365 68),Z3858,(R Z7002 u95 95),(R u68 Z365 68)⟩,⟨(R u96 Z1210 96),(R (R Z4740 u78 78) u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2079,(R Z5180 u124 124),Z2079,Z2079⟩,⟨(R u117 Z2843 117),Z5853,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4054 u79 79),(R Z7184 u46 46),(R u68 Z581 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z4842 u78 78),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R Z2290 u106 106),Z5335,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2954 57),Z6186,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3446,(R Z6580 u95 95),(R u65 Z24 65)⟩,⟨Z897,Z4298,(R Z7480 u47 47),Z897⟩,⟨(R u4 Z1827 4),(R Z4948 u79 79),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2585,(R Z5653 u106 106),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z212 65),Z3696,(R Z6835 u46 46),(R u65 Z212 65)⟩,⟨(R u30 Z1093 30),Z4604,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z2002 u47 47),Z5057,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2737 117),(R Z5768 u106 106),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3882,(R Z7034 u47 47),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4759 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2138,Z5228,Z2138,Z2138⟩,⟨(R u128 Z2894 128),Z5986,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z620,(R Z4104 u79 79),(R Z7245 u47 47),Z620⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z4860 u78 78) u106 106),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2332,Z5398,Z2332,Z2332⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6266,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3500,(R Z6638 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z952 91),(R Z4410 u124 124),(R Z7553 u46 46),(R u91 Z952 91)⟩,⟨(R u68 Z1863 68),(R Z4993 u79 79),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2635,(R Z5690 u124 124),Z2635,Z2635⟩⟩,⟨⟨(R Z275 u78 78),Z3739,Z6904,(R Z275 u78 78)⟩,⟨Z1132,Z4652,Z1132,Z1132⟩,⟨Z2025,Z5109,Z2025,Z2025⟩,⟨(R u53 Z2754 53),Z5791,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z466,(R Z3988 u78 78),(R Z7078 u46 46),Z466⟩,⟨Z1302,(R Z4778 u78 78),Z1302,Z1302⟩,⟨Z2221,(R Z5269 u106 106),Z2221,Z2221⟩,⟨(R u57 Z2918 57),Z6058,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z663,Z4143,(R Z7290 u47 47),Z663⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z4878 u78 78),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2430,Z5525,Z2430,Z2430⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z6326,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3585,(R Z6702 u47 47),(R u4 Z152 4)⟩,⟨(R u4 Z990 4),Z4512,(R Z7678 u46 46),(R u4 Z990 4)⟩,⟨(R u117 Z1914 117),(R (R Z5014 u79 79) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2669,(R Z5716 u106 106),Z2669,Z2669⟩⟩,⟨⟨(R Z329 u79 79),Z3799,Z6933,(R Z329 u79 79)⟩,⟨Z1174,Z4705,Z1174,Z1174⟩,⟨Z2053,(R (R Z5154 u106 106) u124 124),Z2053,Z2053⟩,⟨(R Z2805 u126 126),Z5822,(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4028 u78 78),(R Z7139 u95 95),(R u91 Z535 91)⟩,⟨(R u91 Z1375 91),(R Z4798 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2241,Z5294,Z2241,Z2241⟩,⟨(R u121 Z2938 121),Z6118,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z731 u47 47),Z4192,(R (R Z7367 u47 47) u95 95),(R Z731 u47 47)⟩,⟨Z1734,(R (R Z4898 u78 78) u124 124),Z1734,Z1734⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z5545 u106 106),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3337,(R Z6386 u46 46),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3417,Z6486,(R u1 Z11 1)⟩,⟨(R u65 Z843 65),Z4266,(R Z7455 u95 95),(R u65 Z843 65)⟩,⟨Z1802,(R Z4929 u79 79),Z1802,Z1802⟩,⟨(R u128 Z2500 128),(R Z5569 u124 124),(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u68 Z173 68),Z3647,(R Z6776 u47 47),(R u68 Z173 68)⟩,⟨(R u117 Z1064 117),(R Z4575 u106 106),Z7810,(R u117 Z1064 117)⟩,⟨Z1972,(R Z5038 u79 79),Z1972,Z1972⟩,⟨(R Z2717 u124 124),(R Z5751 u124 124),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z372 68),Z3862,(R (R Z7006 u47 47) u95 95),(R u68 Z372 68)⟩,⟨(R u96 Z1217 96),(R (R Z4744 u78 78) u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2083,(R Z5187 u124 124),Z2083,Z2083⟩,⟨(R u117 Z2847 117),(R Z5861 u124 124),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4066 u79 79),(R Z7193 u95 95),(R u68 Z589 68)⟩,⟨(R u96 Z1432 96),(R (R Z4846 u78 78) u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5353 u106 106),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6214,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3469,(R (R Z6585 u46 46) u95 95),(R u65 Z28 65)⟩,⟨Z911,Z4373,Z7495,Z911⟩,⟨(R u4 Z1834 4),(R Z4968 u79 79),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2600,(R Z5664 u106 106),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z219 65),Z3713,(R Z6859 u46 46),(R u65 Z219 65)⟩,⟨Z1114,(R Z4612 u124 124),Z1114,Z1114⟩,⟨Z2008,Z5068,Z2008,Z2008⟩,⟨(R u117 Z2741 117),(R Z5773 u106 106),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3894 u78 78),(R Z7050 u47 47),(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4763 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2160,(R Z5232 u124 124),Z2160,Z2160⟩,⟨Z2898,Z6006,Z2898,Z2898⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4109 u79 79) u124 124),(R (R Z7262 u47 47) u95 95),(R (R Z646 u78 78) u79 79)⟩,⟨(R u30 Z1517 30),(R (R Z4864 u78 78) u106 106),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2344,(R Z5405 u124 124),Z2344,Z2344⟩,⟨(R Z3073 u64 64),(R Z6280 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3536,Z6654,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u91 Z961 91),(R Z4474 u106 106),Z7576,(R u91 Z961 91)⟩,⟨(R u53 Z1874 53),(R Z5001 u79 79),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2647,Z5698,Z2647,Z2647⟩⟩,⟨⟨(R Z280 u78 78),Z3759,Z6911,(R Z280 u78 78)⟩,⟨Z1141,(R Z4662 u124 124),Z1141,Z1141⟩,⟨Z2029,Z5129,Z2029,Z2029⟩,⟨(R u62 (R u53 Z2758 53) 62),Z5797,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4004 u78 78),Z7089,(R (R Z491 u78 78) u106 106)⟩,⟨Z1328,(R Z4783 u78 78),Z1328,Z1328⟩,⟨Z2226,(R Z5276 u106 106),Z2226,Z2226⟩,⟨(R u57 Z2926 57),Z6077,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z706,Z4162,Z7302,Z706⟩,⟨(R u1 Z1663 1),(R Z4883 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2438,(R Z5529 u124 124),Z2438,Z2438⟩,⟨(R Z3263 u95 95),(R Z6336 u46 46),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3591,(R Z6728 u47 47),(R u4 Z156 4)⟩,⟨(R u68 Z1006 68),Z4528,(R Z7719 u46 46),(R u68 Z1006 68)⟩,⟨(R Z1945 u46 46),(R (R (R Z5018 u79 79) u106 106) u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2675,(R Z5722 u124 124),Z2675,Z2675⟩⟩,⟨⟨Z334,Z3806,Z6940,Z334⟩,⟨(R Z1179 u95 95),(R Z4709 u124 124),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2059,(R Z5162 u124 124),Z2059,Z2059⟩,⟨(R u53 Z2809 53),Z5828,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4035 u78 78),(R Z7155 u47 47),(R u4 Z551 4)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z4817 u78 78),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2248,Z5302,Z2248,Z2248⟩,⟨(R u121 Z2942 121),Z6142,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z762,Z4206,(R Z7385 u47 47),Z762⟩,⟨Z1750,(R Z4905 u79 79),Z1750,Z1750⟩,⟨Z2484,(R Z5550 u106 106),Z2484,Z2484⟩,⟨Z3353,Z6406,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3424,Z6510,(R u1 Z15 1)⟩,⟨Z859,(R Z4274 u106 106),(R Z7459 u95 95),Z859⟩,⟨Z1813,(R (R Z4934 u79 79) u124 124),Z1813,Z1813⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5574 u124 124),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z180 1),Z3680,Z6788,(R u1 Z180 1)⟩,⟨Z1070,(R (R Z4579 u106 106) u124 124),(R (R Z7827 u46 46) u47 47),Z1070⟩,⟨Z1976,(R (R Z5044 u79 79) u124 124),Z1976,Z1976⟩,⟨(R u53 Z2724 53),(R Z5756 u106 106),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3873,(R Z7018 u46 46),(R u68 Z379 68)⟩,⟨Z1224,(R (R (R Z4748 u78 78) u79 79) u124 124),Z1224,Z1224⟩,⟨(R u57 Z2093 57),Z5201,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2865,Z5954,Z2865,Z2865⟩⟩,⟨⟨Z602,(R (R Z4084 u79 79) u106 106),(R Z7199 u47 47),Z602⟩,⟨(R u30 Z1453 30),(R Z4851 u78 78),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z5378 u106 106),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨(R u57 Z3002 57),(R Z6224 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3475,Z6602,(R u65 Z32 65)⟩,⟨Z917,Z4380,Z7510,Z917⟩,⟨(R u68 Z1848 68),(R Z4972 u79 79),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2607,(R Z5668 u106 106),Z2607,Z2607⟩⟩,⟨⟨Z248,Z3722,(R (R Z6878 u46 46) u47 47),Z248⟩,⟨(R Z1123 u94 94),Z4626,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2013,Z5080,Z2013,Z2013⟩,⟨(R u117 Z2745 117),(R Z5779 u106 106),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z436,(R Z3977 u78 78),Z7062,Z436⟩,⟨(R u121 Z1280 121),(R Z4768 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,(R Z5258 u106 106),Z2198,Z2198⟩,⟨(R u128 Z2902 128),Z6022,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4118 u79 79),(R Z7274 u46 46),(R Z650 u78 78)⟩,⟨(R (R u30 Z1521 30) u32 32),(R Z4869 u78 78),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨Z2376,Z5411,Z2376,Z2376⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6294,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3546,(R Z6673 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z976 4),Z4488,(R Z7639 u46 46),(R u4 Z976 4)⟩,⟨(R u53 Z1888 53),(R Z5005 u79 79),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2660,Z5704,Z2660,Z2660⟩⟩,⟨⟨Z295,Z3763,Z6915,Z295⟩,⟨Z1152,Z4677,Z1152,Z1152⟩,⟨Z2035,Z5142,Z2035,Z2035⟩,⟨(R u62 (R u53 Z2762 53) 62),Z5807,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨Z506,(R (R Z4012 u78 78) u106 106),Z7107,Z506⟩,⟨(R Z1335 u94 94),(R (R Z4789 u78 78) u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2233,(R Z5282 u124 124),Z2233,Z2233⟩,⟨(R u121 Z2930 121),(R Z6086 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z711,Z4174,(R Z7328 u46 46),Z711⟩,⟨(R u65 Z1698 65),(R Z4888 u78 78),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2449 u79 79),Z5536,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z6350,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3603,Z6737,(R u68 Z161 68)⟩,⟨(R u68 Z1013 68),Z4538,(R (R Z7778 u46 46) u95 95),(R u68 Z1013 68)⟩,⟨Z1952,(R Z5023 u79 79),Z1952,Z1952⟩,⟨Z2680,Z5727,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z341 4),Z3828,Z6944,(R u4 Z341 4)⟩,⟨Z1186,Z4720,Z1186,Z1186⟩,⟨Z2065,Z5168,Z2065,Z2065⟩,⟨(R u53 Z2819 53),Z5834,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4040 u78 78) u124 124),(R (R Z7167 u46 46) u47 47),(R u4 Z560 4)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z4821 u78 78),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2259,(R Z5307 u124 124),Z2259,Z2259⟩,⟨Z2946,(R Z6154 u46 46),Z2946,Z2946⟩⟩,⟨⟨Z773,Z4222,(R Z7393 u46 46),Z773⟩,⟨(R Z1763 u106 106),(R (R Z4911 u79 79) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u128 Z2488 128),Z5555,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3373,Z6426,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3430,Z6526,(R u65 Z20 65)⟩,⟨Z887,Z4286,(R Z7471 u47 47),Z887⟩,⟨Z1817,(R Z4943 u79 79),Z1817,Z1817⟩,⟨Z2560,Z5580,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z202 65),Z3686,(R Z6803 u47 47),(R u65 Z202 65)⟩,⟨Z1082,Z4596,(R (R Z7843 u46 46) u47 47),Z1082⟩,⟨(R Z1998 u47 47),(R Z5050 u79 79),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2729 53),(R Z5761 u106 106),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3877,(R Z7027 u46 46),(R u1 Z396 1)⟩,⟨Z1235,(R Z4754 u78 78),Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z5224,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2883 u64 64),Z5970,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z612,(R Z4098 u79 79),(R Z7229 u95 95),Z612⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z4855 u78 78),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2323,Z5386,Z2323,Z2323⟩,⟨(R u121 Z3036 121),Z6242,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3493,(R Z6618 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨Z940,Z4405,Z7520,Z940⟩,⟨(R u68 Z1857 68),(R (R Z4976 u79 79) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2611,(R Z5677 u124 124),Z2611,Z2611⟩⟩,⟨⟨Z254,Z3733,(R Z6897 u46 46),Z254⟩,⟨(R Z1127 u94 94),Z4645,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2021,(R Z5085 u124 124),Z2021,Z2021⟩,⟨(R u117 Z2750 117),(R Z5785 u106 106),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z459,(R Z3984 u78 78),Z7070,Z459⟩,⟨Z1291,(R (R Z4774 u78 78) u106 106),Z1291,Z1291⟩,⟨(R Z2214 u47 47),Z5264,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z2908,Z6042,Z2908,Z2908⟩⟩,⟨⟨(R u30 Z655 30),Z4126,(R Z7283 u46 46),(R u30 Z655 30)⟩,⟨Z1573,(R (R Z4873 u78 78) u124 124),Z1573,Z1573⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z5521,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨Z3211,(R Z6314 u95 95),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3560,Z6682,(R u4 Z143 4)⟩,⟨(R u4 Z984 4),Z4499,(R (R Z7657 u47 47) u95 95),(R u4 Z984 4)⟩,⟨(R u117 Z1907 117),(R (R Z5009 u79 79) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2665,(R Z5710 u106 106),Z2665,Z2665⟩⟩,⟨⟨Z306,Z3784,Z6926,Z306⟩,⟨Z1161,Z4689,Z1161,Z1161⟩,⟨Z2044,(R Z5149 u106 106),Z2044,Z2044⟩,⟨(R u117 Z2783 117),Z5813,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4020 u78 78),Z7122,(R Z518 u27 27)⟩,⟨(R Z1339 u94 94),(R Z4793 u78 78),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2237,Z5288,Z2237,Z2237⟩,⟨(R u121 Z2934 121),Z6102,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z719,Z4186,(R Z7349 u46 46),Z719⟩,⟨Z1720,(R Z4893 u78 78),Z1720,Z1720⟩,⟨Z2454,Z5541,Z2454,Z2454⟩,⟨Z3321,Z6370,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3633,Z6748,(R u68 Z165 68)⟩,⟨(R u53 Z1027 53),(R Z4556 u106 106),(R (R Z7787 u46 46) u95 95),(R u53 Z1027 53)⟩,⟨Z1962,(R Z5028 u79 79),Z1962,Z1962⟩,⟨Z2690,Z5734,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z351 4),Z3833,(R Z6978 u46 46),(R u4 Z351 4)⟩,⟨Z1205,(R (R Z4734 u78 78) u79 79),Z1205,Z1205⟩,⟨Z2070,(R Z5175 u124 124),Z2070,Z2070⟩,⟨(R u117 Z2833 117),Z5843,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4048 u78 78),Z7176,(R u4 Z566 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z4838 u78 78),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2267,(R Z5330 u106 106),Z2267,Z2267⟩,⟨(R u57 Z2950 57),Z6170,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z784 u32 32),Z4234,(R Z7420 u47 47),(R Z784 u32 32)⟩,⟨Z1779,(R Z4915 u79 79),Z1779,Z1779⟩,⟨(R u128 Z2492 128),Z5560,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3382,Z6442,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3412,Z6474,(R u1 Z8 1)⟩,⟨(R u1 Z817 1),(R Z4242 u124 124),(R Z7440 u46 46),(R u1 Z817 1)⟩,⟨Z1790,(R Z4923 u79 79),Z1790,Z1790⟩,⟨(R u128 Z2497 128),Z5566,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u68 Z170 68),Z3642,Z6768,(R u68 Z170 68)⟩,⟨(R u117 Z1058 117),(R Z4566 u106 106),Z7803,(R u117 Z1058 117)⟩,⟨Z1968,(R (R Z5033 u79 79) u124 124),Z1968,Z1968⟩,⟨(R Z2714 u124 124),Z5746,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u68 Z366 68),Z3859,(R Z7003 u95 95),(R u68 Z366 68)⟩,⟨Z1212,(R (R (R Z4741 u78 78) u79 79) u106 106),Z1212,Z1212⟩,⟨Z2080,Z5182,Z2080,Z2080⟩,⟨(R u117 Z2844 117),(R Z5854 u124 124),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4055 u79 79),(R Z7185 u47 47),(R u68 Z583 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z4843 u78 78),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R Z2291 u106 106) u124 124),Z5336,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 Z2955 57),Z6202,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3460,(R Z6581 u95 95),(R u65 Z25 65)⟩,⟨Z899,Z4300,(R (R Z7483 u46 46) u47 47),Z899⟩,⟨(R u4 Z1828 4),(R (R Z4949 u79 79) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2597,Z5654,Z2597,Z2597⟩⟩,⟨⟨(R u65 Z213 65),Z3707,(R (R Z6852 u46 46) u95 95),(R u65 Z213 65)⟩,⟨Z1103,Z4607,Z1103,Z1103⟩,⟨(R Z2003 u47 47),Z5059,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2738 117),(R Z5769 u106 106),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3883,Z7038,(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),(R Z4760 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2151,Z5229,Z2151,Z2151⟩,⟨Z2895,(R Z5994 u95 95),Z2895,Z2895⟩⟩,⟨⟨Z624,(R Z4105 u79 79),(R Z7259 u95 95),Z624⟩,⟨(R u30 Z1508 30),(R (R Z4861 u78 78) u106 106),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2334,Z5399,Z2334,Z2334⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6270,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3503,(R Z6642 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z954 91),Z4418,(R Z7557 u46 46),(R u91 Z954 91)⟩,⟨(R u68 Z1864 68),(R Z4994 u79 79),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2639,Z5693,Z2639,Z2639⟩⟩,⟨⟨(R Z276 u78 78),Z3741,Z6905,(R Z276 u78 78)⟩,⟨Z1134,Z4654,Z1134,Z1134⟩,⟨Z2026,Z5111,Z2026,Z2026⟩,⟨(R u62 (R u53 Z2755 53) 62),Z5792,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R Z487 u78 78),(R Z3993 u78 78),(R Z7079 u47 47),(R Z487 u78 78)⟩,⟨(R u30 Z1305 30),(R Z4779 u78 78),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2222,(R Z5270 u106 106),Z2222,Z2222⟩,⟨(R u57 Z2920 57),(R Z6066 u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u30 Z664 30),Z4146,Z7295,(R u30 Z664 30)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z4879 u78 78),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2432,Z5526,Z2432,Z2432⟩,⟨(R (R Z3237 u47 47) u61 61),Z6329,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3586,Z6716,(R u4 Z153 4)⟩,⟨(R u68 Z999 68),(R Z4516 u106 106),(R (R Z7682 u46 46) u47 47),(R u68 Z999 68)⟩,⟨(R u117 Z1917 117),(R (R Z5015 u79 79) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2670,Z5718,Z2670,Z2670⟩⟩,⟨⟨Z330,Z3800,Z6934,Z330⟩,⟨(R Z1176 u95 95),Z4706,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2055,(R Z5156 u106 106),Z2055,Z2055⟩,⟨Z2806,Z5823,Z2806,Z2806⟩⟩,⟨⟨(R Z541 u79 79),(R Z4032 u78 78),(R (R Z7141 u46 46) u95 95),(R Z541 u79 79)⟩,⟨(R u91 Z1377 91),(R Z4814 u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2242,(R Z5295 u124 124),Z2242,Z2242⟩,⟨(R u121 Z2939 121),Z6122,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z758,Z4197,(R Z7373 u46 46),Z758⟩,⟨Z1735,(R Z4900 u78 78),Z1735,Z1735⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z5546 u106 106),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3341,(R Z6390 u47 47),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3418,(R Z6500 u95 95),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),Z4268,(R Z7456 u95 95),(R u65 Z845 65)⟩,⟨Z1803,(R Z4931 u79 79),Z1803,Z1803⟩,⟨Z2502,Z5571,Z2502,Z2502⟩⟩,⟨⟨(R u68 Z174 68),Z3649,Z6780,(R u68 Z174 68)⟩,⟨(R u117 Z1065 117),(R Z4576 u106 106),(R (R Z7812 u46 46) u47 47),(R u117 Z1065 117)⟩,⟨Z1973,(R (R Z5039 u79 79) u124 124),Z1973,Z1973⟩,⟨(R Z2718 u124 124),(R Z5753 u106 106),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z373 68),Z3863,(R Z7007 u95 95),(R u68 Z373 68)⟩,⟨(R u96 Z1219 96),(R (R Z4745 u78 78) u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 Z2086 57),Z5189,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2848 117),(R Z5863 u124 124),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4068 u79 79),Z7196,(R u68 Z590 68)⟩,⟨Z1447,(R Z4848 u78 78),Z1447,Z1447⟩,⟨Z2295,Z5362,Z2295,Z2295⟩,⟨Z2999,(R Z6218 u46 46),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3470,(R (R Z6588 u46 46) u95 95),(R u65 Z29 65)⟩,⟨Z913,Z4374,Z7501,Z913⟩,⟨(R u4 Z1836 4),(R (R Z4969 u79 79) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2601,(R Z5665 u106 106),Z2601,Z2601⟩⟩,⟨⟨Z225,Z3716,Z6861,Z225⟩,⟨Z1115,Z4619,Z1115,Z1115⟩,⟨Z2009,(R Z5070 u124 124),Z2009,Z2009⟩,⟨(R u117 Z2742 117),(R Z5774 u106 106),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3911,Z7053,(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4764 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2161 u46 46),Z5234,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u128 Z2899 128),Z6010,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4111 u79 79) u124 124),(R Z7263 u95 95),(R (R Z647 u78 78) u79 79)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2345,Z5407,Z2345,Z2345⟩,⟨(R Z3074 u64 64),(R Z6282 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3538,(R Z6658 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨Z966,Z4480,Z7586,Z966⟩,⟨(R u53 Z1879 53),(R (R Z5002 u79 79) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2649,(R Z5699 u124 124),Z2649,Z2649⟩⟩,⟨⟨Z281,Z3760,Z6912,Z281⟩,⟨Z1146,Z4672,Z1146,Z1146⟩,⟨Z2030,Z5132,Z2030,Z2030⟩,⟨(R u53 Z2759 53),Z5798,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4005 u78 78),(R Z7091 u46 46),(R (R Z492 u78 78) u106 106)⟩,⟨Z1329,(R Z4785 u78 78),Z1329,Z1329⟩,⟨Z2228,Z5278,Z2228,Z2228⟩,⟨(R u57 Z2927 57),Z6078,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z707,Z4167,(R Z7303 u46 46),Z707⟩,⟨(R u65 Z1689 65),(R Z4884 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2439,Z5531,Z2439,Z2439⟩,⟨(R u128 Z3298 128),(R Z6338 u47 47),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3594,Z6732,(R u4 Z157 4)⟩,⟨(R u68 Z1008 68),Z4530,(R Z7723 u46 46),(R u68 Z1008 68)⟩,⟨(R Z1948 u46 46),(R (R Z5020 u79 79) u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2677,Z5724,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z335 4),Z3823,Z6941,(R u4 Z335 4)⟩,⟨(R Z1180 u95 95),(R Z4711 u124 124),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2061,Z5164,Z2061,Z2061⟩,⟨(R u53 Z2810 53),(R Z5829 u124 124),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4036 u78 78),(R Z7159 u46 46),(R u4 Z554 4)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z4818 u78 78),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2254,Z5303,Z2254,Z2254⟩,⟨(R u121 Z2943 121),Z6146,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z765,Z4210,(R Z7388 u46 46),Z765⟩,⟨(R Z1760 u106 106),(R Z4907 u79 79),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2485,Z5552,Z2485,Z2485⟩,⟨Z3355,(R Z6414 u95 95),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3425,Z6514,(R u1 Z16 1)⟩,⟨Z864,(R Z4276 u106 106),(R Z7464 u46 46),Z864⟩,⟨Z1814,(R Z4938 u79 79),Z1814,Z1814⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5576,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z181 1),Z3682,(R Z6789 u46 46),(R u1 Z181 1)⟩,⟨Z1076,(R Z4585 u106 106),(R Z7834 u47 47),Z1076⟩,⟨Z1977,(R Z5046 u79 79),Z1977,Z1977⟩,⟨(R u53 Z2725 53),(R Z5757 u106 106),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z387,Z3874,(R Z7019 u47 47),Z387⟩,⟨(R u96 Z1226 96),(R (R Z4750 u78 78) u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 Z2095 57),Z5203,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2878,Z5958,Z2878,Z2878⟩⟩,⟨⟨Z603,(R Z4088 u79 79),Z7200,Z603⟩,⟨(R Z1473 u61 61),(R Z4852 u78 78),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5379 u106 106) u124 124),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u57 Z3010 57),Z6226,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3488,Z6606,(R u65 Z33 65)⟩,⟨Z924,(R Z4382 u106 106),(R Z7513 u95 95),Z924⟩,⟨(R u68 Z1851 68),(R Z4973 u79 79),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2608,(R (R Z5669 u106 106) u124 124),Z2608,Z2608⟩⟩,⟨⟨Z249,Z3725,(R Z6879 u46 46),Z249⟩,⟨(R Z1124 u94 94),Z4632,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2014,Z5081,Z2014,Z2014⟩,⟨(R u117 Z2747 117),(R (R Z5780 u106 106) u124 124),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z440,(R Z3978 u78 78),(R Z7064 u46 46),Z440⟩,⟨Z1288,(R Z4770 u78 78),Z1288,Z1288⟩,⟨(R Z2210 u47 47),Z5261,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u128 Z2903 128),Z6030,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4119 u79 79),(R Z7275 u47 47),(R Z651 u79 79)⟩,⟨Z1567,(R Z4870 u78 78),Z1567,Z1567⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5412 u124 124),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6298,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3548,(R Z6674 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z978 4),Z4490,Z7641,(R u4 Z978 4)⟩,⟨(R u117 Z1900 117),(R Z5006 u79 79),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2661,(R Z5706 u124 124),Z2661,Z2661⟩⟩,⟨⟨Z301,Z3776,Z6917,Z301⟩,⟨Z1154,Z4678,Z1154,Z1154⟩,⟨Z2036,Z5144,Z2036,Z2036⟩,⟨(R u53 Z2763 53),(R Z5808 u124 124),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4013 u78 78),(R Z7114 u46 46),(R Z514 u27 27)⟩,⟨(R Z1336 u94 94),(R Z4790 u78 78),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2234,Z5284,Z2234,Z2234⟩,⟨(R u121 Z2931 121),(R Z6088 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z713,Z4175,(R Z7334 u95 95),Z713⟩,⟨(R u65 Z1700 65),(R Z4889 u78 78),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2450 u79 79),Z5537,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u128 (R (R Z3311 u124 124) u126 126) 128),Z6354,(R u128 (R (R Z3311 u124 124) u126 126) 128),(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3609,(R Z6739 u95 95),(R u68 Z162 68)⟩,⟨(R u68 Z1015 68),(R Z4542 u124 124),(R (R Z7779 u47 47) u95 95),(R u68 Z1015 68)⟩,⟨Z1954,(R Z5024 u79 79),Z1954,Z1954⟩,⟨Z2681,(R Z5729 u124 124),Z2681,Z2681⟩⟩,⟨⟨(R u4 Z345 4),Z3829,Z6965,(R u4 Z345 4)⟩,⟨Z1192,(R Z4727 u124 124),Z1192,Z1192⟩,⟨Z2066,Z5171,Z2066,Z2066⟩,⟨(R u53 Z2820 53),(R Z5836 u124 124),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4045 u78 78),(R Z7168 u46 46),(R u4 Z561 4)⟩,⟨Z1394,(R Z4822 u78 78),Z1394,Z1394⟩,⟨Z2261,Z5309,Z2261,Z2261⟩,⟨(R u62 (R u57 Z2947 57) 62),(R Z6156 u46 46),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R Z779 u32 32),Z4228,(R Z7407 u46 46),(R Z779 u32 32)⟩,⟨(R Z1764 u106 106),(R Z4912 u79 79),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2489,(R Z5556 u124 124),Z2489,Z2489⟩,⟨Z3375,Z6430,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3441,(R Z6570 u95 95),(R u65 Z21 65)⟩,⟨Z888,Z4290,(R Z7475 u46 46),Z888⟩,⟨Z1818,(R Z4944 u79 79),Z1818,Z1818⟩,⟨Z2576,(R Z5581 u124 124),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z206 65),Z3689,(R Z6825 u46 46),(R u65 Z206 65)⟩,⟨(R u30 Z1087 30),Z4600,(R Z7844 u46 46),(R u30 Z1087 30)⟩,⟨(R Z1999 u47 47),(R (R Z5051 u79 79) u124 124),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u53 Z2732 53),(R Z5764 u106 106),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3878,(R Z7028 u47 47),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R Z4756 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),(R Z5225 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2890 128),Z5974,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z614,(R Z4100 u79 79),(R Z7235 u47 47),Z614⟩,⟨(R Z1498 u94 94),(R (R Z4856 u78 78) u124 124),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2325,Z5390,Z2325,Z2325⟩,⟨(R u121 Z3037 121),Z6246,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3495,Z6622,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z941 u27 27),Z4406,(R Z7534 u95 95),(R Z941 u27 27)⟩,⟨(R u68 Z1859 68),(R Z4978 u79 79),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2613,Z5683,Z2613,Z2613⟩⟩,⟨⟨Z257,Z3735,(R Z6898 u47 47),Z257⟩,⟨(R Z1128 u94 94),Z4647,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2022,Z5087,Z2022,Z2022⟩,⟨(R u117 Z2751 117),(R (R Z5787 u106 106) u124 124),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z461,(R Z3985 u78 78),(R Z7073 u95 95),Z461⟩,⟨(R u30 Z1294 30),(R Z4775 u78 78),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2215 u47 47),(R Z5265 u124 124),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2914 57),Z6046,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z657,Z4128,(R Z7284 u47 47),Z657⟩,⟨(R (R Z1576 u27 27) u32 32),(R Z4875 u78 78),(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z5522 u106 106),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z6316 u95 95),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3581,(R (R Z6690 u46 46) u47 47),(R u4 Z144 4)⟩,⟨(R u4 Z986 4),Z4500,Z7673,(R u4 Z986 4)⟩,⟨(R u117 Z1909 117),(R Z5011 u79 79),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2666,(R Z5712 u106 106),Z2666,Z2666⟩⟩,⟨⟨Z317,Z3786,Z6927,Z317⟩,⟨Z1162,Z4691,Z1162,Z1162⟩,⟨Z2046,(R Z5150 u106 106),Z2046,Z2046⟩,⟨(R u117 Z2785 117),Z5818,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4021 u78 78),(R Z7124 u46 46),(R u91 Z522 91)⟩,⟨(R Z1340 u94 94),(R Z4794 u78 78),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2238,(R Z5289 u124 124),Z2238,Z2238⟩,⟨(R u121 Z2935 121),Z6106,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z722,Z4187,(R Z7364 u95 95),Z722⟩,⟨Z1723,(R Z4894 u78 78),Z1723,Z1723⟩,⟨Z2472,(R Z5542 u106 106),Z2472,Z2472⟩,⟨Z3325,Z6374,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3635,Z6749,(R u68 Z166 68)⟩,⟨(R u53 Z1032 53),(R Z4561 u106 106),(R (R Z7788 u47 47) u95 95),(R u53 Z1032 53)⟩,⟨Z1963,(R Z5029 u79 79),Z1963,Z1963⟩,⟨Z2692,(R Z5735 u124 124),Z2692,Z2692⟩⟩,⟨⟨(R u4 Z352 4),Z3835,(R Z6979 u47 47),(R u4 Z352 4)⟩,⟨(R Z1206 u32 32),(R (R Z4735 u78 78) u79 79),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2072,Z5177,Z2072,Z2072⟩,⟨(R u117 Z2834 117),Z5846,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4050 u79 79),(R Z7179 u95 95),(R u68 Z574 68)⟩,⟨(R Z1418 u27 27),(R (R Z4839 u78 78) u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2273,Z5331,Z2273,Z2273⟩,⟨(R u62 (R u57 Z2951 57) 62),Z6174,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u96 Z804 96),Z4236,(R Z7425 u95 95),(R u96 Z804 96)⟩,⟨Z1782,(R Z4916 u79 79),Z1782,Z1782⟩,⟨Z2493,Z5561,Z2493,Z2493⟩,⟨Z3385,Z6450,Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37428 ok37428)
