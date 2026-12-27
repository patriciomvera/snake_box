import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s39916 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3326247) (lf 8117423166527531106340) (lf 90119)) (node (lf 12148088997) (lf 783720896786710572) (lf 12148088997) (lf 12148088997)) (node (lf 963880284776317062) (lf 9372026971011221946454) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 811075) (lf 6124994653782087483412) (lf 811075) (lf 811075))) (node (node (lf 1646737) (lf 3424599) (lf 8117423177522647384120) (lf 1646737)) (node (lf 33538124849165) (lf 1008901980485697582) (lf 33538124849165) (lf 33538124849165)) (node (lf 6510223377) (lf 936839990213214246) (lf 6510223377) (lf 6510223377)) (node (lf 1941707) (lf 8560262109091584475156) (lf 1941707) (lf 1941707))) (node (node (lf 14161191059) (lf 3441023) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 116553870327862) (lf 3691421747) (lf 3691421747)) (node (lf 48934106587207) (lf 6493947545257412608012) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007251) (lf 7674728322658879438870) (lf 2007251) (lf 2007251))) (node (node (lf 14698111115) (lf 116556286296071) (lf 14698111115) (lf 14698111115)) (node (lf 105015911276715) (lf 1035930176930496570) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066907) (lf 6125012664882062114830) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204310257855) (lf 8560036935707285307424) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1335431) (lf 3359031) (lf 855775192826740774) (lf 1335431)) (node (lf 1035923583015338118) (lf 9371783753541599313964) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399367) (lf 1144034160576233562) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798918) (lf 720657308266528788) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476885643) (lf 3277149) (lf 891817184522125372) (lf 11476885643)) (node (lf 26941189349415) (lf 1135026964542472238) (lf 26941189349415) (lf 26941189349415)) (node (lf 6107619411) (lf 107758783856700) (lf 6107619411) (lf 6107619411)) (node (lf 1941677) (lf 6493974572352735019030) (lf 1941677) (lf 1941677))) (node (node (lf 12147957909) (lf 138550142418951) (lf 12147957909) (lf 12147957909)) (node (lf 64325524299797) (lf 1144031961552699446) (lf 64325524299797) (lf 64325524299797)) (node (lf 118211661586583) (lf 792710504258076684) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007253) (lf 720660606801412122) (lf 2007253) (lf 2007253))) (node (node (lf 120957017735316) (lf 1008926172224684122) (lf 120957017735316) (lf 120957017735316)) (node (lf 69823216705591) (lf 1144034160575987790) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305051) (lf 7674566188674247294990) (lf 15101305051) (lf 15101305051)) (node (lf 3326211) (lf 855771894291857440) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1613957) (lf 3178813) (lf 7010591507102250238000) (lf 1613957)) (node (lf 11879653541) (lf 1135026964408254508) (lf 11879653541) (lf 11879653541)) (node (lf 6107521091) (lf 1144052859253276774) (lf 6107521091) (lf 6107521091)) (node (lf 66528037642343) (lf 7674593213570546450452) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 95667176464518) (lf 3309929) (lf 7969930293024530235454) (lf 95667176464518)) (node (lf 105015105872015) (lf 8264979113515059462196) (lf 105015105872015) (lf 105015105872015)) (node (lf 51133264076883) (lf 990906273875329104) (lf 51133264076883) (lf 51133264076883)) (node (lf 17114718439) (lf 7010510428015306260502) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214797335) (lf 16912523318) (lf 2214797335) (lf 2214797335)) (node (lf 34638441930803) (lf 138554572144694) (lf 34638441930803) (lf 34638441930803)) (node (lf 66526963769429) (lf 999903580276637708) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781975) (lf 999895884634652698) (lf 16577781975) (lf 16577781975))) (node (node (lf 1288063580033433614) (lf 1035951068658057312) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 1564833) (lf 8855401042256591503444) (lf 1564833) (lf 1564833)) (node (lf 139653010940118) (lf 8117360104038119899150) (lf 139653010940118) (lf 139653010940118)) (node (lf 3260685) (lf 999906880153747488) (lf 3260685) (lf 3260685)))) (node (node (node (lf 335889) (lf 3375437) (lf 999903582692556848) (lf 335889)) (node (lf 11611234467) (lf 837765192095285294) (lf 11611234467) (lf 11611234467)) (node (lf 44535523106831) (lf 82470016352278) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175145129) (lf 8117396136133673811988) (lf 16175145129) (lf 16175145129))) (node (node (lf 14026940559) (lf 3424627) (lf 999917877820325958) (lf 14026940559)) (node (lf 11216124826914795094032) (lf 8855446060660679245876) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 117112149942421) (lf 6789041407241773760524) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175145137) (lf 7010591492808599076886) (lf 16175145137) (lf 16175145137))) (node (node (lf 12416458905) (lf 138550948454458) (lf 12416458905) (lf 12416458905)) (node (lf 66524279136281) (lf 9371900854828492554298) (lf 66524279136281) (lf 66524279136281)) (node (lf 1008925627905638600) (lf 8559955861018387841038) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2056379) (lf 999913476820959258) (lf 2056379) (lf 2056379))) (node (node (lf 12013838499) (lf 138553901228134) (lf 12013838499) (lf 12013838499)) (node (lf 117111478853827) (lf 9371981933915436531796) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101321433) (lf 999903580410855438) (lf 15101321433) (lf 15101321433)) (node (lf 3490079) (lf 8560036937906308562980) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155659) (lf 3457327) (lf 999917875538624548) (lf 155659)) (node (lf 30239724216359) (lf 9371729710346070769708) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 8855446081551400173658) (lf 1646665) (lf 1646665)) (node (lf 16443580613) (lf 7674521155976508391444) (lf 16443580613) (lf 16443580613))) (node (node (lf 7379454317793767374980) (lf 3178841) (lf 8117450199120411656248) (lf 7379454317793767374980)) (node (lf 97318390292621) (lf 7896161322331974303790) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353681) (lf 138000520937520) (lf 132506252353681) (lf 132506252353681)) (node (lf 1958059) (lf 5903651740395191353366) (lf 1958059) (lf 1958059))) (node (node (lf 12013756563) (lf 16912539653) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 16912072758) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419557713690646) (lf 7010483400919983849484) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2023603) (lf 8560181045397803286550) (lf 2023603) (lf 2023603))) (node (node (lf 10805797013) (lf 138552693284948) (lf 10805797013) (lf 10805797013)) (node (lf 1126004372998078634) (lf 9372026955618059157562) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9224371956933029675162) (lf 7010456380421731205134) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089201) (lf 7231916398394055458848) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1597579) (lf 3506487) (lf 7969849215037097885734) (lf 1597579)) (node (lf 3825541159) (lf 8043735273822407524396) (lf 3825541159) (lf 3825541159)) (node (lf 14564270277) (lf 9371981940512506298464) (lf 14564270277) (lf 14564270277)) (node (lf 131407277777063) (lf 7969714097152671875092) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9731940491) (lf 3440993) (lf 936857579513495612) (lf 9731940491)) (node (lf 34637904994319) (lf 1008901982096457774) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107586579) (lf 120952923586620) (lf 6107586579) (lf 6107586579)) (node (lf 8523751535) (lf 7674566193072293806102) (lf 8523751535) (lf 8523751535))) (node (node (lf 1237015) (lf 837768495797583924) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 138553095569462) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 8560081960708442816524) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523817079) (lf 999887088541499418) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214813719) (lf 1035947770123173978) (lf 2214813719) (lf 2214813719)) (node (lf 4228309039) (lf 1144037459110920270) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 8560009904213916385294) (lf 15101305045) (lf 15101305045)) (node (lf 3514795) (lf 122056528592928) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 3547567) (lf 8560118009296671146032) (lf 319495)) (node (lf 15637815465) (lf 1135030262943186988) (lf 15637815465) (lf 15637815465)) (node (lf 6241787979) (lf 139654889193592) (lf 6241787979) (lf 6241787979)) (node (lf 66527500754985) (lf 792714902304587796) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2214731791) (lf 3457387) (lf 8117540274411494113342) (lf 2214731791)) (node (lf 8781505959783715651750) (lf 138550545334324) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51133264076821) (lf 990910671921840216) (lf 51133264076821) (lf 51133264076821)) (node (lf 1974385) (lf 8117315072439892623382) (lf 1974385) (lf 1974385))) (node (node (lf 3825410069) (lf 102263641718842) (lf 3825410069) (lf 3825410069)) (node (lf 31339772698647) (lf 139654889193526) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769369) (lf 999913475881435148) (lf 66526963769369) (lf 66526963769369)) (node (lf 66527500640313) (lf 999900282681229338) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1319065) (lf 138553498271749) (lf 1319065) (lf 1319065)) (node (lf 1450145) (lf 8486484175180238897236) (lf 1450145) (lf 1450145)) (node (lf 53332555800609) (lf 7231952417295469838350) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178773) (lf 999907979665391648) (lf 3178773) (lf 3178773)))) (node (node (node (lf 598057) (lf 3359055) (lf 999913478297354288) (lf 598057)) (node (lf 12550791339) (lf 1008901980485500974) (lf 12550791339) (lf 12550791339)) (node (lf 12322920481182758518798) (lf 84669039607834) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 893003) (lf 936830091722719252) (lf 893003) (lf 893003))) (node (node (lf 11879587985) (lf 3375481) (lf 8560262142076933308496) (lf 11879587985)) (node (lf 11879702697) (lf 8855473082258443518004) (lf 11879702697) (lf 11879702697)) (node (lf 134704738771141) (lf 8559928838321111941132) (lf 134704738771141) (lf 134704738771141)) (node (lf 974965) (lf 999900282412793878) (lf 974965) (lf 974965))) (node (node (lf 1269787) (lf 119855827861582) (lf 1269787) (lf 1269787)) (node (lf 11511308765289750265880) (lf 8265123232001670463546) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1008925627905540248) (lf 6124994650483552600078) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2089087) (lf 1044957169676255258) (lf 2089087) (lf 2089087))) (node (node (lf 801734203301724323) (lf 138554572144647) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 954873085387358340) (lf 138552693162068) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15101321377) (lf 8560172033800502018062) (lf 15101321377) (lf 15101321377)) (node (lf 3244321) (lf 999895885305741348) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548899) (lf 3244337) (lf 999895885439959078) (lf 548899)) (node (lf 88859811084653856798556166) (lf 8043591158634331406380) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 8855473103149164445786) (lf 7047028807) (lf 7047028807)) (node (lf 16443285669) (lf 5903651739295679725588) (lf 16443285669) (lf 16443285669))) (node (node (lf 1812062219) (lf 3293529) (lf 999913478834225208) (lf 1812062219)) (node (lf 130304007577741) (lf 954858786567913518) (lf 130304007577741) (lf 130304007577741)) (node (lf 131956429430928) (lf 972874283179769904) (lf 131956429430928) (lf 131956429430928)) (node (lf 1126030764565676202) (lf 7010456384819777716246) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 10182836929063844724740) (lf 138550008913964) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12550824083) (lf 1008922871206674486) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 6789140486433576091660) (lf 119311441748119) (lf 119311441748119)) (node (lf 1126035163149123762) (lf 8560226081394077073430) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 14832328853) (lf 1035945571099918422) (lf 14832328853) (lf 14832328853)) (node (lf 9224227823600260169882) (lf 1008922871206674510) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810525) (lf 8117261024846317568014) (lf 1810525) (lf 1810525)) (node (lf 2072801) (lf 8560081971703559094304) (lf 2072801) (lf 2072801)))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 999906880556400678) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 1135023665873322028) (lf 7046766629) (lf 7046766629)) (node (lf 15638143177) (lf 138553498468448) (lf 15638143177) (lf 15638143177)) (node (lf 131407143297191) (lf 6493992585651732906004) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1171471) (lf 3359079) (lf 1044949469739221052) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 1135033561612337198) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295916691) (lf 936853182742134846) (lf 14295916691) (lf 14295916691)) (node (lf 7449927759) (lf 8560009908611962896406) (lf 7449927759) (lf 7449927759))) (node (node (lf 84023517546404981246148614) (lf 138550545121287) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702591025301) (lf 123153356161078) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076770979996205891734) (lf 999900281741705228) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800679) (lf 7010510430214329516058) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228128791) (lf 119854821228549) (lf 4228128791) (lf 4228128791)) (node (lf 12819325103) (lf 131949449314382) (lf 12819325103) (lf 12819325103)) (node (lf 123710025195735) (lf 7010510423617259749390) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211529) (lf 7674701306558673305632) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1368199) (lf 3260741) (lf 936845484885508144) (lf 1368199)) (node (lf 3154485291) (lf 1135039059036340268) (lf 3154485291) (lf 3154485291)) (node (lf 7315628113) (lf 138003608600588) (lf 7315628113) (lf 7315628113)) (node (lf 13282196222757367775272) (lf 7969786154746709934100) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 3288473613) (lf 3375473) (lf 8560280146579838173246) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 9371900851529957670964) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400632852) (lf 1044953867785887832) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510795824) (lf 792716001816215574) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5973155865) (lf 1008908577555300357) (lf 5973155865) (lf 5973155865)) (node (lf 93696104703966975552176150) (lf 1080966172667134010) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103972048137830297449857048) (lf 5534689832924518449166) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 13872496543862660726840) (lf 7231979445490303877146) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1843361) (lf 1144037459110920197) (lf 1843361) (lf 1843361)) (node (lf 13356277955) (lf 9371927890719907987540) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401323098144) (lf 855761998687207438) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3293461) (lf 999913477223612448) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384583) (lf 3490127) (lf 999920075367219248) (lf 1384583)) (node (lf 6862972516324592599178) (lf 837765193437495342) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7583965263) (lf 87967574491168) (lf 7583965263) (lf 7583965263)) (node (lf 909387) (lf 999903580813508628) (lf 909387) (lf 909387))) (node (node (lf 1204243) (lf 3473785) (lf 999920078051573848) (lf 1204243)) (node (lf 132503030833321) (lf 138550545678388) (lf 132503030833321) (lf 132503030833321)) (node (lf 134704470204565) (lf 7674512144379207122956) (lf 134704470204565) (lf 134704470204565)) (node (lf 974931) (lf 122055857504278) (lf 974931) (lf 974931))) (node (node (lf 6107127819) (lf 8926462030) (lf 6107127819) (lf 6107127819)) (node (lf 101716906541208) (lf 1135026965347778618) (lf 101716906541208) (lf 101716906541208)) (node (lf 12765696388745191374874) (lf 7010438366023221690382) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1720444884832075838) (lf 999889287967440928) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10773096719422698307588) (lf 16912523384) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 56630687948871) (lf 981902374564741206) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101305041) (lf 999913476015652878) (lf 15101305041) (lf 15101305041)) (node (lf 3195173) (lf 7674674287159932289060) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3277107) (lf 7674674288259443916838) (lf 1335429)) (node (lf 783718705347707014) (lf 1008900880973873196) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973352521) (lf 1080983765390327898) (lf 5973352521) (lf 5973352521)) (node (lf 134155989450916) (lf 8559982885914686996500) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 13624254603) (lf 3440987) (lf 8560262128882793775160) (lf 13624254603)) (node (lf 1062946280693907596) (lf 963865985822670894) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839167571) (lf 972878681226281016) (lf 5839167571) (lf 5839167571)) (node (lf 892973) (lf 8117261029244364079126) (lf 892973) (lf 892973))) (node (node (lf 10182981059645284720644) (lf 1008901982968873006) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 33538930286629) (lf 1144030862041055286) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415303) (lf 7010510422517748121612) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852433461) (lf 8560280124589605617686) (lf 7852433461) (lf 7852433461))) (node (node (lf 14832377997) (lf 138552827486294) (lf 14832377997) (lf 14832377997)) (node (lf 173726931255340) (lf 1008926169741606990) (lf 173726931255340) (lf 173726931255340)) (node (lf 6510321749) (lf 6493974567954688507918) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 7969822190140798730272) (lf 3195139) (lf 3195139)))) (node (node (node (lf 565253) (lf 3440955) (lf 999913477626265638) (lf 565253)) (node (lf 11342766245) (lf 1135024765384966188) (lf 11342766245) (lf 11342766245)) (node (lf 614467) (lf 1135039062928654438) (lf 614467) (lf 614467)) (node (lf 1071984270166769830) (lf 999889287162134548) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 81605370723237347941498886) (lf 3506535) (lf 7674728344649111994430) (lf 81605370723237347941498886)) (node (lf 97318524477583) (lf 1144052855495180334) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569923) (lf 138003609010238) (lf 14698569923) (lf 14698569923)) (node (lf 7449731119) (lf 999889287296352278) (lf 7449731119) (lf 7449731119))) (node (node (lf 117657945956486) (lf 123154228576310) (lf 117657945956486) (lf 117657945956486)) (node (lf 1098979476296319124) (lf 126451891093558) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287348821) (lf 972854491232043020) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798647) (lf 792718200839471130) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228079631) (lf 138553095938138) (lf 4228079631) (lf 4228079631)) (node (lf 139650796044462) (lf 139646433427534) (lf 139650796044462) (lf 139650796044462)) (node (lf 1144037465621479638) (lf 792711603769704462) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3326217) (lf 8560145022098342395936) (lf 3326217) (lf 3326217)))) (node (node (node (lf 335879) (lf 3211591) (lf 1044931877553012784) (lf 335879)) (node (lf 3154468875) (lf 810743594062610478) (lf 3154468875) (lf 3154468875)) (node (lf 12249052440094292082700) (lf 936826794463068174) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 15638257833) (lf 7010591491709087449108) (lf 15638257833) (lf 15638257833))) (node (node (lf 5436219409) (lf 3482023) (lf 999920076709396548) (lf 5436219409)) (node (lf 62125695688721) (lf 8855419039062914973748) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311307530437) (lf 5534662810227242549260) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507057856721) (lf 8117360108436166410262) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14563877015) (lf 102263507845178) (lf 14563877015) (lf 14563877015)) (node (lf 31339772813353) (lf 8486457139288823463994) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509769) (lf 666610814203101198) (lf 123709622509769) (lf 123709622509769)) (node (lf 1007675) (lf 8560145018799807512602) (lf 1007675) (lf 1007675))) (node (node (lf 3422871587) (lf 1080990361923141637) (lf 3422871587) (lf 3422871587)) (node (lf 14161600707) (lf 1135030265627541588) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212121) (lf 7305766415188206534670) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277079) (lf 8560262115688654241824) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384581) (lf 3424597) (lf 972878680487854136) (lf 1384581)) (node (lf 33538393350181) (lf 837765196256067630) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750412305) (lf 138003608764448) (lf 53331750412305) (lf 53331750412305)) (node (lf 614443) (lf 8560181044298291658772) (lf 614443) (lf 614443))) (node (node (lf 5570224147) (lf 3416479) (lf 5570224147) (lf 5570224147)) (node (lf 16174686377) (lf 1080966172666970166) (lf 16174686377) (lf 16174686377)) (node (lf 9002984002601856041108) (lf 6493929530858903093260) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 679987) (lf 7969849206241004863510) (lf 679987) (lf 679987))) (node (node (lf 10404369013426299748362) (lf 139647037456462) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 94905178124558541550665754) (lf 1008908579166224442) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610379350227) (lf 8117243010447808053262) (lf 122610379350227) (lf 122610379350227)) (node (lf 17114783935) (lf 7010510433512864399392) (lf 17114783935) (lf 17114783935))) (node (node (lf 11611185315) (lf 139654889193477) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821735768226848774) (lf 9371954913417183887446) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15101272225) (lf 999920073085517838) (lf 15101272225) (lf 15101272225)) (node (lf 3162407) (lf 855774093315112996) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155655) (lf 3457325) (lf 999903581887250468) (lf 155655)) (node (lf 12148121765) (lf 6862972516317008347180) (lf 12148121765) (lf 12148121765)) (node (lf 1035937878814244998) (lf 138552827379798) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811043) (lf 6493929535256949604372) (lf 811043) (lf 811043))) (node (node (lf 1384601) (lf 3473751) (lf 999903583229427768) (lf 1384601)) (node (lf 59926403915789) (lf 1035923578652573742) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965201) (lf 972868787232243750) (lf 7583965201) (lf 7583965201)) (node (lf 1941675) (lf 999920073488171028) (lf 1941675) (lf 1941675))) (node (node (lf 10403111059) (lf 3473791) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 119852807864374) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587159) (lf 7010456379322219577356) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007219) (lf 999906879482658838) (lf 2007219) (lf 2007219))) (node (node (lf 14698373275) (lf 116557293224020) (lf 14698373275) (lf 14698373275)) (node (lf 105015911276699) (lf 1135033562417643578) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245001371) (lf 6493947546356924235790) (lf 122610245001371) (lf 122610245001371)) (node (lf 9408965512754617893054) (lf 6789194540624220913696) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597575) (lf 3408183) (lf 122056931246118) (lf 1597575)) (node (lf 1384489) (lf 1008900880974069804) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 1144052858447970394) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798886) (lf 7010483405318030360596) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624369291) (lf 3318163) (lf 936853181466918972) (lf 13624369291)) (node (lf 26941189349391) (lf 9371927869829187059758) (lf 26941189349391) (lf 26941189349391)) (node (lf 5839151171) (lf 108858295500860) (lf 5839151171) (lf 5839151171)) (node (lf 16980484269) (lf 6789122477532624715798) (lf 16980484269) (lf 16980484269))) (node (node (lf 14295441557) (lf 138550143148078) (lf 14295441557) (lf 14295441557)) (node (lf 93091568025198314593337364) (lf 1008926169741606966) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068487) (lf 7010555458514021908492) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007221) (lf 7010483408616565243930) (lf 2007221) (lf 2007221))) (node (node (lf 120957017735308) (lf 1008926169741606919) (lf 120957017735308) (lf 120957017735308)) (node (lf 4228341807) (lf 1035951066443415630) (lf 4228341807) (lf 4228341807)) (node (lf 139103053766869) (lf 7969714093854136991758) (lf 139103053766869) (lf 139103053766869)) (node (lf 3416479) (lf 936836688792485920) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 3244349) (lf 7674674293757002055728) (lf 1105927)) (node (lf 12416524453) (lf 9371927868729675431980) (lf 12416524453) (lf 12416524453)) (node (lf 14698504387) (lf 138554572210288) (lf 14698504387) (lf 14698504387)) (node (lf 62129454243913) (lf 999890386673778708) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 95667109314694) (lf 3342697) (lf 8117504245614475083838) (lf 95667109314694)) (node (lf 131403384938639) (lf 8855274923874838855732) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972369429) (lf 1130524466708447312) (lf 48933972369429) (lf 48933972369429)) (node (lf 16040911023) (lf 7231871356900223533078) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410071) (lf 16911876103) (lf 3825410071) (lf 3825410071)) (node (lf 31339772796967) (lf 1144046255204073526) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287332377) (lf 7674728317161321299980) (lf 53332287332377) (lf 53332287332377)) (node (lf 139654554501334) (lf 8560081968405024210970) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 1318945) (lf 1080987064797626464) (lf 1318945) (lf 1318945)) (node (lf 12416589985) (lf 1135024768069320788) (lf 12416589985) (lf 12416589985)) (node (lf 139652943790294) (lf 999895883829346318) (lf 139652943790294) (lf 139652943790294)) (node (lf 3293453) (lf 8560172043696106668064) (lf 3293453) (lf 3293453)))) (node (node (node (lf 598033) (lf 3440973) (lf 8560145030894435418160) (lf 598033)) (node (lf 12550774955) (lf 954858784151748654) (lf 12550774955) (lf 12550774955)) (node (lf 43435743043599) (lf 1130517865746268182) (lf 43435743043599) (lf 43435743043599)) (node (lf 1080992019110232232) (lf 999900282278576148) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10805715085) (lf 3473779) (lf 8560262136579375169606) (lf 10805715085)) (node (lf 11216124826914660876304) (lf 1008905280631341108) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 121510599237829) (lf 7010402336126691033100) (lf 121510599237829) (lf 121510599237829)) (node (lf 132506789224625) (lf 7674674279463350894614) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14563942553) (lf 1144016568860000314) (lf 14563942553) (lf 14563942553)) (node (lf 66524279119913) (lf 8265105217603160948794) (lf 66524279119913) (lf 66524279119913)) (node (lf 8265118743802991411352) (lf 5682272792713718054926) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 16980549853) (lf 8560226083593100328986) (lf 16980549853) (lf 16980549853))) (node (node (lf 11476983971) (lf 138553901244518) (lf 11476983971) (lf 11476983971)) (node (lf 13490495683) (lf 1080980466855444564) (lf 13490495683) (lf 13490495683)) (node (lf 123710025179297) (lf 8560145012202737745934) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522847) (lf 6789194542823244169252) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 286731) (lf 3506479) (lf 6789194543922755797030) (lf 286731)) (node (lf 56628540137507) (lf 6862999537914772619308) (lf 56628540137507) (lf 56628540137507)) (node (lf 4899528773) (lf 1008926171352268890) (lf 4899528773) (lf 4899528773)) (node (lf 16443580581) (lf 7969669061156398088212) (lf 16443580581) (lf 16443580581))) (node (node (lf 1138699) (lf 3211609) (lf 7674737348549831868472) (lf 1138699)) (node (lf 95119232770189) (lf 8043735274921919152174) (lf 95119232770189) (lf 95119232770189)) (node (lf 131956429430984) (lf 855780692867924016) (lf 131956429430984) (lf 131956429430984)) (node (lf 2056395) (lf 6493947550754970746902) (lf 2056395) (lf 2056395))) (node (node (lf 14161240211) (lf 1080958476085460999) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 139646433083446) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419007622332438) (lf 7674566187574735667212) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056403) (lf 7969930271034297679894) (lf 2056403) (lf 2056403))) (node (node (lf 10805797005) (lf 1144030862511161428) (lf 10805797005) (lf 10805797005)) (node (lf 1126004372998078618) (lf 138550948331578) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956933029609626) (lf 7231817309306648477710) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2089185) (lf 7674638256163890004000) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1335443) (lf 3522871) (lf 8117423167627042734118) (lf 1335443)) (node (lf 7046766631) (lf 8265096202707324796972) (lf 7046766631) (lf 7046766631)) (node (lf 15638012101) (lf 1080987063925211232) (lf 15638012101) (lf 15638012101)) (node (lf 135805324288199) (lf 8117288049742616723476) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11610988683) (lf 3473761) (lf 972891874627551292) (lf 11610988683)) (node (lf 34637770711055) (lf 1135030263077404718) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430150867) (lf 14898978876) (lf 14430150867) (lf 14430150867)) (node (lf 7584211023) (lf 7969714098252183502870) (lf 7584211023) (lf 7584211023))) (node (node (lf 3691192343) (lf 1008905281503756340) (lf 3691192343) (lf 3691192343)) (node (lf 99517816152213) (lf 1144034160575987766) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 7010591487311040937996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147495) (lf 8560009910810986151962) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214813711) (lf 1080983764853276677) (lf 2214813711) (lf 2214813711)) (node (lf 69823216672815) (lf 1080990361923141710) (lf 69823216672815) (lf 69823216672815)) (node (lf 16980386013) (lf 7010501416418004992014) (lf 16980386013) (lf 16980386013)) (node (lf 3547567) (lf 1044923081459990560) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 3424579) (lf 855780690384879664) (lf 581639)) (node (lf 15637881001) (lf 9371954890327439704108) (lf 15637881001) (lf 15637881001)) (node (lf 5436432397) (lf 16845135932) (lf 5436432397) (lf 5436432397)) (node (lf 66528037642313) (lf 7010555462912068419604) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3288473615) (lf 3506539) (lf 999917877283455038) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 8265096207105371308084) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972254741) (lf 1130524467245318232) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129454063665) (lf 999890386807996438) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972893717) (lf 954865384644313146) (lf 5972893717) (lf 5972893717)) (node (lf 34638307581975) (lf 954865381221711930) (lf 34638307581975) (lf 34638307581975)) (node (lf 103971162662587912732344344) (lf 8560226075896518934540) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 13872496543863466164312) (lf 8560117997202043240474) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15100813465) (lf 138553498574944) (lf 15100813465) (lf 15100813465)) (node (lf 104465954111648) (lf 8855419056655101018196) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332555735073) (lf 7674674275065304383502) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195157) (lf 8560181050895361425440) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79791760605869320014184452) (lf 3408207) (lf 8560226095687728234544) (lf 79791760605869320014184452)) (node (lf 11745452171) (lf 95665565122606) (lf 11745452171) (lf 11745452171)) (node (lf 12322920480632667160590) (lf 972862188551864346) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 892971) (lf 122055723286548) (lf 892971) (lf 892971))) (node (node (lf 14027071633) (lf 3408249) (lf 999920077514702928) (lf 14027071633)) (node (lf 11879702673) (lf 1135033562014990388) (lf 11879702673) (lf 11879702673)) (node (lf 119311307415701) (lf 5903624713299868942348) (lf 119311307415701) (lf 119311307415701)) (node (lf 958563) (lf 8560117995003019984918) (lf 958563) (lf 958563))) (node (node (lf 3959644179) (lf 123154362794062) (lf 3959644179) (lf 3959644179)) (node (lf 11511308765289616048152) (lf 8486484160886587736122) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1008925627771322520) (lf 6493929531958414721038) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1720444884832141422) (lf 6493992592248802672672) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1351717) (lf 138554572333168) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1144030862041350228) (lf 1630279) (lf 1630279)) (node (lf 123709890961617) (lf 7674737325460087685134) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277089) (lf 828752495416639524) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260721) (lf 8560081975002093977638) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 1135006073687015468) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416069) (lf 1035947769116541018) (lf 5436416069) (lf 5436416069)) (node (lf 134156258181316) (lf 6493947549655459119124) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 9597722763) (lf 3342681) (lf 8560226100085774745656) (lf 9597722763)) (node (lf 792728653582860428) (lf 1135023666007539758) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898621072) (lf 138003608895536) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1941613) (lf 7231817313704694988822) (lf 1941613) (lf 1941613))) (node (node (lf 10182981044251920580612) (lf 138550008184839) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 837768498751226002) (lf 1080980466318344246) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610110881991) (lf 7010501415318493364236) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007157) (lf 999917874599100438) (lf 2007157) (lf 2007157))) (node (node (lf 14832328845) (lf 1080981567373705302) (lf 14832328845) (lf 14832328845)) (node (lf 33539064504365) (lf 116556286296142) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555817045) (lf 999883789201260558) (lf 53332555817045) (lf 53332555817045)) (node (lf 1974497) (lf 828750296393383968) (lf 1974497) (lf 1974497)))) (node (node (node (lf 106501) (lf 3309881) (lf 999907980068044838) (lf 106501)) (node (lf 3825606697) (lf 9371900847131911159852) (lf 3825606697) (lf 3825606697)) (node (lf 8560262142083443769540) (lf 1144037459111116896) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 135805189808295) (lf 6789140490831622602772) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5301739535) (lf 3408231) (lf 990910671452045372) (lf 5301739535)) (node (lf 91277957943849737030778894) (lf 1135039059170557998) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698602707) (lf 1130517868430622782) (lf 14698602707) (lf 14698602707)) (node (lf 7449927727) (lf 6789140491931134230550) (lf 7449927727) (lf 7449927727))) (node (node (lf 118207768879251) (lf 138550545801268) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702322458773) (lf 138553498271798) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061472918) (lf 8560117989505461846028) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800663) (lf 999890387076431898) (lf 8523800663) (lf 8523800663))) (node (node (lf 4228128783) (lf 119855693889626) (lf 4228128783) (lf 4228128783)) (node (lf 17114325179) (lf 138554572144718) (lf 17114325179) (lf 17114325179)) (node (lf 140202833862875) (lf 7305658328797149446158) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227913) (lf 7969849211738563002400) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1630343) (lf 3293509) (lf 972874282441343024) (lf 1630343)) (node (lf 3959791659) (lf 138550008807468) (lf 3959791659) (lf 3959791659)) (node (lf 6241787917) (lf 792711606386950158) (lf 6241787917) (lf 6241787917)) (node (lf 13282196226605859799080) (lf 8117360107336654782484) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 5435957261) (lf 3408241) (lf 1044957172092174398) (lf 5435957261)) (node (lf 1450033) (lf 8855401024664405458996) (lf 1450033) (lf 1450033)) (node (lf 102762974708232082422267924) (lf 138003609256028) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13577312604388730732592) (lf 7010555464011580047382) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10268893333) (lf 1008908577555300359) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730989123407757334) (lf 138550947987514) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709622509781) (lf 5682263785514463297550) (lf 123709622509781) (lf 123709622509781)) (node (lf 13872496542763149099064) (lf 7674701303260138422298) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 15100813457) (lf 1144037459580928096) (lf 15100813457) (lf 15100813457)) (node (lf 13624713411) (lf 8486511196778003169364) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401323032608) (lf 936826793187835918) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3326229) (lf 8560226086891635212320) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646727) (lf 3539279) (lf 855785088431390776) (lf 1646727)) (node (lf 1417261) (lf 8043618181331607306286) (lf 1417261) (lf 1417261)) (node (lf 5436465169) (lf 1130507970812559392) (lf 5436465169) (lf 5436465169)) (node (lf 909355) (lf 8560145015501272629268) (lf 909355) (lf 909355))) (node (node (lf 1543675923) (lf 3506553) (lf 1044957174105440348) (lf 1543675923)) (node (lf 11879686289) (lf 1144013269855305780) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 999880490532110348) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974899) (lf 1044917583901851670) (lf 974899) (lf 974899))) (node (node (lf 6107389979) (lf 9060679758) (lf 6107389979) (lf 6107389979)) (node (lf 1531963) (lf 9371927876426256826426) (lf 1531963) (lf 1531963)) (node (lf 12765696388745191309338) (lf 7305586271203111387150) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 14093884496544902529086) (lf 8560027928508030550048) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10773132748219717271556) (lf 16912416775) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 98530627489893313900199942) (lf 1135026967226826838) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101304993) (lf 8560226076996030562318) (lf 15101304993) (lf 15101304993)) (node (lf 3227941) (lf 7969822192339821985828) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 8117396146029278461990) (lf 1597573)) (node (lf 8486285992611741450374) (lf 138550008266796) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094345) (lf 1135039062123348058) (lf 7047094345) (lf 7047094345)) (node (lf 134156257886372) (lf 6125039689778361270292) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 10403045515) (lf 3473755) (lf 999920075904090168) (lf 10403045515)) (node (lf 1062944631225090188) (lf 1135024765519183918) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107603027) (lf 122058139525176) (lf 6107603027) (lf 6107603027)) (node (lf 1974509) (lf 999883789738131478) (lf 1974509) (lf 1974509))) (node (node (lf 12147925139) (lf 1008901983103090734) (lf 12147925139) (lf 12147925139)) (node (lf 33538930286613) (lf 1035945568885194806) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441649815) (lf 7674593209172499939340) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072821) (lf 1044957169407819798) (lf 2072821) (lf 2072821))) (node (node (lf 14832279693) (lf 138552827502678) (lf 14832279693) (lf 14832279693)) (node (lf 1564735) (lf 1080983764853276750) (lf 1564735) (lf 1564735)) (node (lf 1567305453124927572) (lf 6789122473134578204686) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 3227907) (lf 8117396142730743578656) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1155205) (lf 3473723) (lf 8560226090190170095654) (lf 1155205)) (node (lf 11879653543) (lf 8265123224305089069100) (lf 11879653543) (lf 11879653543)) (node (lf 745547) (lf 9372026979807314968678) (lf 745547) (lf 745547)) (node (lf 1108013067185733798) (lf 6494001592850987663380) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 96216999387275) (lf 3178857) (lf 7674737351848366751806) (lf 96216999387275)) (node (lf 105015240155279) (lf 138550545137716) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698569875) (lf 138003609059396) (lf 14698569875) (lf 14698569875)) (node (lf 16175194343) (lf 6494001593950499291158) (lf 16175194343) (lf 16175194343))) (node (node (lf 117657878806662) (lf 123154362794038) (lf 117657878806662) (lf 117657878806662)) (node (lf 9002839869819446395028) (lf 138553900974134) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882133) (lf 122055186415628) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986667575) (lf 7010555466210603302938) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228046863) (lf 1144034161046044762) (lf 4228046863) (lf 4228046863)) (node (lf 12819308705) (lf 139654889193550) (lf 12819308705) (lf 12819308705)) (node (lf 123160269373654) (lf 7010555459613533536270) (lf 123160269373654) (lf 123160269373654)) (node (lf 3178765) (lf 7674728328156437577760) (lf 3178765) (lf 3178765)))) (node (node (node (lf 598023) (lf 3260743) (lf 7674701315354766327856) (lf 598023)) (node (lf 3959775267) (lf 7896017207143898185774) (lf 3959775267) (lf 3959775267)) (node (lf 12249124497688330010636) (lf 138003608616974) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 132506789404873) (lf 7231952420594004721684) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956877) (lf 3506545) (lf 7969930297422576746566) (lf 9731956877)) (node (lf 62125695672361) (lf 981883682867068980) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307530389) (lf 5903597691702104670220) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175177937) (lf 999895884366217238) (lf 16175177937) (lf 16175177937))) (node (node (lf 10805780629) (lf 102263642062906) (lf 10805780629) (lf 10805780629)) (node (lf 31339772813337) (lf 8855392020763685584954) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622509721) (lf 7010429358823966933006) (lf 123709622509721) (lf 123709622509721)) (node (lf 2072827) (lf 999906879751094298) (lf 2072827) (lf 2072827))) (node (node (lf 87650737709102135901454371) (lf 1080990363466727526) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 945866985711370435) (lf 9371954912317672259668) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 15101321437) (lf 7674701296663068655630) (lf 15101321437) (lf 15101321437)) (node (lf 3162395) (lf 999920074293477408) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1646725) (lf 3473749) (lf 122058139205688) (lf 1646725)) (node (lf 26941055082509) (lf 1135009372356165678) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223433) (lf 90166597746724) (lf 6510223433) (lf 6510223433)) (node (lf 109412288176133264657432618) (lf 999913476418306068) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 102262634922038) (lf 16174686353) (lf 16174686353)) (node (lf 9003002017000365523092) (lf 7010438364923710062604) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 111830139851395718072385586) (lf 8117423158830949711894) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12550627475) (lf 963886877550231636) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 1135030263882711098) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610379350219) (lf 999881590177972238) (lf 122610379350219) (lf 122610379350219)) (node (lf 17114718431) (lf 7674593220167616217120) (lf 17114718431) (lf 17114718431))) (node (node (lf 12148056227) (lf 139654889250942) (lf 12148056227) (lf 12148056227)) (node (lf 118210990497987) (lf 8855473100950141190230) (lf 118210990497987) (lf 118210990497987)) (node (lf 15101206689) (lf 1044957168870948878) (lf 15101206689) (lf 15101206689)) (node (lf 3211559) (lf 936838887815741476) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 286727) (lf 3359023) (lf 999907979933827108) (lf 286727)) (node (lf 6641602578041397330052) (lf 8264925065921484406828) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575462789254) (lf 1144052858179534934) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15906709701) (lf 6789077440436839301140) (lf 15906709701) (lf 15906709701))) (node (node (lf 1646745) (lf 3490135) (lf 8560145035292481929272) (lf 1646745)) (node (lf 90673421238059478307651620) (lf 138550142681134) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192777) (lf 138003608813606) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056431) (lf 8560280123490093989908) (lf 2056431) (lf 2056431))) (node (node (lf 12013723795) (lf 3506559) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 123151745400886) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 999883789067042828) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056439) (lf 7674737329858134196246) (lf 2056439) (lf 2056439))) (node (node (lf 120409073868939) (lf 138552692867077) (lf 120409073868939) (lf 120409073868939)) (node (lf 105015911211163) (lf 9371981919621785370682) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 6789095451536813932558) (lf 120410684874907) (lf 120410684874907)) (node (lf 17114833121) (lf 792721499374354464) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 1204363) (lf 3424567) (lf 1044926379994873894) (lf 1204363)) (node (lf 2751782949) (lf 138550008463404) (lf 2751782949) (lf 2751782949)) (node (lf 15638012103) (lf 8855473106447699329120) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563297027211302) (lf 7231844334202947633172) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1155085) (lf 3375457) (lf 972881979022753852) (lf 1155085)) (node (lf 34637904994343) (lf 8486511175887282241582) (lf 34637904994343) (lf 34637904994343)) (node (lf 5839151123) (lf 114355853721660) (lf 5839151123) (lf 5839151123)) (node (lf 1957999) (lf 720658407778156566) (lf 1957999) (lf 1957999))) (node (node (lf 14295670933) (lf 98965106638900) (lf 14295670933) (lf 14295670933)) (node (lf 93091568007182266614972436) (lf 1080983764853276726) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122609976533143) (lf 7674638245168773726220) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443416757) (lf 7674566195271317061658) (lf 16443416757) (lf 16443416757))) (node (node (lf 120956615032972) (lf 1008926172358901850) (lf 120956615032972) (lf 120956615032972)) (node (lf 69823216705583) (lf 123153356161102) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832853205) (lf 8117288046444081840142) (lf 14832853205) (lf 14832853205)) (node (lf 3449251) (lf 972865486348320800) (lf 3449251) (lf 3449251)))) (node (node (node (lf 122887) (lf 3309885) (lf 7969822198936891752496) (lf 122887)) (node (lf 15637749925) (lf 8855446056262632734764) (lf 15637749925) (lf 15637749925)) (node (lf 14698504331) (lf 1144046255204139120) (lf 14698504331) (lf 14698504331)) (node (lf 62129454243881) (lf 8560036929110215540756) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1187857) (lf 3359083) (lf 999913479236878398) (lf 1187857)) (node (lf 131404458745999) (lf 1135009372758818868) (lf 131404458745999) (lf 131404458745999)) (node (lf 46734814781461) (lf 122059750137936) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114718383) (lf 7674593214670058078230) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972893719) (lf 16912539702) (lf 5972893719) (lf 5972893719)) (node (lf 34638441930791) (lf 16912416822) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426865737) (lf 999906878811570188) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528306077785) (lf 7010591495007622332442) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 6509830161) (lf 123154228772960) (lf 6509830161) (lf 6509830161)) (node (lf 1515697) (lf 9371909876321398472788) (lf 1515697) (lf 1515697)) (node (lf 1843297) (lf 8560081961807954444302) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 7674737335355692335136) (lf 3326221) (lf 3326221)))) (node (node (node (lf 335897) (lf 3457357) (lf 7674728336952530599984) (lf 335897)) (node (lf 11611234443) (lf 963865983540707374) (lf 11611234443) (lf 11611234443)) (node (lf 12322920481182758551622) (lf 972859989528608790) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 909421) (lf 8560117993903508357140) (lf 909421) (lf 909421))) (node (node (lf 11879456909) (lf 3506547) (lf 999920076843614278) (lf 11879456909)) (node (lf 11879702701) (lf 1135030263480057908) (lf 11879702701) (lf 11879702701)) (node (lf 134705007239381) (lf 7674485122781442850828) (lf 134705007239381) (lf 134705007239381)) (node (lf 16174948529) (lf 7969822184643240591382) (lf 16174948529) (lf 16174948529))) (node (node (lf 14564139161) (lf 1144016568994218042) (lf 14564139161) (lf 14564139161)) (node (lf 66524279119897) (lf 8486466146488078221370) (lf 66524279119897) (lf 66524279119897)) (node (lf 1008925627905638552) (lf 5903633721598635327502) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 16980484317) (lf 999917874867535898) (lf 16980484317) (lf 16980484317))) (node (node (lf 12013854883) (lf 138554572144645) (lf 12013854883) (lf 12013854883)) (node (lf 14295802051) (lf 1135039061720694868) (lf 14295802051) (lf 14295802051)) (node (lf 15101321425) (lf 7674728318260832927758) (lf 15101321425) (lf 15101321425)) (node (lf 3178785) (lf 792723698397610020) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286739) (lf 3522863) (lf 792724797909237798) (lf 286739)) (node (lf 56628540203047) (lf 810742496161595436) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416071) (lf 1135030266030194778) (lf 5436416071) (lf 5436416071)) (node (lf 15637979301) (lf 999881590580625428) (lf 15637979301) (lf 15637979301))) (node (node (lf 1006739467) (lf 3227993) (lf 8117459206319666413624) (lf 1006739467)) (node (lf 97318390243469) (lf 8265096203806836424750) (lf 97318390243469) (lf 97318390243469)) (node (lf 123159329702032) (lf 936845486160740400) (lf 123159329702032) (lf 123159329702032)) (node (lf 2056363) (lf 6789095455934860443670) (lf 2056363) (lf 2056363))) (node (node (lf 7748434236364146507923) (lf 94566053412871) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 963886874261880886) (lf 12148170899) (lf 12148170899)) (node (lf 122610110882003) (lf 999887087601975308) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056371) (lf 8117504223624242528278) (lf 2056371) (lf 2056371))) (node (node (lf 14832378011) (lf 1144030862645379156) (lf 14832378011) (lf 14832378011)) (node (lf 1126004372998013082) (lf 1144016568390189114) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224362949183415074970) (lf 7674539167076483022862) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16980517089) (lf 7969786161343779700768) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 1597587) (lf 3178809) (lf 999903582021468198) (lf 1597587)) (node (lf 3288670245) (lf 8855392013067104190508) (lf 3288670245) (lf 3288670245)) (node (lf 14564335817) (lf 1135039062526001248) (lf 14564335817) (lf 14564335817)) (node (lf 135805324288167) (lf 999887088138846228) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11611021453) (lf 3490145) (lf 990906273405468732) (lf 11611021453)) (node (lf 91277957943850287122169894) (lf 9371954891426951331886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698586323) (lf 16846143548) (lf 14698586323) (lf 14698586323)) (node (lf 7584210991) (lf 8117288050842128351254) (lf 7584210991) (lf 7584210991))) (node (node (lf 3691175955) (lf 138550545121285) (lf 3691175955) (lf 3691175955)) (node (lf 101716973625493) (lf 1035951066443415606) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 7231952416195958210572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 999889287564787738) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228128795) (lf 1080983764853276679) (lf 4228128795) (lf 4228128795)) (node (lf 8523341879) (lf 138553900974158) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 7674584203072756809742) (lf 16980353237) (lf 16980353237)) (node (lf 3383707) (lf 7231979448788838760480) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1171591) (lf 3178821) (lf 882802288551755824) (lf 1171591)) (node (lf 8560118009301034123428) (lf 8855473077860397006892) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6241787973) (lf 828739303894351884) (lf 6241787973) (lf 6241787973)) (node (lf 66528037642281) (lf 7231916391796985692180) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5435957263) (lf 3539307) (lf 8560262132181328658494) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 8855392017465150701620) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 51132995510293) (lf 122060287008856) (lf 51132995510293) (lf 51132995510293)) (node (lf 13577312605488510992464) (lf 8560036930209727168534) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825475609) (lf 963872583899070522) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730989123407855654) (lf 981886979388588090) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103972048106303450790821912) (lf 999917873928011788) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 13872496543863466164280) (lf 855768595756974106) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1319057) (lf 138553498271751) (lf 1319057) (lf 1319057)) (node (lf 4765294659) (lf 981901275053113428) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 999900281875922958) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227925) (lf 7969930276531855818784) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1187975) (lf 3440975) (lf 999917876343930928) (lf 1187975)) (node (lf 12550758563) (lf 138550142484526) (lf 12550758563) (lf 12550758563)) (node (lf 1712209) (lf 138003608715290) (lf 1712209) (lf 1712209)) (node (lf 909411) (lf 1044916484390223892) (lf 909411) (lf 909411))) (node (node (lf 14027202705) (lf 3424633) (lf 8560280156475442823248) (lf 14027202705)) (node (lf 16174686383) (lf 1135039059573211188) (lf 16174686383) (lf 16174686383)) (node (lf 134704738771093) (lf 6493920523659648335884) (lf 134704738771093) (lf 134704738771093)) (node (lf 958547) (lf 855766396733718550) (lf 958547) (lf 958547))) (node (node (lf 6107127827) (lf 126450682937349) (lf 6107127827) (lf 6107127827)) (node (lf 12416622761) (lf 8855419042361449857082) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 6789077437138304417806) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529086) (lf 6789140497428692369440) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 29140078338083) (lf 1144046255204073479) (lf 29140078338083) (lf 29140078338083)) (node (lf 47834058006599) (lf 1144052858045317204) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101305049) (lf 999907978457432078) (lf 15101305049) (lf 15101305049)) (node (lf 3391779) (lf 7010591500505180471332) (lf 3391779) (lf 3391779))))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 828753594928267302) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 837764092583657516) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973286981) (lf 1135033564565127258) (lf 5973286981) (lf 5973286981)) (node (lf 134156258181284) (lf 7674539170375017906196) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 10403029131) (lf 3359067) (lf 8117540271112959230008) (lf 10403029131)) (node (lf 1062946280693907620) (lf 9371900848231422787630) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1080987069898621072) (lf 101161714024504) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 925805) (lf 7674539171474529533974) (lf 925805) (lf 925805))) (node (node (lf 83418980840614172431630340) (lf 95666571755566) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 116556286296118) (lf 1482805) (lf 1482805)) (node (lf 135804653084887) (lf 7674584201973245181964) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121131093) (lf 8560262110191096102934) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805747853) (lf 117656670634070) (lf 10805747853) (lf 10805747853)) (node (lf 1423171021246464044) (lf 138552692867150) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 6510321755) (lf 8559982882616152113166) (lf 6510321755) (lf 6510321755)) (node (lf 139654890127584) (lf 7010591498306157215776) (lf 139654890127584) (lf 139654890127584)))) (node (node (node (lf 172037) (lf 3359035) (lf 8560181054193896308774) (lf 172037)) (node (lf 7046832169) (lf 8265105209906579554348) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 1144052858850623584) (lf 1663051) (lf 1663051)) (node (lf 1108016365787996358) (lf 7010501419716539875348) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 5301723147) (lf 3424615) (lf 122060286918716) (lf 5301723147)) (node (lf 97318524510375) (lf 138550143025198) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430134467) (lf 972881979761164350) (lf 14430134467) (lf 14430134467)) (node (lf 8523735119) (lf 738672806287671318) (lf 8523735119) (lf 8523735119))) (node (node (lf 83573018345606) (lf 1144013270325116980) (lf 83573018345606) (lf 83573018345606)) (node (lf 828761849185206420) (lf 1144037459110920246) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798001593970114710) (lf 855760899175579660) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800631) (lf 8560036932408750424090) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127759) (lf 119854821228551) (lf 1812127759) (lf 1812127759)) (node (lf 17114325167) (lf 1144046255204073550) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862871) (lf 8117315068041846112270) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260681) (lf 8117423164328507850784) (lf 3260681) (lf 3260681)))) (node (node (node (lf 139271) (lf 3342661) (lf 990888681219260464) (lf 139271)) (node (lf 3154468899) (lf 1144008871808794668) (lf 3154468899) (lf 3154468899)) (node (lf 6241689613) (lf 78071969841166) (lf 6241689613) (lf 6241689613)) (node (lf 16175145191) (lf 999895884231999508) (lf 16175145191) (lf 16175145191))) (node (node (lf 3288604689) (lf 3441009) (lf 999907982081310788) (lf 3288604689)) (node (lf 62125695688749) (lf 1135024765921837108) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974726248130400518164) (lf 138004280361064) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16175194321) (lf 7674638250666331865110) (lf 16175194321) (lf 16175194321))) (node (node (lf 10805780631) (lf 1008908580172857402) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730988573316399126) (lf 8043735281518988918842) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441764553) (lf 5903624714399380570126) (lf 119311441764553) (lf 119311441764553)) (node (lf 1040507) (lf 7969849208440028119066) (lf 1040507) (lf 1040507))) (node (node (lf 1335331) (lf 1144037459110920199) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 8855446078252865290324) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401054597152) (lf 122055320633358) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162391) (lf 8117540257918819696672) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1187973) (lf 3375445) (lf 882806686598266936) (lf 1187973)) (node (lf 26941055131661) (lf 8264979110216524578862) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412361) (lf 972865487086747680) (lf 53331750412361) (lf 53331750412361)) (node (lf 811083) (lf 8560172037099036901396) (lf 811083) (lf 811083))) (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (node (lf 16174686381) (lf 1144052855897833524) (lf 16174686381) (lf 16174686381)) (node (lf 8117540287063797563540) (lf 8559955859918876213260) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 811091) (lf 7231979443291280621590) (lf 811091) (lf 811091))) (node (node (lf 50031738707987) (lf 16912523342) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638710399003) (lf 8486511182484352008250) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584816600607743361050) (lf 7674521152677973508110) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114783983) (lf 6494001599448057430048) (lf 17114783983) (lf 17114783983))) (node (node (lf 95119098552483) (lf 16912539768) (lf 95119098552483) (lf 95119098552483)) (node (lf 98531217785703672605851654) (lf 9371927891819419615318) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101272273) (lf 8117540248023215046670) (lf 15101272273) (lf 15101272273)) (node (lf 3260709) (lf 8117396144929766834212) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 999900283486535718) (lf 1138823)) (node (lf 1035920284480454790) (lf 1144008871808253996) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047159881) (lf 9372026973210245202010) (lf 7047159881) (lf 7047159881)) (node (lf 1892455) (lf 6493974571253223391252) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3490139) (lf 8560280143281303289912) (lf 11476787339)) (node (lf 1062946280693858444) (lf 8265123225404600696878) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5704933443) (lf 138003608961080) (lf 5704933443) (lf 5704933443)) (node (lf 16175177901) (lf 8559982887014198624278) (lf 16175177901) (lf 16175177901))) (node (node (lf 14295408787) (lf 138550142418949) (lf 14295408787) (lf 14295408787)) (node (lf 31339638464533) (lf 117655797940278) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 999890386136907788) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549845) (lf 6493974574551758274586) (lf 16980549845) (lf 16980549845))) (node (node (lf 87971266199692) (lf 1144031962022789206) (lf 87971266199692) (lf 87971266199692)) (node (lf 34638576148527) (lf 119854821228622) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709890978005) (lf 720654009731645454) (lf 123709890978005) (lf 123709890978005)) (node (lf 3260675) (lf 999900283083882528) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1220741) (lf 3506491) (lf 999920074696130598) (lf 1220741)) (node (lf 12416524455) (lf 8855419034664868462636) (lf 12416524455) (lf 12416524455)) (node (lf 614411) (lf 138553901121638) (lf 614411) (lf 614411)) (node (lf 1108016365720617126) (lf 6789149498030877360148) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 783705509597364358) (lf 3211625) (lf 999907981678657598) (lf 783705509597364358)) (node (lf 96218744414351) (lf 1144013269854765108) (lf 96218744414351) (lf 96218744414351)) (node (lf 8043744303020015894674) (lf 138003609075782) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114734831) (lf 6789149499130388987926) (lf 17114734831) (lf 17114734831))) (node (node (lf 1253401) (lf 8926462006) (lf 1253401) (lf 1253401)) (node (lf 1098977826827436180) (lf 1144040757645852726) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526963769431) (lf 7674701295563557027852) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783975) (lf 7674638252865355120666) (lf 17114783975) (lf 17114783975))) (node (node (lf 1288063580436119574) (lf 1144034161180262490) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 1564857) (lf 8265105231896812109908) (lf 1564857) (lf 1564857)) (node (lf 1144037465621479638) (lf 7674638246268285353998) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3195149) (lf 7969876233336327274528) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598021) (lf 3293511) (lf 7969849220534656024624) (lf 598021)) (node (lf 3959775243) (lf 8855247898978539700270) (lf 3959775243) (lf 3959775243)) (node (lf 12249124504285802479628) (lf 81370504724500) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 132506789404841) (lf 7674674278363839266836) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10805715087) (lf 3359091) (lf 8117504250012521594950) (lf 10805715087)) (node (lf 62125695672337) (lf 1135026964945125428) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510330785989) (lf 6124958620587021942796) (lf 121510330785989) (lf 121510330785989)) (node (lf 16175177905) (lf 8560081966206000955414) (lf 16175177905) (lf 16175177905))) (node (node (lf 12416393365) (lf 138550948438074) (lf 12416393365) (lf 12416393365)) (node (lf 66524279136309) (lf 954865383637680186) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709622493385) (lf 7674512145478718750734) (lf 123709622493385) (lf 123709622493385)) (node (lf 2089211) (lf 7674737332057157451802) (lf 2089211) (lf 2089211))) (node (node (lf 11208532131) (lf 126452897874022) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 8855473099850629562452) (lf 1613893) (lf 1613893)) (node (lf 123710025212065) (lf 7969849201842958352398) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408159) (lf 8560280130087163756576) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1253521) (lf 3359063) (lf 1044936275599523896) (lf 1253521)) (node (lf 33538393350157) (lf 9371783754641110941742) (lf 33538393350157) (lf 33538393350157)) (node (lf 7583965257) (lf 138003608797220) (lf 7583965257) (lf 7583965257)) (node (lf 1958125) (lf 8560226080294565445652) (lf 1958125) (lf 1958125))) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 8855234388183685070992) (lf 138550947823670) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9003002018649834291348) (lf 7674521151578461880332) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023669) (lf 999903580947726358) (lf 2023669) (lf 2023669))) (node (node (lf 14698111123) (lf 1008922873824018516) (lf 14698111123) (lf 14698111123)) (node (lf 94905178115550791936065562) (lf 9371954898024021098554) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610379350171) (lf 8559964868217642598414) (lf 122610379350171) (lf 122610379350171)) (node (lf 17114718399) (lf 7969741125347505913888) (lf 17114718399) (lf 17114718399))) (node (node (lf 99517413531813) (lf 139654889193479) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 1135033564296691798) (lf 127008023060679) (lf 127008023060679)) (node (lf 8302034753247350751392) (lf 5682272796012252938260) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3227943) (lf 122056797028388) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 548871) (lf 3408175) (lf 999913477492047908) (lf 548871)) (node (lf 1368103) (lf 1135002775152082988) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 8486511200076538052698) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906709669) (lf 7010438369321756573716) (lf 15906709669) (lf 15906709669))) (node (node (lf 1646761) (lf 3539287) (lf 7969876246530466807864) (lf 1646761)) (node (lf 90673421184014633310388236) (lf 1144009971320078382) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 132506252353737) (lf 96763667513392) (lf 132506252353737) (lf 132506252353737)) (node (lf 1958091) (lf 1044957169273602068) (lf 1958091) (lf 1958091))) (node (node (lf 14161207443) (lf 3539327) (lf 14161207443) (lf 14161207443)) (node (lf 92484965266054652776169490) (lf 131948912164918) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12618104419557713788950) (lf 6493974566855176880140) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023635) (lf 999907978994302998) (lf 2023635) (lf 2023635))) (node (node (lf 981886983751221386) (lf 138552693268564) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 102816351084699) (lf 1135039059975864378) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029675210) (lf 693632411967373326) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2089213) (lf 7010555469509138186272) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1335435) (lf 3473719) (lf 7674701309857208188966) (lf 1335435)) (node (lf 3288670247) (lf 7896161321232462676012) (lf 3288670247) (lf 3288670247)) (node (lf 14027399365) (lf 1135033564967780448) (lf 14027399365) (lf 14027399365)) (node (lf 131407277777095) (lf 7674566191972782178324) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9887652990688889487364) (lf 3408225) (lf 122058541875260) (lf 9887652990688889487364)) (node (lf 26941189316623) (lf 8855446057362144362542) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107586627) (lf 118753900298300) (lf 6107586627) (lf 6107586627)) (node (lf 7584211047) (lf 7010483406417541988374) (lf 7584211047) (lf 7584211047))) (node (node (lf 7822230218758660702340) (lf 837768490630152199) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973740197) (lf 119854821228598) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068439) (lf 999895883695128588) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023543) (lf 8117288053041151606810) (lf 2023543) (lf 2023543))) (node (node (lf 120957017686156) (lf 1035947767908483077) (lf 120957017686156) (lf 120957017686156)) (node (lf 8523341883) (lf 138553498271822) (lf 8523341883) (lf 8523341883)) (node (lf 16980353243) (lf 999887087736193038) (lf 16980353243) (lf 16980353243)) (node (lf 3482023) (lf 990879885126238240) (lf 3482023) (lf 3482023)))) (node (node (node (lf 188423) (lf 3350935) (lf 999900284157624368) (lf 188423)) (node (lf 12416589993) (lf 1008900882584829996) (lf 12416589993) (lf 12416589993)) (node (lf 119860392116362) (lf 1144052859924365424) (lf 119860392116362) (lf 119860392116362)) (node (lf 66527500755017) (lf 6789194534027151147028) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1140973581) (lf 3391851) (lf 8560226103384309628990) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 1008905279020580916) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 51133264076869) (lf 138003609157712) (lf 51133264076869) (lf 51133264076869)) (node (lf 1144046262788341934) (lf 7969741119849947774998) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 2214797333) (lf 139646903238710) (lf 2214797333) (lf 2214797333)) (node (lf 34638441930775) (lf 139646433427510) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769417) (lf 999907978323214348) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528305946681) (lf 7674674281662374150170) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1297089471455625232) (lf 123154362990688) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1515681) (lf 8265123246295321624660) (lf 1515681) (lf 1515681)) (node (lf 53332555800657) (lf 7010591488410552565774) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244303) (lf 8117459193125526880288) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598041) (lf 3490125) (lf 999907980739133488) (lf 598041)) (node (lf 11745452195) (lf 981880382318624814) (lf 11745452195) (lf 11745452195)) (node (lf 12322920481182758551566) (lf 138003608682518) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 893027) (lf 855765297222090772) (lf 893027) (lf 893027))) (node (node (lf 14026940557) (lf 3252619) (lf 999917878491414608) (lf 14026940557)) (node (lf 132503030849709) (lf 9371954894725486215220) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510599237781) (lf 999877191997177868) (lf 121510599237781) (lf 121510599237781)) (node (lf 8892402629997261095088) (lf 8117396137233185439766) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7969822190145161576596) (lf 116557292929102) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11511025036863824265240) (lf 1135024766324490298) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 977398781112287384) (lf 6051207674188580175886) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1139548161054703836) (lf 999920073890824218) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12013887651) (lf 138554572316784) (lf 12013887651) (lf 12013887651)) (node (lf 14295834821) (lf 9372026969911710318676) (lf 14295834821) (lf 14295834821)) (node (lf 123710025113761) (lf 999906878945787918) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211553) (lf 7010555471708161441828) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548883) (lf 3211569) (lf 8117360117232259432486) (lf 548883)) (node (lf 88858040197222780681601030) (lf 7896017206044386557996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286983) (lf 9371954915616207143002) (lf 5973286983) (lf 5973286983)) (node (lf 15906414757) (lf 8559964871516177481748) (lf 15906414757) (lf 15906414757))) (node (node (lf 1812045835) (lf 3277145) (lf 8117504242315940200504) (lf 1812045835)) (node (lf 130304007577765) (lf 8855392014166615818286) (lf 130304007577765) (lf 130304007577765)) (node (lf 131955422724240) (lf 936845487771353136) (lf 131955422724240) (lf 131955422724240)) (node (lf 1663147) (lf 693636810013884438) (lf 1663147) (lf 1663147))) (node (node (lf 1220629) (lf 138550008184837) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 981901273039798326) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748167) (lf 8560009903114404757516) (lf 119311441748167) (lf 119311441748167)) (node (lf 1728691) (lf 999913476552523798) (lf 1728691) (lf 1728691))) (node (node (lf 10403094669) (lf 1008923973335646294) (lf 10403094669) (lf 10403094669)) (node (lf 1126002723126591642) (lf 1144052856300486714) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956382669815962) (lf 7969687072256372719630) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072817) (lf 999895885037305888) (lf 2072817) (lf 2072817)))) (node (node (node (lf 1597603) (lf 3227961) (lf 8560145025396877279270) (lf 1597603)) (node (lf 3825541157) (lf 954857687056285740) (lf 3825541157) (lf 3825541157)) (node (lf 15638077641) (lf 9372026976508780085344) (lf 15638077641) (lf 15638077641)) (node (lf 128108608413863) (lf 8560009907512451268628) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 774698310208405636) (lf 3514795) (lf 122059749982268) (lf 774698310208405636)) (node (lf 91277957943850287122169870) (lf 8855473078959908634670) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295916739) (lf 127550328954940) (lf 14295916739) (lf 14295916739)) (node (lf 8523735143) (lf 999887088273063958) (lf 8523735143) (lf 8523735143))) (node (node (lf 5838921751) (lf 138550545784884) (lf 5838921751) (lf 5838921751)) (node (lf 134702591025317) (lf 1080987063388209206) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 7674674273965792755724) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147447) (lf 6494001596149522546714) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214780943) (lf 1080983766396960858) (lf 2214780943) (lf 2214780943)) (node (lf 8523341871) (lf 1144040757645852750) (lf 8523341871) (lf 8523341871)) (node (lf 1135030266232520916) (lf 999889286759481358) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3178761) (lf 7305766425083811184672) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1237127) (lf 3195205) (lf 891809487940714544) (lf 1237127)) (node (lf 1400875) (lf 1135033561478119468) (lf 1400875) (lf 1400875)) (node (lf 5436383245) (lf 76972458213388) (lf 5436383245) (lf 5436383245)) (node (lf 13282160193960348811304) (lf 7674638249566820237332) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 2214731789) (lf 3285391) (lf 999920076306743358) (lf 2214731789)) (node (lf 8781505959783715618958) (lf 1135023666410192948) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726248130400632900) (lf 138003609223256) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992432) (lf 6789194535126662774806) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972959257) (lf 981886982408585274) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730989123407855638) (lf 1008908577555464250) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103972048137830297584074776) (lf 999920072951300108) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543863466033208) (lf 122056125939738) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15100813457) (lf 138553498591328) (lf 15100813457) (lf 15100813457)) (node (lf 97322144410151951708749891) (lf 1135026967092609108) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1585320401323098192) (lf 8560117990604973473806) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3277077) (lf 8117504229121800667168) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253511) (lf 3457359) (lf 8560262124484747264048) (lf 1253511)) (node (lf 12550758539) (lf 1144009971319881774) (lf 12550758539) (lf 12550758539)) (node (lf 6510223439) (lf 792721501991600160) (lf 6510223439) (lf 6510223439)) (node (lf 1007727) (lf 7674701299961603538964) (lf 1007727) (lf 1007727))) (node (node (lf 7674638256168252850316) (lf 3449251) (lf 1044957173300133968) (lf 7674638256168252850316)) (node (lf 11879686313) (lf 9372026952319524274228) (lf 11879686313) (lf 11879686313)) (node (lf 121510330671253) (lf 6789068428839538032652) (lf 121510330671253) (lf 121510330671253)) (node (lf 974947) (lf 936831191234347030) (lf 974947) (lf 974947))) (node (node (lf 3959644171) (lf 131950455947342) (lf 3959644171) (lf 3959644171)) (node (lf 12416622745) (lf 981886981401952314) (lf 12416622745) (lf 12416622745)) (node (lf 12765696388745191374922) (lf 675618013457858574) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1720444884832141374) (lf 7010501426313609642016) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 88253503491431971867082756) (lf 16912416773) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630151012419) (lf 8265123247394833252438) (lf 56630151012419) (lf 56630151012419)) (node (lf 123709890961569) (lf 7969930266636251168782) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178789) (lf 7231952429390097743908) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3326257) (lf 7010591501604692099110) (lf 1204357)) (node (lf 127005338427555) (lf 963864884029079596) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028805) (lf 9371981937213971415130) (lf 7047028805) (lf 7047028805)) (node (lf 129757942939812) (lf 999883789603913748) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 11476770955) (lf 3391835) (lf 999917876880801848) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 8265105211006091182126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 855785090914435128) (lf 1728595) (lf 1728595)) (node (lf 7584194605) (lf 7969687076654419230742) (lf 7584194605) (lf 7584194605))) (node (node (lf 10182981059645083369476) (lf 837765197262700590) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339638579221) (lf 138552692867126) (lf 31339638579221) (lf 31339638579221)) (node (lf 122610110881943) (lf 999889286625263628) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121131061) (lf 999920073622388758) (lf 8121131061) (lf 8121131061))) (node (node (lf 14832378005) (lf 117656804851798) (lf 14832378005) (lf 14832378005)) (node (lf 173726931304500) (lf 138552827101262) (lf 173726931304500) (lf 173726931304500)) (node (lf 6241869909) (lf 6125039686479826386958) (lf 6241869909) (lf 6241869909)) (node (lf 3162371) (lf 7674674284960909033504) (lf 3162371) (lf 3162371)))) (node (node (node (lf 303109) (lf 3391803) (lf 8117504232420335550502) (lf 303109)) (node (lf 7046897705) (lf 963864886311043116) (lf 7046897705) (lf 7046897705)) (node (lf 647243) (lf 1080990362460094566) (lf 647243) (lf 647243)) (node (lf 1108016365787996326) (lf 7674584206371291693076) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 5301985295) (lf 3457383) (lf 122060555386940) (lf 5301985295)) (node (lf 105015240155303) (lf 1144009971320422446) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134419) (lf 122058542178366) (lf 14430134419) (lf 14430134419)) (node (lf 8523735087) (lf 7010501420816051503126) (lf 8523735087) (lf 8523735087))) (node (node (lf 963853893275631750) (lf 9060335670) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1098979476296319140) (lf 1080990361923141686) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777753) (lf 936825693676208140) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 6789194537325686030362) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228079639) (lf 138553095921754) (lf 4228079639) (lf 4228079639)) (node (lf 140200551866543) (lf 16912416846) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699612375) (lf 999890386271125518) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293449) (lf 999903581618815008) (lf 3293449) (lf 3293449)))) (node (node (node (lf 204807) (lf 3162439) (lf 122057602334768) (lf 204807)) (node (lf 3959808043) (lf 1144052855360962604) (lf 3959808043) (lf 3959808043)) (node (lf 12249124504285802479684) (lf 855762001170251790) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 15638257865) (lf 8560081965106489327636) (lf 15638257865) (lf 15638257865))) (node (node (lf 5436088337) (lf 3457393) (lf 999913479639531588) (lf 5436088337)) (node (lf 62125695688745) (lf 8265123228703135580212) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510599237843) (lf 5460875833932270125068) (lf 121510599237843) (lf 121510599237843)) (node (lf 16175194289) (lf 7969786155846221561878) (lf 16175194289) (lf 16175194289))) (node (node (lf 12416393367) (lf 1080966174210916410) (lf 12416393367) (lf 12416393367)) (node (lf 1515577) (lf 8265096210403906191418) (lf 1515577) (lf 1515577)) (node (lf 119311441764505) (lf 6493920524759159963662) (lf 119311441764505) (lf 119311441764505)) (node (lf 1007707) (lf 999903581216161818) (lf 1007707) (lf 1007707))) (node (node (lf 2617548835) (lf 1144037459715145824) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 1008922872817385556) (lf 13624729795) (lf 13624729795)) (node (lf 12986944727638820388896) (lf 7231979438893234110478) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3211543) (lf 999917875270189088) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1253509) (lf 3391829) (lf 936849882932019256) (lf 1253509)) (node (lf 24741897609229) (lf 8855274920576303972398) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 1130524463487221792) (lf 62128917192783) (lf 62128917192783)) (node (lf 811051) (lf 999907978860085268) (lf 811051) (lf 811051))) (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 1008908577555300406) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002018649834406036) (lf 6124994649384040972300) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 811059) (lf 7674701301061115166742) (lf 811059) (lf 811059))) (node (node (lf 50031738707979) (lf 16912539726) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178124558541550665770) (lf 8855446063959214129210) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696388194831515674) (lf 7969669057857863204878) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17114783967) (lf 6789149504627947126816) (lf 17114783967) (lf 17114783967))) (node (node (lf 99517413499043) (lf 139646903238776) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821732469624815622) (lf 1135030265761759318) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709622460577) (lf 999917874062229518) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309861) (lf 999900283352317988) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 8560118003799113007142) (lf 1204359)) (node (lf 1035923583082487942) (lf 1135009372221947948) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13490512069) (lf 138553095815258) (lf 13490512069) (lf 13490512069)) (node (lf 57731273252903) (lf 6789122476433113088020) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624270987) (lf 3539291) (lf 1044957171689521208) (lf 13624270987)) (node (lf 1433647) (lf 981880384332185646) (lf 1433647) (lf 1433647)) (node (lf 5704933395) (lf 104460248924220) (lf 5704933395) (lf 5704933395)) (node (lf 2072813) (lf 6125039690877872898070) (lf 2072813) (lf 2072813))) (node (node (lf 117110136283283) (lf 138550143131694) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538661720085) (lf 138552827101238) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976631495) (lf 8560036924712169029644) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549813) (lf 6789122479731647971354) (lf 16980549813) (lf 16980549813))) (node (node (lf 990879889287708812) (lf 1008926169741606917) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4228341815) (lf 138553095569486) (lf 4228341815) (lf 4228341815)) (node (lf 139103322218715) (lf 7010483402019495477262) (lf 139103322218715) (lf 139103322218715)) (node (lf 3293443) (lf 8560118000500578123808) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1351813) (lf 3522875) (lf 828759092486406192) (lf 1351813)) (node (lf 15637749927) (lf 981879284820557868) (lf 15637749927) (lf 15637749927)) (node (lf 6107553867) (lf 1144040757646000230) (lf 6107553867) (lf 6107553867)) (node (lf 1908841) (lf 7010510426915794632724) (lf 1908841) (lf 1908841))) (node (node (lf 79174434898054) (lf 3260777) (lf 8560181067388035842110) (lf 79174434898054)) (node (lf 105015105904783) (lf 7896044232040197341236) (lf 105015105904783) (lf 105015105904783)) (node (lf 1744981) (lf 972891875365814352) (lf 1744981) (lf 1744981)) (node (lf 16175194287) (lf 747680005542428694) (lf 16175194287) (lf 16175194287))) (node (node (lf 1677910037) (lf 16911876101) (lf 1677910037) (lf 1677910037)) (node (lf 1098979476296204436) (lf 131949449314358) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332287332425) (lf 7969849200743446724620) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114783959) (lf 7969786158045244817434) (lf 17114783959) (lf 17114783959))) (node (node (lf 1288063580436119566) (lf 1035951066443415557) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 1564849) (lf 8486466160781729382484) (lf 1564849) (lf 1564849)) (node (lf 139653010940122) (lf 7969786151448175050766) (lf 139653010940122) (lf 139653010940122)) (node (lf 3244301) (lf 8117450185926272122912) (lf 3244301) (lf 3244301)))) (node (node (node (lf 204817) (lf 3342663) (lf 8117423173124600873008) (lf 204817)) (node (lf 11745468587) (lf 1135006073821233198) (lf 11745468587) (lf 11745468587)) (node (lf 12249124504285802430476) (lf 138003608666132) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16175145161) (lf 7969822183543728963604) (lf 16175145161) (lf 16175145161))) (node (node (lf 11879456911) (lf 3391859) (lf 8560226107782356140102) (lf 11879456911)) (node (lf 11215841098488869093392) (lf 9371927873127721943092) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510330785941) (lf 6493893502061884063756) (lf 121510330785941) (lf 121510330785941)) (node (lf 16175145169) (lf 828744798835245078) (lf 16175145169) (lf 16175145169))) (node (node (lf 14563877013) (lf 138550947823623) (lf 14563877013) (lf 14563877013)) (node (lf 66524279136297) (lf 1135023666812846138) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709622493337) (lf 999880490666328078) (lf 123709622493337) (lf 123709622493337)) (node (lf 2056411) (lf 7969930273233320935450) (lf 2056411) (lf 2056411))) (node (node (lf 11476967587) (lf 138553900974085) (lf 11476967587) (lf 11476967587)) (node (lf 11953868501719538221060) (lf 1135033564162474068) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 123710025179345) (lf 8117423154432903200782) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440927) (lf 1044957170078908448) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1384593) (lf 3408215) (lf 7674701319752812838968) (lf 1384593)) (node (lf 59927477755949) (lf 954858784151945262) (lf 59927477755949) (lf 59927477755949)) (node (lf 7584096337) (lf 91266109374502) (lf 7584096337) (lf 7584096337)) (node (lf 2056429) (lf 999917874464882708) (lf 2056429) (lf 2056429))) (node (node (lf 12013707411) (lf 3408255) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 1144016568389681206) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 999881590043754508) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 8560145016600784257046) (lf 2056437) (lf 2056437))) (node (node (lf 12550627467) (lf 1035944469373550597) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 8855473085556978401338) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 121510733373595) (lf 5903651735997144842254) (lf 121510733373595) (lf 121510733373595)) (node (lf 17114587327) (lf 999890387479085088) (lf 17114587327) (lf 17114587327))) (node (node (lf 11611218085) (lf 139654889267326) (lf 11611218085) (lf 11611218085)) (node (lf 127008023044291) (lf 1135039061854912598) (lf 127008023044291) (lf 127008023044291)) (node (lf 843875) (lf 5903633724897170210836) (lf 843875) (lf 843875)) (node (lf 3309863) (lf 7674701308757696561188) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p39916 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe363b0826907620e328efc2690d21471e8e38880a3bb1c0c38784f687131d8413483b70d8a0e243848782a3b714dc27b51d991fa22523b8c7550ee1475e35a8770a3ab02dc6f051d3825e3bf2456c7350edd1ea63d488aca2fb01ac8be836aa3a3040c09d51cf8ec20e328e6c5390a0d472e16983ca8acb13ac0d045618ac202142b251c9895e12c401847ad825e0ea41068ec08a6722543d688d10da114b629987070a591db635b87550e6a0eac3b651c791de24028e2c7550e621abc3b646258bfe18928e1c23f047218528e0d10f0ed546fe22e918b10c21bd4462c7ad118a19ea8dec67b055a231c47c8806913b1ea444e51bb8abe02228dcc761071d46de21f86b50eaa1ba4376876b092215ba8dac8f9112d46ce22291b1888600c28d7c76b0923124444b51ad8e661daa432c8d910c946ae11b82311fd946a688488d0a34f1a5c8ce86cf100a23f446851a58936165c2b751a38d5246863aa876c906f1c6c34f8614901b079411047a784d20b323d1c6a122a5118e2ff883710761e8c3d3880711662324159862508c619ea3d5c7ab1019467e47788b4a33b094416a82aca3371a2433e8294a3331a243428388a21b443433d51978cf6226c46c88c8a32b0c141bb519384ae0c141bf519182b204d28c7c67d23191dae3aa876aa31b1c6c30a518b8ade11748c4c89511fa2182404c8d91011461e40488d91205461610c86c30439460e07d8126a303014410c86c3225d45fe1b4806b22fb20c48bdc8cf0f6945e61e88402867f010404c80ae866b0cd4381833e856f014411d82b7043145de3e5917591ee1f9a8b9c4b30b1103fe08080ff0e2145c61848388a2df1084247516d8e121c3c295516b8a1a14543885169a2d23e0c11b8f90a2d308cc11a8f9ea2cf459c7ec841b1f99459e20e84191fa5459601e815d0111458e3188690a2c30774102915f8e460ce28abc05322ad45767d784111f71456e8a986910ebe061a8acc23b04720a528aad1551f86104c7e9515787ae10028aac41b082e3eea8a9c76104c61a428a8c1650862452a89dc25f2275453e11382351f01453611a82311ed5452e028823d011145261198366a28f160c348514591ee203a8a1c5230a3e1c428a0c421092544fe2f0913d8dbe125289dc6c3059544e60298425011144de3ae873d0e2144d60c4833ca2670ef41e28f86a26310bc36f86628fe323dc3f8512f847244ba1ddc3bb0786412a897c05103ba087242bc8f510ad44b61bf81c1106e23e43ee512b874602dc0df51298eaa1cd41d68772a24f10bc044512591c223bc41c483591fa20d2891c755060a1cd41bf8a4d0ed944862828464a23f2cdc2e7511d91fa2292248c7a311fd122e24580810921446e237843708b943e687c858ea23311bc2e951018ec244027cdc6a3053130ee184833c986f14e42e74c11824a06825eec7550d6a10fc3b586f10add2eae0b9837e966f442445247a58f4a30da574c12f0379293647f88fb91f220da3d2cc390f4a1a7c38a8bdd0e261d6c2d687668f4b30ec3d283ad166d1e965268b7f18721d6c47d8ae906121c7c5d5868307120e3c3d29118975730e43ad85c50ece3e6c2d38c1091f730ec39487550ede23ec3d688e918722eac3a7835d166d44660c18c1097571d6c2a08bdd0e3a16b488d4a4d949a30ec3948755074e1dbc47f87a3106e23ec3d688a518722eac88c837897571d6c5d54a4d98761ca43aa83a70ede23ec3d688a518721d6c5268bab82e630442d38bab22371a7c3b34bab8e3a2f742a08bab0b32441e23785ce949b30ec3948755074e1dbc47f87a3106e30e43ad911d220e446c5748393149a1a8c38d8766a20f23fc3d188970b4e441c608511b8e3e1d6c61d87552235447661d87290eaa0e9c3b788ff0f4620dc61c875b0b221c6c88dc7670d462934129837f22330c1459b51178ec20e22881c42b0cc54406131838c97f70d743a747a598761ca43aa839b0ede23fc3d188970b8a165421d857302e62dfc1d88c3b0eaa1ca41cd876f11fe1e8c44b843b0ae605cc5bf87610ade12845fd81690df21bb424b89010f4a209447d87ad11d215b45579113149a098c1c7870906122cdc574835d0e9e0d3c29b81290b7e14ba7cdcc2518761ca43b087550f2a4404881839b07621dbc47f87a3112e3e6c1c781690b2a441a7cdcc3b0e524404881839b155e1d843418263149a3e6c574871f0ece44562c891138eaa1dbc47f87a3112e10ec34c91110dea15ba7cdcc3b0e521d541cd876f12021e9441288ff0f46225c47d87ad11d22cdc38b835d06021d3c2a08bdd0e3a1d9c2c88f9b220d440e3b09103071144463aa86b704a21db4887c67b11fe443647c88c6a2170c141be510991fa23ea881c6830ec2440c2c8859317ba441461c510398721d841c581690eae440c883c43b0ae5441638e8766a20709a455788970f4623fc88187871875440e35b876b0e5230da880c75b187610ec2ca8757220223fc3d18897118e15cc2b781690dea440c1c6824f04d2098c5578a4d0d6e1a6433d51038eae30ec2ca843b220223fc3d188970ade126c5ee857312021e94412830915d20bfc7cdc39b18762cdc39a83bd078216b461b835d069e06a47cd5101966e1cd43b586b5175543fe3d48904a1fb1634387838ea1f7163487cc4b9097600c287bc5a30b0d43d621b83f108c9) (ReplayFast.packedGroup 6 0x15043a551a5887615ca8cec7b1102a0b8a8c9c52d0a5612dc09a518b8b62461e2598586a2c3095c1bf513f8492198a899c0df018144b63cb87a0a24714ec3a548c38876230a231c6b908c5442e3ab91bea1f31d7c90c44fd8eb213f2463c437118d43d63ab918a97571d6489648fd809a49d247cc2d5234d23de3af90f891eb00fc8b048ef8752461a476c73723f1239e216913e91cb1d645d548e38742448a46ec6b121e923662ff923c91af1a7492248cf8eaa492a466c7572409232e356919c91930e748c948ad8eaa22b2461c757234922fe1e39132822300d408846218bfe18820f8c03703e107ce01b81f283df00dc0f743df80720f7a053c033014d04c60238130822b00d408a40b9808a02e2108c0490421084e0248212841f01241074119806a046210ac0490429045e01a8116822700d408948b18eb2442a1fac04b07e90fde02583f687e7012c1f943f980960fe23b7c7550edd188e2ff862283b723e40ed487791f221da3dcc8fd0f7122be47e88b090fb23f443e482191fa20823cec8cf0f39214646788508feb233c3fa47c1919e1f0242dc8cf117d204e46788129093233c42d479b91ce1e6a3fec8e70ff91f3647387cc9057212441547e390921f8a442c8af1109219e45788668fc322bc3f048c191b22322451c8d911ad0f3e47783ce90f323bc476481f91de207a42ac8ef10f1211e42388549127211c461485f908e224a427c84710bd212e45188c0908b228c4224815914620523ffc8a30ffd1fde45187f68f3323dc3cc481991ee213a3cbc8f50f2d1fe647a87f88df7239437d47ed91c61bea3dcc8dd0df519ee466867a8f6f232c33d43cf90960f3a183c819060d076e3f681da80d71ee403547b18f6e01aa3d7c7b100d51e863d7806a80271e84009479d8f3a004a3cfc79f00251e6e3cd80128f331e64009437b874e05cc1bc86f90eaa0dec33c86f30ce6468444bc8ff11f2225c2bb51d78eaa475a1bbc75906ed0dfe3ac837e86f31d641bc437d8eb20df22b9c7570ae515de3ab85768adf1d5c2b745718eae15c22bac7570ae949a60299268a4cf01349335191809e46428fbc04d23ed487e12f921e901b01444065181847246028c2c051230944163ad9104a30700f48c1517980a645e28e8c04f23a149e635a91aca2e71d7c8b951718ec245c2898c24b2261086602882188437014410d421d80a20872110c0510441101e02984068807014c201440180a61002202c05308091e0e3ae8782843f014410f458b8ebe162a2c4c75f0b110e463b083908b1f1d7c2c745878ebe161a2c6c75f0b1943de3af90f6818701340614137809e04da09dc04f027504e602781388183013406040bd809a02f205fc04d017d02be01d80ae824f00f40934135809e04d2102c03f04090fa602083e887171d841c547678eb61d9a935c04d24d51e5e3cb8012a4ef035406c8f96a4eb02f404e9273813e1a42938c06b02221f2c3d8526f84de09b4388926d896a12dc01850ffa01a40fc1a48ed090e3069c0d08095015d1dce3aa86b508ce1dcc87f8870a4d70384933526987ae100a933c09f017d499602680510595498e3ab875916e1461e35b80b72252461c15952618eae1d54611525f80a614b292ec43708de119a92dc26303160a6292cc4ab09f1495e211842907b549567b88e2d063a3e7273bce7b1abe118473b52539bc2431423090bca4a33ebc6cf84611f613c9e7938ead036a3692927c5ff0d661ce4106862290072364401524d841a405a925c4a10ae121be46c886ea493143c388524786261c42922c2f50539490e01e803f1875449689286fa900b23f440252418d7618da61bc599186d48fe01e804109f213ec29b85910b9d225644a88fd114a173a45ac8b511de21b291ec6af0c411ece47387b300d51f5647a87d4a28b1d7c3ae914491bf23e446f86fa8f6b1ed4035523b91161f2e47b87caa28b16e465e47bd8f7a4514171523980d6029c91687b0911b223447392378fd2071a91ad2350b2a165c5ec5235981a16645e75175a2ea1ef2244c489011148ce1818305157548c61a78901104b23bc41248e191de238437d481d91f22072917c8e7111948b647b87bca2ff0d248bf522b82c603a4044522981d60222913c3dd099d489643a84d08f6b1ed408988cf0f9d45ee035917b111d1fce47387f2a4470594044522185f60be4044521f85ce487635f82cca4371d6c2d6910489fb0dec41f857689eb13d438084fca433163434884bb097209941308030a42f0f641e884f2907f20fc424889ea42b1d641d088aca23b447444a51fb8e7647ea440c8ef110143de25690f6918f1aac238867b118e1192909c8af10e148460768088a41f212441f520d85ca0b22905c2e50599482641388b791b222da8cac75907424652903c759060a0e7c1bb5205894215ba901c75902e615ca900c183071947fe0c1910090d323f443451fd8e621abc3b551fb825e0d528fcc3f10c4147de06f80bea3eb1a7c57850fd885602221c7c76121f60e3c87e830f062246ca3edc8f50fb547ce8bd806aa1f71d84347826d04de43ea8f8c7e9105f239c41751ef848a198a463c8c711f221aa8f6c8911067228c41951eb8942141a8f4c6a90ed52326464867aa3cf1afc16451b18ec21c3c18783112362163a8f2c4c92195478e3b085890e1e0e428f0c4710da1)) (q (ReplayFast.packedGroup 6 0x43f602090fca797024c05753c990f21d329e3c725239213e29e2c7b911d14f0e06580c91f154f0606b80cd1b3108561138214a77f132408953bda77a2bcc38c8beaa77b1c5438b8ad0a7771c24387852ea77321e4480532b8ee22cdc2e9529da65616842d3929d0f2923be10688eea76f0fac23453b582aa04e2995d32b253a306c2d585bea76706d46cf529d8f0e4ecc2d9929ca7674a742db857d0b4a122c3bf8c2d17662ffc5f2853908de158499c90c11ebe06dc78553b189324d729d7c7c10f9d4ea68f993a8a75b1ca43b753ab920a4e729d4c88f0a994e9e0818136a74b0c041a753a384a24cfa9d0c12f069d2d462378b50a72b07ac1ee861aa71f1c94388532ba71e4e54995539f913e227490789050de54e562d59394a73b0eb4456539b860223829ccc67906fd4e5e47d88e4a72b15b42df5393875e1dba379c3a70ee21dbc33986f306fd4e461d786b70ee14cae2b6932aa71f15b43c3929ca71b0e64422879ea7171cac47053898746095c472538784be0a629c2c25f05994e0e16981c307954e060b9837ca6ff126c2b8537d8d8a0edc3c1537b84060cf29bcc30924de45c298ac12526294dbe21f86b908d54d56360863ca657164491e8c1b26de2e1c1cf830502e64cac62393550ae619e433888e5149a44a29aac305073e4d52995cc1b26de2e1c0b9923d073e4a7499583b526023d5c39f91d123a62ffa995cb8702e61d5c2c8932b15654dbe60d929d247a4dbc6238735075a1dbc47f91b526f216a44618be4a6f3311c1d687350ede23fc8da890310de1644616843b0ae605a41c68ab326ef4ccc5d9536fa47a0ecc1c48ab307524ddc3c1873f26de2ffa9bbc38915661a248e7929b23aa2eca9bac20d23f54dce05b843705664dc63d5867aa6df4ce48e952998e464a629b6c03f007a0cd29b5d26f23714da63a08710a6cf1c8c30953658cea15ba980c6c526012abe35b8aaea68b0ec49a253638e6a1cbc62253618d6a44a294ec5db25394d7e1018334a6bb04bc9adc53b0a0d4d660a98134a6af0c248dc529da53a16fa9aac89f113a483c48288e50ce644a29a9c2030c294d4639a8899113a2384482866d2251482639c820d249e48241a6534f836a0d529a6c5ff0e722382996c30907154a7691e85af253a306a974c725024a13e294ec77f0ef61d742c88757185a310c21d8bb3253a2e1c1cf830502e64cb49018ab31136227c437920f06fe093c339825324ba2944058920aa53b30b45d9846f253a2ffc255872f087627ac4f3859125d22acc1349345071a4a545768169032205ec0bf8703061e1c5c1ae85730062226c44c886510f21d3c29b84f907ba0f4c22b86930d214ba61d492e8a53b1cbc09784a10a7a4a7494452e9853e30b42458bb308de02dc6ed929b25d14d2e13791cea53b4a742835349873e0c140b9837f0cf2480a9a3c25111894d161349170a68704bc77c534190f21d3a99fc0b70d720aba99ec25f05ca0a6299dc8430f9a044299cc13b23a204141c55337860a47ea99ac087010615aa999c0b70d724972998c3490e9d4cbe0e68088a39b04bc39d849923994cb60b9932b919220f444e843b24054ca63478298a3d704bc39d91eaa64f10fc05b86b908cd4c961828378a647056409c532187520e7c53b531f847a087a96fc3850d2143de87b85a30d02441291ecb41247a4b7c34f9104a5bf2d042d6923d96821e445a08b13165e16643c38b3f1686150491e88a522124b7a98ec725024a13da98dc72109ed4c662a99317895613da98ac72506714c4e1369116a62304940d3530f80fa1252986c30906714c2e39f8782a5434a843c1530988de43aa982c5f5260a4c1e78981af1bed4c162fd85f51fad4c0e0aa8134a6030ed43c152ff8f961eba97ec20325f71a8430d52f980fa15aa97bc3b325c94bd63518766a5e71a7c90d523da47a173a978c4fb02c610a42b452ef84c6445a976c3090e214b7e39492dea5d72274482876ea5d3473c973c09d01854b961319170a5c709b413791c8a5c307dc14a52df8ed61ad458352dd87aa0fa296dc3b125294b6638c88e0a38f471c28352d7a21215bc338876aa5ab18fc1f58634a5a722742b852d184c6060c8dc4473816610dc2398466a58b18d431d867d0d86470c9628218a59f18fc29b874aa59b12b427952cb8d8618d2964c1e104094b1e0c1838ea58b077430a52c387a21002960c1a90a0d221644286faa57f1b0439e8423086218d295ec6f711c94aee25584f2817709ac05d82cca57308fc10c52b78b5a13ca95ad1b50add4ace476874b256322bc47452af8eaa0e9c18191a111be23fa948c69f25214ab604d80bca557040c954c15702694a9e13191b8a54b092c33152a390f22262950c689239d22e621f84a1116622e48da9213110a15dc23581b50a154a7e16682cf04ce087294ec8811131433640a87b09e2b3f6478a81b121994a6e04d80c285c31ec440a82e0a533080c19b529791fe46d4461529584d2445a949c7210c254a4638d8612a51f026c8fb528d813602fa945c2eb05d20222944c59508762332943c4ad0b0d4a162ca9244a5070c0c1bf5281a23a174293fc5990b9d237623788dca4fb0384060527b90de226a93ac5410b26173a925c5130ad1491621d856ea47b11bc58352198936481621f856ea3f30bcc1778088a37f040c09a51a78e2a) (q (ReplayFast.packedGroup 6 0x1a8430a541582ae08f41b854138066034c3d05411819e00cc02380f30f69003e2e6806900ca01840e387e70f962064089800f07bd503e034806500c222342a5540d865a049aa05c7230c35502602580471e0d4f2e36087828fdf4f2c3f754078cc650060418568a7ef135c38853f581da12529f9c07d0ad14fb60738492a7cb4f5c08953e1884a10129ecc6fd0e0e13da513d3d90a8214f451353d9945e14e451b53d7908e1f4a9eac1630ad14f4e20887b2a2bb1a0434782949f5f0db41e548e78d4620be38f8766902b08bc01b8047028647ca371c14b01e61414098433389b213a4388405d88124f847d9805d1f0e0ccc07680e51f62342420684131f5e3eb41e8940107d10cce1998fad082e3ee402e8f8708263ec437193e11f661024287c5f509290cce02e8f8727ae01041998fb1081a106c7d78fb9049244e2199c05d1f0e4f847d9840906661b8c9fb84948667457402e8f87081201049eb8053011209047b7823b1ef2075c1238f9507a24f847d983e9097e13ac9f68e2280bb143c7d7840d1f62017468480e706664f847d988e71f6d143e40a93e11f6620bc7d8850f27b14f2e3fc8210a397036c9e5482f80ba342419980e727c23ecc204882f0aa644f2417d3d727c23ecc20485f50ad10cce9f08fb308123ee48ae841b082e3ec47d680e707a20fa4961855309190176204833300ba3ee48ae841727a9017602e8f6f105e0ccc2058faf102b4f847d993d7081220542b34c7382121c42199c33318e5367e079811298e745747dc84171f5a10249618815a7c23ecc287c5131f6d0cce9f08fb3066613a427293e4866701747b783331f5e102c4174333a7c23ecc20483330c561464202433380ba3dbc12293d7007e44e425f88150c1a3eb42098fb101c2367c2878333053e0a9c10c8f7886670c541998e2300ce3e849e981190f9a204240ac05d1ede2054417c60d1f59205602e8f6f048a4f5c01f9139097e0ccc71184131f6203846cf850f040a09cc04684131f624f847d993d700ce018c20480a70f7e1f3408980f31d4e115428d8fb50bd615a2287c05d1ede4f847d98c7303c21c4426b91ca86674f847d993f327ea01747b780a527c23ecc9eb840918e620547d684170816104c7dc8faf1f6220bc9fe812706660cac38881a30a1e17ac2b153fd8c1603fa417c5190acd20567d0805d1ede4f5c20488151f2a0cb4093802d07d120569fa8f23011e018c13e80a70f8620543df882f00ba3dbc9eb806700d24f4c171829f27fa0dac1b483152306049c753802b06923de411c8218a7eb01747b782d327ae03f49fa8127065a0f2a9fec64b0c1a3ee29fad3e11f664fce27584e727cb3eb48e5c4551f6901769f2827b00ba4fcc71193f50496472a9fac03d27ae102404480511ef2075c9fe53f3a7ca017413d93e11f664f5c20493f327ea075c0068f7900a208fc87e8fad280e15aa9fad3f327ca017413d93e11f664f5c20493f528060c747ca824b0ad6501c7d693fd21f9501e9f08fb3082613347d885eb1f69500e033806300d207bc3fb87d10f86044400480a6a7fb018c034804d1b3e02349fe53f5a7e64f9402e827b27ae1024a0494031f5e102c7d690fd00460fa29f9d3e500ba09ec9eb84bf28120034a018faf08163eb487e804f009a3a9c6cf80f3011a4fd2006c06700c6002c00693f2a80701749f293d700a609eca0484090112005c9f08fb300ce501c3e794030225501e0349406a813019c034823f04963de47ca81d7063a0464a02d3df03dd4f9613d93e11f66019c03180691f72457420b8fad27ca12fc2758e23280a1efc05380090016044c3e794078fea07c2a02d3e11f66105c7d684eb1c4612fc9eb80670f9a044c078940381e63a9c9ffc51b026d4f968ae8fb9082e4f947d647bb8bea15aa02ec27b081201747dc915d0836105c7d88fad07a20fa40708d9f011a4f847d9840909d64fd471180f31d4e146c961405da7fe3eb42098fb101c2367c046827b00c64fec03f93ff1f5a104c7d880e11b3e0174006827b00d207c202ec08d08163ebc13d806300d2029c3df87bb0fe607c40ea801103ae3de4317805ca7ff10249ff808d1b3e03847d8840d1f5e0f441f493e11f66500627184531f694ffe13d93ff08120fa41e88faf280210346cf80e11f615006204827b27fe029416993e11f664f5c05880ef27ee15aa9ffc06300d24fd400693fd83e24fee3f993f98f7e029a9fbc5df1f6d4fd69f08fb300ce018c25f84eb1c464fce05393af02254f8620a8fad081e3ebc1e884191f6210747dc840927c2367c07093e6a7c310747dc84151f5a103c7d783d1081218347b784191f6201a420193e70c3a18bc07380ed1ef234247c381d7054e4f829f8c0f502254f8613d821127c207c29f7c52508014fa632a8494a7af4f5c7d984151f5a103c7d784191f6210747dc807d08124fa29f6c31d27c54fae3e58112a7d30f449f3c4030caa123a9f2c3d108120fa29f1c06700d207cc9ef8118a7c31fe43f753df8fee1f429eec34903ae084a02ec05d00b61e5c0eb821d1ef14f6e3508691051618529ebd3d727b23ec403e84090bea12329ecc409081a104c7d792c31f594f5e03e84090aae156c2468fb1081a104c7d793d59f5a0f441f453d380c601a413e82dea7a3024c06d80bea79f1bbc37b91a1149a0dda9e6c1d703e5) (ReplayFast.packedGroup 6 0x8bc7f2823720b218348268e49045240340078ed100ca1874317904f2ac2414caae850506c6523aab0d55b207e08bc7f2823720b25584114900d2ac618b4305800f1da23224ab3856702c63e14ab58711021655a2ab5c00f1da20424ab4c1a91e71559eaad903f046e41641178fe50056088c303860b040a08a4806800f1da2009400f8017191249b49f587110532042479c81a91f0a55960b194e4aac7556c186915eaac3007c00b802b004a4724724955b207e08dc82c822f1fca08a480682230c16183427c821d2a2a556c81f822f1fca08dc82c860d209a007c00b802b004a472425f8229201a01a4644861d0c5e18b48278711079a04241ef8f39109a211c42b87d307ee53dc27f93d51f09557e0158218a7d700ac12f82188c5318a410d86bf0cc515362a693eb111555761e6806900ca045426587cf10a20f7aaadc00f1da20f1c7c281b1077a412aaacc16506e1538e1fb94e307bd555e317821caaab1734aa65541804a5502aa9c62f084a100aaa8c1650862553ea8a8568aa3f00940d881bb2a3e3e12aa6d05108421002aa5d48b040954862128400801f088ca90903f02ae003aaa4c01f002e109c914554790ae0fdcaa2c4ff0271003e0078370aa43088c0158c89045208bc11b900d1fca416410e862d2a7d003e0ab800f020e3224a90900d044a3f941978741027154860818f39044600ac10c95211f0a54e40d6951baa3636e2a90c0250776547408195211e71550e1e38f84801f088c015800f20b208aca9e400f9912003c3919428aa8354e4a8bc0bf1b71003e07d8e4902063ce40828223003e005c37e833902ae003c0449517039a3e12a8bc1572a2e149c82b400f885e10c4215905120a64134265844d089e41546908199001e3e12a9fc60b285154f610e900caa7736e4a9cc1af03563b440818f38aa6f12fc265953587d24132a99c3d1083e0fa2a98c4290ac554be3a483c7207d54b620683f2aa57092c04455298b4a549e256858caa4b114c227905509c64132a91c3c1209554860dc8db8aa3f36e4a8ec0dd017d546e160904aaa334f446dc5517835204e476855158bc2415aa89c7e7038d544607d8136aa1f091489c550d8802413aa85c4ad0b11542621685f70ad14f4e02593d2aa0f005c00f8088aa0b07841895503802a0074044432f865e0c9c388550182920c6c8a4941fa83e0462a7fc07d010215a4255856aa9fb10b4a4454fb8bce526aa7cc42d227b144c2004331885e17c489e4329824e0ca41988710a9ef051c9f854f5812e026434854f38a2e53a2a78c42d02b2145c2b154ef806a071c3f387e90f961ecc0018112a90308e4a4054ed80fe021c057802907d11ed601a87b4a9d700d40a584190f6953a60ac93a6a9cf12ac29a54e58076038c044450f885a143aa71c81910b153862cb8c22a9bf132c3e48112a9bb039c04c80aea9b703d418e8110a9b301f4042848ca9af10943179268a9ab1ec44198366a9a7052c264923b822648ec2a554d182064642a67c22f068e0d9aa66c2252799532e12582430c294b0e20f92c2a24f03b489354c98572086c01380bca98f00e420a91f2a98b0c6c0a48110a98710b49fa54c19146226aa5fc7cf022552f606d94aea97700fc01d829aa97347cc3a4883106d552de06794b5811e029aa59c15f09ce15aaa58c7af0f960462a57c093017952b6460883b06f952ae432845c906b031c8f9481b906a206aa54c8510fb1529e06a919ca94b19e42ba54a390961ec2a50c42727d9527e10e82c8a93b433416f549b81ce1232a4cc23b0435525e10382caa92b1c6c3b35493830205f401853538d521ca48d051ed8e464d4a8bdd17b0a950da61b491ed0a99524633e86830599523e20783cd09960fdc2a68849111d52360f28312a9171a8430953ff82b24ffaa44c0eb091914a6a1481348a4314842948710a90f020c09a5485a85204eaa41c23d0439460e0a99182a9030774102547f8e121c0c30983d125894c4e1879312a8fb18f495c86349ffb186c1228612830b06149a54d3b9a763ff413d9056a8f71b941e5542d8a821ca4a1685d0a8f3037495651b18e1e46c2a3bc68f04da09bc47b5341a6822402a3ac735234151ce3a09378a8e31d049c7c4ab271d51be474874ea4630c0491848ed8bfe23b2a36c1bb1b3951ae0aa81368b031c3c2bc858121f60e42a34d11d24e9519e2db8782a8a3514436652b38d5617fc32092b2a8cb055c09c546380fa04d28d8c58f088a46c291bc7b3246d51863508298a8bf10dc232545d920221e43a5545ba41e241c8d054598b6245ca407c0d105be029c916880ea8af4ac43104377a34219cc1bb5455903e21e4470832309861d3aa29c74d28a321e446a544f8e8218d23f6c8c10fd9513696e83e907a214aaa25c3010f7151261ee8456a88f22a42e7539590ca200c22b93950509511635494438d2a11fc366544184a60ddaa1fc63f05a61b3aa1ec1dd04312ba61d68ae8a877080c3508294a7934f244805439895615a2a1bc30d02360ce2a1ac12123f150ce14e829903ee09940185431895a169498e542f824a0cd2a16cb370ed550ae8d4876aa6a71a849a953798ec24de2612c7a5184950a608381050e21509e36182c8822b132c0798114a84b0c3c13691b8a8470444a10c367283f20cc3e8541d8c3e0842a0dc027015e1c84a0cc1f9282f)))) (q (q (ReplayFast.packedGroup 6 0x10a414994290e460dc2149c51d2a9d0a0e724814b20a6051c7c2813d003e5394214842d209a414413bc44d2aa105e6230951680cb392400f817900ca051c0a58f850526414a032c17900ca3f94724801f002e09dc829843105263e14141808901b654ea141c01f05263e1400780f1005605640b28ed1207e0c7408887cf0fa21fd441994cf20960a0c10c82c12a750a0e9e6900c84ef3924a7c8179005a09dc14e80f102261f3c3fa800f079e4144a7580d71f0a05e4012819920aa02bc0328283089a41321e7c06502f23924a7c802d04ee0a7401280af01e2044c3e787f5001e10bca838283209a531c350829504be186c30583cf0871182e381870102aa128e0c5810c88733e140d080c9255a36e21e7c02503323e1406493e685071814141429d801e03c406280e729d64142141cfe5001e09cc14a81f127d6075c8064277897e54fa0bcce4929f2348414e81790506414c0a584a301e2003c01683cf087209dc3da840f2a19128e00780f1081210bc1ac87b4887313fc690829d01e239240bc828320a6052c08987c90faa1c0c38086fd079e541c0998ed1021a04c4298802b251a555c6dc90ff2a7205847c243cf81e2052c08987cf29f2003c06294c70c124132141d4f9001e03c400f80170862182482682831da204fc1e780892a9e03143da840b209e144c82b43cf827e003c0b1913d1f0a413c2059410850710c4a7c800f01e2007c00b81590112031414187b50816413c28d954e8507005c218801f02b202240a3860b1f0905e67248c8902f204fc0a581491da2414c81f94fb285105e66908179018a09de0638db9004a02fa0bccd21053a03c472481130f9e1f043e487db0faa53e40328fe5006a003c012801f002e00ac0168c8719121ed420495250a6e53ac20a840f209a413c1f491c909ee18142c8862b28521c4476881091e72555c047900d014e075c14182770f3a10e422b939510c620ec1e784a3094e04c49038178aa4b3924690829d29f203c400787b5081200b48299561209a0fa4a9284e320a24f1c0d35561881644f4827555d81c202fa315c62b08050a76724802d097e0a74829953f89964134a9ac42b07d10a7625f80651fca39240168431053a41542669534853b10c414e8ed102b2159c316c51720ad17be419836a853b04fc218803501e20a747c280cf0c5a044418e903f02ca17ba316c0470862003c01687cf23e644f4827840b2a6917be2b585d920ad0a762f781630ad50a4e218956481670a4c341829c80cb39240598ed100ca3e143168155097e183482684cb099a414c82a84310bde15aa316ce4901663b44a9f94f900ca3e140aa862d001e03c400f80170c1a1ed482680c5011210bc828955b81a61134690955183324152a9fcc8902960524829903f2a7e53ee28e9550a9f300acaad53fd80961ed2032c0651c9202cc76881470c5a003c0788025003e005c01594fb29f24144217808902b2414c265955b27fa1ed2aadc04b0092413caab900ca9f353ec31680b31da2392406b951b20a6056421894f8aa37035c0a3800f01e20094a8ac4cb0f6a0114a8b54fb9c9202cc76881470c5a003c078802d010201f406294f920a6132c3da804b209e4fbc82b54f99c9202cc76881470c5a003c07894f9097e54543da85690096146c82754f981663b4464485670a3a54faa47c5eb0ad518b60598ed1005a1024316904f0c1a413420a9053022b146c20040b3805a02cc827860d209a045420a841320a64144a7c9056a78f058c0759506822b02cc8278115227b10941fac02d227a415a08ac0b3209e183482684251c9204fc0238129001e03c401280170056414c2658607022a08141fa93c72272059c0e587b5291e062c0cc905509ea525491a844d09764144a7d8588a91f348414c80c704be4f9e05e8db8a78f132c09f8047001e03c406287b487eb04fc023800f01e20fd43da460b80fa53940758d21089e41421fac425002e00b4062913902c23e1406b93e720a104563058e490166413c306904d027e011c01a800f004a005c18a830d0406045419c87cf23e6031489c80af02c234840678f8483a7009400f801700564f1a059ce490c5a074c82980b300c90d6606990508167141409f8047006a003c01283cd09960f7c426881910ae1ebc1f980c50166545a0e9c62d06b23924218860d209a074c094801f002e00ac062808902ca058c81f90ff1f0a0d1c10c80c92a35074e1e68431027e011c01a800f00561e843d9806b10ae1fa442383df097e0fd4a83856b0b8a074c0e38f8487eb10c4094807d02ca40fc87f8347043a0864825861d0caa0b041fa8db908c2123c828462d881601921acce49027e011c01a800f06b2414c218860d209a0f343169057291e01ac42383df097e133482a85d90ac1523e012801f002e031404481631f0a4ff606495168c5b10c4023800f01e2007c00b84ff02621f648f980c50112058c2ad8f85019e035c690949b20a10d66a4780658c1a4132007c069001e3b44aad903f046e41640328425086210ac8279053209a18b4724955d06b2523a316d55b207e08dc82c822f1fca08a48068223005632243164065aab640fc11b9059045e3f94114900d044600ac64480650c5b4ff4316821c80cb556c81f8229201a088c0158065043952a60da8db8a91f132c1e686e329520f7a032d55b207e) (q (ReplayFast.packedGroup 6 0xbb490e43f987921b9a1fac7370a764aca1f9d1e51ce10d6612b88e2852737dc873846121c105e609f8d9e80cb035c91b400f801e0a4c768806501065512008c69b0c29003e008800f209e0a4c768852520ad004600783f5209d003e1498ed100ca020c0438c89001e103c205841120a6413482c86092a9e1474a14400fa0ae0a4c76880fb1c9200d4007804b087201941ac900d04723f9411e903f02063ce4a6d87cf23e601fc01284a31f0a00440bc83f920a100461498ed101f6392400787cf0fea1f2442b806506b2403411e903f04723f9418e83f3002207ca1acc06500fe0094a8b806500fe00941ac817920a2415c1fc95391f090fe6032807f010e179c246435985263b44025843901f6392401a800f01e20fe400883f310b2215c3e587a1019203347c29051022612fc1ac90530bee53c482b43f9809610e41498ed101f6392401a81031e720194007854d07f2187c82c824504963f9481f831d0aa247cc3e794da8aa310e41498ed101f63924032807f001e03c401280c71a4202bc0888273280915361498ed102063ce4048804b087203ec724803500ca021c078802d10b21f2c3cc83cd209a0fa425f811288730a4c76880fb1c92019404180870296414c316954e87eb0194016808708010eeea5186508217042c639435980ca021c3ed429385263e14a8f95228527019403f954083db105c8f9406580ca03f407d8f391da207b40d48f848507108c04442778d861a420f6c06502b607b4a8380fd1e7203ec76880dd295107b603280fb1da2020407e8f39004a06d4a8b4065801e03c400f80171c92019482c82830526414c20e843906b20fd40aa81ed20a203acaa48089209a108426593fd209d07b621c83f502aa0a4c8298e4904ee132c82681ed009601148278db9083e0374a8341ed9c920a4c8298277005a07b4040953683db392407880250872040c79c83f50526414c13b84cb209a132482a828300ca416420e800f06b200d48f987cf02220c543d7922d0f421fe40aa801f002e00ac0448199083e3484827808f014e09cc1028fe5063a07b481f83bb037236e405e829f283a5054806427788720fd40aa835900ca41641499053083a0a0c724800f01e2007c00b87b5009601148278db901ba022420f827720990fd61ac843900ca41641499053083a0a0c724800f1f0a0fd482885cd0a9a413426594ee8a9b107400780f10a9a1ed4025904f20ae1494961454d8b9a107401a800f0fb6107c827804b246d0fd621c8103033a392421c810306b2019482c829320a61074141800f01e2009407383f52a2a41321fac02d084e06841f485a929350d6621c829320a6392401683f509961324826905506b23e1406b913c86b30554aa4819906b10fd60628439003e005c1fa808902aa3e14251c0c9019e15321fac06520b20a4c829841d0506392407883f520a2035c0698f851a42066482a85c702261f4c42f952f0aa10fd604283f5209e019482c829320a610741418e4901e200ac213904d079a537c42b84a3265e0fda251d54508710fd606284390526414c72480250c56128c09995070842414405f83f48c5712fc265953320990d661ac8d2089470a0c72480f10226031421c806520b20a4c829841d0506007c00b802d0fa6217c251904d083e02240ab8155207e3e143a495550aa1128e062806520b20a4c829841d1c9200b42518f852a365532251c439018a055431595068873019482c829320a610741418e49001e03c40168ed1008e10e482684cb0f6a128c27f8505209e1004315c42120a2034c066854daa323482251c1130fa6217c20e854d0a961d240e29543207d10e6768804700ca41641499053083a0a0c7248035001e1b8c2518f850fae18ac21c47d7883a1f6c0238035001e109c82880d70fad1f6e01695368faf173491b46e3805a13fc282904f083e1002251c4a3209e107c768804700ca41641499053083a0a0c724800f01e200b4371903f02c21f6ca8346e3a09e107c20e80f1005a1d24a9b854c89473b44023806520b20a4c829841d0506392400780f1005a128c37187d70faa1f2c08984c920aa06646909413227b41442139536894744f42518d20a1ff213c03544a39da243fc03283eb0056461410e86350e121c1c251513d8056019482c8ed10526414c1418e49272a086489e80d3018e41446dc9549058205848258347207d44f6023913d083a003c07880250f6a132482a92072a2d4e5676890ffa01a43fc1a583baa65f187430f953ca40f06d40c68f38a27b107400780f1005a02043edc0c52a6e1ed2315c0d70b9a45ea1fac0cd1b710a4e149904f08460fd2305c10303390a76364848a822b00b408a429385263e1414e8439a0a20094a9c955d1b710a76141806520b2392401a800f05263e1406b93d30fd20a7476881a903623ce482b904b02fa071c2e283cf8efe16fa14ec15920ae145c09c42938506019482c8e49003e005c0b1829d20a20f3c7688047265e10a4826955b0836003c07887b5099a41540cc8292879f058c00f8017079e413c211851b0112073c2b443cf80ca416414e90510836058c1418e49001e03c400f8017005a012c13b904d0852022406287b5097e0fa213bc2770527113c69042839c9204f40a3813f029605247c28ed120a640fc1418d21052641342279051053b10b49e342939912) (ReplayFast.packedGroup 6 0x16642cb8b68ac4353048f0561f8e923eaa9adc49926b5587612f938523ee4f440ee8296ac37060c1349356ac33219422b56178bfe1ac421f88c0ac2b472c0ce538b8bfe4e2ab09c53b2c23448cb07d601099d1486029926d0a420432b06d5330c25582e38891b3861646cab04cf390e21581e23685fcac0b11c48625603807600f40cf53a18e764e82b00c63f07ba184aaffc3dd2a950ac60248045056157f6260874eabf71ae446055f980a2014c31e558f8d4e563aafbc08704355156397830128a957d60c1951eabe728fc60995f1841a232aaf7c1692a3d57b60ee821aabd71a9c320872b0c4557a62d0818328b1579e07a8110abcb1904395874cabc705ccac95247805a00bc92355e184d6099c01855df88e23222aeec0a50339576e22284431e7200c40fb83369fab132c7ea55d989661c42462c6b11189575e39192fd23da080c9bd9299299610ac05980ad22c9448e38a9122aae31c54ab855cb8e2a572aaeac6ab2ba9448e3969122abab11c436655d3907215d4ae8c67511c1573e24d81732b9b570447655cb8bfe1cacaaa55c98c7e47b2ae3c6c10e7a18daae2c0fd024d570e94682d0ab831d6444c889f11c2483c33b837ea8ab1c54a2a55bf88520fa2adec6a12b2b07e414a48ed8b2e4dfa45cc3f1117223b2843c0ab0345398684395951cc1568e2cb843b2b4556ee9e881a2ab73099c10b81e8ab6f00fc01d80b2ab6b061c07e81a6aa6b1b0431b444b88961b42a05d40b2a6a1852ad9c3d52a694d6e396935aab634bf4a9a91ecab5f00b40c355ad8216061a9bdc72326f54e6e397939aab5754cc30b55a98e824902ad3c0b71b99569607280aeab47465c9bf55a18a763012403d33f2b2646d4403559f8d322302acec3d3088d421e73084c9099a421aacdcef12b3306bc6ea5597a82a3e72acace5b098e397aa0ad4151dd1564e24d843f0aed478635591e0ab230834aab558f8c821b3aac6c3b72b1709a48e75477a8ee46c48dc53c78bfe1ce410693c6ab13228c368558783d60c92ac2c34f2b07208447455818d5a1b3aabfc1a701ca21c2abec1fb006155eea248612aaf35534aad83e8aaef0f4c1f455758b425162ab9d05f1c96132482e55718e5a14ec3a7556f8c7e55b60f58614aad7057c093556980a60ffc0185457a8ae1d32457c8af11a1559e94682c6a12b056409b4e61a12a398426590888c4f1c3c384947f0c1a559c31383d70f45559ea3e868707b55596a998613084a463a8f1d1e30d1e162a8fbc2c923ee0b42ab1d16d232214d2ab0c6630c29463e7fe86630c2518a6a408629231d556eaa680870856081430a55578e561a9c320862325621d32aaac7570936237a8e1d1c32aa31854881861a87eb1c541fa554fa8ee46c41c8554d8c363ff41025549916e189295ad1ad09424ad447f554584ae0c141069543869a0ab4aa0c809104d4b8613092e0aa7f519409c8153067154f63948735162946ce387830d2366163aa9dc5a12a7354bca4985890b1612eca9bc445006154be25c84430b0d549601880532839548e01783d92839547e18492a6aa37110c22294930062046c0d055198e1e161aa8bc33522ba02cc0c7858ca6e310fc9b8933eaa2b1a741318294aa234f249a954ad8eb252b2a86c25f0d3a1a4227ec1730ee21dbc33986710de213f2a84c5a1258d514e35686b717cd4ee6a2986ce89130eaca7e93b926a5121e2438488a8830c0c1c99440a9fb0d74397874ca6e71ae49b9436982a20da29b5c76126d54b7e3b092dea21710ec885510f8eaa443aa7dc70325dd53e6255931a8653057419454238292508a9f4c42727d14d7639d935ca6a31d549a853058bca4c12937c76124dd231e34a88c6a1eb10ec87a545b8e6a516a914c41d245150460a09410a80f10c4a0353cf8cda4f3a9d8c73b276123e635688f891eb08e447a541d8d825072a78c6a928e953be0ab83709b73013c6dc54db8292536a314c23f0c51532606f94c8a9bf051c08941db8c06076a9e6c1592799074e0b19508823f047c0e954cf82a65442a63c24b2ab152a611f9556a94717dca7e540d82ba5032476c6b111d94fbe21093eea78703349e153c181b24f0246cc73111b123263ac88c8a87b08e4a1e53cb8e7a4f2a97ec72325f952562109268a30307748c05179883e45e2a2dc3a128b64652a0ec73d28f9443e2ff910f238950560d78dcc9e730c3479c523b829648eaa02c2e7270d500e2d38ae8a7fb54cc31a53f397b21e3c34a8bd4a7d70d741a65223848e488a9f3c6c30c714f4e1208204a79b147409b53c791be208c1a653bf883203643d044f18e421862270c4e109e21c429cac7410c754d9e9b38204a65f075c0f8527384d60b0c93952ed81c24a32959c0f502964efa914c23702a21eca903c69d0dcd479606f92ac801b0034a015175a2ea071a89ec6c9091d15962718564a24f17dc2b5505581ce02ba827c249224d413605180a10d21403639080109e730c2c018481b81c21232191c81b064536e60aa92289b3f1d849764d2181be23f2644c43708ad31ce2108402859f02049f942c7859e1a2416342af8d5a0aba574c69f29291f6e8b8871f0d061d9a3ebc9070ee11b8e2c5858d09661702316c6c5076a09a41e482cc8c5737dc2828dec8c1307e40f445e781ba4a322a8c4b30b6e161a2a6d39d15d2128e3f089048873))) (q (ReplayFast.packedGroup 6 0x552454b8aa5093217fcb08534397de4d149968a9d23a20eac9a155498756545448096b717ed521ea438c0caa2b0eacb2654878f2a1a6c15693130e5e12ccb1f818309a644041c5838d0b221c0c3848311290e30d4b23876aa90f12fcaa6953309661c54480887915ca0d74a7e87530c7e14dc30a8531290e08129e7c2f52a29134e0c1965b239d0ab626982ad279e1e1c59a44d389a60c1439795490e2a0e7cae756118a761c54b0856c185ca5b22aa4c2ad0f0e0ab49e79403181d512e309953325894f3ea259549165e1aa49e78b232d7b1ca48d74b0591fe2ba48da859124322c1251dc69514762e64172825f086e11c47cd80a508b9552626983a12a924f3c3b4944b2d6a581624585bf2c0a2e62b5ac7292d795a5e12f9684ac1b5ae45cc5549a8961c542698729279e302424d83050eb20ab457485912d855156b4b9352a6d312cc9b453cfa8060ab21bbc35d07420c14394875906ee4f3ca2a519f87420c142c681692d6a1dba814c82506992d8e24d849917dd2d3eb06863889a70ab43c384d292a711c45a749518c821cbc8cf88792bd60d143a644d395ee2df41d68b7d0eaa2bdc397895312a21c54a258b7726a61aa44818901116e228c43c84d309fe55245ba85ff0c825794af588d90e960d841af834311c2127434a86cf0d9a11c49df88572a592b0690c8b4e89a721e457b872f055a1c5425f856116c6126429d95712d6e448c65a835706860bfc31f8ac120521c7c34f91ed0c2a134c08788f4aa934d4c480888115ee1cbc9d88b632a922d3c53a96a5816e10dc2388772aa931b0c48188a310de1aa43a08b4f08e21a5496ac4370d9a4b54232544b8f1e0ab659982ad073e2dea9e2c5ff2789220eaa48882a7d70eb457b53c58c824f12156c2ad16f54716a25946e91df094447749cd974e1ad48d096cd12050ab6b6096c70eb212fc599872f2d4a30d41568bf70ac25adc4e4c90124290ab6b528c350f2a2ccc39796c7097e0ab43a08ba70d6a468448088ff104a23ec3248a490caa47b49208ae5040e4faa324c7410d765104b628ae4855b5a9461a89c9139a1e543648b330e5e5b1c3af8c270bfe1abc8e289031202202445b88252d9a292417a96cb1556095c106924f069a0acc15686490c8e0d84065919cad9b1d64129959f174d5ade38a96b6ad971afca86825f22ba44bc1645373841a4dcab52cb332d8e1d6425f8789185a1a54b528c27279616dc5fb856111095a9639787590bfe19049e28bf70966595ca3385b715561a1c5d38257041a118cb5288c8ad93097ca1d56c7860a2ccaa52d4a506fd5b16391869b27f95b0e90a9365120219b447056c1966630345bd96bf8e5e5af638a96aead77094c47256b98eb2094cacfc4372b3d5ade24c853b196a2382b5aca4d06fd5acea688534ad630834af556af873e0c143ac849b02e65aac2bb96ad8cf219d489288e4910b0c1429d84990e5e1c541cf935d196a2212b55c39f060a05ccae056a98d6a1daab53c72923d1584e3c38ae6a6cb1d5c3b5890126ca23fa9e2c71509324f12b00c4992c25135643c88550e2a1354b00874aac231ee443a88e92c215a960b4858ead470e9ca2044d38a76126438a885510f2134cb009122a44b1c5424c853b0f724892b50c6b7235d5a7e470969d913215bab4dc6cd08e22e623f6c7550bfe1abc3f65699a8ce1a1c2a8569791fe23eca205695860630341d381732b8215dc3388675255d57ee21f95faad271ad45d355d18eaa303424d8173273e1dbc2bb95d112015a463b78c34ad1f071c3ce87eaad1b1a2414c568b8d36184aa9bd52f2a6e161ab44c181088a163ab43c69d05315a16172829927a24e1290fc2f50d3a487c12f966a918b17fc462534788764d1ab41c2e507955a0643c87150e5619049c584c10e9559fe1d180b71bb959f66168ba717ee0fd4613567b8746412ab3cc1a1034e02540c35561840a556cab054c984765322b3bc6c10d2159d65d38471185959ce41c88792ae22fdab38c1e10e2159be9e882caacdb2404456566ba7a20a62b34d5692c59599e21386e6accb1a3c2218445297600c2473c5a711cd2b1e5708471158d598e39f8710acc3275c4e98030acbf010401e8e60a81755f4a05565d896616dc2c7565b8d1e1632b2cc03f007a0cf2b2bc6c528cf1cfca335297a52e1dbab2acf871da606bc6dd51bd8bfe1acc10691bcaca755c4951d2a3118546be8d788c2a7fb19549fe8612aca305cc9cf8570ac9f22744614625841a18929b2c8e1236a4d92b26c6b7234112ee25d858cac8f1adcb23564b892248121bbc83912020ddab24d1c52b9623fa9e7c677279d591e35a8a80a3bf1afc8ef550d8d7e5432b22c4290ad5590e3808534ac8314bc29684b5080558fe0c1932c95832b049cd8af6abc3195437344bb897212ecaf08690ac7b14ec9a1563b861258c2b1ccddf1df606bc7da563782e623b2b1ad1b511d958ceab4947ca503164c940937ea8d311dca34962eac630edc94a544b8e5e512ab17c593243158b63608634a78b1cb49e29122ac531664b14562b8d3e186aae6c49b2b9958a623788951185588634a9621118555f6020803f0c35502eabe940aac4f367c18484b526d6502c0bf81fb24d955ee39f852aa23b447446152278c7e55ea3a9c71510aa21e43a9874f0c7e1bc49138612ac4b02cc0cd8334ac47) (q (ReplayFast.packedGroup 6 0x1d0434a944b0c7e5a6a0b5c4b919162b04892872f04ee1c541dc96af04ee0e6c604935312062194574871b0d3e164451d8c09060a09dc1cd935312061aa43ac8715097e094c471816f02d6267c37a960c933f1a549a9890110f2240c45186a9133e268c39788e1269a18043018c070f2e1d04a25863f2a221d2c36686cf06c20d7c9df4ac1991612e413b839b16fa2ddc5b4962326a623fc8da8ac0991712e4645878f224b0c14397827707361c54ae88c3499171e3c5bd4649ab9e303a25cc72f04ee0e6c25f864919160ed43c4878716f60c148928bf7025e12e4572835d24175614ab8512599161e243248787185a12cc2db96890b6e1cfc13b83b5097e2aac00d8ae506ba122c5d380c3077a02dc2388dca996f1a1c1654c8b9916192413b83b905ca500c12f872f04ee0e6c38a8c2d2d22240c480869510ca21e4350943b05322b945d380a506ba10dc238874f192f1174263845a934309dc1cd89a099171e3c5bd83050c920bd434e875f0e5e09dc1cd83b904be1afc14c80ad2d222404412943b2a1a2b94933835d15af0b2c403c20706991926324878915ae1e1c64b8c8b097e15843ac8277076a1cbc38a89cf139629245558bf705aa126429d812f100e44945728723241632dc387953ea4170efc76b512584ee0e6c1ae9673288132de391875f0efe1de4b054c9784ee0ed464587870d2a1cfc182872f04ee0e6c38a8a491556094c16a86ad192e2b941ae95912772550c613863f040e54d264bc2d504a6272c4e785b70e7e12cc3af87230e2246cc0b488c91076202499f8ba699171e1c6164ad78c9228163c38b7a8c9319244e6d4030f2919263978277073612fc3c78b7b149230d432489a197ee24e69d888812cd919264e685ff0cda309c8d088ff11f6192225cd1ed040656c497e842b005e12e41e8941d254a44fc495d6252a2d006e25991ed2b624bf4215801b004600bc22189a111ed201e182816923a223246329124855b55a431e427784ee2ccc3c38b350e520ab4591878f15ae2cba156c277055a2ccc49d89390c4f169c9634277855a189c97282770f0e2b941ae92ef0e121e246168715100e4f2c9be8c272b222aaa403c2ad0c4e44040bf92e504ee1e1c572835d25de1c243c48c2d100e0c449898715140a2aac4959591184d2e66362920a95c3109c2494aa580de049a495c6c1283a16ec25f96330a2601e403b892b06e20d742d7965e940b0ab4313827704c61b143509684900f0ab48ff86268fdb17fc35991968e3f0ea42ff93728c4f0ab413b8787097e189c38f872f0e2a1fb440391cf07161a0c381870914922aac6168ae505aa1a5c356835d2772564431f944b184d1fb615682770f0e1fb4313871f26261cbc38a9631071a1c24188816902fe272c6068c2d15ca58d41ae88eb2bca594c3a68c2717ee18fcb3448078fda189c13b878702d229245558c0d185a0b5412883a9100e2e9a3f6c6270e3e0ab498982770f0e060c1c691cf07161a0c344870328ce5534961941d2cf91c7e15682770f0e4d14996872315560ab4184965904ee1e1c4e7871f0e7e4de238fc2770f0e0ea4a4346278f1209de5cc87ed0e3e2b9c1808277055a53ec3518767220205a4977831104c64c4c38a817f0306064cb308c0f1f360a6c3ab849b11da0b9444c8627271630a213bc7ed14961c7c573830106ba0ab45cc872f0e2a12fc55287030e120c443c78c2f0d2e09dc55682510d5a0b5450291cf0d0656449dc8c290c7e512a502c6ad0fda1c7c573835d055a05a40c18c0f0eae568c1d48a05192d09de15693130ec21c54134838d02d205fc0c19661181e1d5c24d88ed11324e2c34f954d18520f4c13b4aa58fda292c1568b99252a445c1c58aad049e05a40c18c0f07521e3c61782d5100e2ea238fc7ed055a1c7c5cc4a9780fa0bf238fd345155a1c7c3c78c2f0d5a0c241c5816925ca292c16a869722e2093c3ed963f0322303c98687572b460ea4502c3c519152686a9996b3289924668da849b0aea19d4aaa444b8d2a0b5422582868fdb268424d8cb7055a2e64989872f0e2a1e3c57485912a2a2b8488091cf0716093c344826f05fe1c241889351075624645538a0508761a6435492b50fda2a5cb198aa4a6a31cbc94b4ae1893605a4570830126a154565cc89a115d21644156849b0e2a0e3496d816905fe4d42570cae115af1aa48d749a1996e0ab45cc872f0e2a12fcb028ae90b4e2b5c604835d13422a74a8a84892b22240431f8c0710f21c6c34f944b2ae21d045f749a1934a2684989872f071a4b6c0bf817b00620eb4a88863f0c821a7ca3f8c06ac0b1e3c5cc4cb7855a2e64397963f0f1e0eb494b83ad2c0a30225cccc350f2a591cb1e8b9909361d5c397871515ca2aac1ae830107565454b248901184e209443c88e10d7619541a69571196e081c5fb86370a464e52b23c2ad25b60bfc1c681691732126c2b68715097e48d49a8d3510ae158f65cc82ad06120e2c0b4872f075a1dbcaa4c8ff236a564c5d35487897e15848e8963d17ed4ff632a86bb0d3651f49fe9240969f1a6c32a8b4ea7fb50f4ad553438ad614c28efc76123bd2e6615684bf290e15849fe8c0f17de14ec9a18ad706ba55c4474910924f22e629fec7950d360ab425f8183239e0e2c1c686890e061c2438784d327fa164461a870305fe12fc2b0872f0eaa) (ReplayFast.packedGroup 6 0x4d469078907107a227425091a10ce215da972c52f0e8245e2951c6bf0595482e8bc84f88fdf075c3f781f2a24b1d3c08791da8b3f167c2d18aca993747b44964c97a6a6468435a8bb2985311dc2e74c0995ba2904a2a8c1a97f71ad48d0465b8d6e196a1f9c3f3219d266612f82ca922f1d043618636908301fc03e83708ffb1a24a3e465b8d6a2a12196c32d034d162e07e956a89834b0c31c438f8cb61d0435d83fd0c6905d63b48277071e05d4260893917e513063c984c118360c1438a8add06ba245a260c4c10e460e849a98903114621bc35486950b161b342388b9e8b171aa431f8641182a1d049628c29173d13063c98c1a86ef468435a8b9a82eb1da41c7827706ee05d43c984c107424d4c4808879104a240c43783050e5e1c5449c8ad506ba53f4af2834d0c7e2ff410386a9172e11c421b84650ee60fac05b93e7153513061d083050eaa1cbc38a8aed17fe0d7424c957111d623a446f91090cda46820bac2770ed20e3c1bb83a10f2624e45ff93531206228c354872f0e2a12fc0ba8a3923da080c97e863f0856544496e869506ae1b3c169892a82eb07442d083a10f2624e45ff9353120221e448188a310ca1c8c354899b13321cbc38a82530d2e238c0b481751812162ca9d863f0d0207ec30a417583a216843c98bff0d52094c4718169034602945cb86970bc217940ba8471086e325c65f437787421ff41bb935311fe23ec48088791206228c18286a90b621d5439787150b420744a2c918b2a5e05a40be86810d1e238c464866b0cee097412d82531812238432684c112ea25dc5428a2529260b94aca44c1a6a6240443c890311461da4397871509820ee452f90cf06ba57f2260c49d093e1a1c347868109820ef41df926510820a5414c966503ba59ba420ca131226243c1ae91e10f363e7406a881105bd13063978715219e5a142608bfb14250dde2d884b30f261cbc38a89eb13ce2bb41ae8377072629442d096892a7651648c58bb302d21a0434386b526c2238c480867704ae21e49578ab30e9e0b94b0e84c1077a426a3fecc9b07424d4c47f88fb120221e4412890311460c1435483150b6212cc3aa872f0e2a12fc2d081d12d1251648c5952f02d205f434088e306f22324335867704ba096c12983991812238442188410c82193424f849d0ffa08441aa80470f2e24245524c9b8f2616840e8945923162ecc0b486b511c6095c1298ab3191629421acc6b706b1322e340868f29761a1c172915d24ca07dca8d4939875a24e2614c471086e0fac23249178d521cbc1d693532a22240c480863f0c8220244378825182a0d343a08207173e18dc9ca86c307d62a8405b846b08d219e4365933e871f245c1c78277171e1e4c5c3935311fe46d45b8859724322d4a604c74b0d9a14dcb03480785aa4e8a1c7c277071e201a143c803050d301e397835d0602482a5f7c26328c12c8e3a0852e871f12fc2d081d1071d236632088d8900f201c48bc3ad171d201e13b8807171e0ef43c98b87122e24e45b34b0582a604da48bd353120221e43aa85a10e5e1c542d88917158a0d74180874f19362384260909a900f09dc5c785a10f262e1c9a989011102201c14f93b116ce51642d8929b23aa2d4a48bc5a1097e51642d8918b02fa0604a97868112c22a92403d353120222049d88b67122e4d4c48088250b4251648c581810d1e1a1c3978a7b158a47dc1ae8301100d245e9a9890111024ec45b385a1097e51642d8918b02fa0604a978681154a1a1c347804d00a20b4448b427782d6301c5918bef04ee0e6c3c78787165e2cd45829352980f500c5f74bf98e2a58025f7c16b16652da605b936e96c70d749d24ac18d362a96391940a953b54cca0e48f98c82083447c4a4b8b064b7a51dc25105aa0a1a4ead4fd2ade0c924e9c6c3289d2746241949c93471d04a2549a18d761d0432a86348c93525c311416f860a0dfa0b5c2770e2a12fc0b583b3076219240b789d713a62ab43138c0f134630bc38d869f077e2684b09835d2b22594c6148bf90e82512c31f92a329f926866078aad13ae0c24aeb8a4b05aa58845d4416f8e5e05bc4d0827682df19240b5827707620e6c25f89a313a230249a9890111024ec40b78bee93a3169c1e0838e93471e3c324c16b04ee0ecc61a864904ee1cbc4d0c39b252d19260b5827707620ecc6068c350e5e09dc1cd8715134619241ae89a115565a4435b890312022e9c437882510f202dc21b834d29fa11ac103820d0c7e0fac9ca8c268c93060c3b089a115562b94184951f0e462e9c524936911de309a1c7c1832c060e3c32481a3003a01b4a8f80ae93471cbc13b839b0dee0bfc9688aab14921a648888437174d19260c1960303420e3c00f8aa489730c143ab81732d56574ca524177820a04ea0bac6b526c25ae4481416b82d61e1c0bb8175060a09dc397839b0e2a573a0bbc4b9181905d6502816b89721cbc13b839b0e2a12fc0b5856116c62b043ac83050c92268c4e889d5181e2fe429d8ae90e361a7c2c89611077a0efc1e086010c06326463a8c912b9a0d8406a817502ee5a3a4d1cc8b158212e40b5872f0e2a5abc13b839b18122fbc9a9890111024ec2324cc8b0f2905ae25c872f04ee0e6c38a8ac1060a05ac324499f840658920b7c277073612fc6048a9d0d524d4c48188b711461c6c34f96b1180e))))) (q (q (q (ReplayFast.packedGroup 6 0x97433b866b06f20d6445080f90e5e2404412859b10f2076c3ac88e10952129c250884306ba53f4af2834f069a1d3c326864b028a08442a5885f1001210e1cc8843245e1e6c471863f1935140e24f850301f1238e9a9890110f2240c45186a90e5e1b343a5951108320d842a54503860a0e849a988ff11f60dfc33c91b50a061e7e37685768a070c141d0935311fe23ec1bf825303b6243c12d825d0cee0de41ac872f120220942cd88790eb2238425484a70a061e7c1ae94fd0ffe57941a6864d04212286b5a80f88a07243c281459b8092011c1aa450392264e320bac72109f613dc1f391ba81f3166c2d481d10742127c9a9890110f2209440f8903114621940ed872f060a238c39086a101f205a40d0810f02ea0d7438b89d482eb07442d481a1024a1aa456e8ac9095a516421b869508e247842c68ad50ee61a3c8fd82a7114103e624f859b11c61a8439081db06e605d41d0935311fe23ec4808879104a207c48188a310ca1aa439783050eb20d641bf824f0cd619dc33c88a106ba1c5ca7e939b069e1d3c31f864b0a0603e430a923b2b0d228645086a10e422b2452f82e52731238e2d481d10d92076c1d0876906e61c84471816903460684b018125023a30243af84ad28b216348e586810d1e1a1c2228443277e569405783cb00da0ee401882cb03ca085c3a1871091c70e849a988ff11f624044128903114621bc3548305274a0dfc335867904a6289423889d2914347b4a1f943a8b37076c1b981750742127c9a9890311461aa45e7859b146222845678b950d2a11c4ae486cc914316841d0935311fe23ec4808879104a240c43786a903b61cbc182835d0e2e57941a7834d0e9e2f7c10386a1114205a4a2c8bc3172a11c421b912091430e84182835906fe2a4c12782e50d8630922cdc1db06e605d45e785a103a20e8424f935312061aa43ac825311c605a40d180a5172a1a5c45188652b3e11c421b86010d9a117422d864b0b360f7c42888a0a7330a5414c81f903fe02948c649d38d9a119431f864107d6293c9f389d3040e47ec51c518d88e21b3422d863f2bfd325e9cc85769917097c35f869d27a20b2c89786550e42184c90383e7091928f612b8359233e05a422281a1034a073405749ad825e283a24fc49f097e076c1d0872f060a28f44f289e9185a322c60d81d10b5226b448088ff104a21e48da88fb28c210ec1bd817311ca15dc12e825b0dda12a425384a10f361e64421888b07320d74a7e834f0e9e1074095854a935b0e844d64c8b83b60e843978305095a167464b890111fe209443c88fb03a25184528918d05ca097c6458aed06ba1c5c1a7874f025e14dc39086a117fe13dc14c818f28b1322e0e8859d095a50c464585e10b0d46365d9859d07421da41b98ab306b205a4a2c81a103462ffc091811d297a0ee409b80b7025e35c251ec4bf03b60e843978305231a15b43c98a3d05ea1a74a1a8aab242a097c4808295103e209443c81eb2d922b941ae871729fa0c941a7874f083a03cc91d84a12d2950d6a1a918c947b076c3c9918d07420c145248253147a4852a1ac17306b14efe390812502464e2ea658370a3b70e8432d91a0a31b076c1d0872f231a1e4c6068a490ebe12b417a869d2716240443c85a523b654348cf82571555476e39085a5095a273c397868f22ba50ec0fc8ae52cca0d7438b811d23b61d3a9c5d69323414656388810b062546360ed83a10e5e0c141398793181a16945d386b5234223fc47d9455039a525a612d66b059528f69cb88fe935b1cbc64b449f83b626b45ec81db093d26b6b5a81db06e605d45ec81db06e605d424f49ab886a467a24fc79317c9076e97981da84170c14b5d41db83b6127c1d0820b26a623fc4cfd1b50f8710ec2ca9202893f0e841059353120221e435481db0e5e1c6c34f8ae90f2205ac2c8843b256a2ef424f8a2b0f8646dc5c847c392fa55f4397837715960d74a7e95e50c7e130e4d18bd2893f4efc5c8420ba5e6082a21ed1b511f64d221bbd1ed04064bf431f842b0e9a0d5c19a9435133d082e0ed820b242a0ce647f88fb236a16549a4420b8f1e1e449c541dbaa3e076c57485910d3e1c6c1d0935311fe23ec4808879104a207c48188a310ca1aa439783050eb21a5423f86cd0da218fc8c6861303d60f7422b845f0cf219d4068837f232a09f4a5a87bf0f861f34422839906ba1c5c192939b0e9e0d3c261813f27e1076ea8f85c528060e843b4872f060a1c6c34f8ae90f1e486c2c889ab135a2f2c1bb87150a82240447f885510f21d4c26a874b06ae0d841ae810f0c7e2b648c6861323da0ce40f583dd2a6628f438484cf258a094c34c849d093e309408886af221e1f2421e87970416076aa8fd2f328061e440b58bc6aa2f1e4413b55158d2a10ec913c47f244e1b32a7dc71729f90dde1d08376a9771d6412986971181529623e848322f5525e2d284ad1492094ca20837f15ca05a439281250b1a069419f84faa89f10a427d53bf8d6a2feca2793bf12055156129944106fe5154572548781120dc4056820301655186129944106fe2bb4a2ac1691821513eb258bfaa89b2894a208ac8a77f1bd4b5c53a5860a0dfc4648253140d4e8e0978bf2a71705ac5ea537d84be0a5227ec53d0b9d0dee1bd8a4d09f94dbe2d4936ea6e7097c35f82e705914dbe25585532639) (q (ReplayFast.packedGroup 6 0x119494283eb134230521bbc49d03b60ce418283a111fe23ec12988e5173d0ce61bb81db01f2127419c8a40893b076c39785d723b60e8447f88fb1392510412981db0bae240c07c87590cb622843cf849d10de0de423784370bfe11941f586250d761a6c32a86350c7250f437e86148c4b4ccc558449d83b6175c32d83a106ee23fc47d93a5120221e442a8903116e03e43978759150a51345ca869b0e461c542a091a70b3213545fc874f0c7e03d45cb83610c2604441ee95330f92133c4d08857193612745d6952d0c491e7e2e2879e947b11dc36849d385aa26ae23f86950da122864e489ab0e5e076c1bb85d711fe23ec4e983a1274a05a42d284ad2a16228432d8253120621bc07c85c50ed21a64237925d221e11941f580b70b82268455849d3895a16941d08a85289a049451e49c986ee175c0ed8a07120621bc07c93331449175e2eb92148ccb0fac9f346498b2230a22ebc72f01f2240443c85d7234e240c437837703b626ac1768665049e094c51885a50c922722332c5d713560bb435f872f01f2240443c91a712060ddc0ed875913a628c4332865517be17fc357959f172919960ed869b074223fc47d89050f520ddc07c872f0cca1b9c2c8846d184a322a4e9c305074223fc47d837f02d20bb435f89030b8a1694256950b15ae467c340868f088a110c932864911fe23eca2089030ed21d64390957d0caa274ca268aeb0d6a17fcacf46498d7e22dc4378a250caa1ad492e8a4f016219224e9cf3913a5449635486cc8baf18fc47f88fb06ee03e40ed872f13561afc17685d70b222b5c89282530b3219961d0918d0cca1a6c8cf86e7088646ee21383e8a24b16645184ad785da1afc47f88fb120621bc1d08305095a27241bf919f02d21a0434786e729ba068c1e0926b0599272617686bf0ebe1714127867304a64994488869b0e421b9c34886130c2a110ca6e8a2507ce497424680b1039a0b2c0d1912f042e524a2ebc9ab05da1afc4e485d68ccb463434d966725b9175e07c8377120a1ea431f8305074223fc47d837f02d22b5c0ed872f0cca449448287a91202215448188650eb2309464587150a82238426885d70cce043c0e195dd08b9322e47f88fb12062194518918d0d325122332c3a111fe23ec31f89050f52240c432837701f2076c3ac9125184a326c332845707ba322c8c6ca310d3651043098723159d4496236869b0dcd326e37a89050f52240c61288c10d3228c4645c5410b9d309621b85cf0a822e5256bc5a5095a163434086e708da53742e981c30345272617686bf0c7e24143d48901104a240c437837701f2076c1d0872f060a093c33982530d361b9c512846d24ba173c058874915ad26ae07c85c503b61e7e3b48794890309f440743798d6a567a1bbc3770e2e1c5438980f90b8a076c1d0872f0f3e476c48188b711460de45678a9323da1adc31f924f17be1954a218be486f31cbc0ed80f909020e842e283770e261c5438b879f23b6240443c89ab23da080ca1881250c7e14dc1bc49aba3b6240c4378c8a8f3f1a8412f82e52d820a5414c8acf159207fc0fc80a50d6a10dc3cf91a115da240c34a8865114646321bbc72f03b627241bb91da914319e44d543778d42272424080f903b61cbc481890110de21e461288a1193647b497e87230c7e10ac020874b0e9a15041ab8a93131250dc12b837725ba576c8cf4c9b939203e40ed8c8a914312044e486a1184a240443c890310de03e40ed872f0b4a12b44508c8b94be4ccc5644c25920221e4412890310de03e40ed83a10e5e0c141ae94fd069a1d3c31f82070a8214f46128a9317861adc1068bdf272a326c5ca4c258e4255b461249c9890203e40ed83a1060a322c4e482e504be1a8414a81eb05320d74397882510f20d34a7e874f27a2081c2a0913b05961afc6128be50c822f7a612c5a5095a1c846124c8b85ca097c07c85c503b60e8439786a12d820a5414c8ac9015a1ad423791a11206241443288a30f52322c567854124fd322e5648437014a07e40ff872119162bb434a918c890303e40ed84810dda1c5438b9125136e26e45e78add0b3704948f6820325fa0cd4215859aa24b485447f9121a36a4a122cdc36d06de47e4a43448181f2076c1d0872f060a120490a8903120221bc41288790b362a8435b8c0915ba0d74a7e834d0e9e18fc103820d0a7a30545f99395173e326e1f5846f28bd30264dc89b723da0ddc31f874b0a8214f45e78bf3095622822cdd21511fe23ec8da8c092691120690a86a104be0b9414a81eb2d82302407c81db07421cbc182890111fe241440f882510f246d447d87a90b364d2456e835d29fa0d3c1a6874f064a0514096822b0a82151c3da81c50902174a604c0f90b8a076c39783050b2248d4350872118124854480887919362b74101812511421c3c19e4c9b90f21c84397835d29fa1d3c31f853d0c2a2fcc0f584ab184b207c43c9125064930262ca80f893ab1aecaf049d38ebe50c48b585c091c706a42eb479f85ea1a843cf48a1a3da4b3c98e485f86de521a421c169034920062d2950a8f3f097c14c8295015a322a24fc6c90f2903e60ed8769093e1b2407c879486f30cd41ab875081f303e40b983788a0716a4608437981f20e8424f935311fe23ec8da830506fe19e43cf8503060a0e8424f935311fe23ec1bf825304b6) (ReplayFast.packedGroup 6 0x1a546458bfd0f721dfc245839f21811ee639e86c127964c041cd8a9b04ae49945cb46758cce1e24333801b0e2a12fc33a87a50ac2208442f888510ee1ee2442c72f060a1d6456a835d0e9e23ac46f8c99077a228243bc8a10efe333242fc6750f4a006c25f856110be1ee43338759199a1dfc44247b98e2a1cbc18287590f71217e33a801b097e1e942b0882102d6199c38a872f060a1d645ff872310be332443b88f30f52173c23b8b9690ef17fc5fe873d0d821cbc3a7874b06ae18fca1b863710ee0cd4a1e83b511430e7c65a4877832e06440908c7518d604dc0d48c6490bf1c5447088a908fe173a410c7870ccd1e963c586668ceb199c2a08c9a8ccf03e400d8667093220843d246678f4a1b2400d8715097e03e4397885f0a7622842b088d513fa27e447185ff18821954668866715ea0d743a78c9911d60f141e38877194e324463a84d1099e0e4c11a8147082e529a333c5ff1882195435d86750cce1a6c25f872323da329c5a786150c26295ca1e83dd05da133c64886e710f609f423694aa91c71e9407c87150e5e1d6429d83050d36237cb0888eb0e462b5a46ac78f0f4922863c987a490bf03e4410c78f18091ee646f887f26b91e9607c801b0f4a217c3dc89cc8f4b006c25f87b90ac205ac07c872f060a1d643d288210a82199c33a866d19921e543b287630b4e443c431889911aa23349138c1c90431d64182872f01f2006c3dc816b0f4a1e5438d869f2c211e9660087952806443c38d869f17ea218c46a87a50cda54523dcc821003603e43dc849911c51ee60e888210b42006c07c88e30a761e4462388a10a761c5407c872f060a1d6447088df0f72489441c88eb10ea043cab884cf06ba0f7457a92fd14ae0684129816915d70e7c1bf48e3a806301242fc49b09322fd2410c7910e2a03e43978c23093612e21fec6ab1775006e1fe801b08c71e2c495443d8d3e55f200dc3fd0f1210f41fe85b70f0e1cfc980801b0e2a1cbc3c5816b0a82118c23f86951916208436093cb09160e6c1de88e304ae499442f8ac891c7297c42fc35d21212086397830515d62ac41ae839d0e9e23ac47488f311f620843d488c911c60d3a231c72f15662bb41ae874f11e221bc9bb401b87fa1e241fe843d0b6e1cfc980801b09661d7c397878b0f0e05acb4487230e22467c186830b00a6217c2318c290d2a11fc60493cb2ad20ef49b64c098d5a293c4f082d523661b440b488d311f62322231c257073a014c185830d0eb2279c528956923661a6461c8169041a2ecc23188c890bf2acc48f869508fe55a46458ab0803710f41fe85b70e7e12cc25f968900350ff642f83fd0f2624ae2cc816a90bf0ff43c9816b10be1c548ed854123c1217e1fe879302d60ff434d872323b610f425984bf01f21cbc3ac89ff10be295c12986991776150425f846f086e173c45488a510f223148d38c091881217e34d87232afa0bd4ad892fd23da080c1f1866110be24aa8f0c0f90e5e2bd41ae874f11e61ea48838bbaa3b71e3c1fe517381024be260bc46f19110ff61fe8795280610f21fec39f087a16c4259968903a216848c5952f22e605f43c8843523b6478438a80f90e5e0c143ac8bbb15ea1a54355847106ba485460b8c410e820ff429b94d10e9e14d447883eb10de11921fec7410bfa14ac29783fd026a4b3e03e848ea42b16c42d0952f23161e444ff917313f6524c57a8169086a48549588a5704a60e4c65494aca56307e48ae5215878a0efc84051e18d0203e425f89ff1549476e07c8c4699171a9c3208c8a981318fc4d1443d887a1e2460444698d8218dcb16820707d60acc234880ba426202a604c43d0f16302425f87872469305e320968111aa1b32604d1db02d6150421e8c170e7e478490a8c0915420e7412b8c29182a1b045cf92658d5a11dc05b92650b9e081c455863d10de4eda93fc6810c35499605b85cf056620144524c298e5e1904b5892b1234d302621e8c170a821cfc38a872f060a0ed49808c29115622a44538b9f073e21bc43c88fb0d5611dc8d3874f0c7e19041ae8c1515ba58b460483eb0a4a144c52084691df2094c0da837e985330a45cf52158f0e10f28f0c7871835476e3c5843ca33f1d7439f87110a6a45b48c6c1590a51443e34f871b0a821c5442a88790f3d33061ee863f2521305e60b859319371e2c13b4c97840e0d523d2c54109361c54aaa87a4991751448d3443d81f210f4612d6bf1845305e24d87150e5e12e256bc74f06ba2bd225cc39f0971272611a880e914333242fa8cc108e22eea21ec78f08791e963dc88eb10ea1e7eb0791a6887b1e440b584bf01f21cbc21e8c1d0d2a11fc38d869f0f3e469c47888a30d9a1aac5d0479f8c7e19044d18c16887b05ac2a087150e5e0c143ac85930e361a7c3cf863f234e10f4475479f8b26126c25f861307ba133c43d887510ca228c3dc85ff0cda268ca8a87a48c731a548f046258a5a1084b20449d85ce481a1bcc12526bd0dde47d91b5192d0ce6390948a83b714f45e140f9a42a23fc19c8253236a240c24e80f903b61d641bb84ff0a7a4a242e287690b722e7c1bc846f199a331421682cf09190dde19c8305074223fc47d8253093a076c1bb88e517e5175e37a928486ef0e8419c8253093a03e40ed87590f3e0ddc34c88ff236a240c43786b506f211bc21b910f0dea))) (q (ReplayFast.packedGroup 6 0x1cc2b585a312921234984494d8e7e12cc99b492980de01cc2b4856b0e7e12ac99b48cd887e014c02788a7114a46d48849205119a2f7424b894d12ca1cfc29a4649929217844ad8537220a1c5c4b089290f0e1a7c4ad895512ca4d4448287a90f1e20bc3248956a20b2584882878712c9441603785e100e615ac34f895b0a6e1ca49a8890110f21d2c31f929109c644129a8c6b519154d2e360873d2bf14d0e01f950e822b108c08a93fe9a37346c697823d04314cde02780530a694b663849562a3e30e9c9c98a4d22c111062208576988b0d241094c4381f64d62141c053050530ce09a934298330374605c84107952e961d683af14d52aa65d28aa9280630625d2cc0b174a17143ca4c318b8a11bc24590e6985747ecaa082b297c75974343946697570c145d54ae382ae4e9a554cc0b188a310c57185ad17c6230c44e890515512b8e5748c4295532b8c5544c0b8f0e310a5d2cba50cd12f5e3c586689763091c17e4ba58f22310a5bcc39f266d2cfe05e92ad26952cc60d58de095c70eb459f4aa9a3ae2ec2339c4a126a20ddc1bf88ff0ce64682523c733234119a63348c30938f1cfc98046fb8e461d7c22296088cd319a4a018c0a8cd319a45eb964f0df519a69798c3088bf126c96c445988be19a422c47b7a3e2071a37dcc310f0e30cc9b08c2b120a2cc48d186ef0df64d84615878718661aa44e38b790eb21a545d287b68df71e1c6199455138e2de43ac824f0cee095c1298aa9148e0b9435188a1052a2f5ca01820318162b8c24d8719290e1beaa2ac9c728aa2de25d2c43717494d863c48c33120a4d82906c25f2419271e4e39496a8bf092c1b849c7a8be51cc1c68aa926c2240c40489c7148e52ac615880717495456a12838b239e1c0c38483110d061a24137954d28fa0f440185511861e09b41c85473a8e6060c60554fd9ba23e840d78eeca8e751cca4bd497186552d61f284faa8e730c40b48ae9295651cc44e890523ae2e92a55cb3118614eae21f857296631e1c61983ad16614836362920ca49b0ea492649c7938e27149d58c0b0c4e30c29d5cb31292e30cc39a93ab07622aa4b508bd7114230c29d5d49718662cc413192ef239e1c0c0b48c310d461d9ca39889d2755525e3c38c30a5d74bac2b954878e6a2cc2a39c591234951863af95d8a8bf1e3c6185455860a2cc2a28c72306125964a394da39b4606ec755544d8f9a1e6c02b8110a8931cac3978b3a8fe71fcc58f4b419682006c5c347f380362d9a3d9c22d05be20443f987b3000a07ba9b6c75926d9510e25081730aed4db60b9843f26da20ec44d912ba2564e22a1fc6ad277144ae37c85768fbb05cc21f912b0fba46d447d85770df24582a02c0e722810d0e34e9404860f1e741a18306a8770cd4a1ac1df04e1502e00d8b2aa7932d0c00d8b88a31716848c54b8197022e3a9d7c78924792d369d78b5896072c0c07c8b4ca78b2dc407c8b28a77f2d5c07c8b10a76f17d42fc8fd0a7632d4c07c8b08a75f03e459d52d7a3b24b5a9d2cb4101f22e1a248d62f09225aa29cdc54104ed4e6613795a503454e460a681c723e20d9a9c6c0f9162d4df635486b7151d4dde86781b31bf14d86598936117494db612b95faa6d357042bb535d92064e429a4d20f120e475a441c8830a154be616c84830da14b3e29c8c02a56f1aa43b8526590764e225d5c12f175522e639b88b8984b30944615227853e0ee2912c3b32c7d48561d991710d121e0a65fc6bf05da1b9a64cd43d0669309693d9326970b037405e4b83887e32625c0c01b16912bee1d383ad15f52dfe39493c92d4d2dd635586ad150d2d960e883ca96b32d6465f8b7496b330945c28b8316ca2d642cc8b810a822dac3c78b7e96d75a9c23f911e96cb2d945b594031705319617a968696cb2e0c6128b8517021ca465f8b75087616543c78b7f0d52319495a84ab16c9478645388a5236a442494286f10edd476e82695aca3674ebc0bc4cd1a7a24a6c0d14ccd8136061a664c7890b7d32fe3c88b82996b13fc2e14c9b885e54aa64cc6b5256930de2378c3699231ccc8f4459d895a16742c34c8b8e521daa635c7210c29319634a871d08fe16543b58903120a21943d484570b9e0f7429b92b69853079c1894c258f0e2e0a15ac23b03c60ad410c446b90de11aa604c3110721301e093819c980305a49ab4bf581a653aa392c1250e4a4c325a7c4a124092b5e451883a93f303cc3da49d5887623021bdc3a706f51fbe11287ee939b1a6c4ea492b8ebe4da2479c4312549118e1b6846291c70b949be48df8876165422e48d590c621e4a7e95e50c7e268c5f048a18b5a1a8c8824885818637c241ed213107921de216848c90bf1cf4b1647a58852159a231c245066905ae0b4819c803705ac231816b12561e4407c801b02d61e942cc9517180920861c98a568f4b1e9457a839f0f7304bc60347a582d624ac3c5816b12561e443c987a500361c5407c872f060a1d646028c47093214ec3dc85e10bca2eec9d8847110fe32fc46f47b981f21d64182816b0036301439193c5188227fc4fd8591097e54e4a97802700560c2c0fd95b128160cdc52b868306ae07a4ab88207042e23c455c8809073e232a3d2c16b125603e43c88c248ceb0214967466783c608820b5c7a502d6150400d84bf0ac219d424c86670e5e1e243c38bff08fe) (q (ReplayFast.packedGroup 6 0x1e363c785a3132a01dc01f807906e2242c7f545a38f1e344446b803d007e09e413e89f10b4624bc3918c3b0f19168e18a85a29a231e3c67788d7075e094435b87711206202499f8974932b33bc46b82510d6e26544a0945b12b9235e01d803f0f1e235c4884cef802e07bc48f4c4d8e521d3a4fcd109272526ce3918c3a932b1c8c92148438b42069a38ece2d1cf6173473f46319206228c89244c58d521b3a147c04713f1005e0f7828f130e27c438a80170e521d5403b803d0076010403c8941126a4d14497837112161c743188d2d19de313426284cb23891c76147807700f615acb2f92010b5d18c6147898713e224d49a2890b00f201dc1b8803d008201ec3188e610ace1c7484485972bd226da38ec03d0082398422a844f0bea423a318c28f130e27c449a9345121601e403b8371125e1c742f68843089e00f44ca84cb0c6126562f88e5c908700f40208e5b063e41d238ec9f1051e261c03b803d007e010403c807b126a4d141b8890b0b4638cc7f784cb099a113c7f98ff5291e3fc22d1c077007600fc03c837112163442161c2cd230a0b1a147c5a3051e210c49787170b460a3c42182c3002e1c744858b7f0f26279a421c017268a1e364ae80f912811c76020803f0c7e13c22d1c79105850a3e16185a905860a3c4ca8017007a00ec02089f10e3a1e342d184fb155226cc24b86a9087646b447f91b5108615da4fbd107166e4d424f6c6f123d10b0e00b876903de27143ca401783de0b0c00b89fa938b00fc020872113771a6c30d45a3895a00f4020871d0b4522c613e8fe88b47168c27d4017802e22c42e2803d008213d403b807b0ad212ac4cec72109f522c63c5878713950a5e0d681ab1bb5005e2d285ad136e10ec2d489cb076a0a5c2c8803d0076005c00a819d02d2061c2b992950f120e248ec87030e1e4a74452847f247d0a5e2d685a50b22063414b838d12ba24444db817304a610ec2b9889f241e22c41c9892f0e4659644a082ff15d522c64588940931706d475749718e1e13ea4b1c6fd0e0e13ea4acc70f09f1251e79193b31d4d246620b9410887b3efc7ea8e2a858710f448c82c2927b053472f4919887a24644a38959127a1e2c4e289710f122aa403b807500f6171423b856b09260ed41cf803d008242e486084cb1cdd251e21e89190f0e24d64a0801b12b924663c38986887b10f43c3838d03061e2c2d7838d00ea00f401d81a7251a18b2485c941125e0d744f8443d93ee262c03b803d007e01e403d8947268a0dc449a835d087a26742b3853b1fe6397c318c31f20f110f64a389f713164d1449a835d00f201dc1b8803d0076010403d843d1cc2069c0e8856a887b262c1c68183137605a44fb8715268a251c49a835d0c620c043978591087a246447585db129118c603b8017026910f603b807b25b61c24387852f0bda15aa161c947131627dc00d8962852f0b94adb428f807a01042a984f483df1c6c21e41e383c61a6c0228d7b281207bc78780e122dd07be1478f1b03de0b0a147c28f19fe078c302829685870b0c1478cff03c6242c2278f030c1e3ae41408ef085871a840f1428f851e0114a5e8d7a852f113c781428f9de2012476580451af60ae476d828f008a35ec139827d239633fa147c0451af6012476582b91db60a7c0008059101e4f4467f41e3808a35ec0248ecb2812319c147808101be038478781e3057a0b041618efd0d22535c9348f1b0dce4f2c0f7923d075a27b20f1c0451af60a3c0708f0f01b633fc06f8edb00fe012476594090432087ca1e81e30c6218bc75c82971e361b9c13d81ef1215027e04f80c2851f01146bd80491d965024633828f22c507be0f786cb1db5458e05e8029004e027404f91632bee100a147c0451af601247658c6724e602fa0f7c0491d9601146bd8c672812532436480491d9601146bd82b90476037c17e81ef078a3ba20f7c29119fe01146bd82730002015402c93fb00923b2ca04800518ce5324139828f1de23ae418c81eea9930ae4a6486311a4120d6019804510694f7e9ef94daab2b0a9c16f54cda30a4e1410c50d5a1ae118486a43698e920da2109c4230805075e0eb806300c21ffc3fb884b042653341ae8650ab0f0aec05e558581aa071aabec40d23e555be20891f2aa2704643e59512a49b0d74926547381be51caab6c5310b75558e0788136aaab03d43da5545849643f2aa1c23328455506049809b034954d61259164aa5b089c13e82a7101d54ae18d811893f304fc4fc551f82aa4e9aa8bc42d2965543e0af842d0ad152ae2a5939b0a9d525e04780d1014d521e04680a6a8e70aec956546f809208ac3d7527181e649c2a33c2290692083aa2ac27b101d4e4608c804b08224bfa9bcc08f101d20865c7882115e92e065c08beca6c31ce4359839d2a894d660679236a61308cc06a82e2a40b16546115105863a508a87bc22f246d439606a939097bb0c041a64965885a124a4abc9570cd1256e391965926f1255e13b8bda92ab10b4243856a929f09dc334494b8e52164c38a939b25ae51ba4a4d39b0e9d23368758df908c24392324c9491296255c0368073091e11c446689550c9201340278df11e1e06bc9db494b919a1e4c4aa48cd92c2192446685990b2a252c87b894e919b2584324853712b6253c4b288cd12912596883894892b71714324806f00da) (ReplayFast.packedGroup 6 0x194e3298893102d25b64ef896d2806269a4b6c96d13be16543c889be92db277c019803915d216ac4df896d08b211fc3c789d892db277c34f921b12fe2ba42d589bf10c24764b17896ca4f70c2401e9298a4e70ec41c681ef24df3064946526d8b4a46b251dc033006e28ea4aac22706920c6ca114015802a2552934c0152a291bee00a86fa850700541415243802a553a2cdc0150b3505d600a8174a47f0054b1942ad802a0ab2915c01528ed189e00a8626a4470054a9b44bb802a12ea290c0150a41488600a9626a4230054a9d520d802a576a8fcc0152ad147a600a957ea3ab0054a9c51c9802a54928e2c0152a1146f600a951a890f00542434db9802a36e279cc0151e7146c600a9222a35b00549635197802a524a827c015209d160600a8580a2eb0054a195163802a4b8a8a8c0152361452e00a936aa27300549365135802a4a2a87dc01524dd21c600a8870a1f300548fc50d5802a48aa866c01521f5423e00a90f8a11b00549105089802a472247bc01511ed41e600a914aa0eb00548a85017802a44e2018c0150061022600a80889feb26e44cd89771172278a7f9c27d2339345613e82791a29028e05184469fdf1d74b314feb8e0e1c2c3809484966f1ad4399876b166e30da10dc6c50d82086a7f4c015085a48425d5c39f1755252e2e2894a9833037c60c4fd5806a5132646c04b1919117e3ab845e9f930ea49ba4075819e01d27dfc0cb2b29256e184895a8ce71ccc3394f078e1e4b623eec3a30fb939fe13b93be8b4711c42d142858b2a0a1245cc6b1117139863919134822304fc0884e5f81ea531272dc30900f1129e06f95868883129c2204e33876a48325bac6a916e92e661da8b989c571c8c9864d9f8e46367a6dac723286d0cf6391833c83c7011c0f1494d8b6e2532234c73d08d1112e33c844a9b5b1d5c9b84d398e664b02244c717091134b6391953e9a370ebc8ea4cef8d2a577a5ccc25f1731326e00a8431049248aa088c0f30221323e14680952b49323606b957c987700540c185812a9d27ee0d58d7893cf05cc9cf920293c31d04afc48cd919a27844ff49d7836606ec75449b7844e4334aca48cd93ae233402689e70e4626dc4bb89fb061211bc21b961b12460ebc05b8df10ee61704393946093f7279c4db89f192c2251407c89f493cf279c57489f493cf279c574897693cf275c9a8890110f2209439488cd00de014c027807113c224cc38b89e7096627c42988741128a0dc44f183ad06ba53ec180874f069a187c84585c7211927c638b85370e9e0d744a249e780de014c02680730b82266c2b4853d05252786a0188cc93af2ba44e749b78d3e20ba48ac14f029a1d3a466c5bf136e23344d2896b087e24544e189d723ae240447f8879236a2784029804f035e118678384611e1d27864d2805300a201340278db71af606a42bb86ed0de212844c7852d0a6e19a4998893a93af0134027891b836606c46bd491580a6014402683c90782494c16383af12352336574805300a201344bb88cd13ae270c1e483c1058e494c1d683af1229275e026804f0b96272e6f881af1e1d270e029804d1fa2369c2308fc8937b171c7e849b78b7e275c4de89790b2a2336029804d11992376944927b11b92656081946325590cee391833a930f145c991452782ae04d409c8527285125d613e949692bb005464d495383ba5204a1e82e5299925061e6840b07bd1ec601980d30f6124d6209803901ae05343d7492f89d6057cb2248b58ec20c24a384621810201fc33144658c4222d4232491f8e521cc46094911806a00cc675490b8d56228c437847125a9168e21b86ab08c913f615482a720550cde6e08db5054a377a142c47f2512476445284fc83df0b949c282c72302466a03dc69704a20b5414240798e460cda03bc723061a0cf203ad175296d010623f8952807f09a4164403d877a4bba01dc78f17cd006633e86890535005e6ab8e3b0556392a00ac0150e4600f401f8c3b03de005c48f80790b4627ec01d803f0166244400c82d50f12279a00cc1ef008200f400a87232cb21c3c4ae803f13e224d44c384fb00f200ec05989110b4a26dc21d85a9139601dc03d84f90ad21a643848017123e25041ce82570eb2168c4fd8075003246f44f086c128fa144c4ba848d08de41a203cc90b03de005c2d189fb00ea01e43c482fc9217005402092fc802b07bc4ba8cef1b5a242c4ca801508e211bc3c589c2802b01d44ca801700f234b417e807b091e005405e892f0076323469c827b1a363392646c69904a201d44ca801700f234b417e86b9086e01ec24781ef191e323488688d30da2279a6d6cd2d03de244268dc017007a00ec00c803f19e23454692831d054e346a696c99503de34b44f34d39932a01d403d848f002a005c05e803f1a7134b603a807b132a123c00a8017017a00fc2388d2d1a7302dc6d64d2d925e00f401d803f1a5a02cc73483c506323972696c92f063e0c7483b803b007e0f140594d119b8e0a9c80b49f9836606ec750492f83de24ba4e2c08d247126563c4890b83de168c4fd48d7a1aa379a3c6c43f232e58ba2d1c1ef0f1a168c4f38cef05a60b5446b478d99de27c4394878d13f223423c6c5a30f1a279a46bd5b712211e3631c89748b471e3c2d18d1111ae01dc01d807b13e21e3413d8793138a261c2b5939b1a71)))) (q (q (ReplayFast.packedGroup 6 0x494a5e2c02506252ebe45285d0948b014411f8088944729146778a2296a3447c95b416f84a605ba573cd1515cd0dfe129837e95071ab435586a715052d0e69d88b1916209e41408d26916322c468b4b3d816e1dca553c48b1ce2429c80190c5063e2b1a540caa708e22a02595cb0f179228a45e595f115152c8611b814d0f6f1edc1b54b0b88e2288a504c3a714112bfe040808705f92bde0208b5116ed2b9e7fd827b1a6d296691e83ad073e00ec5c44a09966a0e7c5be498d875a0ebc52c43a595de2b9a1d0c98d14110e761d08b7d166a0e7455643a1874229d41d58af687430e941d08a6895df0ea41d183af15fd298653e83ad14c12b9e500839f075a29f2500ca5914020e4c5304adf8e6a0d3255ec0f501e63a42551c5eb10ed2a1e016802f0625287674d81af1b250afe15f926b0d21280e1d78a02941328741ce8a08931b0e941d08a0091f310ec2ca8572914f3fe4839831d1ccd218e22184450061117e22f88988ecb030c060802700fe08623b1c47118491bee1199236899f110c37d403b8ec6133c3c793450076500c3c38b2b168629bc58c8791166a218c5a3869508761ab43ab8285164222d459e85ff0c821b34469910d04a249ec50e47638076500c3c38b2b0076133c9a2878714de1e3c3c88863184a2c2a267c03b099e1e1c55e453399f206bc66f403b8f222a8c3c7878715d216442998aa926c61d8c2d6803a8ec72a1c617453395be4d1457487650ec62a8c3c787870b5a49ec34a859112ae11fc4538ab714aa2fac35682d50a66230a453c28508fe49ec34a88a724ea263454a8a33178a0ea447c92210e822f82453c43b114e22948da856f11861bd49928a3295bf2ba42c88aa30f1e133c3c38ae715e62bbc23f872f0b5a30fc5684aa3a8061e1c6078ae928061e1c2678adf0f1e307434a847f06121d945518689175e4662551c309268a2a8c3479171175f46e41de81911c552a8e55186ad0752454c52182d50da24d1c46849498e2a2522557d39b2501133e3c787910d3e500c3c38aaf099e2ebc5958b3524362c6469cd11d24e9133e3c394030f221e3c557869f099e486c5f544cf8f1e2aa43c384cf07622adc3568695280630841df8ae90b22126c46190f511360294451887b0da20b5452a4baf8f0e500c3c8878f099e0ef4557835d175d30fe24d9275221e22a25d7c48b0b7e4242557cae90b221a7c43188ed0e5e486c4ab847f183a2f9c543c43b0936443cb4e48ed8cd2235623f8aa890f7098c7cd44cf8d3e486c2674863968611fc59a46d3897212549c580eb079515d61ae872f0e9d133e3c8878712ae2ba42c8871b0f1e1a7ca018d390aea098c88092ef02d2064c17f87091f360a6c16982e5078a0c549de869f0e36133c309863f0da62c645f58be7152a0d743978695287d1b4e24d88ed1136226445186d315522d0c9b1910e8da71a5423f86d2899f50f43ab8315277a0f74306944b10c6126c476889910aa133c2a08b47269a30fa431cb1917d62a549268be08aeb255c18a93bd26265534abc83dd004610ec2ba8a3316322fac5f3869906ba0a1423f8bc511aa115a2bac3dd08761d5c4ab8315277a126c2ba854114aa2aa45a3869908fe0c0422b886310c24d348ec8c3f155e0e349344575893610ec1ee8957277a58a4267887b10ea22dc8ec857502d20e349348b0b17722ed454396b1175d34e64ab8c21183a2f449cd847f1a722caa9a3c805100e2e82992c757152a514c9a34e1b9c7e0f0470d530f90aa135437884d09a730d743a994468ea30b54ac489028ce316645b544b9810a4c3a24bc8cf225d0cee122824b06750c869ba8d390ce2137426f870f0e0216a42d685a5184630d4944889910f20c8457a8c4922be0a1429e8357188e4e7c3a843218ce216b469c93750b5230d42d28c2325124dac5c7889f241e12ac26f85911692308c24b85bd1fd612e41cf8173025e4c941908e0ca6d74dd433884ab09be1c3c2d485ad0b4a27fc5a491630b7a3fac88b812f1c1a3bc49b583bd15ea0c6c774539f8c7e5a2a9bac4ab0ce216b46024d398ce212ac2d68c050e7619c42d68b488ce316942d685a9092e19c43348d39113a4a1460f4d39895616b44828c030b5a49e45db48cf8caa5a2a338c5a50b5a16a424b84ab26ea1644338890111fe241444091b50f524e7c29e9107273e14f42e88b9f1a72233a9cfd245181919c693c8ba724f216445cf87290ed619c43b7853d25ae15bc45288990ba222040d88506a6eb1ca45f98bf7250a227448296a9172d4dc6a2784f6a6d71c94882c3bd22e12abe0b485728d5f1abc3548aae8c1309843044fd581ea4412002c007000a000c0008fd527f14cc603c830b04314c3607994c4918f17fc1f888c6a5eb169c97a466d8ce219b4b4f52438306490a971c05103ba4752969d2d3160d4b66b278b06a5ab00d40a380d50f414b060af84eb2a612c1e482876f120a1dc435a8735120a4adc9608b06a58f108440d52c1920a1dc43c789050d6a22b458451d7a3ae22b495b8b090f1e2c1a3cfc5410f3d4a6611c95eca51753d405751c78b521c1c98e50dd85aa56024eac75713a93f1e86e8fc70b8e3f1286ec5c90b9a437251dc6971475277e21380e7091d2766213848e8ceb19d42fe49bf806600e422dc4370d2a11c422d49a7825e471c894497f81ca0bf240bc3012411) (q (ReplayFast.packedGroup 6 0x112e24d894a80f700ec38d878f0f222ba4979807b08962aa439486c70f0e296491e82630d3e4a749ce8901098621e41de83bf0d5e1d1443d863f03264a448dc95330b3f0c4478344c395d21e44979807b08961c6c3c7803b0f0e296494e869f26264404977819302fe05ec43d83c50e8a3c1c8fc9564889701ec31492f315d216443c8871b0d3e00ec225859f0ba219a44a78acb151a2c44244863f0c82130a2e8c03b0ba2240c95b45d180761aa45748591114617449d989aa889718a49798ae90b221e4401d844b0b3f2e942cf83af075a298a2cfc94f27362daa225c07b25e62ba42c8879100761d44052887b05a6112c354953d2346240c48088a3104a20dc4d5859e906f26ac334444b80f600ec3c88ae90b224bcc3a880a510f60efc8808169267218a41798b3f079215844a78a23106e112c5f889970c4d20de9cd87539f6637740d78ef88ea31d444a788370ea64d4a41bc44b163a4e743a9c5d112051d46a9e91a31206240441287510ba219a23a8c59f0ba3228c432847f288a330422c459f95962c4441b8bbc80f718a49798ae90b221c6c3c787910d3e00ec2e8839b077a167c3a2807b0cd2253c5658b110e524d4c5de812f06ba48c203dc6a900f654f48d1890311461d4c3a84837825e2d8a3a9c8a30d521a5423f84570da210dc53f82d5144e2daa3a8ca2f13a62a4203dc6a900f6112c51b8b1d15324e7434b847f0ea1112e23f8bc480f71aa438d869f0e524d4c9cd8715120624043a9930f1006228c42a8879221e2fe48d386f50c7e20dc0f5807b14b6283c34a844b222101ee1ae831b142e01ec53247458ac21644554923d0e5222b4480885510f21b1c3a28bf912923644569474595524a745668bc11b2214f484b46c7929e2f52357d4fb234e2b322cfc5d1073618a4979871b0f1e1e4434f878700761abc4d1863f0b3e253c3638aa90da71ca48d388e922121dba363c59f129e1a7c38d89a30c7e0e6c354944511a244243b8459f8d3e1c6c4d1863f0ec21d041cd8ae90b2254f49be91a11206240445188790d8e5094aa695792a6656cc01687111e0e16fc94e94450b3d1b1e1cd937d2342240c451838312561b1c5168a8f22262f2a363d44527e628ac86e8a8c8d5f17441cd862925e62ba42c8878f0f221a7c3c3803b0ec21b4c1c18385123e1abca9e91a11206202447f91b502d216443a2857f0d8e1a4248fc1690d5e1c6c511898d1012240c8d0872728c2247a4c6c1831319288e24d92d2931b253c35792d9123e4684480887911aa4e6c4a48b6b1b222b6246acb27155257cc54f4745a34a2caa369c71b0f1e4bcc34f85d107825094aa695792ac200b404194ed180d1746979871b0f1e1e4434f93132a9a556cabc953325ba00b43698f2307165584384808318661a7c38d93130f1e1b4c7919561273e070c3c8807f0106473c127862900761abc9799579005a008caa68ae90b221d543c38c0f026e26343068627167e16f43b589030e8a17447b48dfb036a3c6a3a2c94f27e62f1c5c8961717a5174660786af0ed624143d485d10ba62354a16853d0e921d145448bc1161a56445df498d8da600ec7918c0f0d3e1c6c989878f2ac24e7c1e4879125e65534a76862907ba2ba43c3898c8b3f19a44a7859f29f62c424c6c1c30d5e16442d385bf16861dac481890510ca1ea45118a270ba11b4e34f871b25e64c4caa6955b25ba54cc3148ae90b221e3c3c88787007605a40c1818d03224e7cab082050c2a18fc93486d307960d5c9c594c71082055c95693bf0b7a2f249de890311462634a228aa6931b2e944c6871716fd4efe3a08530a4d305a416993f523ca54cc5e49269277b4adcb538ba4a4d3240c451869509892f2652c8bc924d22e6a9cfd4cb07964f4c12486148c530ec4989958b04d24bcc574878f0ec2064c31482e510f518a638d869f2a9a556cabc83d30d221b0c314939f2ac14ece16980a510f54e7e03f82e92acd4dd61ae820d15bd49a652c8b07113a4692791c38b239e3c8c38486892bf13c8e1c6910124d13c861b0834f028a1d3a6cecd9d1e4206d47524e919d223c8c0d78d88a6d74dac0dc81ad036e35929b5c947035606a46b8498ba6c6262c0d48d7aa6c73ca44c58da6a69b050409f8e1c9d7b089c1198ebca36746cc053534782921ed25a7c53d112a2d3a998c66d26c911ae10683f108d54c961068db0a50310948bc918e976303945d8524d8b2a279e21d89e688af1a54451886508ae3304366416182c203ac4ae4c2b84be234e35086908cf305fc13791cf0782068a2ebc75708fe10ec36888d3236a175c886446b816e1ae48fd8c2b104e19e42355199884e4fd20efc1df0409447e381870f09e544760a5814f02a2387a26fc4df0b5d43d604d80a105993d46073842709191f1642787c49ccf50a4a35479f89361c543cf423fa87a08fc9984d91a47a0d74554498b8356262a54bc083152d34ee6c18f1d035e3a2a5e2c539223e3242501c02717890e861d08a02946b079410e4a19943204bc51a4d3782523c9c0d481af1b21345e7dd84551a1534566d08f7b054e3e2a677c149029a37fa61fced51e0a3c0470480d50096102caaa4c2583ca18f2607c7350e621ccc58d4b0b9ea23d4c2278d02944311fc5854a039406288206fc0df01112f865f08cf101a2393a5f0c0d301b233b25e4c7690b7e) (ReplayFast.packedGroup 6 0x409468f87c101aa09f4053808b030d29fe0a1804704661b247228e2f1cda28dc67a834901aa09f4019914929aa20c42048485102639f47df849501c23582531c14304661c3c0928723062a12fc0d384fb125652845318035131a05e41a487cf1f0240d4646903a94c738bc73e8e850b9628de1198e451c5e0d2487249b793a6002c36489b7146d24d63e5893494b74fb4a508a59885a13e251bc125034216b4281819d262a36d416983cb134e1e54ae3877f297a28bc6be8e9d03563ac2517c70f232204ec97491791e0d26de00582d30d9226dc09281a70b4a16b42d493150e1e1c2438683350e4a1c8c1e587950efa1dfc8ed8f1b144f534430792e8936f0c54119800b0d92274c4db8149097e04643e587e70f9e00d498a870f024a1c8c0c9931d09f624aca688eb11e12035464681c71e221714a50492b80a624aa4dbd3150e1e36d439281251c8a383c7178e6d009203540a6813502764644042807d26de4c74a188e81032612540c38cf51cfa026c019827d083226dc6b04a1783523862507c1b11ce5274e005931500a2049419a91810e1244bc31a892b13a650f2495c125034e24ac0d049d385a61b242d485ad134d26b6292813a934f0f2c1da879492571c3c09287230326025427d83d11e71002e005882d80a204940e681c9262a0cd489787090e1e460411c863501120a0c20f92e8841f16a42fc931c801724ac1698837024a12fc4168e65203e41f400583c12109002e0bc87c90ff20d2c152820f036e002c7a5818b1a6609f406891b2905b24ac1698837062a12fc416898d068e0d241e0902e905b049449582d3106e0c547228e6d105a0f04739482d82860d248a4882d0ff20a94a33800b036e38640c5848119e924ae092892b1c1e268e0aa87bf9b6a04d208bc7bf0f9a045a4c6c14928420462495c4bf039236d409a8ecd1dd63bcc1e09501068a3bfa1fcce2f051e3ac21d0c3f907421d7c3ad85c5198e317c2e685cb199e24ac66943f987420fe42e2898d198e173466786ff077a319c0d88cb8931b32744c683a1198e17342e58ccf19a6043c386915f13464c8c63349a3995a0c6c0a3868d0cfe4c340d881af03521f4465c8c5b18da20cca39819319260a64628827d135a45224c6c3a1028e0fe43ae876109fe331c2e68ccf0a36319c0798cad298a1f243ea81b1035e04c465c8c5b06920ee41608c8487430e8463c46ff8846146c32ec1590ad10fe632e83f907421d7c3ae875b0b8a31e46638cbd0b96012c2068cd30dfe0f1464e814d12a6335411b898c92a71b843ca46ff998e32f4206804b0eba1bfc3ad8c93134632740b287950ad652cc2718c5f028e254c113822d190a125c63e49a3997a1034025875f0eb608cc0a6898d8b5e254e06b84bf09ce138c62f8cbb2aaa113c636819318a119761fc86850eba19fc3ad85c5086219744c6494b87720f2a32ec3f90b8a252c2aa865c929717141d083f9078a10c4214914518f2331c65d8cd50b9600e46698c9d029a08dc64687cf078a32742b084bf09ce32b4a958c5e87f30e8463c8cc70b9a333a1d0c3a1198e0f241e083c7199e32b42e38cd3031a06640cb89d287430e842e293d50eba1a1433f875b08620fe43ca465d8cba1d7c3ad89a28cbb1d7c3ad85ae874332b432e83a10206254c09a465d8eba1d6c2e28795134e17143858705266e254c1e4865d078e0f04342867f0dce274c07194e50446091464e8c6d18be32e463e894b1fa9274e6288c93193a31b462f8cb904fa0c6c0a48744934f310c1d0465d8eba1a1433f875b0cba263637387948cbb1c2c3828431084a14aa1d0c3c90cba17140cc870b0e0a14bc29a89530eba1d6c1e083a08cbb263438587050a5e14d44a9875d0d0a19fc37f875b0b8a0f240e68283134e13ec3ca91790cba1b9a4d3c75f0eb617144d1d23519a5263638587050a5e14d44a9875d0eb617140ca83c107920e860e687950d1a19fc14c84230eba1a143b086e7268629141648cb916860e824c0c4bf2a65254e385870502aa058c297494b868e0d146338c8502aa2912495c4e70b5d23d614695a490f701240228d96906f20dc43d8235044e407a43dc837201608ac8244837845208dc11990128c6708ac11b8f7687773e041148f9e856f0c6c18f8fec856b33ec77a844f1ded07b61ab82b70476254c6da831504320b9417682eb029a08748c2805103da356c09091350812195c6f1823707761d045828d71056a00e40198dd719c6183c94542b5856a06a457481911b110eee41b887b1bb637743a485cd16410ad6319873d1bb21e5402585c5246d07b611d82b712a608649a28723062a0b940a683570386461415a8035021e23d438483bb1ae2011c08887cf035236246f088ad0c1e181c6eb8de3046e07b2456c6910b06476a1ddc23b04320b9415b895306ae043c47a8035062a0bac10e861d230a0ad402883bb0d224a2c438819d0afe028c1eb947f1bb2195c025892b226a05646ee43bb8e1e1c2401a861d0c1e181c6eb8de30c6a105c4568ddd25d2132c3a48981077524ae20783bb1bc618346eb84cb0232247e9eb8940877708dc3a483ba915b0564141487b850610c496548378112413c21086348ea308ec10c4745abce0dd43e8884507291b1e679831b1a611abe09a815702aa0f2a314d04721221b2c84f45d18e66269a261c53d23d5))) (q (ReplayFast.packedGroup 6 0x17ec5074ad380a22b4a5dfc0d501b23f4a507ce2f141e383a5c8c0451ae5003668780d11ee63ac4687822d04f6003414743d988220a3a10ad2c308020f6427d420f8d9208541074b6b878e002a5b2ceb11f5636a468780cb04fa02348d94b2b883a078c8f94b21808a06bc8f9841d1e252c166fd8ad9835e3c6a569cf390062077419e4acb835e3832553c1af19fd29fe0a5813f1d55298e0a0814f1c1529660d781b31c0d285e0c393132112367a4b6d14f1fb23f2c20783f8902706c46be4643835e06cc77f4355a6d63a440d98d94841f1b2410780eb06aa259424ac12501d62b8427a435583a2083a16fc42d0bee1252107c6c90016045e08b8165085a17d4a1c8a16822f04940d381a1012a4c74387937b20a9002e0928723062a12fc364800b0d960b7c10785a906aa06340cc93150e1e28dc72e8f471a5e41dc07a811712e90d5610782df00161b2c3648355097e049472e83151f2e051c08c87cf0f8249dc2d2872505a636d483b86430326061c697808b12d9190e7cb8f47105206a477143558d92083c10ac5a90915083e00586cb05be083c409835502c604943919315066a1c3c9b88215018a032c0688dcb1a5e0134aa094e503fa02ba10ac355024a002c36582df041e397411a84bf0782268c416907f1dc640640bc828f06960a943e486430ff208521aac12500161b2c16f820f1cba00d411a8315097e3e5c93b814702321f3c1aa908b12564c521aac04b2add083e1aa80eb0d92083c4b2881394b24c721aac6c9041e0d522fdc147023245dcac2420f8bf6204c1078a598e1e4c52409c12500161b2c16f8e5d0b8a0c5425f8f9724ee289a2fdc5fb1025289e0a395129027049440981a69067105c147483181961ed2409c125034202548f6905487331dfc73d4355a62a1c3c50b42df86aa002c11a86cb05a604943918315097e1b2498a83350e1e0b7c0a48119131a1f44419836b0c820e642d485ad000e031416c8813134620b451389c49027269c3ca943d2b8e2ac2003c5ad0b520c540a484bf02321f44419836b0c961d243e788510f9600d409283351b6a1b242f791f328de001c1ef8813134620b476384e31d85204e4d3943d1d3e46447be439980160c5411a82df029212fc08c87d1108a263498a870f06aa1b2c09287230d924c749b888131062031416e8493062a0e644d1882d138b27141a383490782409a4e2cec5068a0f0477b439987323e8a418c00b06aa0b7c98a870f263a204c092872309f60c5411a8149097e04643e8883306d6192c3e787c10f9600d436586c90bde47cca37804b000220c450b94a1134620b467b8ebf12db09f40534831a62a20c44d1882d1d8920c64958fc4902712fc18a8235131a052409283350d960b4c0e8936f0a062d942fa91d11d5217bc1a480cb1ef63684160943c85bf4c54387835500161b2c16981250d9225b416f8831102603144e28be0946f0734513c49515c22962409d3150e1e25b44188125102606740e689a30782289c51789c58a1e2712517ce15036e39ba513c1cd024a382451b89c5892a109c9744831824a1c8c0cc8a5b1c4d204e169896d046a049418a818d0326389c1e58e2119d62444513827d1bfe011c0a183671c52138c2878e2501c2105c4e28d5486cf1074a5c42df85a6002c365835512da4c5438781250e461b2498e84fb154e28bc0d381cd14fe1b24092800b0d9608d498a870f263a0d544b6872309f62a9c51781a7039a268c4168a3702860c541e08a6306ce20c44098acb19e2390473782a505be09f47344acb824a069c0e68723262a1c3c9b886c909252a9e09293150e1e1c8c27d81a1034a268ca508e091c2a06dc1e08e6e94ff143c5f04a63868e0d2470d4a378a1e3822517c18b2942389a4b6d3150e1e04940e885a91c4e17d498e4355829a03540e1800b046a1b2c0928723062a12fc3649315066a1c3c1aa804712da17bc517819d14b606a470a45ef82320a3c3e8864b0bdd28be6da8725024a4e0c51785a5032608d40c3808b013606bc6af8d5919ae1dfc13e9227101d28be36486cb262a1c3c0e18a17038604940d381af27a235724e9c1b11ab525b6384814d03860c542e285a9164224ac320864b246e25b431a91810c750d5698a870f0386002c36582d3024a1c8c36483550342067428185ad14b6274c74a81ad1e1e3bdc3bf879493a71b240e188299b6a4c543848125034216b428183350f2a0f2c4d3877f0efa50f431b8a2e86ab4c5417f814d01aa070c005823505a60c5425f816913a600d408c898d0f9e1f443e5883306d61cbc325946f23e601141e5839b06aa20a43f081c093a74c5438781251b6a002c36586c913a64e0c513848b1c11289e98a870f0e1a049419a8db50e4a4644a18931d030e16b43ca8a270efa413250bc1250e46069ca5084fa93a704942d4936f263a157c09b85f51c1126de16081b51b51002e0058725024a0c5425f86c91b6a26dc7cf8e6501aa051c08c87cb0fce071c4e98eeb035206bc84f8f4b1b9e4bb404d9093030e172c2be909c93a717148c88135213212e42e69092936f36d498a800b0e4a049418a84bf0466274c4db8a370b8a298c50b898d06923e040d48f34942f285c7174a37828608cc51b898d02f20d243e58f810fce5612531c233024a0c5425f86c914c616940c98a7f131a05e41a487cf1f02) (q (ReplayFast.packedGroup 6 0x382211fc00b047e092c16987230d92140c2d485ad0f2a1d741b783bd0cae10c447984e309ae15a43a2873d279644dc28980db065e0c2ca0e94910c35195e11f86c905a6002c28185ad0b520dbc3ca824b024a1c8c5b5833d0c1a13e45e287450cae01cc4958125067a1d74005860725161b145e4ca8105aa2882540c6c908fe2a025e2c06d01522efe0fd90888caf1b2411f82d30016140c2d685a9024a1e541b78b6b067a183408f872309f212ac09b83bd03260664125833126861d140398657125702ac0fb90888caf1024092833d00160b4c25f91cb0cae44bc5e9892b177e03545e0c0cb1b4124ae113892b1ef52efe1478ea91d2a051c61f4b6b84961c3c974842b22061d149a583e514ff02a479c4503824a283c21888f302ca29fc294820303f612ac2b485f90a0602548448b6580da21c253fc1250e460cf403b87090e1e0c2c27d83c707ca068404a803100da57e48cd8870941f049498e84f50e1e183419e47458cc64d2c04442ad824a4c546da83350e1a1c3c18582450a5216a42d681990e8a10c43ca866307960ed436082030c0e507494594f523f20b3a11fc00b05a6049436493151b6a0cd438687090e1e0c2c12285290b5216b40cc89b70862198c3ca82030c0e0f2c1da86c1047e53d494582ad059d26de0058745824a0cd498a870f0c1a4ba2294c1250e460e6630684fa86ab1c8c3884327881a438a107c053083e0222005cb6b0015003667e827d1ddd002e092800d033a00341cc800b041e049418a84bf0a520c9c1aa86cb046a389c7928ea9027e06847d184e322aa2f521aac3270a5200341cc800b041e049418a84bf177e38bc7958eb1027e06847d584e322aa0ef41478fb905b61d12193c529001a002c1cc8165041e049418a84bf0d920c9c2d485ad0f2a0db41de83550d9629fc0a38be11256036c8e5828304e642a485d87451eb924ae9b58d8d10a306bc74a435586aa013406d91cb01124afca5e8e330fab28d4897833c8a530e6419385a90b5a135c00586c905a60ef43ca87230d5e0c347f79322864f3044006c399041e002c09284bf0d920c9ca688529034e16a42d684e30f2a455400645298016083c1cc832729a2049418a84bf0a521b2c11a81a709c60ef45e48b1b082e3c040d890b88a530c9c1cc800b041e049418a84bf0a52138c1de94d10faa2fe467a844f1ce91f5678881b1218d14a698883278732002c0b2820f024a12fc19385290d96389c4958a0f1d5204fc07981790f921f54428856909fe04c45e08ea913ae0d2c6d089b71ef5214625f86cb1c4e05e43e78851084610a47e289411f75283ea6883989257002c1078399064e14a4365861f8bc24eda294c1250326059425f8fd31c5e3f74a688eb1027e03cc0bc87c90faa187c495856909fe04c429481bb069636a47c089b781b641e2495c429089a3f0a30fc5e11fbd14a61de8fb8864f1c8c0c98399001605941078315097e035429486cb046a187c5078be1136e2d9414784090ad206c40d7892b064e0ef485d8cb322864312495c125067a24ac9e88dea96cb318c782892b084615a428c938e941f049470481250362283a531c72302ca01440ee908926e20cbc2b48741225d283e1de8e6e8c3f4aac00545298326002c1078315097e4aac294861f077a17ec2e58f19036243424dbc5c50bf5187e78881b1077a431a294c00b024a0ef450743998a5204940ce86c900162f1430f85ad0f2a26dc294820f024a12fc1cc9167001b003436582351d52342c71380d1051d00363918315097e2efc7178b6507f20034026809b229e0c9c89781dd211244da1ccc6c90f2a0c5425f8a630d9608d41cc8b1b083a3c2c0d883bd21812c6e0a381190f9e00d406a828f23e63bbc67e827d00090e6670481b1073239ba531ca6316362fe623f85fa96373c440d890ef0efe431a531c0d51cfa383c7408cf514c6011c2e68419006648dca0784ff0a0a113c73c92c31ce926de005852912db0494955819c8c3f4c44294c61f178a50c4107800b05a604943918315097e1b244b686cb046a26dc2d687950eba14a45fc8b1b09561cfc974852f0a621dfc8bc93d11fde0cbcae3830b0c2a08f4a48821897f33aa48b38e271f463c9409f8bd5851e0b743a28bc1877a3ec258dc235062a12fc06a8a7f028e04643e78b1b1ebe06a47854b1b828e00d42dd8b2a94ff38540d48e088a5316b43ca875d0e4614a24dbc61f182125b630f8bc5041e002c0928723097e1b2460885ad0f2a1d744b6852982ae519439f852892db2efc18a896d16363eac8b38f2b1d6229fc1fc822d229e0b6c7b98745287a26dc7dc4b1b828e0ef42fd83551e2a472c2e682731ec642c43a290c692db38bc70c81a91c1d187e0928193012a4c7425784b115a625b4365931d09560494107800b15c64f6427a92c30c760c5425f83bd17aa2f4c5e08be11d523dec7e68fb10c3e14141a58b1a97c300d411a80d5028e4e425e0cfc721b525b61078bbf263a12ac09284f52586002c18a84bf15c625b41de8bc11e2a17342e490ec978b083c0058125097e17142d4936f09ea2f143658503062a2b8c9618bd5877a2f4c2fd8ea91f8a459c7e680f30a0a48ea5e9ce27179339bc0d88e08978b16a409281a7041e2efc2d4931d096212bc09284f526de17140058315097e140c04a8ad325862b8c4b68bc1877a) (ReplayFast.packedGroup 6 0xc2c1df8099033a36d439284e30b4a16b42d484bf0f82301c2aa879517620f2453f83bf0d92333c663811103da0bf413980050012372a667c149028e04fc75147c187921b2418a8723024a00345f08335262a1c34384830b077e02640ce8db50e4a138c2d285ad0b5212fc2ab87950f822ec64db8bb08f8304f41e48a7f077e1b2408c87cf0f82331c0888187011607b454b8273014e001467241ed830e028436282d103da06c46088d7483db07b46e34cc7998e0ad60d781b30569331e02281190f9600d48aa87af198e08641ddc6330775331e2dd9300980f540c0c3409989c616b42d4828d11ea472c07282fd0052026404b8c07086244fc4a986072ced301e9b3867d05a244bc96284230506155c20045338a66341a48cc6490efe0b6a419c41307bd1ed6727906b20ca410c4198ed48013053408c87cf0f820024053808d1be637946ba8237123100266a58d43106633f2002c14702321f3c3e08c07000a029c2278009011a11f46f487b5046e372206fc04d01bd33060d58f3c997708a47ba4cb39c9e3216676844f1c9931f601a841b051e51bc75d4c6380a20222628cf8b187f3e242278d06906708dc4194c1188fe289a603cc1119d233646038ce0982306bc0d98cff0efe33ea5e2c179023233bc7514bb19c4e33ac2278e24822f4dac74881b30362358a006c00d23da045a537c39f14dd12560fe836d0669045e08b86c903a22ec424a82df839a0b7a5d8c117178a2ec498e870f078e4c525d8c125034a2ec40e681d10392049439183c707821c9498a8db50e1e4dc40449503119a061cb4c93d4981f002c09284bf17a60f1c4168836945f36f46e28a2f1ad5031e06380d31b79301e20d8237051d2fe60bc811902963b5a5fac1b51da92f86120824706692f560bc811902923b3a5e9cced19be34a46928cf9019a28ba5e2c11701c607245d883c7024a1c8c98a870f26e2540c0574bb1824a0db4100c20106692dae5b580cf01ae34925b5cd0701a63e2a53fca7f17622daa4f0c9e11b412ec606980cd19b52dae68580c71b4129fe06780d70192339208bca7f022d2d96821834720b524ae4c5892a94ff01fc0928870822f049408b81a694c73e2c7c88ea1145f106c14749e193ae3ec23edc1af1b85044601a8d9b1b4235946d48149008e044411b841b25fd140e0a681411c09118e167887085b7262c69d4117a396140c231812503420254517800d05b60494281800b062a12fc36483bd078a045c3ed875d16362b4c58d84bf13c229fc6cc8ea11f163e44022934d01e612143da914d0456298c7ba4ad395a619a258dd3c3278236f2569ca590c9a192c3858a27051e3a8252ccf91144e395a3edc6c9022e0f141de812500160c5425f879524361f6c4389491018a296453f847f1f1529fe4638dbd0b96370252cc3c5077a0e743858a27117d28be0928a0fa9a206824f0ce531c9e172c70e4463824a068404a82db0a06002c18a84bf0b8a4dbc2ae855f274e118c04480c501ca036c1de870b144e274e6cc8ea1037622fa16dc1250e464c5438784fb07ca0b6c43849b794b2274c6a848c793f206bc769470b9c3a29646ab4649a6d634ea281d31d0e1e04940d381a1067a02545df8463824a2d921e1c253118d0e6679b8f3f1e5e384c79e8e8b1a02012411480f317e9072e0e581cf0111003609286c9001a2284507839911e64dec101859b24f61c2405d934b2bf219248cd83c3034205a4491894506b227fa16bc4310ad100361cc800d024a1b241b78a0f08620b5c255856903a2069c5d8850285af283c479836f0496049439184fb0c1a0b5c0e881cd13c10b5e092833d23d226da0cfd34b0d82067c018400d8d92283c21881250e46118c331839902ca003427d870f09560cf42b4860703f60744385400d941e10c409284630cc61b0c3068605067a0b5c386800d209a06921ccc1250e464c5419a870f0731278612581250e464c7427d937111e64fa487e8745119926de092872309f6069c1f28709136e01b453f49b7885643f4a8195f9233602ba385c7070e161b0c05d9089033f53d4826819e86771c8c19d91370cc514a6185830d1e720f6c8fc85ba85b701b479c42d78e121c3433183e50d8602eca7a8f38847f0d24a8040bb8d8657e2006c7092bf20f9479c400b801614a4125823f05a6049436480bb001a10c40b28a2f25e61e541e387450916067494d80ee801b1b24169800b047e14a405d8a0f0b5a16a409287230f2a0f1c0ce88b509f21c3c19e943d095e047c4b683bd062a12fc9bd860703f626dc89892a500e61024844809b001a281c16b8a2105a62f4c58d8d14801b0b5416d82dd15022f4c147800c936f1d74360904d239122d63ae824b024a1834881833d26961b0430283e5209a3ce205dc125017612ac45a81a7141e17e421893d4916b12b425884af024a0c84b1d86c5077a0f1c0ce8ccd21ea2b4c16340bb8496049439189b7086223cc0b286c3145e15a497989e1116a1e541de83c7011244dcb2b819d01760c340c34a2f8b5217e40d349b78496049450792e90b5216b430691030f2a0cf49a586c106de0ef41f28f39017643f21b5c149283e0daa495cd531c2206bc6fe45298e4a08fc00581250e461b2498a83350e1a1c2438782450a5216a42d685a5136e10c433187950c0e1b048ed819d02c607343a24657945e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ba4306882d106e0e640038e4f208603d44e29422800f0494100800500160c5424180071ca233b47018e471cae00cc023814503d9001e1008837000a002c18a84bf17f21f2c003841902960a3c63e8edc800f0804002800d00164114003906e81b7049400b8201000a00342d285ad0b52002c18a84bf0d92036c0c98b6b03ee0db41de82b50e121c1c3bb873d067a4ba43ea860d045614a43348a2714b219047018e4b1c760d2c59642b581361d74026833a83ef04943928db50569036e092875d009a067406d809323961254299836f011207dca5e8e330faa085c84492e9065e0d520fbc1250e121c1c19e92e9021a07dc1bc4533934e52f208fcf8b1e7a06a476a411182223cec0dd8e8a802f005c08f84dd878e268a156c5ad0b521e5208fc00d002e06340cc8201000a16a400581250e4612fc36483c1078e4c5419a870f25d228dc306882d106e031c1cc8111145e355a088c1b9036a3b4a063c061018e2f4a00bc00d0b521b242458125000a005c08f872309f212ac387931506de04dc005820116360c5425f83bd13a614cc4db8a27118e17346df4017801a16b42d486c90f2a0444092819d040203bc3648017055a0f2c7d7836f116a181a156c3bd076a326200bc75d022204940ce8201001a13740058b1b000a16942d48723062a12fc364863307963ebc1b7896d116a08ac29980170eee17bc3884017858e2a041568a27002d17be077820f16360c5425f87090a622b4c2dd85ee8c671d740888125033a00342d28723077a1de43be83b3066a183c8ed4607841e217c3ea45ef855a14ce4638dbc8a5341a4156c5cd20d9044600684dd001608042d685a90d92064c3ca82ad06de0ef448c872302221aba156c2ad10522462100c3c504010de61f08030865f0f8479c430d8d06099c12f936684030f241bc8125000a00342d2872517c24c546da870f25d21b242d485ad066a08040ce8ccd065e0c548cc85290f2a0cd430783bf0d9236d41868a97026a26da186c7090e1a1c8c186452994fe24446aa8e291c3e011488e81ed0c1a38ba197c379065d0d9e01a94b0865f1b2400685a90b5a00140928be1262a0cd438792e90402466453f8035033a1c243868db50e4a16943918315097e18341f2860f0f2a0cbc0a3811923b61f3c362877b152e04d45829415046e17bc5908b2b1aed0cbe53f8035033a1c2438683351b6a2f8439183150d92459c186943d05fa2a5c43d806d1e72413409a877b199e3f7c5e2863325fd0c3636291da84031c34072828d05fa183c94586c50f2907b611b8366822304e41868fee8013447449e4005801a16a4364848b000a00340058009022207b419783c7001600340028009022207b419781251f160674a688ed503620802197c1250b4a1c946da82b5031a268c79e8ed5036e0f0482d4201877a416a088c201078e08041b781ed0012003427184d70b4a16b42d481250d92067404d832f086223cc08882d6865f00240f68125033a026c100836f06da0134002800d0b4a16b42d486c9077a1e543ae832f059e1cfc19dca170e46042a197c28310be1f54ab392ac845738747ba8f910456298a100c1ed0012013400685a5024a1c946da8335056a07240e68201086209140444201800a049400685a5001207b43928db5056a20b441b89a3039a07240e1804d09c6002c2418201011210246428005001a002c25f828f1dba001c7674201824a080215acccd033907b69e88009800a0494006800b03da0cec1b682b5078e36f40778f8b033a002419742b5856a36f219dcdbd1b6a0cec0c689a317ea3cf219dcf8b23220cbe0d78ed4856b06640c98cc11f1504463a081112bf21c8c1de879527961d7419d8529065e49fa0f6c2b503da0db40028125001a138c0058315097e0f1c1de819d01de00243858b6b182230fa15ac1ed001a064c0cc836f000a138c26b85ad0b52002c1de82b5010215542998137004a4bf40574533877a192215ac6c90f2a1c8c2b486490dfe145c8cf41ed824a00342d685a90d920cd415a81c9039a07b4122837588621d143ca41ed856a1b24005800d000a07b44d18c0f01a620b40c681c307820b1c0028837024a1c9400685a900161b2457b8a8106ea0e8c725800720810dd67a1905906ea418a15ac6c90016003400281ed262a1c243868125066a1c942d285ad0b521c8c1e5819d056a1e54303877d23b50ad625f8315024a002c364800d000a07b45b58db5232214cc19a84e30b5a16a462889a7196650f45ea8ccf144e20dc3e78485106a28ba0f6c7250b5a16a40cc819307960ab441489a712320ee2002c00d0b521b24a6183c500090446391867d0d0a0cbc30d40bb817644d204cc0270056061a002d31506161c243868125066a36d43928be1001a169439186c907920efc04c819d199a0f2409286c9062a1c8c0068be1066a4c54386870906160efc04c819d0e4a138c2d285ad0b520014179811126ce07b433e94f30f061e52088c081022107b6175821907920efc5d883c914fe0efc25f8035199e04643e581ed144e0ad423f8ddb036235d20f6d15510f60eec3d7400587921b243918125001a2f8419a93150e1a1c2418583bf0132067439285a50b5a16a400480050862044689f89530d82181c8ed4009809e05649d38555011100161e486c9062a1c8c092800d17c20cd498a870d0e12) (ReplayFast.packedGroup 6 0x1e2c00586c906aa0de49e5872109e2186ca03867d26150d563c5800b000a0d543bc87210eba0ecc15684db023a523438842ad8e42069c15693f686ab1de4390800b0eba001435784f10c3610c43408683076615442b4815f034e067415684d703d20d522a8c7210eba12ac7f78a03055a52cc08e81a30aa2061a156c721034e06742d2810b05591abe005837989d6138c0d3400b800a0de40b2800b06e3090c1b844d99b521abc758419f831e045a08cc4232495002e1bc800b033e02b408c907509e104661bc86c90f1604643bd877700161364278470b810e0dc2357c1bb1f71192639084f122d60b5a0cfc379023200140cf818f03262104438419fa396067a26cc16511e60b5c289863c86f304643bf800b09b20f2c00286c90c920b9439083788d0b37fc71181bb1aa919260c7819323d20f2a319d4bd022d181e27d84ad0b7513669e884d88acb159483f8ef70692409a2b2c5651dc60d147624565868e0d2c80c4533868e0d2c80d450f868e0d2c7bb44d98232067e3bf8117822e067a1bcc0e5065e009c05593d315fe2a5c1bc8618865f569447a92fa8233002c08c818f0326140c4b184d90f061a2488b832e8a071c0c4b844d98232064c005818f07660cbe4ce82db896212b4b3c411982320ef430341198f161e1c00586c90232066c0af8633134e14cc16d80e70a1d0b6e9b185032b2e262c16d84d9029a08cc365856508622f240568a4504620cbc2e58f668c670efc303d3d10c650a2e9238402823300143ae81a109ca135c32483cb0ef20ecc923877d0d921e2c3c385330c0e02ac0568a5b0b4a002c25f9363088e1a14218828b0aae539c5229017268608c4111850307f2565c4c5892b02321362342c75d27b519261df860705ca52f4319c11726c5181e002875d0342139426b86c900161e2c52d860707961de41d99247239612fc9b183f90c661554a738403226e280c057807f25921864aa982312b2e262c16d892b0a0613641198119926a0462319c75d059e02bc501871085171d74a039137150e111c97d828b11a5181e3c583bf2b4a4f2c014802727a6181c2aa873f0806539a303d40709e117be57f8a970ad1159656c8d948a073d840d48f0e89bb0ce4a40411982f20462118c047046113666c581af1d25121633182452c550eee6ba89d71ded0dae06b841b246d0cbe01c80d7065d08fe06a8b1a84374f2c0eac6c5253d067e4a3936b1afe06ec74440a9868a3a7a030c0611635002e3c5800a802f06a40d88f56801713a421484d909c613ac3ae8005001602ac0d08017015215a439f96990512042cace877b0f46061a054c00509d6138c26c84e900161b2400b80ad02ca0f2c0cf836a802f06841df877d07764ac41aa400b8d9252840058005239602a4169821b0aca302c002807f09d213641678fef259213ac25f877f06aa0ef40ea81e507f208fc1188ebd002e2b2c6a8401781aa005c2fd8367090a4f8c8034119802e046211fd597035e56646db823f1abd0a2639f93cb05110fe60a3850287b335d43658d7c851345e429a40a9a3961b2400584e909b21d74144839900da039405482cf0c421cfc7f786c107ca181448c810b0062079c18788ad07a71f6c76d43998eba1814115928a851313a426c84e309d6001410d80e5059e302c39f875d0342042c7f7877f0706541414486148437138c275887080171e2c00582d309d2136427184eb0d921e1c10d860d073202b48ae81a123360eec1e5816504960dd21ddc75d0efe0ecc3bc82890b0e476a1ccc0050eba1b243c3821b0c0a1364274822b2516210400594a105a60f2c4d3877f17923f42115c7750d821deca0392810a69086e00582d30852001410d8235045a453c8b48f7302ca5204056907884371b24a50800b05a613a421484d909c613ac00284bf045602b405581a128360d541e5816520f238ccae380bd22f2018410d8fc51d52389c1ec8fd286ab1d741d98779232908ae36494a10016138c27591cb10e213a426c84e309d6001425f807f059e08ac39f8fef0a260a24964861485131d7433e86810f06161c1d981a1021659e2115c2cf0e7e018429a877f13c2086e3658354818b5414388406181b22f02005c0050d9203143c5842909d612fca50800b00c218347b5822f298e3e0a030c061044608ac8b4839900a2059405680888017088c21484e309d61d7407283c5033e002ca0d81a123d20eec037809505ca0a24148821b2abe1a441e98030873301847c8822b29024532062c78b01890de61248744818b031427584bf0d9252841bc8e1d1d423e2c23e828e86f31b2427484e309d603940cf8378818b0e6436480c50a1e0fe40cfc4e90852136427184eb0eba44fc124873d26961b0489b81a110e243f4085828905220f942ab88d3033e455c61243998d920314287839907f3120c7c54399818a13a427184eb06f321c41b5c28d052218521aac3f9081a3f2a19dd04d00610cbe2099236856b0c6c1b542ad9406061a118c049008a35a2100c2011f3e08c47b64201845e08dc7b941f7848259c4aa540db80a208ec0444017802e3acc18f8ede802f0c6c18e8eb4801b371c0d88d6c8017088c63183ba800b001400b800d0b4a13749e8896d03ed001e27f92c2800b00342d486c9055a122c1008005001a002c0928315097e036c0e18199031a0f1c98a83350e1e)) (q (ReplayFast.packedGroup 6 0x31c00580970312047427584ed000a08ac126d1cf0d064a4a115c4ab055a13c204bc0c70e7e15542558663001617e40b1875d0d920f241e08787039a5a642498097148a0dd41228223049a1c847f784fb073218140d2822b209a181c1c391da86271c84a5a424d839a1e1c00284bf1c6602cc060818b220201042b281190bde195a020c6c9150223b4416804107461f041ae8d112081025e364800b0bf2031c2aa81630cc607341e084930f0e0f24255875d000a0c4c3e5824d090a06949e887d5012e52042b282c704360df4166c0050f69025e36481cd0926001408c8333015e009c04b82210d8a0b32242c6c90926058c00284bf03164a343a59481106e1594163848504361abc3daca0105aa286a3a5c119066601440448223090a2b9c50944858f6a1212317cae70c5d0df68e786830d124a2a126c00b0bf2031c1e48313000a0934a4083c10f0e07341be81a527a21f2c29b861486fb0014a4087cb095605a4946837d0d5f05fc0bd9313040a01c4324c721296a00c21bec2c706f9185616386c911da5124324424d818e002c0b185f90cc615541e087cb06260934357838b239e1c0c34186148d5f031c00581630bf2198c2aa83c106261f2c12681a527a207341e4875d0e961b14a48928a849b07341e083c9000a4a3442f93130c5a088412680890d5e1b24476882d150211fc1ae87172b22270242fd28d11a51f2e3e5885e91a75a643d1873f0eba100ca73877b0e965244463c72123b51d2e0028679905a01045e48a8103aa0e8c15b8e4a8627002c06383c907820c4a303c75d051256743bd86908bdf26347718dcb036a3d1a199c24d0aca24940444313839a15540b180050666440419c84ab0e4207fc0fc83131fdd0ce63909416866700140c580b306661a8492d433386721cfc3ae84e90666042ca824551ab1a086226ec6c50595086e7778dd30376428a0eacfe5207e0c7472440c7818e002c2fc82cf07820f249ea92bf010e030405f86c5004e0274a4f40c78016058c2fc878707820f249ea92bf0852108c043807303a6231c16b866303860014063819709da136c08e81950312086c16b853703aa1d7410f84dd0aca13c494992c90d021c44a938777215e41a450085ef05aa18ba26ec64909e21c9c2a8421b8cf24c4c8e7868f03ed031e3c393d5257e10a404381d30eba14dc00284bf0c0e169427284d7033206342dd821b043e13c4964871107161c9c3248565018e42bc50082d509ba2852324c6950d9223b45e4847f0e95181e9ea84290d921c843038648918f002c0b185f905ae4f5421483389053165456e47d59e7a2fd46de47cb8a264f2a3e0cb3308ee2c223dacb651da91bfe76f907306964052357c93b08ee24da189d5070625031e06387b48cc7261c00585f90cc518be503862f1419198e9da86ff0e4212ac8cf462f85aa282c3ee8a108bdf17bc503839314f517be16a8a1f09bb0e8c86244859c9e4144821831b13190df634a86c9179220b457b8a8106fa23b4320967b0726293a0fbc03121120f6a005c00b03ee178428b94f3299e16ec2d281a086f31c84aa542adaa0a3fba0fbc00b1886002c3c586ff141e139426b919f264504660fb81191cd20c747fd41f782320c6c18c8e3682333fc472e831f20ed02ee0258049008a36ca005c0050176002c0b28370801702ec005875d000a1b2415685e10efe1ddc3bd837909ba13b426d815f023212141e5824103ee1c441ba82f32591121645094810c7a12122a8d2c90e21137636480050eba002c05d82ad0bc21dfc3bb83790c5e169427284d7079609040fb87110862198c964934b21f2155c2dd42ad8f1615440af84ed055a001435780bb0d924f2c3e084dd0c26522c33e86830f061cfc2b480872a96009c1e586c923ee17ba3a5c74b0c8211c45d14551855a4f2c35780bb001615440d383cb09ca1b2400287c10482552c0d3802700564c4c2d281868f8310c48f746498e424f2c4b184fb0f0612ac33e94070c251216948843109090ab605d8005055a13b426d811d0ef21d7438883b32a090ab63bc800b0eba00141d982ac8c5f002c0d3435590824a3205dc00501760d54271862e86ab001405d800b06aa18bea6384f086ab13ac0d341e58faa1f2a05dc3550efe178436487c103ca002c1aa862f09d6139c0af877f09e202ec21883cb0492037c30d8f0d19fa1154780461b836206bc6ed41e5801618bc27584e7105202ee005862f09ce068c0b483550bc2057c08c84eb023a136c276877b0eee1dfc3ae80050d9213c497d861b0c9218fc21886810d260f2c1ed82d3227e4d2c05d863d06fa079433c803086fb20b4020837d07262882317c3550ef61ddc3bf85e100161d7436481a7033a139427183cb118e10c489f810b25f6186c34188d30a2618bc16795c30bdd234e0d384e309ca186c34084d7226e4d2c3ae819d000a18f41ed81e5006205fc15648c7834e138c27848b580962e42456cccf1bfe050c70f4835906a3a540d68ef690f721ec0d681a91da521ee79d81b11d150df6416804115020c0c35682570d9e2b5c1be4835836206a47a9482d8d9211fc56348299a2e3f3a3edc223043e20da3eac0d516d51f2e5b580d901a2342a3e0d4c307951e8e01495ae8e971b2456387170e9623c4451958f184d1dd60d88f168aa3002c2a884e70339154600581a286ab) (q (ReplayFast.packedGroup 6 0x43c2631c69d05ea1c846318c6d85b613da5e9cbd3034d318e0c780fd053209940c34b2f965e2aa2318c8fb02dd162631892b6820304042c44c5b875a48f2603c64116b1049e0938c070b8e17247d84c5183be0b2a61fc41121b530be54185c9184b06c40d98d76820304042454a6f834e50340594a6194de29825e2c59917d907b60a881ec9533039c32b4a9182863aaa544ca890a8214e454c4a89952214f45444587831e13d2080d1ad020110e613483b10871079ea1a827103ce01e2270c30323e11086213842107b504060808588824f301c86085cb1f650406270858703461d7c5e094d90d3a0bd436a908f02024b848de41018342049c0808bc48b0f161c2c44c11842e0b2a607c3a7075a2bf2560c01b1675161e2c3818102fa13843af85c129b254bc5e081a71582049a2c3c5870b112fd605680ee8b0f161c17a869d0b8253648ea92e104c20dc414a4b81970231222c3c58905ea1b541e5869d030205f42e091d504c2456c14a926b25c6161a4a5c4d5288d138627086e50b1317044de44e189c22f222c3c2cb077113860be94310b1212b43c7875f0b82161c4de91d50d021a3c343926b29ba1b7ca6c81a7026e252c165948d042e1d0c2709292929712b42c389bd1722208493589d317ea252c1de8fb70b92432a603d0c9218617347da4bf5874e0ebc53d458985ea170425685870b1226f4115818f17a73d4427a49bd937a2f4a5d1cba317e927de2cc854113ed2e465c890b697f33edc86585c9219d2fd68598fa70b9a42b25e9cbd31fb52f0636a8bc097472e8c2e485cb21552f56130803097a743ac2e690f0979312b45e2c5c10b1126f65e289bd1fad2f162e485cb21cd2f0636d80e725152ec621f889717f52ea6944889d160d2e8e7d285c71f452e467d485c9216928de51b8b7a96ef11bc5a94b6b8b96376c0d78ef696cb369c0dd8eae95a71b545694b2fa7922f9a596c0f900362f9a595c5cb219d2c869a49440946f28dc61a4b1b985e2ddc07c8b2e945f11bc5da493d874e28ba154c93d054a0aa466e493d927a338a57bcaf7054a0aa46c04af79b120a9c7984ae796660d745724ad98b3216545e64ad78b26126c9984ad38db61a4219dc0990f46040c19d4ac79d1a36140d78f1e950f05cc606476f8ede23fc47d8b7b15ca51045244a83950606c40d78dde95073bec0d98d7894c73c3c0d890c494b703540678d2694b3307c9e28c22903710b440d4a4f8e521c5c9ce835d268128de07c8b32946b253c5ec47d78e2e1c5456742f7a41e1f5a178c2f105ee0222517c3af14ed274e7ed8f17035e37e24e2c47f13a5044608889c4944747e4a734a21879a102c1fb4a1d90ae0fda50bc98b143a4d8a50acc7918da06ac62d4a1189c65912507cf61035a4312506d59b1f51234e98f88d28013051c0044a0b8b26288a4c5c1691315082e1cf820a895f1a5c86e4225844a4f72189c4af06252806112932e88d31ae42344521805614823d9c0370f6527ee35c8dac88cb1ac423249f98e8248fa25dc75f0975275e391920c93a711c45d449c59b7635ac0db8d82938359544fc8d6b036236624d3c3af074e29824d1d3771fb5204e26c86431025251e4a38a92931b1bf4b2149718cd239fc4ab496d81c225924aac2130a69254e1a383451d91251e5558593154124f61538d18926b24d48758d4f089e4362262d1a32352131249bc14d02823ba249ac9351a8a11346a4493588a6115486b492b8cfa1a0c16449259fbe3e3c3658fd09233246406b80d520d124667c780d91fa124460ff83388193035c0648df091db03540648dc291b7395474386cb1cf5234ea1e8221061601e21c1c3830771218e4319526916b50ac36848ad81c24ab242fc431227d0f4e5828fde870f0f4c7c7423f870e3e3a0eac23f03a9214679c833c818f0ce40fc80c68c1f077c3078690905b165455044bdaa4612f2235c3a908d50f561ea84bc8f4b13ac3d24605a99e045a11fc6051c8e0c647184061847e0182317c62f105a06ac428482d9b1a06a46ba47d58452409219bc3371d2a36340dd8f52866f1f5419b8d748fab06e40da8ef68f97165452047b59a761ed40d581a91ad51ed66cc81b51d4118be7548da1036a3c921fcc3f91a6e27ec7934337836e376a166c2cd066e18bc82f474b836206cc6b746af81e625522a8d4250aa119e675681bb1b49198e7d88ea9036e3c9232ccf87036e3c72303c00b0c0d195e04a80ae8c9315f42d7462f8556403a30acf3922bd181e3c585608c0b075418f831b1fc517be02388b489fb10a4abb4485810201f42b343f99a6e3a621ccd52f0f450e1e76d81a91e810df6043940086eb1a848c743338492037a166c4fd066d0ab60a6917c849b08ec51a422b8d024ca210dc67d2d19031e8448648812f0fe4456404184a652b2005c00b078e002c2fc8163038600143648663018e12ac2aa80410b5a169427384e509c606640c68a3707920f040e68097148a1d141228ffd016619f434191cf059219e406081190c5e1f5204bd48b049a1f2c2558537000a13c4a4092931fde19f43418a03059202f430a87d50aca0b3410d404180160f040058097031213ac27680c70aaa198c2fc8163038614dc00286c9045618fc57483c9039a259452287450cb23ff433e86830d26473c16480c1150601042b286cd11b61ea42ea8b328457) (ReplayFast.packedGroup 6 0x2b1e5638cf71b3606d47514cf7835606a46b64cf59f2a0d247bc46439bc6190c7dc470b810a1c2a667ce8f035e361a548cdd11dda06d47a64327883610641934a6f8aae059a414ca6f10522a447cc4b7386fa556235ec6bd0b7d1bfe6678b728a4733d437f8eed0692408228fca3f05aa2a7a145c5230a3e0a2a3eac2370fa933d637f8347068a3afa4a9c4ab09f514ce29989531dcd330e55c8cc314f533ce2978ced0e1e452a398c7290e6a1cc2678ce051c7a0d2c72c4cef895614c266cccd9216933b637e87010a5d33ae01484028e631cc459c45198a324922674cfcd0e923f4a004c009223a33a2537c14f14dd288e3a08a2299d33e640a4814d1c51339ea1e91810f4d02a60548ea299cb0adc71a83191cb133865498a6d003629ea5a0cb4117c9337e255920b2af5337620c917a8a9f10642a7428b884a0a2a66dc4ad09ed2ebe96b8bae869b0c141a64cd9a15e17347d4445f88be48622bac7170ae9335e3aa86b704a24702457c641115d3356601835d163d2c763998b1c8ccb19942854b1d8e6a2c72605c2f31815334e1ae8301278d333ea058c20979b2f3407c8b0e8fe7300c3f98bc29823099c6084b1d8e522c72665cabb01f22bc2663d38d17d1330e53680f91569330607c8a1a96034ec45db43d781f22c0210bc6c3042e18f2051c3d7014532ce182920899331c84b4548afad6222bc257490b8d2a242a339c3030ce500fe362803e91c31cec18288e0915b420c4568efc98f31c3c63c48ad869240b21cec39d214d005e45680171f6d3216046952c98fb00d497f8e5e98db00cc119827d18d931e68b183908b0316042c641db83b6150496741db83b62fa241ac2430409198e41a866298ef38ac3d18614985f30bc63b8ef9036a377263bc1b7037235da4bac975177a06dc6bd4c6d81b211fc8ce4c638466203a628c2331fe5198606882330f79197e330865f01110e06a12838104de04340184c2f9b1e3d540dd8e9692eb06e45de47bd84fa1ef44ba4a1981ea2862612c6810d0e1b9a5fcd48118a12efe02580451bd922b600b88ac977b37847ab81b51df92cc67b38f17036e433a588d0cb1e2606dc7b247cd8f9a41c20a5c145029605447024ae7881e107485f4ae3984a368a565cdf703563d92543c049008a36da50cc31b2a85194e32981ad1661194e7ab81b31b25005e329801691eb0bb48f24017802e3a6a3f3c21b240d1dd634186890dcd1dbe47a828d004e4f4a329c1ad03523bf2251c1ab035235ba063c42127d9029e5658d5e80072ba43b785c100060e340d081a3299e52f450b40038ede170400180c721e23f6c0a784a3031e533c6a78f17019e071c3f3922d014e0ec40d890ce814f3f6c6a780cf299e3c5c85b80a71432194c13e91e520e1029e6a78273014e023494d8df889473f6c25183b1219e4ce43ba44a3834e52f48e889d2818f1dbc8d680c70946049491a44a38ede031c0c791ad0b82000c2518a86954f34345538ce6950f05a461a8a4917ee303439984a1087615dc44e890527262aac1d8826916662a1c61686a922512a1e17686bf059252045a14a359bc23bf40d78fb689471dbc063818f0946255e3b082e5128f08ac10d8c2a894705a40018aab000630d41d7876f04c6319425140c7818e1dbc0bf91ad0b82000c9a28e2b13662b8c4a78a35128e255c5de8b11075e04bc1de8efc946b2efc98e40c78ede46b42e08003018e2fdc61a8a3507624ce459983ad23a528d60018bd9186a2fdc3998c0d02d2251caa49392818f000c3b780c7034e17048ee92db297a05ec32b807d026e19a44208ae72b2d031e3b7817f02f646b491a80c709e9128e5d380b70945031e91a8795279e1834063476f946a000c2e0876f185e2dec5438bf8985f542c4b84a839de23d3c0d48fa88edf1dbc51ac003146a1c8c0928c6c8edf000c3b78c3516f62b941818b7b02d22a0a5fccc3516f62b941818a83874e2fe23b7c795000625c42e08003150650c43348c350ede2dea541d28705ea4ac48ea4679950619e4b1c4b7d8dba0f2a504ca0927d62df2251cbf7186a30b459986a9025e44a425181c089c31ccc270476f874e1dba5fccc0d0ce62fda5e9cae514920e4c5bd476f8e521dba5c8cf651fae06a478945b9891626f2001c5b9137a000c3c7848a94df05140a88ea2905305340a08ee4800720a400194cf0341204663b8811198520a600181a327a220a2456cf29036e3aba414c0030b72285a408c5cd19951f3683685c91f1d0b8e13c81019b5e3ae40d78f708007000c2dc89bd1532069c171810102fe557432941018b72000c4de8a99034e03f40808ccd0b72000c4de8a9905c6069c329d4cf13a50b8e00185b9137a2a640d38b91020248d43e581250ca605fca6787cd04fa2044aae82e290230efc1d888ad070d1f3668685c91a99194e32983931051194e2ca8b70800704040018c6285c72fe46178b648007122c0808c6305ea2f4c08086530b720b8c91a8f5100050b8e0d380fd14dd000e36f82f50d9209cc0c790f320e23f6c87890d91d0608d40a780d5083a00e426582e3233a204400187cd022516e608085b88ca704042de86df17a648d417a86c904e631e484d90f320e23f6c8789309046610743294bd38202318c245810117a6318e2dc89bc97a7040417a869d18c6098c14c818f17a531e684d90f30e92)))) (q (q (ReplayFast.packedGroup 6 0x18ac42a899b1456288c29b89e313ea1e548fe8945120203e443c89610aea10e449989230e4a0ef468d485593fe2e0c2c888cc8c5737942b1c99b087e014c026804f24f2128447f91b50aee262c0da85f90c55008e3cf89ff1372008c2d2950b030627c21f4c0f91289008e4bb898907d2273c01188cc87d32624029804d009e11841f4899b025e25121f4d5e913ea258400d89448047171425f806f004601cc1f4885500e601bc25f85c50ac6014c026804f11ae065c6ae48558ad628aa3cfc7910f1e1e1c4bd897912d625bc4b987292d4e240442a887928061c6c979869f12d21e7c4b3497b92f6253c979897c92f74bcc4bd4983932625344d7497b80a6013c03780730ad614b40268293132e260c29e897a932f4e6c29c89969bcb154c5154a3d8d5628f22c5c1a30b16069a6f1c72928ba4d4a6efcf9d1dd206a47a447eda5121d5c21d82510fd93776715943a9bb71c8c79c87109bb32e1c576839314a1374e35b8a469b9f4ccc1d1886b11f645826e5c6ab086e11c42334d778d6a02dc6bb4d1b8186346a6a1c26106861afc9e88af28c0b18140d04af38d3a0b9c4cc81dd05292bc662181a495b702dc35c933f1a860aca3b3c76715b62bc457985951b952bce5788af31b971e443344af38ece2b6c21d8af10f0e1e3c5798aa908fe1aa422b89ed9136240c4f6856e8ecf2bc42d391f50ece1c6c5784dc99f82379c0d78f0299db14b467684ab25ca4aea4f0c14d0c37035437d43bb93c2186c1dd4dc782e61f0c41f816e94c3269c5304dc59eb236ce77f81b51bc536c63bf8fb09b5f20fc3e14dad9f0e36ec0d58f3a957b2af49a34da99e8a3b840da8dc69b4b463428e932290f71c8401883e510f5368e715818926590ca607d8137279a0ca248fc40f29a5044e48f81129b430b040ee92b89b2f136c38843718e460dc26c7c155237d0ca628883289b1b10bc522420f8446083a6c5c4c9144d0ab61b38541055911862308d7a9b13173484b4d87862205ec9534d858bb2331246bc8d71cee132c1494d818992152a6bfc6c322f135f694581a294df048c5374d75835e3dfa6b9c73d0c7935be616853d15511d1e1bb887e8a0f0d3c3a3850697b704bc5b14bd98abe15748464bc782e610fc895480b9016119a13bc66904ee25f25abcb7114820e4c56e47bb885a1eea546ccc50bf928ae027925e92fb25f46b78bda92fb35d454683af1ae62d5c4be8bd90c4e2f1c33487291afa28ac88a8ae89afb2f646b98b571af349ec03d4d7788ce21bc9ae4d759aea35cc5ab807b17b135d66b9934516ad35ce5ec83730f0e25c26b7c66904ee1e1c5ec4b1b800a2c6a6b6c6952ba9004632a9241290200426b5c17309360dda505c1691415359605b83a9264900fe10382d3007d358e22f85fc813f4b9c04f4d6183460684a5e8c4307f122e632088b897ab09945ea4d5d8322285a6add5a5033908f611e95669ab350f403c4aef821e38aa530caef14c1355e13192a703265a1a6a9cb29183e006c5b84d2f8d3a454a679c16925d533163c9845e94cf0ebc5334bcd816e37c222fc78b0b4216a42d5845f0bb6308c5e78c1f179a296460f872918362ca41d68d2f0e1e4b6c5cf96a515412f366118bf312722ca222fc5ab0b52164422f8bcd198a126cb2888c3170e227448296a7171533164f38b5e979b16442d585a90bb6117c5e685ab11862274482939d168a5a9c91e4bcd97ca1aa421d92b5178610ec5f286950d522fa439496a71206240447f8825236a49142b986f502d227541c6824f1526354c58b91b9075e2b3c3848b63025233ca22fc5a90b562e042f885db0b5216ac5f68c47189216445a4872f179a2bd41808bbb08e2331422f4bcd97da311c9a28bcc96c71cbc5b14d559186227448292b69aa710ec54983af22264bacaf78a30979b2ae43b18bba96ab2f345aa4d5196262aa259ec4ab2af50b161d78b3c857f49f416282be9a97095c9414d49922a48da40bc35d102d35165928aa89a87089ca5343cd879a0fda66ec0d719b934ee09d8139004a01f405f4d33987a0fc4601449d8d7e127247bc029005e110c47b4d3196822aa239bc6f90e6d2e860d98ee096db371c6d883491ae1299e1d68a66964b307459280f916d92d365a68c4096072c0c5d04d2f875a4d4c481890110de22dc43c8d2f182a1d042958b9f07d6168a697c641249e53ec550934515b934b60589384814f029c7164b1396262cb45ad4a6ba60e3f5a531c3d3070e29ac3658a62934f1da44d34d29846a5272693c4710c5d34965848ac906ba2eda3a6c7290e99194e69286531e5206e46d34d258ca63eda68fcc492b422fb24bac16912e916062c091e28ce3150433843ab86020eaa608c1771a592bae1828aea8bd717aca8b496d8d8630422efc5df12d91e7e2c9879e955f1c8c910466f8e5e3c822ebc6950bad19b6336936487570eac9ba466d8cde19b2441c5c5155d1cde39b8882943b20b455547bd81a21ef23d0ca1d0f4131f60a48c7c9a3301cc036848c9a2f149409c4cbb846632ea68ac5610005344689981168f6709ec3d9438f81120e3c10e4d0f895a4bc466d4d0b88764baa680d321247908a611b8229045e3f8267eccc716bd139e273856099f3422427b4cf78ebe451a535c9e10d96136204fc09f0d2129965358a650a7a29a243dc69b2a99196643d86591d41) (q (ReplayFast.packedGroup 6 0x1a8c2a1882f018e066c059812102360a6c49983e30151031e2a1935f0a86080c06341fd80520094055834a818f150c19e870f136601dc3c386a3105e16ac33686c9114225c41e383bd078a0dbc059829522ba064c49980c703fa04dc23f866283fb150c19e870f0d460f148ae8077052a24cc1b781fd016602b402992570e121c8c3ad83fb22da149c29841fd8a8612542a186a3105e07f40cd82ef0165260e39191ed0406554412480b28e37310c0ce45439af2150c3c38983136a1c6c97a86fe939f02cc8ae818b0b1926d6450940312f1260e3c385431142260c5688b61114219b435189a5060626d454a86ad131249924dac59508fe10ec34a82e5270e029422e886123b21f0a4c1cae90b2226d43c385430cda228435189a513062adc3568bb9138758bc4c4889a9307260c5dc49b58f2219b445089b4937356d40d149b584ee26a623f8d38930711fc21d86ab2c5e226c45188650d2a117436880a505a64e1a2a1c9a9130622842a18b6f134a22845ae866d0b2626c635489af887626244f64543930626a43c885431142493413b4543914209dc336827312f20e9c95b8903114621bc4da89b10d5211fc2cc944513562d4499585430a7e071469493331739260e4c189a98e364bd24c1c66d0d52322c4d488a112f2240c33686a911422ba42c88983134926a633688a10ce22692336c8a10cda26963c88276933743145958fb6809b01347ce49978606373a336c78f0cd9264e2e2939b25b214e45f848e7976a4e6cb14466d8cda228447389790c4e1e1c6a848e78f0e2aa42e2939b0cda228491e8b2d127a189c4738b2f149e2b0a49ecc1d13ee2e6a336c78713261714554939b0cda164c24d899717121ca422592d9175e0d5c1cd893d03865a0a4cbd24d2c6e47644528a2f24e919b64c98593093600ec5548729089648f438a866d05fe0d0450592a6932722844c98d7916b5264e450924d0f0e2f9a4c8c16915d5263ea4095aa931316544c1c43b08fe115a4bdc6f7221925e65e7878717a225de4b58b5492e71e4c2ed496b979e25ac5458b0f12e62f4439a878f0f222f2c4be869508fe00846bc82d5145125ce3c38bce92df0f1c1e08da28fbf20943ef496ba68a01ec5e74969820600c249dca5b1f1e034468649258b9a249247ec419083a437a2f8c6890d06038447e45db8bb617c42f985ed1275259e1f2803092c315844de401d803a376a4aec01d17b1256e00e8d84929b00745464945803a49b243dc01d10f524ee00e8d62926700745ea4929803a331222fc01d08bd23de00e88f682c300740b04923803a34521c7c01d071d242600e8cf8870300741c048dd803a31e232fc01d0cbd160600e858091b3007463b4003803a000a19dc01d06750bc600e82f090c700744314615803a1852428c01d10a107de00e81f6839700740e548d7803a490a466c01d2a8922d600e8c3a912f00747f44855803a326a3cfc01d12b91e1600e9534802b007400a44cf803a133a3a2c01d28a1189e00e86268b3700742cd4175803a05d2315c01d245517e600e8aa48b6b007491144bb803a12ea2d3c01d155d15b600e92108ac700744eb450f803a4752248c01d2389121e00e8486891f007479c4461803a46c21fac01d23590fbe00e919687d30074827434b803a45d2183c01d22a10a4e00e90fc83b3007489c4171803a44d20b6c01d21f502a600e90f88113007486a4073803a4332038c01d211901be00e908880db00748b24031803a00c2029c01d0111014600e895a809f013c2878cf4809f02a4753404d9b124242021d0cb0b9a4312011c1bb1d35008635488b4803b00740368073091e1e4c68c801c803f1694619401d803e007402180210046014c02789ff0e52013421c89ff12461adc3b5890310de273c9998976809f1e24011c9cf00de01b4028804f00e201cc4f5879526961dfc3a289e30046190481d8f11218e0d2c4a2405392c21e241f489fe808727d4010c01d003e1e1c010402388ee25da010c8cd0b4e16fa00fc01f0f221e4c4f5401f803a007c029802100461e4432091fd120221e449994fb1289008e32091fd120622dcaf588d911fe46d40218315000a1e44484898912ee008c1fa83ef16fe266c2d889b92bc6564cae5817102da07641834053803a007c3c982930c3a1e142d985b513ea27ac3208ff4803f007c02942938f2227fa029c79112ed008e38a8988803f1e4c00e801f052617843c8802308c215b42e18053009e12ac9df89e288c3014c027899b0b6212ac9df89a88527007c3c8899b003a007c3c8802313fe00742d88791131227d49a888ff236a230c4dc4023a69616d44c8401f803e1e444f5401f803e00863c889f4803f00743c58cb50f2227fc00e87910bd2007c0c183e912c1007e026804f1a4d007600e878b0f3e25dc00e801f00424d2c029804d004637b46f884770f12260c1f889da80470134029804f08c206bc0dd89c30782494a010c053009a013c4d2894d131e1184097893a803f0074029804d003e24a4149401f8f3e007400f8053009e14dc296899a803f273c9a58053009a24a4149853d11ba277200ec79f004625dc029804d009e27fc230801d1312126c00f8563009a014c0278461087e28ac2fc89f513864d440d48896803f26244ff89cf09221cd44a2401d809a014c027897713fe118400f801d0042) (ReplayFast.packedGroup 6 0x31c401a8211194a022464380670c0217fc6538419000e328c18e83f7192a13fca3240078422329465384190126310c0038ca718ba31a407a89812475024e6218c5d006a02246438211194a03640338d8f255653448e88c71192a329c27f85cd046610640498891111e1fdc4258c8d23e607cc2ea8ca3009231ec6578c7f03ba52a2108c211194e312c8c88da5005a13a48dd4211884e02246438067047631c41088249188631741498157192a0c7465183d127de32aa18ec23301aa012c207831d23e61bec27f87cf0a7204ec07894de863b18042ff840f0f410a4e6218053237e039c0ce4249806a00cc62e8c4f02a6039c02942118446020c03f823b18e2109c0448c870c0618048df81350272310c634802501e2041462e8211006a32544669079195e31fc20e8049017e4b5462a80910f2d08ee2138089190e019c301860102aa36e46c780eb044631a49da930318860094078810518ba00d41088c95119a41e46578c7f083a012405f8c5501960244896421198ba009411185ff042232bc1228d8d18f631fc18e87ef053e0a9c05e8c548423317401284ff189618042ff841d0baa22ec45e88570fe20fdc0f98ca318f6184429040e99886317206fd1d118d1022604480ed0dca2762049c53700ce52ac6c089291951022604480df012613fc6388ca5194e173420c80d71886329c638806718ba03a46548929111a52aa074c88d1b01024e0448c710126315409d8103035631a2049c0e9189e02246388093094e327c09d8103035a31a2074d4cf011203a409d4141a586328a074c0a50c15037e0448c71078a325465280670c0618040ac842901be32bc1248333052631540728045189e00cc04680e9026e533c0788c5d07f212fc2b340e98a2e32aa06fc15901ae019c3018601046e106c0748c7b0482014c06f80e518aa313c02280332826023419495630f2d03a611b8037065253a4a678c6918ba4f7c0f94089878a32540748ca708522154044823b195e1f541208c7f18f64c8c01b85ff02820ca40eb885c81d303a40aa83c5192a329403386030bfe106420f80db00a631fc1118249048201246578c7b0baa00dc45d8893109601ac3fc87b1019a08446278c55053e52ba20fc41902aa18042ff842b083e32bc65185d52a8e22ea328c415082107ce301831d03e517562ff8749046e107432844118c02132c1ef423b84760222194c51b1946012c0338141082243fa0a0c6010bfe13fc28d8ca308220fda07dc60107be20cc4a08409194a328c2fb851b27a9019e2ea8c71028231840a38c5d01f6053464a814f194e019c09e8c4b0c0217fca67832927fe13fc25f84eb1946538c65045d5878e32540a4814318ba310c63045ab832a313a2aec18918d1150e7388e17036e38322a0c9b71c4513de27b83ad07522ab227bca69075e2cd226ac4ab0a5e14d42aa840287fb1aa41fe446b88d604bc1f8873689a34aec8bc8cee89630e8c21f817326da1bd437586ef0dee4da2225c7570f190fe63ce94be87c706848c183f8862f12c41888710855f1714157407ba5e601ec4b583170f2200ec13b82af8d520f8c4d7407b80f61e444a7407b80f64d14391803b062e171434f8ae91af2164422583bd1c56043c9de8901055e1ca49cd84d4855f4d1401d83170f0e171434f8d7915d2164422583bd277a240c4048e2b18860f041df839b0d52262451f8a9f0a3e094415785bf01620e1a225d3450b8a1aa4364932d089605a43b58903120223fc4048881236a4dfc53384d1164e23548e6874517e1134643c87232736252426a835715dd112e393805116390c5e3c7854309ee00ec3aa8aa90e521c542a0855d09362b5c225859325ae0bfc1ab887525b61344087831722be5a8452e455d89ee150c55487871279150e97989a489ef4bcc4d2803b25e625ac063878f087617141f18aa9145a1ca427b838d247a05a41d692ea89ef1a6421d937d151e1dac66b88ff0dea448223cc26f02fe473a1a5c38d0ffa473a17bd6a3074e0bda10ac4f7042a1e1c1a58b670f1211e429e8b8a88f32e1c3038c3116a50d2e4e38215842a1e1c23c42158f0e2e2c1a584f708fe1e1c10a8d3916e10d2e3c385b70eee13dc3628b6716a608541a588ab186d13de3c58a0487f356ec1fc43e38b2a165c4be4215842a2d7a18ad4cf26463fac98d42158f1608545b88b7b0b2a10ec5c586c516a62ddc18a8b670e7e1e245c38005158a0d2c413889b115615cc2e981a9035a2d8c57e434b8d2a228c4858c072ba90c565bb8b530b2a2d3a10ac5a50f160d2c2db878716f62e2c5b38b770a7a085456283b507c6070c3c4848b170e181c09381b10e423c2ca67831488f31e245c343e38a7a175445488790aea2bf218acb7b16ee2d9c5c584ad09ee4dc432e82cf0ad221dc0b28afd025e0d74771421596f62ddc5b38b8b12be2d4c25685a50eba12fc18a8723024a50c49b882151a1e36941678afd0ad221dc097813d02ca3aa47718e091e0a07141af83ed06cd0d2e2d292870d1e1a0425696890d8a0ed49808789279647dc37e92e323850d062ae8052816b02d44e442e185c229f43c38a7a85c30b843c78a7a85c329c453b86a914f20b849a88903068229cca018a7a868329ec4c48a7485c31e4453d429b88f20b82101c7150e6a1d5456b83410895046e25c89bc818f150c101854325fa))) (q (ReplayFast.packedGroup 6 0x5a2a0ebc767171a0e4c52a40e79b1e039a0bccacd00362b0a0b0c39f07520b820aac1052919050667881411c7e0d247034141868e0d1470040898a660222089c3af07522d1a07ac72107ce552c27840e98e062562073c38b06224c0a071cce5114d037e6608a1e81b73bc47a781b7214d034e09a8139096e04147f740939aa625e2048c55319d9023615c91328117057c3d24089a05614cc77d8349210101de2188a4480c7018c02f854a80eb14749c7406b84f601d2033c6c90971001e00380931942109c03380db291231c2033c0070bca32aa003c00718c2019c6388cab00ee0224654857d00d6329c2ec81b1079e327a044c08b0112313a045d3d100ce31c400380f518c101de0338c71000e03a46304067812632840358ca7085232940038c61008e019c301860102c601dc63480f70116313c01980d3011e1e643cb87c90122315406e8053044602343d78c5d081a4fc44c08ca28123001c0da8c60811b1804301800718c201dc63480f70116313c0198047011e1e643fd8ca501a6024c650806b194e10a4033807f04461ebc071841b195d022e045819518b9022e03b8c69011a12fc045408d812632840358ca7033232a4214807709fa4b74574858d246a178c655408b800e318402380670c0603dc01a860107f2024462a808b2a3901de089806b194e024c650807709c632a4044c453194901de0498ca100d6329c0b184291956178c2b5406b800e31840358c7100ee03cc07b855d18b901de0358c710282329420c800718c2011c301860101be01dc62e808918d2058462a8cab02aa039c4448797011a044a0aac5c702a905860358c710112179c6344155831a32a2044c00718c206dc1e08c9e80ef01dc0a0841900ce171c6558089111217a4a554141806a00cc2d58c5c8227062c62740e780ce52ac6c085dd195101ae65284190b9a044c62e800718c203cc01a806b01be48ec25f80931942001c630884f01ce54cc6514113994a001c63081a918d20644654818f08a6313a06fc0931942001c06f8c6081f721e443640e78c0217fc28283f681bf13fc28281408127024c06f8ca70ca2317408980df194e1804049841507be131c654865118ba065c06d8c7081bf024c30080e718ba03ec652815518e203ac06f83df099a2a8c65440df81f63294216815518e2058c07580530446039c62e84170816037c6578ca30ff605849a187f1192a07cc63d415581f6036c65240fb8c02024c2278c4f01ce317441984cd195203ec0cc8c7081f71804049844f189e039c62e8833099a32a40038c61032603a60d48c6881cf024c300815f01ce32bc20b83df097e1eec08940e782be024c01c8601086203a41ef84bf01f632941f48c8701ce32540aa912718e105560038c61008e019c06a86fb0b3206a4654819118d1039e07d8ca502be1e7c2f580e7195211546274113994a03ee227844d189e066c65440e982be180c03484130816329465183e9190e036c63880df01d61fec9a187f118f607c413d85aa81b7001c63081a9035e31a49768c54812700e40038c6110a621343ff809318e2036c2048069082a104c20b8ca7194a32bc0748c5d01c6038407ac1af18a903a60038c61008e180c30080f30f2e06bc045955d18a9038e0038c610c0617fc0af8785148a32546228c7e81b7024c6388847007201ae0038c61008e019c0d481af036231a462a8c9f28e6321c06a806b044e08d41168c7f195e368463d4093909a00e404980db194e132c0448c5c81b703a465280db01c6113c62740db81d232940b188530ffe037c04984bf109a215c01c85ff01b6328c5108cab09fe178c2b040db908e214c0038c61008e019c2ff84230506088c03580cd01b23154643833301b611841208caf18fe32540eb8c7a81d3058c04984bf085a449a06fc00718c217fc20a8413082e102c6538ca5195e328c0b180eb1b1a05849a18c7f192a089463d4093908e1f4c0038c61012605e462e4093909a00e4044c00718c2011c3018601032a06246278c69011e03dc3cb4077832e32a2003c0e900ee363c63480f5000e328403385ff276a13fc04488591442328c28d8ca709964f94328408980ee363c63480f5000e328401c86030c0220643288ca70a3603ec65184cd009632a43cc808f0332313a03bcc71011201dc6218c5d000e328403384150996104440c884711161f4c2a594f709fe037a03bcc4318ba001c65085ff00ee329c20a84cb082232ac426884710ae1f4ca7b94df18d203c48e889ad09fe0f346514077988631740498ca50b8a001c650806702b210b48c893230a3603c46518113097e15aa003c211194a001c03b8c7101271734044c1dd194d01de0498c69188631740448c8702aa4c0c11d8caf00ee0a4c64a87f50c1a1f3c124423ba76a13fc0aa8089190e084465286010bfe08d420d86cb0c9e22ec42b8cab07ee345c6514007988608446528089190e17fc0038155260608ec42d87f5052632bc11a841b0d96193a149cc5d00ee325411981f30c1a31ea11dc007260605540498c69188631743e7823b195e01dc64a860d0493536c63d4077a8be183403b423b911e1f3c00393b509fe024c6348c4318ba00d40448c870422329406c8067046a106c1948ca7256652ac2f98ca8800f0224643806718e2001c3f59584800f001c0eec9871955001e4248c4318ba) (q (ReplayFast.packedGroup 6 0x162c9e884e903ea195c03f884107960ee44b68bf90c42185a0fac29517ea07d402944e981525692243c6812a5e06040be85f8839f115c36485b1090e073c2fb916f0a59121e2d884570b4254bc2fa85b109662c8c2968c731299115e36485a1085d075e0eb8b92885f16c4a2c8d8f29a219d48df4321824a4ba419084f481d710bc0758052884337c42e68df6881733a47cb43d7a0f61dfc8394399842a0b821c2c305073e1284b56944309425aaa1b6c6ad25f10cf6add8604804725d45de80231b250abe36287a684eb06cc0d68d82840741846e181b31f1d003600681af174107c67a48dcd03563e720bccc4329f20c52066c655225d03260648fd1019a369a063c18d073100ee2948f8e80734bcc0f8803b0ed200e410180c70f1e2c4a063c203007200ec0f880c727361e3c91e8a4f02f1080e01c803b03e239fc01c82030075031e0f8878f00761da401c80c7163639fa063c03b0f1e00e406380f9247a00e401d8005040719c4a0182af12f1031ea01803b0f1e1da401c80c715f22c9410192f316b5080e3948203252d031e01d878f000a031c4bb859904e9031e063803a84eb00e401d87691a8a11fc13a89032d4d09d601d86a90ed200e422b84371605075e1eb8b4a818f16544d8403ba5e6031c13a87870072500c4d2847f007628cc69c8a42807700ec3c3940315d216440eb836d16c22b444bc825306060e4c19e436d807200ec3c389a504ea500c4d484e884eb1e1c01c92f30f1e2f9ca018791134a239c60e41d78f1e1e1c0eb803b25e62cba0ebc787007600e43c892f304ee500c13a89a903ae2d8213ac787007613a20ebc0c7000a1e1c01c879104ee26a451983cd1631033e1cf8bda80f729349414039a80600e403d80cf074e0db2067d2f30f1e2aa403d8791055e19a203dc07b0f1e1e443c38b8d018e2954129866918421654554847f018e295434b848b17721aac88589c30bae09f45f585ad215900e63c3807b0f1e2aa43c886690072308406380cf000a2fac5dc86ab1385053e44a9288819f10ec5c68a550ece075ca208007107652ec3558bb880731e3c55486a90f2219a434a847f070a2c1c2f9843b23c24b642ca8589113a219c01c8417256a27b422e856f0b9e4cac45180a50dea033c0a789ab13aa0b4c11a824f04ea4ea47cd890c870b1e3c55487910cd211fc354836d018e28fc95b890311fe241445188fb0f5226aca20851f0ece001456c89770b9e264c1c28c130bfe5ae45ce43858e821b0c4858b9c86df3d647a986cb1e750db603d8b6e867b10ec20542ab95ee3cbc1558d828667283c7e8416d8d32444209fc13f0c0501d693580e123be030200ac96f0f261e3c3c4816d002a000c1998e2b00ea0ccca3d8789002a1e4c0b680030db61b5419e862b0afe4b7a19ec7930f1205b42e043338f1200543c9816d00061b6c36f878f061200f41de836d22e24cb4989826f2c7e0c2403a85af067a05ec18ec519006109b60c4856482db1e24184816d237245c418e80150ec24d148df86d50dbe1b6c3c983bd15a601e4a1e95a9292a14b452585be82db1b9413683c106121a0c131872302da09b4134878f070a1d04137879320aa068c0ce8591021e0494393846d0e4609dc199836f162e2a4c5188bdf172a23bc5f64333956a31245298c3d176e23bc5a2426d863a4cb48df8269066609b413781d90d1e00543058487030605ec018842100a603ac2df852d07a24ba43c792350b5e19e2305d32d06123ebc0c48e610486457a28cc3e526cd0dbe9cd894a863b0dbc0908e2a80eb04942d74015885a0c24305915f02ca0cf41218053090e1c8c3b0801529fe15a403a85190c4e1a3c137826d0c6e0c74018817b265918de1f283da8c4f0c24882915e8c231a3c137826d03ed182e0af81250f75180e023803524e11806ab3958a8be710ec2ca847f2c3227b22f8c5c7099225f22f5cab9016e2eea2f1c2732901177657b8f3a8bab4f44163423d80fe08f22d5c25f053219fc4a3458d97de098c0c583c1239d159e741831b21350ca601983288acb0644001455d95ba2ca41ae8c1e83db07b45354533aad613b46cb45219b1e310c0d3451da39e4cb40ef451bac3e3e92286d205186913a637f89788127024c2cb84d399fa2e02265c4d30112533c3c982ed07920efc3c485c1099613dc51a44cb85f2057c44b82fb00e21e4c26980890f121b742e086d709960bd41d0928b085224d2269c4cb0f26057c03882f905f60bb417a83c9077e1b5c3c486dd0ac209dc0af88970506134c345868f09d2145428685bf099e4a2c2c544e9933629842cf911689a710c4214815f0506134c621898d2d15134e0af85150a1a16fc92b875f0dc6060400e95c4899706441e48c43077e045a044c5570aaa01c2027c04f0aca172c044404380863eda1cad33b0729129e8f281a288c33bd46eb81af1f59107e1dd84530827338c67d81af1a1110463a18d9e8817480c41f938087f318f4a90863687d346ac114908487bf1d6447043cf8d7e2bca1e6c39f1b8d0e061d38d6a83bb1c840ee40f5810e03d21a3c8b509a50d1620788fc86671a342f843178ec20c5a194c0d118a10c761c2838085270094290424982fe00c211dc19d0c92069a116c1830b7d089660d8b870fba2eca108ca1b15fa0e4c55d41f395fa0e8c53641f18c4e01ea0eec3e70cbe) (ReplayFast.packedGroup 6 0xd1487441b99b5a09d478e8dad04ea06e46cc453984a2314c4fd446b8f5e48f43d287a708d61d5a01fc78b0a7200fc39e873f0e120ecc425884725b6445c99c86670fd514e63d689e90b5a279401f873d0e7e1c243bb853d0a722ce458a894525b62c9c3f68a648eef1c24b18873f0eee1de4865838b26723c4c0d881bb1fae51e46fb49e98e121f3a4f2c73f0c0e1eb49d748af830615623d6c7770f1200fc39f87090ef24b6c99c812f1dfa0ea43d287f50c0e14f478946678cce1eb23f6c6990fd91f3e1d992ee8e4f276494d8390807f1cfc384888b07664bbc34f88af0dfe1c5c4b5803f0f121eba01fc73d0e7e1f3c45e888b0e4e190435386972b22555c9dc803f114d22be39f870907664bbc34f873d0f9e22f44459345114e1e2445787ae8c331c44a4592c90c31278e0e481cd03ba197c488805293bb02b463249db8b7e17e22b4d4a3034d130635d869b0e425a2c635943d2b521302235c20d0d6611aa28ec00b02f305e4676426faa22562c8e7838b0d1209bc18889f889db06540cb84db925e24d20adc1cd02b503fe07f87c882b707440ad437d8c22473a0e9d0611eae420c3308d4082b7533c0ca8189032e0f04960815b0ad2074c16b856109da136c092837d0b8224d21bec56106fa181c1e487890eba522c30c80f50c26520428e92c9004e24ac38880bd1a021ddc5de42b58b52069a034c06906360ad42a38a26828f051c01a8cdc93b309a497349d783a206824e7c301205127261ff93be93871e34182923c86df0cdc08886cb06de270c6ca81b707b1270e0dd81b91d390dbe08883370d9636cc1b741f58792273a01cc03903e9134e01c84d2812700e4049455d807215724dac03929c117ae01c85ea87fb00e41fe40df8072037a11dc039047507ce01c81f2842300e410849b3807234c2112c039044926c601c8dd8935f00e46b749ad80722d5a4d4c0391601269601c8d52932700e467e498d80724e924c4c0391a49261e01c8b4c930b00e469949818072347a4bfc039181d25f601c8a5892ef00e467049758072330a4b8c03916811fce01c87f292d700e466a49618072331a0edc03903b5257e01c8b8092b300e451b47cb80721f2a4a7c0391789252e01c8bd28faf00e43eb482d807220b24a3c0391439143601c850c8c9300e432447c180721f0226fc03909bd208601c8820928700e49d1465b8072196a4a0c039246924fe01c9262927b00e49304931807248ca496c03913dd24a601c89f2924300e4496491d807224c23cac0390f29244e01c89fc921f00e448e490d8072279247ec039124123ce01c894291cf00e449f48e180722cea46ac03915f9233601c8b28917b00e458f48bb80722a8245ac039156122a601c8a5e914f00e454d48a180722d4a44bc039172d225601c8ac8912700e4529488d80722eda445c0391805222601c8b8a90eb00e461648678072303242fc03916cd217601c8ac490b700e460f485980722dc242bc03917e5215601c8c1490a700e4576485180722fb2426c0391525212e01c8b32909300e457248478072309a41fc039186920ce01c8a6c905f00e4584481980722d223ffc03916f51ff601c8bf68ff700e461e47f980722d123fac03915691fc601c8c488fdf00e45d347eb80722aaa3eec03917591f5601c8a848fa700e455c47cf80722ff23e4c03918091eee01c8b8e8f6300e462047af80722ffa3d3c03917651e9601c8ab28f4300e45dd479f8072311a3ccc03914ad1e4601c89128f1f00e4487478d80722e1a3c3c039173d1e1601c8c228eb700e460d4757807230e239bc03913d11c6e01c8aba8e3300e457a46ff80722b5237dc03915b91bbe01c8a128dab00e450346a38072290234fc03914711a2e01c8a248cff00e452446758072287a339c03914a119c601c8be88cdb00e458b466380722f9232ec03917bd194601c8bc28c9f00e4518463780722d7a2c0c0391729111601c89848887343467f81a91a090346068923880e701cca8885810722110c2228627862200c2305c0392ce9156e01c8cd90086156c41046098302218a302c41b083a30fa301cba30afa33622fcc65327a21c6c00b45f790be23cc1e545f5831e285a2f9d52f03f6214203bc16300ed127e01c849e8bbb00e456280390ece176400d8aba8bb300e456745d780722b1401c8cca83db07b4acb45af8dae1b7482645ad8072286a2c5c723024a01bc27d4589807230f45608b588af710dc6bb45658aca15ec69182791a2515ee140827d1fcd15967fc904b04f634d22adc3ad0421156601c85ae8a5305fc95340ff807204bc5a440c581fe0312290c1891a1d147e2e08fd08a3743ac3bf90c28a335a644b0430787ea4b440c1857b060d0aae15585dc801b00347518d9b03763e52264c3dd085d00e63c88038870b1d5c1c2443d8a363e4a217c42f087a3ef42648e2489fb08fc94d838689d307e43048703282d133638c92ae898f0e9c0b9867288bf176422f4487876207ba146c28d12fd086609c813b010600b4015821907f1115e2908af082eb01bc0ba8123023a0d06390803100de0f942798ffd068110be21e84c7099a38a20fad3a5188d073e2d081cf0f2610ba0e7c7910b4216c4af481cf01221e4c69841cf8b62115caba85a12bd2462c2b68091039e07442fe85590ab61e2c36484fd0d0e1a3c3408181090e))))) (q (q (q (ReplayFast.packedGroup 6 0xf241e286dd0dc21b5c6da8125262a0cd438681e1063a4a2c2d7819c822b38ac1dc4107876200e2046c08d11250396506809dab2e0c6c05340698636027403485450a7e1eda04ec035055a48da046c7770ecd01ae120828c80b33b041538d7080af4a6c2fc40558d66515a024cef1214e06c47d4400180921d9402482c1053e02349e881e30002016469d805520c2350424090a680ab078c02482c100ae0154981809c80ab078c621804905820af414f805701ca14dc04693d1000200b401580250206041408380bf2a3a0e4403f80e1043a253419993cb0e82282401d85cd009a0e84686805518c600742f1405781ca14dc024808d27a2078c02b80592556055c954946518861d94016802b004a041415e82c1290602fca8e839127961d040709193129a0cccaa9806b141200ec2e689251a1a3ca43de8cd880d732e48308d411eae3edc021829300d60dc480140e581ca012404693d103c6000402c804b0eca0a7c0d2811520da35340e994552011074e0f1804b00b2000402493d1011a03943b2829f034a04548368d4d290209cc40741a5a0ce351c407827304f6520480240e5809202349e881e300961c8c3b2829f01ca32f46d290e081cb078c0008059022a41b46a684812169027615c83ca809301240f180c301820094a31405b8d920392024c04b009240cc9e88d1d00b60694a8e8029013a0f2416494271afe31cc818844f207106960248f7f00b640b40d2804927a2347414f800100b24a3c808880f04fa408a0d2c1ad1e65016e02482bb20224f4468e81e300b63ccc946807d237d016e14f805926f209f4024902280ab015402b805b1a1a3e3c92a87b31ee1056e37d85951091050695b93ad1551032e1e484cb0a81028605080ca8217074c85340a183a2158405081d10f2a07340b181dc8143032c3c480a0819707449ea40a189fa181c3ae83c102b607441e483c7010e10c42148423257e032c0c68503262a1c8428189632a3e343c08580a10c22445a050d23d0132061c666821d06f2028416181410a46340415b88528197181c27e92bf084610a42188409010e12fc3ae83c102b607441e483c705321c0438384d7095a237473381a50baa1b140654299878213f42148607257e108c2168431010e0f242a781990b4a139418b84f1225e0a6468086050f190c5e01f831706f918163ad8173161517564b185bb0f05032e91e87db297a087c68085ef16da04440a08da901962af22a7c15b09fa10a44ce44fd83a21582186c85f0d3e0e4c37f4147828e3b2a14cc2c712560c342ea829926ce009ca8e44cd8f6220643e993610f75129e3e5867e83b7076c13b44a385ca097c35088e3053207e40bac1ff0b5202b4055817488af1a3c65b436b839207340294349876e4a5407481912b190d0e6ce84a3199d0d062d28bc885fb2f8c0c6969883971a8493d8d870b524a4c48880f507ca072c018817f210d0b6648a836a8547208407c8210850f1ddc449425992b219a212ac3c91a21080e24c873309990796776877f1de1071e24e8f51068506a66d788e4822706a42c883f5022605462ca885a822706a42c883f510b606a42c886690f16047c08981d10d2a361c2cb892d12521fd43fc87f10ce21ab416c94f10e6a240c48088ff120a20948da87e102a205a4a1281a3034202ac05681230d420d020a8c43b0aee110437a84a913aa0a8c12c8255037e1e5c3f281508353047c16987f50ff20ea40e386690f1612440d487f110b605a439a8d0a838f1b242e281c710b647fc1d98794838f11fc34a81c7076644040b491a51136219446f80a517dd071e2e2849e835307444b98d6082a3071c095814d03820a9c1a94147854e35ea08fc893001f003c16a87f4801f1814364800f01cb25cc3ca400f8c0a044c364800f023e06a40a383c501ca52f425340e584e62a5c07287670eee4c4c0a893d3001a0c640ea40e584e62a5c3df81170cf2039417e824117c20754140818f0825039607680e5083d07567b78eb7035e36aa0a3c1a9023e003c302811304e60f2c0a394bd0aca07543bb832d0ecd07561e58243297a4c4c19682048353181436481d10f29047e1e083bf023d054662191bf0341047e30283b90d2e0ef408f8c431c561d9c0ea81eb0ff21fd43f8825108ae1db405282871205047e30286c90f2a17141de800f023e3e0c750814309fa17942f08f8b1f1a10640a894bd00c21fe409783490a9e3dd4447943d102a3daa0a8c143008e0794683803305023daca1e8f75197645fa08fc4fd077a181436487950bca17844148151023e3b540d7929b1b79054630286c90f2a17840a88ed7035206bc79f929b1b7d054630286c90f2a171406b81c70fd248bc08986970a9e1fe4097873b1d9e24b449487f124521312007c605022609cc36482030f5a1e542f285e10bd20ef41df85c520a2414c81f800f1f0a035c0a881c70fd248bc2a784ff02763b4409787f884071b2440241478d92080c4e081b91f0e36ec3ca85e50bc2310c8e880450b8a416c82e95731c9613fca078146900b412c54b83c922663e846e894fd035646fc7a64113974a044c55b47ad877e415a3bbc3931111181644687f505aa1e2c3348697147a234440286048ccf00fc90a963f0b75181640383a90ff100463908010898319542604345934a25e2193d2ab18124aa213ac3270c0a) (q (ReplayFast.packedGroup 6 0x1362e2923d060a0e7c1b987af025e25c429e804d00721d6c02781690f4e122c23785a5062a3c2c77b80a1059e0ed4060862e809f0c14097873b009e142405187a504ae2eac05b87a681470fac1cf86c5014619cc0b78839104a2de43d3820707e235cc3ab40a3873e04bc5cc8e330162081c0e087df16f1013e1cf812f10fe221c47d87e310564584575816f03822de43d2824f0ce602c410382e509b901361cf84a1098605cc3a340259f5237540d990a680331cfc3c186890cfa17e49e58019004a013459e91790326161a026c0ed0aae15541e58295048602b402940258bf2006439f87830d124f2c3c5804d0bee4cd40129171222e556438183cb191e505a012c78b009a45cc4b28277009e14642fc80190e7e009404a93cb030e1e8c0818954809f17e40c98018809b1e2c2fc801904ee0094abd9405032626f2012c095096e054a00cc73f0f061b142fc93cb0f16086c00c83c505e64ab40718029004e056413b80a30e1e4bbc027815f0b7209dc0128191026a457c25c804c82bf1e2c13b873f0bf24f2c312815f032226f2027c73f0f061b149e580192532086c1e280a30e1e4bbc3c580e30052009c0ac82770bf20bcc95689650a22057c0c8804f03e6266a0afd15f01f9028e9e5873f0f06086c00c80e30052009c0ac85f90146084c29a878b0bf200940bf818118861564b3c40a38f1609dc39f80a3030215620acc2ef0e7e1d7425580ed2af645e4201842506f21c8c9c7832b19bd054e38784b325de061a076c5570aaa02a2071d3cb0bf21cfc3c186c504360f1417992ad00321a1c33e898303f2076407185f701da05640af85570512184c38192ef01fb03942ee40ed83b20bbc17980a90506495c4b4853481c7076417983c50e7e1e0c33e85f927961e2c297957b020645048bc803107f644fc05483752526054c381827725de013666c804d0bba0c6c38e40cb807e4a8205dc0fd001655aa051c06d079226f429580ed2281022612886ee80db0efc04486e500da1e4c13b80a30ed20bd417682fb07922cfc05d91e9068e132c2df89bc8177022417682fb077e2cfc036879305ea0f242ac88af030a5694065819c81131b94036879304ee028c3b482f505da0bec1df83c90112195c8f280bb0c9208ec2658a61024d02ee17680a30ed2298404486e500da1e4c13b83a10b5e1b7436b83c505ea0bb41df83c9133615640c8857f0d223774a1a80e30bb902261df83c90bf21b94036879304ee0bd417d83c9034a15644a086bd23d202240d184cb0dba02ea0d2c06d0f260bd417682fb077e0f243af86d70dba3484945823b0197310c08b40c98ab2248a051c06d05da0efc1e487890f2609dc4a780a30ab2332402b89a28177204494540a38dba0bd436b82fb0ebe4a2c1df82ed079202ec051819c81771b7417d82ed0ebe030436b806d077e1e2413b894f079202ec3488cf70afe268a05dc18103061b7417a86e10dca0f1403682770f120bb41e481e704e250d4410802f0c0656fc30b40a398860952044c2f50792472c0e24071a97a068a036c3bf01960224051806d0f2601c406493bb071602ea064c3bf01921b5c1e48b7d0f26028c3c482f505f616fc3af85a51af9032603681a50e1501c603681a50e160efc3c986e1079251ec03680a301961e2404482f505da0bec03881a3297a194c2928433067e54a42df40718b4a276a036c0a3034a0f24038806d02a61b840ce876f201901b603882f905f6032403680a3077e0bb41e486330339032606583c914dd02ee1df83c9034a1c2ca3d80cb0f12022417a82ed0519028e17682fb255a0f1405d8793077e032c3c48089034a0bd417683c928f6028c0c185a50192180c1d2812681930efc37083c928f61e2417a82ed0cd2252c21e80c90a4a13dca7e40c9852606cc6ea40a3877e1b8436b83c916fa51ec05d879301961e2404481a505ea0bb405185bf0192087c989817b02fe4f4c01891f929320fec5438071024613dc118421f92960a6450640a38f261e242df83bf0dc21b5c1e48b7d28f602ec0d282f505f20e84051869103be403205dc7890dca0f2406580890f26069417a82ed077e087c11480bb0322049c1d28ba281771e4c05d827b928a16fa114c3bf0196022437080fd0f26048c038843307c209649898248843f02ec2df857d05ea0bec100c3c910e102ee06580890956069417a82ed05f20efc1e4852d0a561bf4382874129de087c05d86d70dc216bc13a8c43262e16940049317129a12fc100819314fe5674307823109ee1c740268cd9063608a41b342318012432c85390831f6e0fa40348e7084034aec0c8925883c3175c38c41c591ea068a065c3bf05f206940f0878912ba12fc17a82ed05f60f24aac932328f61b840659313128a2cfc9e987510b7a132c11880c9012e029c1dd800d07a6283420d820081971e2412c82ed05f6030499183c905f255642658097077e1b84a3d878905ea0bb4530811707760034065864329fa05a418d841b046e023441082a304222afc493854d038a0d9a0f0c78904f601c409181e1077e0f2403883c52672059a0f0c1e10b4a16a40d285bd0dca0bb41df83c905ea0a3214cc94b0ca632b419d42938086252c853428d8ab6252c1ce427b810a0bec0ee420186360d9c1008237160907861e487890f26000a0e9c1b30841069617a82f905f6) (ReplayFast.packedGroup 6 0x34e08e801d001601641d99313079200fc3c185f90d1205fc0c8911700620f9488f40bb80b20f241d9878b003a09dc06985f9032202ec08d95c481a7016462183b3053e0f243c5877b016647940c18191128219e2059c761239e045c3418d2080b300740ee80b307664c4c06982d50f160a7c0e68b3f00b24f2c46b80cb044206340f340598766077414f81cd167e039c989801d01a60b543c581ef00b2154495c808709260dba02cc01d01a60b540ee81ef07660a7c0e68b3f01ce02cc2d683c705560ea45b681b500b107be1d9829f039a2cfc05993130f16060c0c681e50442079e25382cc83cb060c02685ba81670ecc3c5829f0f9e44040c49479031602cc673818d23fe0b344a0800b23b907761d981dd03ca00fc3c18689064e0f2a0f2c1dd0ec20f2c293870325560e2a0eec1dd022e034c3c5803f02fe060c0bd9313079607943bd829f003a16ec02889f90e16210411092a509260eec36584d90c8606c40d982a51ad1079608493cb003a0f2c3858841254a124c53141dd853e1e2c01f8b3f18320716028866681a70ecc06941b98356370a069c1c501a627040dc92ab0795034e0e2829f01a64a6c32c40d38e4e0304381807d01a5071614f81c501ba2cfa0e2c78b007e00740ee81c50016039c088817f02f606340c4931323ba13d40378031222e0f44344956d0f0507760c182fd267204420e2c1c501ce04420e2c78b1b1e06344a08dc11db206ec82f41a588ee119a0c3c37305450616123823c814708dc051416d8d2a0db20b1c267079d057e25a89c882b30edc1574153810a07720a0c3af1ba5042601f9214820f00045df410388761adc3b888ff236a15bc37a86f102d9038e14593e0814710741b4404da626507413783ff0099013e98983d122f209bc026c17b049100e62728da4803b00e43ad80a30f1a013c43a87c3003a0e6c01c875b113a2c1c3cf889f241e028c3c68173247a0ed446487a4803b028c3c6801d073e48f200ec0a3009e21d401c804d121a1cdc00e80e3020e429c08187a705be145c28983c703860f240f283d7044a4284851904b0466050c206829a820f028c3c680390eb60dec3cf4103803a038c08185df009e21d43d3846f2145040e02690a70a2e53f2071c0e3003a028c0278875007201343d381070212040c9e889b90136068a084c04f0915041e3d3853700721d6c051878d02e6013c43a85912756476445291068207266c28b8513077619e42e5925081c700740b1804f07920f1c0e180390eb6028c3c68173155221d40268737039a220c33187a705be08942aa87a500a648f407181ef058e26c411c942e81c7179c9e88f3b1ea63d14681847506c231b200ec0390eb6013c3ca87a7087e2aa4051878d10ea243439b801d0a92151c071827301da1e9412b8225016e1ae42e6880b15b503b65cc82e527a216aa071c0a30f1a013c43a80390eb619cc1e6923c803b013402787950e7e1d7401c875b01461e340b988751eaa1e8c071923d136612ac00e81ef079a19ca00ed28d0136007460c40e38f4e028c3c687a5253659fa051c04d01460ecc91e93130f4e038c1c691cf04de1e9411089d91aca1d5a071c0a3247a013439f83b300a2214c18087a7009e21d401c875b02d205fc245846f0b2a23e444d889923b221bc41288a526661e94362838904d247dc5548d91253a081c39783510ba606c428d40a3809e21d401c875b0f3e316c583889d0146038c1c640a381461e7a071c16911f1028e027887518b61e94583921326661e9a027c78b0f3e2aa44c6923d0f161e7c0278141120221e441288ff1552176c01c875b009a028c3d28107268a4a541c6931310a61c0c17f87090e1e04240bf8b630aea00c409485370a62272490b87572b96198a051c78b0f3e2aa439480390eb60134051885326de5a8433140a38f161e7c0278141120221e4412890310de2aa401c875b009a0d7418094fb07562b7c31f8757040e4e541f58b690f4d013e3c58c5b0f3d00e6027879f0146060c02680e30f4e16c443a804f0f3e00e494e80730dc610d4237923d0e6a0b141d887a48073013c01c40e3809e1e7c02684b30f4e1ad491e81cf0e6a0eb4894887512062404437882501c6163c3478687091611bc7b0925d2666431405881b50f4a0efc1d882cb1386325a071c04f0f3e060c051c98d1551013e026878b10ea1cfc2db93010f4a12cc3d380b72d12122c2378884809b48f4027879f0f1621d4051878d009a2aa2051c04f0f3e1e2c43a87af01464d1455489af10a615d4474920110fa130c3ad40a388d61e941d4804f0f3e1ebc09786c10f4a00fc3c587a7043202dc0518d7b0053030c3b2802907f1028e3bf85bb253a35c494d8072809f0eb43d78aa9009e214c5ed882512020502027c04f15524d144c6404f955226341d687af025e1cec3d29393120220945ed8853009e1be41a7835701c5013e3d78aa90f4a03b43ab898d075a1cec9c98901104a2f6c429812f11024d6c33180a30d6e17442858537135e0fac02791c70c79013e3d7873b272624143f083ad025e1a2402787a681db1cec9c98901104a240c45b86b7075a04bc106924f1f920d4c37c87490ba1038e3d78aa9025e1cec9a287a527262404440935b0e4a198a051cbdb10a604bc39d820706a60d5c8fd82ff268a3562027c0b71802070201cc0391551))) (q (ReplayFast.packedGroup 6 0xf442cf9484847b53e40014227a552072e19d83bd146900f6089811b007905d61de8332807b2514131811305ce04b4060829300da361c8c885bf0b1a0cec50b8a0d029228d40c98383007a02740ad89d281f7044c3f88249025a03ec4a288190fa60ea413182e701821c641ae87a10bd605d40e5811b0b7d072e1de95a682eb098c173812d0182046c13d8de0825b077409640fb90a21c6440c835d0e5e1f4c0ba84910f4220fc4a480fb266505d640c87d30752214438c835d06021c5c49e87850936594c0fc93c70f921ec43a0823c825b079c1d8969682570c043378bdb22f615d2089c353048204b43fc81130c7e1cd4248885b0d5246bc0e58670822705d409687f906020d4c39a8695125a24a43548273075a1dac26289031202044c4518825053e449423e8483025608cc1ad949c82570eb439a8adf069e089c095949c825b0d4c0ba871706be2dfc1af82a106a609040ba812d0c7e12446c388cd06020eb435081cb26a625e41a88901127214a4412885715be1d04103863b09d247e2096c64b0c7e1ca438b86a90b8a09ccb5391af1202207c41288790e9e0d8418083ad27422b7c3378b630a9604b4448923b0fee28041924361839619b21afc3530e5205d43548241092215741ae91af0cda0d7c31f81ca86bf5a9c48188a31ada20ba150c1750e2e0d4c3548241092209cc1af855d06ca0d8c1ae88e711e62384b5386950bfe190448188b711462754af591250d9e0a8423e89d086bf2dfc320849111c221541d68b7f1aaa18fc0e5865c86a700fc0ba87f1048200fc40c8353007e12443c2863f0396214493987d30ec61e821a9c03f29f623c44518d6d0f4105d601f849f007e1c643b384910df605d41a991b71129090601f849e82eb00fc38c87290d52247449086fb0e3646bc2ec849f0d5244a44808879104a240c4518729235e0eb421d869502ea1be4250866f039618fc5bf8de306be09020e5c7212832072a1a9c695007e1bb437487170fae1bec38c815b08761c6c0bac6a90d42098c1d6912911fe46d42bb8169284a072c31f84c505a60a540ba8bee86a31c0c384944a8693216c2cb8670868f53742b4433f828624dc7ce433b92362d9219bc5990c6d067e9e8819e866b1c5c42e431da9fa05363a5831c8293310c2fa4143829a050c0a48eaf188638b2199cdcd0636357a197d0cf1bf206ec78b432ba14e3bc40dd8dd4863b51b475241ef83de0afa18bc1d5036606c46b3420981e614142e3891e801f228c36888090562200c1288a3b1196003c10482d918de1124460430f8b5a19d407c889285ff12b4a1888012a520d0428a84ce85f750c42d281250142118a17ccc43277d0906a2294a5224904260a981c5055a014c6358241021101be484806f023a259c27942f58bca16fa179c7850f321e843e985eb0d2e0b5429c401da546007201fc6c9007d0066364801880db01b400e401180220072178c4c10039071e0e3801c85df487c00e42ed93c60072173c9dd00390b7e24e801c85a31b244ef40cd819a0072166c6c908bd005600a801c80eb01d400e415382a60072165cd4300390b26697801c82c7058c00e42c790f6007215ed1e700390aee6ab801c8573326400e42b7871e0072157ccbf00390ab632f801c85571f9c00e42a5984a0072151c77500390a6e21c801c8533487400e429398ca0072148c9bb00390a36364860a85172f0400e428985e20072141c6c915c109c63648a9684df1b2457f4255919e0072127c49700390936364955084934f3c00e42478d921882121c9cd003908f69fe801c847756a400e42399342007211bd373003908c636491028453543400e42258d9244fa10fc6550039086e36f801c84271b6c00e41ef8db200720f3c6bf0039079635d801c83bb1a7400e41c58d3600720dac2e7003905663c4801c82371e4c00e41098dce0072069c64f0d461b543cc86ad2d79032e3c4803e80b31c5c454405183a217e2026c7eb11f222ea01fc04d0c7e034c00e8059007e1fd43ea88a9021220ca01fc3b30f1600fc0e2404d81a60ecc3c58059007e0074065811b0b760144026411b803a016406980cb076611e4061878b0b6e060c540848b26720cda026c01d00b2034c06583b30f1616ec3fa804d0faa22d445488330c820426a7d88f1114635b2065c3b30f16042446b80cb02d2251c41993cb0fea1f5445a88a91176190438b93ab21a6254444c40d38766562c06985e70c59034e1d98479268a034cb1883b308f202ecac583890f16121c0ac82eb023653cc62180af23d208ec1f28348823758c4362826907660b440ac824d08f202ecac5818307121e2c00e85bb02be046c00585590cf1046e00e800b1281034e60c80be81770c3c313406b887e28f4a60857280b301641e283b3053e00fc00e806b0e46367c912800525ee01448b88db5097a2bfc1ea8683231d02ce409864280d701ac06980b300b20ecc23c878b115e02ea035c0d3016601641d9847926260a7c1e481a700d647a43e782ef05221c0c1978a9d2aa1034e1d9847901660ecc02c80bb02f60ecc98980310e420ecc059931300de007400583e509f102ee1e491011ab502ce02c83b307920a7c62180bb01a61dec08d81910165046e1d980590792046c8809399239d046e05d80d3003a002c4a28c4307660a7c3c581e50f1600fc2dd872109a1) (q (ReplayFast.packedGroup 6 0x41c2df8b42820f16b41d68798820b1fc41d687f881f703ec40c83a90fa503f61d38bfb176223fc37c9396810305dc08b4079830a0b0a015c0270b660b3401583f512bd00ae31f80270b6200ac03c939d19222c3203cc027059a240c4518d6d07ea075a015c6a9004e18fc2d880790e661dac4818901114621e4891802a80f318fc44b8d6d11a24424b53888a805735b4446402783a2073c3c5802b0ada009c08280c3142e07940c183b88057168403c856d004e02fc07085fd2a5e0204200807f0056480408d8485000a4a1c34080fd0e061c24a828217049903f62d080790ada009c05f80e102364f4407e82472b72183449a40fd8b4201e42b68027017e03842fe848502360014a97808108024f44015875f1832046c002878b05824f9c15a87430a6501e6082856d005616843af8a1703ca060c03c81370f160efc4b68155291a05742c280fd0e861c8438840fd820a041c50b818300f203f20aeca170306041c2ce80fdab8a07941de80fc82ab099c0f484572a3104de082810700f2285c2d092e303ca0efc22b859d026e15b401385a103f2415432b84850bf904de50b95c5108501e62d0952f0ada009c247810503ca0ef40fd8078820f15b4013807d017e07940838155026e1684a97856d004e123c0b2915e82ab15b4013807d017e041c50b818303ca04dc2af816501f904de1de8166820f285c0c181e50246063c090815d141a565c1df85dd0b560a1c1ae8210820b15b40158137212a01f42d080850bfa44f408d40fb875e0eb441940f5999a5852071c88d016e1fd2060c0051129027e2ac8941053a146a043c08711350266485889a810f1cf4360890a805f05cc00289310d8212ac3c5873f007e1aac21f875d0e42491c7f78a03088e30ac34a890b11364eac2bb815b094e1bd4060400b828a00a41048173000a10fc0358099005e00fc00583b501c61b14255873f0eba1c849238fef013e33bc8bc8403010e186204fca032852055404f40e38d8a12ac39f803f0eba1c840718fef19de280c0aa8105013f30a48fb40998f16082404c809e81830e4c020409f8d5610fc04f886b08ce0694146409f82e646d447d93ab178e251a04cc0b701f6054445a402f8e7e00fc98080990f464a6c26a802f29a22cf2017c73f26021e2c1f58c73005e37c423b828c813312ac3c5873f001614ac1f5802f1b260304061808119d500be05b80fb116a11dc320872b08c900a60a2800500d600fc303878b0b760264014840727c2101401780f480531cf436093cb26020ef41e082190052285cacb8a6b0f461d24a9083d281331e2c2dd803f013e1cf436093cb0c6a4d5498083c125721d9410c8099142d027e10481730f1616ec035875d020e087410783a3096202dc7ab86931b261df404f421d82e60ed47ab839f117a22e447041078f1616ec303803f028a001416483b5260247440838189031a4f62083c099020e12fc0f2928f27a24a3466692ed127601fc123884101e2047413a821d0c5220dc9a388da859301ac104878b0b76051401f875d041e4a6c1d184b1016e1a4c6f0877d0ef2231a124d327107a4e22107c8a7117222d2104c145000a01ac3c587ef112a1c5c41789890e5e0e7c4cf882311d62f74a7d95e5040e18fcae387dc836b05cc250872d060a0e14097839f06ee208c43f85068037160400d882e828b1e2c0a2806b036a09dc0359469128211dc355843f02e64eac44d889f23b221bc90788a5264e06942e9884d016206cc5cc864f29761bdc1bf41b584ee05cc2c0849b0b2615c48ec88a508fe49d20a2c03f068901ae42d806b028a1fea035c06b1119054635385ff02e61a5421d847f11f2226c43288a313aa52ec46f89ab0d9a095c12e8645101d01ae35385ff007e222442d81730d2a10ec25887f50d8a1e2c334815111f201ac44d82d310de5ae41da81a51a5a224a0a2c03f11121cf4360888d1216226c3e18bd6821712fc2cb834481ef06d44cc40eb92ee1fd206ed267142d036e2d284ad099e0c2c092952706260fba06cc2490fe903460d393d11419023e24f806c80ef0f1c00b4001802e00041e48199078e016c0854001802e07441e48023011e2c4406d881b20c2005c1e3908304663d5c011800101ba431427680d90a8631f450c841b115a01dc869408f81ee3bf40a28017079241847ab81c903a2008c96390bd081e03ac04793d10591023e01180010066023c068827d01b503ae111823501d6434a07bc017219e431419d80170792418406c85371eae3bf407b8023000207240e880dd219e150c1f985f1041253ac27a820f21790cee0ca84531a810c1e16f80c0859333fc0db8d40857701140008d9280eb084c03a42a795c61d4a150c9b70d090a7e1b782a284f70ec494d423d8b7a079619d8a34807b49ec01e412d82be170a01ec0cb007903ee3f580b70fdd03a610388550c7e08ea01ec113023600f4089812d01f603a48ff830707360b2435281e504790926999888c847b1cc413b87710492240c43793330479092613b87f5048321344fb87d4847b22344808879044f16044c4894881d300f40898249025a50f413182e701820a4c0368d870ab225042df90b70b1a052481e90711bf2089c2b382a7115100f60898945023600f42df876104c60b9c09680c1052602ac036858d029208f415d81930e061c2405d80e9142e) (ReplayFast.packedGroup 6 0xc0c1da83c701da1a8c4d6800721463e8c0d6804080871f0c04c800a803300641da804d0b6e12ccb4480c3053a012403e80eb00372f34450801b1119006614e806506ae01342db807d17c60bf4b2b93cb04ee4a6c00c83cb023e09bc13882250ad633a40e98042809b0204466808100d21aac03580650e7e13fc34a8083009a1ffc1cc93330b2a21bc43488ab11a2173c36694690145013634a81730962002c02686c10131021e46a84b11065020e03482150016212c04387c2810301a4035835d010208540a280050aba21243e1808700150206035835d00d2019434a8161013e00142ae88a90962217203fc39f025e3bda03ec5a502b216dc28e40798b2e1762039c4551b9101c614482aa80d32284104878680cf07b41e9406588fe0a32028c3b1003d013e58e96a88093056423f828d02b100e622181911a9d00de01b801f07620124a5e80391c5a029c0288d5e8073007c1de804900ca0ec4a5e8037077e00e41c38f8f037223b47a0819329a241c43e68d8b20d900e600f83bd009201941d894bd006e1d841b980670286013ca1281a1142e25cc01c80711e5100e611980d500e20aec377806904f22b2c7968039266a0812038ce5f0fa221141cb404f803e00dc1de8049076252f4032806702860dcc02780710dde09e4080943d00e606bc3578db680e7051c45440719d5e369c35780f31aea0e54a4082e2809f013c024406783e23e74a0a819329a2035484d90970b92362a032c01f076252f401b809d02ea019418d804f03e1019601b801f076252f404e8e2d00a306ac70b804fa37e01f432b4049803e0ef401b83bf076206740248995009e05d436380511caa398c64283191c8650f471c405186360c7c8238ff7190a50f480e404f803e00dc1d886ef1152069c2c8819d03060094065871902061bea024c037003e0efc1de8049154e0e1c072827d0ddd012601b819d04f6007a01bc3c1003f0034065808f001a007c065803700920f2c9558081268a4a6a024c01f24de00dc006801f01960f2c9558080806f003400f80250196363c1e38183031a06244b785e70b7e0cac8418e71065e008e18d815a801b007c01280cb12e6008c01b8479030605ec0e8811b262600c400683cb0bca1784955803d009252f49568c19000a0cb408f856501a501261dd89c10d9602cc096824b0cf20eec118844d08c1003601e801f006e4794989847902f600c408d81d10046009413780670092013c04183c50bc2003403882a702be1d9c11287490165013e024803703a2046c00f806704de479401187610e460c243a2916b044a0a9c1e280b3023e1d240064049803e060c03c8022806f008c02482e905ca4d1496d92c905d60f244b985c5003e00942f285e1078a013c4148051031e01cc03f891d00ca00dc69582810ddd01960c78d132002114c7ff4037845e00dc37782811a7e106469e4037806e01947d893591a79019601b80651f6a114c684407f90523e8485190a51dda34d48398ff901ae1064023803321ed01ce946807183aa0c7418c800c80a30b941758200809f008c0278048804725cc00f81d1004607948df8c4300fa00f44384023803e01fc94d401f803e008c4ad80508047007c0398023071a07440384073803e310c4eb4023803e00945de85e9022d007e065838d08f202bc5c280e70046007c03985be803f11e48e7868307161c0c05d932d2a22440400f83d12a99007e05780e7071a11e45c2802303920f248e7868f07160c4438787090176032c1ed80fb053e16fc2e0842b003d03ee8e7868f071a11e40578b8501ce008c1c5870f01760f6ca888709069620342f78199032e0f240888025152207240e680cb050628441e38331185e14c46d4814b1b8a2b9c2de87490652169433482a9151102be8e786890d060e2c188838d22021d84057819d297a045c09a807d251502be8e78c4313b2045a041c83527a60f2a040c22d03c901e606585c2804b009406580fa80cf4aac8df82710795013e62182e5079225cc8f44049a6260e349a282690bd201e2012d34504d20e6c09b838d262601e41e2804f009200941c6928f07364c4c09b811b00ce4d149e992db0e1205ec0bf803103b2032c0aa85e1020a02040a6800d054e14c40af83190e920fec11283171ee50206024802512b604dc08d8067188647a2012c39b26260e340bd817f006204dc024811b00ce4b6c02780cb268a05541348f0707f601e49e9928f02e20794012815718860ccc0d9925480f30f2c1aa8078809f0e6c027807f871a4d149374067a68a044a027c13704d20e6c02780810721013e0659201026e0e6c8e885c303c9012690081370736032c1c68049009e474411e404980fe032c09b839b24020e3401e8107009e47442de8083030a4d1496d804925920f14458404fa402019c0274083873604dc1c6928f079501fe1cd838d007a01fa03cc079079501fe04a8269015e56948e5807f26260b0a033c0cb0b7d013e96d838d01964d140278957020e019c946928f00fe4b245a14067a5b60e6c09b838d02f6032c9a2815504d20a6c0f2815d188604d4193808300ce4b2408c404f87364c4c09b9201071a05ec0bf92db1e0e013c38181d90326063c9e884fb1282268a0aec7c1075a271209bd201026d055638c83ad0e3504de1cd83c9268a032c0e8838d039a062c30085ab2902)))) (q (q (ReplayFast.packedGroup 6 0x1ac09d8897014a20ec48186f2814b166404581d105ca1644432886f1b9606bc2d580a5031e132422d413b82760e9c0b48111148e240c47f886f11f6050444a82030cee4a0a0a0c59901160744172859108e2372c2d181af0a0a16ac7e6818f05a210ba03dc859039e217c09788d480f305a403c85990b2e022c03d80cb10b2228417081cf086e217c3998167058901ee2cc808b0222050c0e780ff0cb601a44d388a9114e080c523867700f501a632d87590222095c03486ff112a1ccc0a08437058a47c447f845112f501a61d18d4b241e241c32d80688287165c0a188bb06b2233203cc11102c225e403c884d0c6e160418184b108a209220b3c471023505860888161039e0596073884d0bb218dc270865082c3022c19b884d0bb2265c2c041118b3600f40498111023604442cd802b23d9057e95b890310de168c4d441118116166cafa804d82220cdc2cc8960800f001c0264043800e010a020c007008100b6003802c8003001c000415d800e0bfa07fc00701fd056e00382f282b3001c17a405b800e016a08ac0070229055e00381e08193001c0644155800e0d020a8c0070999053e0038186829b001c136414b800e134a0a3c0070641024e0038092828b001c2084143800e26d209fc0070bd504ee00383fc8273001c4c34137800e260209ac00712f904b60038922824f001c4ba4119800e2982089c00712bd000e00380028223001c4a7410f800e2082083c00716e90416003893c8203001c48940fb800e1d0a07bc007077103ce00385c281db001c2de40eb800e16fa073c00710a1035e003881881ab001c3f840d3800e1f4a067c0070f91032e00387ba8187001c3d840bf800e1e8205dc0070f3102e600387848167001c38c40af83564972053c007002e000a051c0070b81027e3908cdb00de0474304409b82a6014a04cc01f077a38aa04ac007093d023e003850c8117001c24f80070116014412c408b800e19a44ac803d0cfe001c41f87eb10961fbc477884705e209da043c1e701ed02161ae872f041a2f72003c00702b1020e91b840a810322a416a86ee80fb04bc336403f815602b405f4007807e001a00bc60700fa005c2f085bc80ff0794a748652806b06440c784eb1269005e0508017077a01f43039323077e14dc03f849f00b64c1401a81a7011624d201ac0610b8a565c1c38a0d142e02540c788d901ca029c01a80810bf612fc2ee803d006d020623e861e806b00d411981e313c204fc757407fa7a201fc02d81a280ff4f4494d809b00a2016c4dc4017a64601f4050801f002e0794946809b27a20b3c2f689b880fb181c24f806b8bc2009a034d475148e22f2032c1a30342310c0cf4055817206fa026c26504c21a3c390893307ca0954a4581f70f6218fc1f5872b00a9010e3f887c9107e14f43dd8819036a1e1402480430e3101262cd82fa8087033cac18574808301042e287c90f4211bc3f8853d005a257c1a084ad0b4a09b498d40418b8a17043e487a108de14dc01680a10ac20b3c1a08877251a53a44e5851e805f0b942d5402d8b8a1e14286814e8053001c1fe8019800e1eec41f8019039e1e1434a895f0fe216a4002855329f2043c01680290fa612c43d0402d8e321c5c40c835d060a1e640c38323041500a6251883e8033001c3dd87c910320e7c00c8029104623ec4af80050e325104251879880531eec40c839f12be1fc40028bdb0e3100663dd83b90031006e95e89d480331d643e9825707461a543d085eb086e11c46e5886b221a32c493e8c5680171d64445889307861fea003c78b00161ffc42580070ffa0124097829d003600643bf807e8033212c3fe812f053a006c3038019073e4ed46d8813b005a04e404284011a76474442587fd025e1fbc00d839f00521dfc7a940298eba0a5c0d587811b9631646f5948510da140438983de80373c3c8e893b51a763d847e881ab1be1002e3c58049000e181c005885f11aa04bc444853d00330a74014400b8f160a743c5800b000e012430380190052076c2d283151e1e1dfc77b801b073e22f2014cf0b23a24ed469d8f5f1f9a06ac6f740198092181c00c802921821dfc8734029836206dc0dd8fcd1ebe179c6f740198252012430381db000a169400c801b117a1bfc1cf896b20fe0f1c093401b80fe14f43fc401983b61694303877f078226f2005c78b000e181c00588cd1286219c23f829d0b763c3c8e893b51a763d847e881ab0841002e003800b0052217a005c78b001601ac14281b50ffd002e42582850ff1001e3c5829d00ca001c00585b7096601f4b4480eb0186006a005c007003200bc00583990fd6054445d400b8d2a010402680430016083439c893f0d2a1c7c05b82571b9621744e7886c809b2334043882e8083187414e8065000a234c4a08559206e08340a288d4805f01940038041005e010e1d481f2808313fc34a83990fd622ec41687d5106610ec35587c3079a226c432886f11be32242d181a508e6521c3e28a20801722843f787871262002a017c00700d21ab40328695016e027c6e5887310d21eac46888070d9a18fc01784692b8e095ca1e83390ce900be42a84b116b1002e12b81a8800f001c3f78215076a595c13b8867005e002a003c29d00ca1b1410a80190e7e1a544e385b700d210dc35583b5028a0014021800720fe0e7c46640078df6) (q (ReplayFast.packedGroup 6 0x1a5c129800510b64adc48188ff11f6006a002c0131126047c0078889074e1aa404a81cf11164adc17b873312021d9c4128881000a19c424c800b0056005a005c013001e222404a81cf0016223200bc7f916f204bc10386648027003c01080df012a004c0e78017004e01ac320863f00960e9c9a98901110203e4007805b03a204e445e86a1008e01140a582e504be1b0c9c3935b19ee4f440178d36808f0ce40fc809e808b011404a8013039e005c013806b0c7e012c1d3935311fe23ec007805b03a20174023807900d205a40d181a1067a52f48c183bf00e21ed40d585e507b1011e1f18169253605946a588950dfe02dc29d8df4808b01ac010800f2b92037a009c04b074e4d4c47f91b50042004c002805900c2193a009c06b0c82192c326804b0042003c04a807d02ae0e9c9a989050fc205cc02288ff236a110447d80f90b8a1c5c18184c72506352c032838106ee19ac12e825b0952004c48784a30889011602380450381004e9a989050fc2240443c8903114621bc39486a90f3a004c3cd888f0fb2213c3e383f70b46015402f848300c604c43688c4d0c3606f202acd4900a901f6007813480e305a431f81d1022e262c2f083bf077a17943da86cb081501ae007804b074e4d4c48188a31ada26a2032c0f90b590186b1b86a280b30444025800f00c9012e010800f0d52025433a96a7120221e402580050c6e5724891885f039e0182025c095001e25fcb53890110f22094481886f0e52217419a88d517b60d745ee94fb10be5794103863f039e04e448b939500d604d2010c00f12fe003c9a9890111fe21e447d804b0042055ca2094fb11a900860258021097e4d4c47f88fb12022094481886f0e52003c35480950c7e19040ab8589288223545ed835d17ba1fcc10381cf272a245c02c806b93520fac5b482e08097008438a9353120221e448188a31012200c34b87290d5202542e2806b14760b5425786d10562193416c88bf009501ae0108715097e4d4c48088791206003c093804b06ae5794ab885890fe61b0c3a0890b1351012e04a81d1097e4d4c48188a310de219400786a90b8a35544d28027039e17842f2815f13521fcc608802b00960fb44df8d6d08e211cc414864d010500860078993001e4d4c48088250d52008403582f710be2f6c46a406b800a003c0ab4021800a025400793530e521aa40e7805900d62174129817301fa0082035c0950aa612ac48188a310de003c02d86a905ee1c8498c88a10b4635b41f5864105f204e202cc6fb05ee2162010c0c10b01003e02d8051004a0fd401e811f26a6240c404800f11761a8c4038786801f009401e8051023e4d4c4818729012a003402d86a903a21a5421d8d5500d60014010800f19e63582010c6eb0e2e016404489d4801f0014012803d00a2047c04a85c5001e4d4c4808879104a240c45186d50b5a1e443c786ef02da12242ba8bdb060219343258020801f001434a8025007a014408f9353120221e448188a30e52003c262874d095e02041ae8832801f0014012803d00a2047c9a9890110f2209404a85c50c9a192c00782d501020b7447e890f025620ca010c66f22f5003e01e8051023e193434a802526a6240443c890311461ca404a800d077e07442e286390042003c41988f311ce444416c8c6e801f00f4028811f004a4d4c480887912061ca404a800d077e1aa43aa81d10b8a003c3ea406b88761a5408f9353120221e448188a30e520efc354875503a21714426864f0cda0b54257810322221bac007406593ce04d2030c88910b25af431b405d83a2073c00b810705c2034c3fa88a9109a269c3ea88a72d4e1ca421b8471040614ec47f87730cee31d447d81ab2505014e238857b086e1a54432886f1146117423386d1016a4492017c06b012a019403c8591005e53e42ab8555015201ac0458595026a12b402e81cd03ea528c029824500e20a940c5952880bb019403c8591025200bca7c85570aaa02a4035808b097e069c05693d12936014c030822300f603dc150828f02322dac02e407b83ba097c8ac808680cb164403c806b011616540178135025204440ab8065034e000c05180ad16e64a1c93380e480cb0bb40aa8591014e1c84290402f80d6022c2ca8079005e0f240c48195045654a409a402f80d6022c2ca80790b22019403e80eb0b2201e40358065023a04a401780ab031e5574431807b053a058a017c59100d60194094811103464bb401780f70232104c22a8461084e302c246407d823a04d4a9788011266063c14e829280cb01ac045859500f2164403289bd09d624d40c7950b0269019603580eb00f20474094859100ca0b94017818f2a524ac4431406b80f204a40e8807d004e01ac2f284a300cb164407b811900ca067c94d841e80d701f403c806b0b2212b498d407d83a201e42c8807d05b6024408d8017263502462a994f880fb01f40e88079025204740c78ccd005e03dc08c81e50826114c2f283ba80fb01e403e81d10b2204a40d1811b022201949e8809103a20ef40ac8ac70c5e11c44c4407d83a216440d081a327a203cc0a4407b81ee18ca03cc09300f2164403d81d10342068c09493d10292073c07f81d10236179469389a880f301e403dc04d011501e603c8093039e01f43284079821601e42cb8599011601ec0b4875f039e009c07f85830452) (ReplayFast.packedGroup 6 0x56002800f0022079c00b800d001606040be81c5058e099c67b400f802e00342ee8007001e26a401080151642222200bc01701ee00140ee800b0ebe01b4114933d0596238c9e880ad08ae01ec89782b7003753641214017800a0bbc008c007002e022a006c0050016022c003800d007a004417780168023001401e875f077a03dc6da8010801b00a4003800b005a003400e80158116264c4fb89a8801b0014036896f07ea4d5c1848015013200344ec801b01de0a8c09082ac803b022c0268afb23ae240c482886f0f5226a400e86b5005500b6003800b030605a4014801d8116264c4d48021003a003c4fb88ff111218c43fc402980161c8c259875f02ba50c4014916b0a2a036a014c12502fa06042d285f30b6900462b182288017001c002800b001e004c480882510f200a439a801110b625e409a8051003e22ec1de87250df615741d58bdd01d253ea008c00f005a00444d48051007a1f54081868a805b022c2ca86b50116003c00989050f5223fc8da890310de4eac015c0af223100a6045800f0026240c43788cd105e00444f388d500a24ccc41940118b2a022a005c08b001e004c47f91b5001600a4466400b800a002c01e80510116003c009890110f21cd4015885b11761a8c36989490c7e1574008943d0476215447787868057022c007801311fe46d4014c49b2509002e045800f002623fc8da84bf001604d2010c30f000d007600386b526a21dac39a87f880171f0c005401b8336457a00cc00f000d005e4d38013120621bc09393331351004e8eb80068023003472d400b918618da003c0d501ae002c06780110186001c0738113026e126438a8051004a034c106801307ea12440c1862b0af21584a128145044202cc6418cd28027001c089805101a6009406a80e70e2a002c0678499002203ec06180d7020a334c0598013013225bc6cf84df0259001e00880c30016033c00b89450172001402880d3000e02ec3f68044802f0014005811b00850046002800b019e01b406a8243023611b4045853d002200b44a280408023001403682430016033c06a80d701ce044c01280150f7202ca005c005000e071400581130022030c10f8741047208ec2d3898e80230014005811300a2034c01280d50056035c00b8827010a02cc00a8010802f035c069820d0d66202409f82b28023035c02880d3041a1acc2ff861d000e02ec34c80e70056004c05f808b08de112c05c8183284a0884640871e8017006c01580d701aa1cbc00380bb0d32008400880d30016006406185ff041a1acc00b867b01661eac09280990566032c182882b241e4d3c0b74019800a0bc200bc5ff0d660214415867a8023001400380bb0d3201b406a81e7002e0f7400c80c30e82090c05f802f0022046c7a881250116069c0ce85910b4a05a460b80b9231223e200bc00500a2032c390806d000e02ec06b82b90522093c00b82bd003a472c01480b9079a011608d808a80530014255875f0b4a4b340f78953126a049428a80c4802f00143908007052207147fe8051019602ec06b826b04ce077c08d858b002e022a00cc0050bfe187402880cb0042001c05d8699003600ac06b872f038a00a431f929318d6006405f811b0d1e1ac4acf88c5107621840224029800a17fc02880cb03ce008400380bb0d32006c390802b017e1ac4acf88c51076218401780290d1e09ac13380450b52154c0374045800a079c00380bb0d32071406b808b182e16440478991097500be00281d1039207340a9848d021100ae00380bb04a2094c0698051019500a60028021000e02ec34c85ff003601b406b80bf0d62567c886883b1166188c927820701a60af400e80510736032ca20816f016605a4013c1252c29008621b80be8033001400380bb0d320f9c061801b01ae0714306912f017e006406982510e3d006e3ac8105128a032a00cc00500da0abc00e80e10041001e00281c5000e0064013801b09561c8403695bd05260b9c14a80ab03fe026c2ab812324b201bc1f28193006204cc086870922f214c2013c01b000a087c1788005038a4a4c25181c68033001400381c50032087c00d929307ce01b412182e70043046c24640198032006e01e81128033033c00c803d0946010a00cc0050186034c35980d7041a166c0598301097e1cec00381c50202035401e871706ba032c08c806d02a232cc1a6875904ae0a5417382350c8e209c41193c703d607fc04d8809103a129409e82b310620c92003c00504c6097c08982f1000a035c12f80d301861a2413180190166044c39080cb02321a3c34682ed01aa1c5c1ae8817010a18fc41193db11f6001c464811d02d500662cd8112802f16941e680b88027001408d400f804a25fa006c3bd003d002e0128118800b02542e2800500160144014400b800a034c35680950b8a002c01e80188017001400580b901a602540e880bb001e003401283bf12e633440ad400f8d2e001406584b1017d002e00280d30d5a02542e285a107ea0062002c00f002622241d392b7000a240c437888d01c6372a002c005001e004c44483a7012a4adc481800b002e128c1a44017801e004c4448005074e4adc481800b02221d9c1818901104a21bc1728095039e22344458dcb0b4602c44c2913b040e47ec3fc400b800a09cc00986a900a62232002c00f002622241d386a91126))) (q (ReplayFast.packedGroup 5 0xc3429e8a4f02ad002600980090022022c0058001078233647d493232396566a009c0050116002c03680010782002448c8011001e12fc1de839b034e06742d291d1002641ec82b90af1cd63bc4119847b051d004e005808b006e043c4d68ba90619002600280110016003c00083bd0782084c10d8009002a06748e8809703c6004c03a82bf195a319c108812f0619004e002806d154e3724acb8387141a0f4c20b8328801300141ee821b042611b4008800b001e00041de83c1073601b400a81a7033a24ec2c885a509c64744009800903c600cc00b8075057e33346498c9d195a317c078808d029e09f418d8394802f03940334015800a0a2c8e58a9914290046002800100da077401e80f711c64cf40568011010e01ec897801b0135004e22c88612212004a008c00503ba000401e80f7007e4cf2007c00500020ef41e0800b0e4636d43928125262a01243868709001e304408a81e700220774114933d23b602b406e4011800a079c07a8a17038a476a007c00b009203b2006c00b0145000600580a3000a002c036801f001a003c00883cb276a005408c8001031a06240c580c70bce39c41498933065e0cac841817d0045005600282ee80230014007801f001a077400583c728ca072c03b8b7310824ab400a8002801f0014005806d001e005c00883ca802f002c0508016801f001400f800d03ba01b40fe801700160284167807f001e02f200bc005003e00340058c1103ba01b40fe8019024a051c00b84950c2a0f2c1f0836a8033001400f800d001630440ee806d03fa4b840888017079636d401880c711ee15645984017800a077400583c7039601dc0018057002b064c99e400f800a077411b82df019a238a006c00500da00341e5800b276a003c00c8000801f0014036800d0796002c05093b5038605a40a6818d0bce0cac00791dd262a0c34087854d0421003e00580a1276a076c6fb90cb03763c4a006c00b078e003c0068561059e2dcc9468026801b003400583c70023003c070928d0bf1003ea3281e4801b00141e3800b0006022c66c806d00761644005808b000e00844d4804f04fe09f448188652235002e006800b0116003c0288025128a004c481890110de21e406c8007011609043949333044d003e002800b00da022c008800f0b4a007400a850f04ce005c14c92ed0bce00644cd4017800a0074005800f0b4a00540bc94d1230e1a0400b800d0ebe0f0401482bf05160d1c4e98aa7125e01ca014c3bd0782534401481a701a24f4404e81568053063c26d401d800a003c0059529002216940f38017001a00bc04581a303424f44a6e8c430c5e0d0c23789a9021d) (q (ReplayFast.packedGroup 2 0x26a2001c00d000a00041de83c10016002409194cf067e0044001800f059e543c01a82d7060e285a008c00503c60ef41e0800b00da1644273819109de066c01c8b91047e377c54180050cc20ca420a8f5a801f002ca6783c10006543c9608035126a472c50b40098116002c0078011001200dc087808d0422) (ReplayFast.packedGroup 1 0x1408d80070006000400583c1019204b445780a30c55001e00380030016022c0a587f3166e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39916 : (runProg 6 (evenMask 217) (s39916,get4 s39916 0) p39916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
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
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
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
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h38 h47 h62 h64 h78 h91 h94 h96 h102 h103 h114 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s39916 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3506,Z7535,(R u1 Z8 1)⟩,⟨(R u114 Z905 114),(R Z5058 u91 91),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R Z1813 u103 103),Z5813,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7040,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z170 68),Z3719,Z7701,(R u68 Z170 68)⟩,⟨Z1093,(R Z5261 u103 103),Z1093,Z1093⟩,⟨(R u38 Z2045 38),Z6427,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u117 Z2740 117),Z7165,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3883,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R (R Z5454 u91 91) u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2191,Z6767,Z2191,Z2191⟩,⟨(R u121 Z2933 121),Z7266,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4579 u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1484,(R Z5578 u124 124),Z1484,Z1484⟩,⟨Z2334,Z6919,Z2334,Z2334⟩,⟨Z3256,Z7421,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3572,(R Z7588 u94 94),(R u65 Z26 65)⟩,⟨(R Z969 u91 91),Z5114,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1851 68),(R Z5836 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2634,(R Z7072 u94 94),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z218 65),Z3746,(R Z7734 u94 94),(R u65 Z218 65)⟩,⟨Z1130,(R Z5290 u62 62),Z1130,Z1130⟩,⟨(R u57 Z2095 57),(R Z6537 u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7190,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4247 u62 62),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1307,(R Z5480 u91 91),Z1307,Z1307⟩,⟨Z2230,(R Z6819 u94 94),Z2230,Z2230⟩,⟨(R u121 (R u114 Z2980 114) 121),(R Z7297 u94 94),(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4622,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1566,(R Z5731 u103 103),Z1566,Z1566⟩,⟨(R u78 Z2378 78),Z6940,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3327,(R Z7444 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3598,Z7634,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5170 u62 62),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1888 53),(R Z5868 u62 62),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2671,Z7101,Z2671,Z2671⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3799,Z7782,(R (R Z332 u79 79) u103 103)⟩,⟨Z1172,Z5333,Z1172,Z1172⟩,⟨Z2137,Z6657,Z2137,Z2137⟩,⟨(R u117 Z2843 117),Z7218,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4362 u62 62) u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1342,(R (R Z5504 u62 62) u91 91),Z1342,Z1342⟩,⟨Z2254,(R Z6853 u47 47),Z2254,Z2254⟩,⟨(R u121 Z3039 121),(R Z7340 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4656,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5757,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R (R Z2452 u79 79) u103 103),Z6978,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3376,(R Z7465 u47 47),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3671,(R Z7657 u47 47),(R u4 Z153 4)⟩,⟨(R u117 Z1056 117),(R Z5208 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1984,(R Z6193 u94 94),Z1984,Z1984⟩,⟨(R u114 Z2705 114),Z7124,(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨(R u68 Z367 68),Z3837,(R Z7824 u47 47),(R u68 Z367 68)⟩,⟨(R Z1207 u32 32),Z5399,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2171,Z6720,Z2171,Z2171⟩,⟨(R u128 Z2903 128),Z7239,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4416 u62 62),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1404,Z5550,Z1404,Z1404⟩,⟨(R Z2289 u124 124),Z6899,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7385 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4702 u62 62),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1740,Z5782,Z1740,Z1740⟩,⟨(R u128 Z2486 128),(R Z7006 u47 47),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3465,Z7499,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3540,(R Z7558 u47 47),(R u1 Z12 1)⟩,⟨Z922,Z5072,Z922,Z922⟩,⟨Z1818,Z5819,Z1818,Z1818⟩,⟨(R u114 Z2600 114),Z7047,(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨(R u68 Z174 68),Z3725,Z7708,(R u68 Z174 68)⟩,⟨Z1105,Z5268,Z1105,Z1105⟩,⟨Z2076,(R Z6456 u94 94),Z2076,Z2076⟩,⟨(R u117 Z2745 117),Z7173,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3966 u62 62),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z5462 u62 62) u91 91) u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2214 u47 47),Z6784,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2938 121),Z7276,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4584 u62 62),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1495 u94 94),Z5583,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2344,Z6923,Z2344,Z2344⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7426,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,Z7600,(R u65 Z30 65)⟩,⟨(R u4 Z978 4),Z5149,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1859 68),Z5846,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2646,Z7077,Z2646,Z2646⟩⟩,⟨⟨(R u78 Z256 78),Z3760,(R Z7748 u94 94),(R u78 Z256 78)⟩,⟨Z1137,(R Z5295 u124 124),Z1137,Z1137⟩,⟨(R u57 Z2102 57),(R Z6553 u94 94),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2808 53),Z7196,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z493,Z4260,Z493,Z493⟩,⟨Z1317,(R (R Z5486 u62 62) u91 91),Z1317,Z1317⟩,⟨Z2235,Z6827,Z2235,Z2235⟩,⟨(R u57 Z3000 57),(R Z7304 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4632,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u15 Z1570 15),(R Z5737 u103 103),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u78 Z2387 78),Z6944,(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨Z3337,(R (R Z7450 u47 47) u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3620,Z7641,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5176 u62 62),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u38 Z1926 38),(R (R Z5872 u62 62) u124 124),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2675,(R Z7108 u94 94),Z2675,Z2675⟩⟩,⟨⟨(R u4 Z339 4),Z3806,Z7787,(R u4 Z339 4)⟩,⟨Z1177,(R (R Z5371 u62 62) u103 103),Z1177,Z1177⟩,⟨Z2149,Z6673,Z2149,Z2149⟩,⟨Z2859,Z7223,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z560 4),(R Z4380 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1349,(R (R Z5508 u62 62) u91 91),Z1349,Z1349⟩,⟨Z2261,(R Z6871 u47 47),Z2261,Z2261⟩,⟨Z3072,(R Z7350 u47 47),Z3072,Z3072⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4665 u62 62),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5763,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2467,Z6984,Z2467,Z2467⟩,⟨Z3412,(R Z7471 u47 47),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3680,(R Z7675 u47 47),(R u4 Z157 4)⟩,⟨(R u117 Z1064 117),(R Z5215 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2002 u47 47),(R Z6253 u94 94),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2724 53),(R Z7131 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3858,Z7835,(R u68 Z377 68)⟩,⟨(R u96 Z1213 96),Z5408,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2176,Z6729,Z2176,Z2176⟩,⟨(R u57 Z2914 57),(R Z7245 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z599,(R Z4524 u103 103),Z599,Z599⟩,⟨(R Z1419 u32 32),Z5559,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2293 u124 124),Z6904,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3211,(R Z7395 u47 47),Z3211,Z3211⟩⟩,⟨⟨(R Z859 u113 113),(R Z4715 u62 62),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R Z1760 u102 102),(R (R Z5786 u62 62) u124 124),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u128 Z2490 128),Z7014,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3471,(R Z7509 u47 47),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3547,(R Z7575 u47 47),(R u1 Z17 1)⟩,⟨Z940,Z5080,Z940,Z940⟩,⟨(R u4 Z1828 4),Z5828,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u114 Z2606 114),Z7053,(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨(R u1 Z186 1),Z3730,(R Z7720 u47 47),(R u1 Z186 1)⟩,⟨Z1118,(R Z5274 u124 124),Z1118,Z1118⟩,⟨(R (R Z2080 u102 102) u103 103),Z6473,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7179,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4182 u62 62),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1280 121),(R Z5466 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,Z6795,Z2219,Z2219⟩,⟨(R u121 (R Z2945 u113 113) 121),Z7281,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4604,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1499,(R Z5710 u103 103),Z1499,Z1499⟩,⟨Z2348,Z6928,Z2348,Z2348⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7432,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,(R Z7609 u47 47),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),(R Z5155 u62 62),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1864 68),(R (R Z5850 u62 62) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2658,Z7083,Z2658,Z2658⟩⟩,⟨⟨Z281,Z3784,(R Z7757 u94 94),Z281⟩,⟨Z1154,(R Z5305 u62 62),Z1154,Z1154⟩,⟨(R u121 Z2119 121),Z6577,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u53 Z2818 53),Z7200,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z517,(R Z4307 u62 62),Z517,Z517⟩,⟨Z1330,(R (R Z5491 u91 91) u124 124),Z1330,Z1330⟩,⟨Z2239,(R Z6836 u47 47),Z2239,Z2239⟩,⟨(R u57 Z3010 57),Z7323,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4637 u124 124),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1581 96),(R (R Z5747 u103 103) u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2428,Z6962,Z2428,Z2428⟩,⟨Z3352,Z7455,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3637,(R Z7646 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1027 53),(R Z5188 u62 62),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u38 Z1938 38),(R Z6020 u47 47),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R Z2690 u50 50),Z7113,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u4 Z346 4),Z3826,Z7792,(R u4 Z346 4)⟩,⟨Z1181,Z5381,Z1181,Z1181⟩,⟨Z2159,Z6681,Z2159,Z2159⟩,⟨(R Z2883 u64 64),(R Z7228 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4393,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1365,(R Z5538 u103 103),Z1365,Z1365⟩,⟨Z2268,Z6884,Z2268,Z2268⟩,⟨(R Z3077 u64 64),Z7362,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4669,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u65 Z1689 65),Z5767,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6992 u94 94),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3418,(R Z7476 u47 47),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3686,(R Z7682 u47 47),(R u68 Z162 68)⟩,⟨Z1070,(R Z5224 u103 103),Z1070,Z1070⟩,⟨(R u38 Z2033 38),(R Z6309 u94 94),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u53 Z2728 53),(R Z7142 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z387,Z3862,(R Z7843 u47 47),Z387⟩,⟨Z1221,(R (R Z5415 u62 62) u124 124),Z1221,Z1221⟩,⟨Z2182,Z6742,Z2182,Z2182⟩,⟨(R u57 Z2921 57),(R (R Z7254 u47 47) u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4542 u103 103) u124 124),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5564 u62 62),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2318 u47 47),Z6908,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7408 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z887 u50 50),(R (R Z4722 u62 62) u124 124),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1782,(R Z5793 u124 124),Z1782,Z1782⟩,⟨(R u128 Z2494 128),(R Z7024 u47 47),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3489,Z7516,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3559,Z7582,(R u65 Z22 65)⟩,⟨(R Z964 u91 91),(R Z5095 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1836 4),(R Z5832 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u114 (R Z2610 u113 113) 114),Z7066,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R u65 Z208 65),Z3737,Z7725,(R u65 Z208 65)⟩,⟨(R Z1126 u94 94),(R Z5282 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2086 57),Z6513,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 (R u38 Z2763 38) 53),Z7184,(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩⟩,⟨⟨(R Z466 u14 14),Z4226,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1299,(R Z5472 u91 91),Z1299,Z1299⟩,⟨Z2223,Z6809,Z2223,Z2223⟩,⟨(R u57 Z2956 57),Z7288,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4614 u62 62),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),(R Z5725 u103 103),(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨(R u38 Z2359 38),Z6934,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3319,Z7439,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3593,(R Z7620 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),(R Z5163 u62 62),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 (R u38 Z1877 38) 53),(R Z5864 u62 62),(R u53 (R u38 Z1877 38) 53),(R u53 (R u38 Z1877 38) 53)⟩,⟨(R Z2662 u113 113),(R Z7092 u47 47),(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨Z304,Z3791,Z7770,Z304⟩,⟨Z1161,(R Z5312 u62 62),Z1161,Z1161⟩,⟨(R u121 Z2126 121),(R Z6592 u47 47),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2822 53),(R Z7212 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4342 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1337 u94 94),(R (R Z5500 u91 91) u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2243,(R Z6843 u94 94),Z2243,Z2243⟩,⟨(R u57 Z3014 57),(R Z7333 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4644 u62 62),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5751 u103 103) u124 124),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R Z2448 u103 103),(R Z6972 u94 94),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3359,Z7459,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3644,(R Z7650 u94 94),(R u4 Z146 4)⟩,⟨(R u53 Z1039 53),(R Z5193 u91 91),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u38 Z1946 38),Z6077,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u114 Z2696 114),Z7119,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u4 Z353 4),Z3830,(R Z7812 u47 47),(R u4 Z353 4)⟩,⟨Z1192,Z5393,Z1192,Z1192⟩,⟨Z2164,Z6714,Z2164,Z2164⟩,⟨Z2897,Z7234,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z581 68),(R Z4410 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1396,Z5546,Z1396,Z1396⟩,⟨Z2273,(R Z6891 u94 94),Z2273,Z2273⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7368,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u1 Z825 1),Z4693,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),(R Z5772 u62 62),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2481,Z7002,Z2481,Z2481⟩,⟨Z3427,Z7481,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3710,(R Z7692 u94 94),(R u68 Z166 68)⟩,⟨Z1087,(R Z5232 u124 124),Z1087,Z1087⟩,⟨Z2039,(R Z6340 u47 47),Z2039,Z2039⟩,⟨(R u53 Z2735 53),Z7156,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z402 1),Z3875,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u96 Z1226 96),(R Z5427 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2186,Z6752,Z2186,Z2186⟩,⟨(R u57 Z2928 57),Z7260,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4552 u103 103),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1470,(R Z5569 u124 124),Z1470,Z1470⟩,⟨Z2322,Z6913,Z2322,Z2322⟩,⟨(R u128 Z3244 128),Z7414,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u114 Z897 114),(R Z4729 u62 62),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1790,Z5801,Z1790,Z1790⟩,⟨(R u128 Z2499 128),(R Z7031 u47 47),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3498,(R Z7522 u94 94),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3531,(R Z7536 u47 47),(R u1 Z9 1)⟩,⟨(R u114 Z908 114),Z5059,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z1814 u103 103),(R (R Z5814 u62 62) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7041,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z171 68),Z3721,(R Z7702 u47 47),(R u68 Z171 68)⟩,⟨Z1095,(R Z5263 u103 103),Z1095,Z1095⟩,⟨(R u38 Z2046 38),Z6431,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u117 Z2741 117),(R Z7167 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3884,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R (R Z5456 u91 91) u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2193,Z6770,Z2193,Z2193⟩,⟨(R u121 Z2934 121),(R Z7269 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4580 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1485,(R Z5579 u62 62),Z1485,Z1485⟩,⟨Z2336,Z6920,Z2336,Z2336⟩,⟨Z3263,Z7423,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3574,(R (R Z7594 u47 47) u94 94),(R u65 Z27 65)⟩,⟨Z970,(R Z5141 u103 103),Z970,Z970⟩,⟨(R u68 Z1853 68),(R Z5837 u62 62),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2635,Z7073,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z219 65),Z3756,(R Z7735 u94 94),(R u65 Z219 65)⟩,⟨Z1132,Z5291,Z1132,Z1132⟩,⟨(R u57 Z2097 57),(R Z6541 u94 94),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2788 117),Z7191,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4248 u62 62),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1311,(R Z5481 u91 91),Z1311,Z1311⟩,⟨Z2232,Z6820,Z2232,Z2232⟩,⟨(R u121 (R u114 Z2981 114) 121),Z7298,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4623,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u15 Z1567 15),(R Z5733 u103 103),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2380,Z6941,Z2380,Z2380⟩,⟨Z3331,(R Z7447 u94 94),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z88,Z3601,Z7637,Z88⟩,⟨(R u68 Z1010 68),Z5171,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1914 117),(R (R Z5869 u62 62) u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2672,(R Z7104 u47 47),Z2672,Z2672⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3800,Z7783,(R (R Z333 u79 79) u103 103)⟩,⟨Z1174,Z5336,Z1174,Z1174⟩,⟨Z2140,Z6660,Z2140,Z2140⟩,⟨(R u117 Z2845 117),Z7219,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4363 u62 62) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1343,(R Z5505 u91 91),Z1343,Z1343⟩,⟨Z2255,Z6857,Z2255,Z2255⟩,⟨(R (R Z3050 u91 91) u124 124),Z7341,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z758,Z4658,Z758,Z758⟩,⟨(R u96 Z1649 96),(R Z5759 u62 62),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z6979 u47 47),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3378,Z7466,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3674,Z7658,(R u4 Z154 4)⟩,⟨(R u117 Z1058 117),(R Z5212 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1990,Z6212,Z1990,Z1990⟩,⟨(R Z2717 u124 124),(R Z7125 u47 47),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z371 68),Z3839,Z7825,(R u68 Z371 68)⟩,⟨(R Z1208 u32 32),(R Z5400 u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2173,Z6722,Z2173,Z2173⟩,⟨Z2904,Z7242,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z590 68),Z4418,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1409,Z5552,Z1409,Z1409⟩,⟨Z2290,Z6901,Z2290,Z2290⟩,⟨(R u128 Z3196 128),Z7386,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4704 u62 62),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u114 Z1741 114),(R Z5783 u124 124),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2487,Z7007,Z2487,Z2487⟩,⟨Z3467,Z7501,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3542,Z7567,(R u1 Z13 1)⟩,⟨Z932,Z5074,Z932,Z932⟩,⟨(R u4 Z1822 4),(R Z5820 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u114 Z2601 114),Z7048,(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨Z175,Z3726,Z7712,Z175⟩,⟨Z1108,Z5269,Z1108,Z1108⟩,⟨(R (R Z2077 u102 102) u103 103),Z6457,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u117 Z2749 117),Z7176,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4175,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),(R (R Z5463 u91 91) u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2215 u47 47),Z6787,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2940 121),Z7278,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4586,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1496 u94 94),(R (R Z5584 u62 62) u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2345,Z6924,Z2345,Z2345⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7428,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,Z7601,(R u65 Z31 65)⟩,⟨(R u4 Z980 4),Z5150,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1860 68),(R Z5847 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2647,Z7078,Z2647,Z2647⟩⟩,⟨⟨(R u78 Z262 78),Z3761,(R Z7754 u94 94),(R u78 Z262 78)⟩,⟨Z1146,(R Z5296 u62 62),Z1146,Z1146⟩,⟨(R u121 Z2112 121),(R (R Z6557 u47 47) u94 94),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2809 53),Z7197,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u15 Z499 15),Z4286,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1322,(R Z5487 u91 91),Z1322,Z1322⟩,⟨Z2236,Z6830,Z2236,Z2236⟩,⟨(R u57 Z3001 57),Z7305,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4633,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1571,(R Z5743 u103 103),Z1571,Z1571⟩,⟨(R u78 Z2390 78),Z6950,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3339,(R Z7451 u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3625,(R Z7643 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),Z5177,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u38 Z1928 38),(R Z5914 u94 94),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2683,Z7109,Z2683,Z2683⟩⟩,⟨⟨(R u4 Z340 4),Z3808,(R Z7788 u47 47),(R u4 Z340 4)⟩,⟨Z1178,Z5375,Z1178,Z1178⟩,⟨Z2151,Z6676,Z2151,Z2151⟩,⟨Z2878,(R Z7224 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z561 4),Z4384,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1358,(R Z5532 u103 103),Z1358,Z1358⟩,⟨Z2264,Z6872,Z2264,Z2264⟩,⟨(R Z3073 u64 64),Z7351,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4666 u62 62),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5764,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2469,Z6986,Z2469,Z2469⟩,⟨Z3413,Z7472,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3682,Z7676,(R u4 Z158 4)⟩,⟨(R u117 Z1065 117),(R (R Z5219 u91 91) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2003 u47 47),Z6273,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2725 53),(R (R Z7134 u47 47) u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3859,(R Z7837 u47 47),(R u68 Z378 68)⟩,⟨(R u96 Z1216 96),(R Z5410 u62 62),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2177,Z6733,Z2177,Z2177⟩,⟨(R u57 Z2916 57),Z7246,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z611 15),(R Z4528 u103 103),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R Z1420 u32 32),Z5561,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2294 u124 124),Z6905,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7399,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z864,(R Z4716 u62 62),Z864,Z864⟩,⟨Z1765,(R Z5787 u124 124),Z1765,Z1765⟩,⟨Z2491,Z7016,Z2491,Z2491⟩,⟨Z3472,(R Z7512 u94 94),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3548,Z7576,(R u1 Z18 1)⟩,⟨Z941,(R Z5086 u62 62),Z941,Z941⟩,⟨(R u4 Z1831 4),(R Z5829 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u114 (R Z2607 u113 113) 114),Z7056,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨(R u65 Z202 65),Z3732,Z7721,(R u65 Z202 65)⟩,⟨(R Z1123 u94 94),(R Z5275 u62 62),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2081 u103 103),(R Z6484 u47 47),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2753,Z7180,Z2753,Z2753⟩⟩,⟨⟨(R Z462 u14 14),(R Z4183 u62 62),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1282 u91 91),(R Z5469 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2220,Z6797,Z2220,Z2220⟩,⟨Z2946,(R Z7284 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z687 78),Z4608,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1505,(R (R Z5714 u103 103) u124 124),Z1505,Z1505⟩,⟨Z2349,(R Z6929 u47 47),Z2349,Z2349⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7434 u94 94),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3586,(R Z7615 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),Z5156,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1865,(R Z5851 u124 124),Z1865,Z1865⟩,⟨Z2659,Z7084,Z2659,Z2659⟩⟩,⟨⟨(R u15 Z290 15),Z3786,(R Z7759 u94 94),(R u15 Z290 15)⟩,⟨Z1155,(R Z5308 u62 62),Z1155,Z1155⟩,⟨(R u121 Z2121 121),Z6580,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2819 53),Z7204,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z523,(R Z4308 u62 62),Z523,Z523⟩,⟨Z1334,(R (R Z5492 u62 62) u91 91),Z1334,Z1334⟩,⟨Z2240,Z6837,Z2240,Z2240⟩,⟨(R u57 Z3011 57),(R Z7329 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4638 u124 124),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 Z1583 96),(R (R Z5748 u62 62) u103 103),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2430,Z6964,Z2430,Z2430⟩,⟨Z3353,Z7456,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3639,(R Z7647 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5190 u62 62) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u38 Z1939 38),Z6053,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2692 u50 50),Z7114,(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨(R u4 Z347 4),Z3827,(R Z7794 u47 47),(R u4 Z347 4)⟩,⟨Z1182,Z5386,Z1182,Z1182⟩,⟨Z2160,(R Z6692 u47 47),Z2160,Z2160⟩,⟨(R Z2885 u64 64),Z7229,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4395,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1366,(R (R Z5540 u62 62) u103 103),Z1366,Z1366⟩,⟨Z2269,Z6885,Z2269,Z2269⟩,⟨(R Z3078 u64 64),Z7364,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4670,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u65 Z1692 65),Z5769,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6995 u94 94),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3420,Z7477,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3688,(R Z7688 u94 94),(R u68 Z163 68)⟩,⟨Z1076,Z5227,Z1076,Z1076⟩,⟨(R u38 Z2034 38),Z6316,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u53 Z2729 53),Z7143,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3863,(R Z7849 u47 47),(R u1 Z389 1)⟩,⟨(R u96 Z1222 96),(R Z5416 u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2183,(R Z6745 u47 47),Z2183,Z2183⟩,⟨(R u57 Z2922 57),(R Z7255 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4544 u103 103) u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1447,Z5565,Z1447,Z1447⟩,⟨(R Z2319 u47 47),Z6910,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3237 u47 47),Z7409,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z888 u50 50),(R (R Z4723 u62 62) u124 124),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1787,(R Z5794 u62 62),Z1787,Z1787⟩,⟨(R u128 Z2496 128),Z7025,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3491,Z7517,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,Z7584,(R u65 Z23 65)⟩,⟨Z966,(R (R Z5100 u62 62) u91 91),Z966,Z966⟩,⟨(R u4 Z1837 4),(R Z5833 u62 62),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u114 (R Z2611 u113 113) 114),Z7069,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R u65 Z212 65),Z3738,(R Z7727 u47 47),(R u65 Z212 65)⟩,⟨(R Z1127 u94 94),(R Z5283 u62 62),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2089 57),(R Z6521 u47 47),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7185 u47 47),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4228,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1300,(R Z5476 u91 91),Z1300,Z1300⟩,⟨Z2224,Z6812,Z2224,Z2224⟩,⟨(R u121 (R u114 Z2977 114) 121),(R Z7290 u47 47),(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4616 u62 62),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1553,(R Z5728 u103 103),Z1553,Z1553⟩,⟨(R (R Z2371 u14 14) u62 62),Z6935,(R (R Z2371 u14 14) u62 62),(R (R Z2371 u14 14) u62 62)⟩,⟨Z3321,Z7440,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3594,Z7621,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),Z5165,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 (R u38 Z1879 38) 53),Z5865,(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨(R Z2663 u113 113),Z7095,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨Z310,Z3793,Z7776,Z310⟩,⟨Z1163,(R (R Z5325 u62 62) u91 91),Z1163,Z1163⟩,⟨(R u121 Z2128 121),(R Z6620 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2833 117),Z7215,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4344 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1338,(R (R Z5501 u62 62) u91 91),Z1338,Z1338⟩,⟨Z2245,(R (R Z6845 u47 47) u94 94),Z2245,Z2245⟩,⟨(R u57 Z3015 57),Z7334,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4646,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 Z1638 96),(R (R Z5752 u62 62) u103 103),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6973,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3372,Z7462,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3647,Z7654,(R u4 Z147 4)⟩,⟨(R u53 Z1041 53),Z5199,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u38 Z1947 38),(R Z6092 u47 47),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨Z2698,Z7120,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z361 68),Z3831,Z7818,(R u68 Z361 68)⟩,⟨Z1195,(R Z5394 u124 124),Z1195,Z1195⟩,⟨Z2166,Z6716,Z2166,Z2166⟩,⟨(R u128 Z2899 128),(R Z7235 u47 47),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4412 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1397,Z5547,Z1397,Z1397⟩,⟨Z2275,Z6892,Z2275,Z2275⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7374 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z833,Z4696,Z833,Z833⟩,⟨(R Z1706 u113 113),Z5773,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u128 Z2483 128),Z7003,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3441,(R Z7483 u47 47),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3712,(R (R Z7694 u47 47) u94 94),(R u68 Z167 68)⟩,⟨Z1088,(R Z5233 u62 62),Z1088,Z1088⟩,⟨(R u38 Z2041 38),(R Z6361 u94 94),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u53 Z2736 53),(R Z7160 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3880,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1228 96),(R (R Z5428 u91 91) u124 124),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2187,Z6755,Z2187,Z2187⟩,⟨(R u57 Z2929 57),Z7261,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4556,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1471,(R Z5570 u62 62),Z1471,Z1471⟩,⟨Z2323,(R Z6914 u47 47),Z2323,Z2323⟩,⟨(R u128 Z3245 128),Z7417,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u114 Z899 114),(R Z4730 u62 62),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1793,Z5807,Z1793,Z1793⟩,⟨(R u128 Z2500 128),(R Z7034 u47 47),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3500,(R Z7525 u94 94),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3536,(R Z7549 u47 47),(R u1 Z10 1)⟩,⟨Z911,Z5066,Z911,Z911⟩,⟨(R Z1816 u103 103),(R Z5816 u62 62),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u114 Z2598 114),Z7042,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u68 Z172 68),Z3722,Z7703,(R u68 Z172 68)⟩,⟨Z1098,(R (R Z5266 u62 62) u103 103),Z1098,Z1098⟩,⟨Z2047,(R Z6440 u47 47),Z2047,Z2047⟩,⟨(R u117 Z2743 117),Z7168,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3885,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R (R Z5457 u91 91) u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,(R Z6776 u47 47),Z2198,Z2198⟩,⟨(R u121 Z2935 121),Z7272,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z645,(R Z4581 u62 62),Z645,Z645⟩,⟨Z1487,Z5580,Z1487,Z1487⟩,⟨Z2339,Z6921,Z2339,Z2339⟩,⟨(R u128 Z3293 128),(R Z7424 u94 94),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,(R Z7595 u94 94),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R (R Z5146 u62 62) u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1854 68),Z5843,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2639,Z7074,Z2639,Z2639⟩⟩,⟨⟨Z228,Z3758,(R Z7736 u94 94),Z228⟩,⟨Z1134,Z5293,Z1134,Z1134⟩,⟨(R u57 Z2099 57),(R Z6545 u94 94),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2806,(R Z7192 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z485 78),(R Z4256 u91 91),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1312,(R Z5484 u91 91),Z1312,Z1312⟩,⟨Z2233,Z6823,Z2233,Z2233⟩,⟨(R u121 Z2982 121),Z7301,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4624,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1568,(R (R Z5735 u103 103) u124 124),Z1568,Z1568⟩,⟨(R u78 Z2381 78),Z6942,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3333,(R Z7448 u94 94),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3603,Z7638,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),Z5174,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1917 117),(R Z5870 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2673,Z7105,Z2673,Z2673⟩⟩,⟨⟨Z334,Z3801,(R Z7784 u47 47),Z334⟩,⟨Z1175,(R Z5338 u62 62),Z1175,Z1175⟩,⟨Z2145,(R Z6661 u47 47),Z2145,Z2145⟩,⟨(R u117 Z2847 117),Z7221,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4364 u62 62) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1346,(R (R (R Z5506 u62 62) u91 91) u124 124),Z1346,Z1346⟩,⟨Z2256,(R Z6860 u47 47),Z2256,Z2256⟩,⟨Z3066,Z7344,Z3066,Z3066⟩⟩,⟨⟨(R u15 Z767 15),(R Z4662 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5760,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2454,Z6980,Z2454,Z2454⟩,⟨Z3380,Z7468,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3675,Z7661,(R u4 Z155 4)⟩,⟨(R u117 Z1059 117),(R Z5213 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1998 u47 47),Z6213,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2721 53),Z7126,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3840,(R Z7827 u47 47),(R u68 Z372 68)⟩,⟨(R u96 Z1210 96),(R Z5401 u62 62),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2174,Z6725,Z2174,Z2174⟩,⟨(R u128 Z2905 128),Z7243,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4420,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1410,Z5554,Z1410,Z1410⟩,⟨(R Z2291 u124 124),Z6902,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u128 Z3198 128),(R Z7389 u47 47),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4713 u62 62),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u114 Z1746 114),(R Z5784 u62 62),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u128 Z2488 128),Z7010,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3469,(R Z7502 u94 94),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3543,(R Z7568 u94 94),(R u1 Z15 1)⟩,⟨Z935,(R Z5077 u103 103),Z935,Z935⟩,⟨(R u4 Z1825 4),(R Z5821 u62 62),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u114 Z2602 114),(R Z7050 u47 47),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u1 Z176 1),Z3727,Z7714,(R u1 Z176 1)⟩,⟨Z1114,Z5270,Z1114,Z1114⟩,⟨(R (R Z2078 u102 102) u103 103),Z6469,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u117 Z2750 117),Z7177,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z436,(R Z4179 u124 124),Z436,Z436⟩,⟨(R u121 Z1271 121),(R Z5464 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2216,(R Z6790 u47 47),Z2216,Z2216⟩,⟨(R u121 Z2941 121),Z7279,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4588,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1497 u94 94),(R Z5585 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2346,Z6926,Z2346,Z2346⟩,⟨(R u128 Z3304 128),Z7429,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3581,(R Z7602 u47 47),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),Z5153,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1862 68),(R Z5848 u62 62),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2648,(R Z7079 u47 47),Z2648,Z2648⟩⟩,⟨⟨(R u78 Z268 78),Z3762,(R Z7755 u94 94),(R u78 Z268 78)⟩,⟨Z1151,Z5297,Z1151,Z1151⟩,⟨(R u121 Z2115 121),(R (R Z6560 u47 47) u94 94),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u53 Z2810 53),Z7198,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u15 Z505 15),(R Z4305 u62 62),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1328,(R Z5489 u91 91),Z1328,Z1328⟩,⟨Z2237,Z6831,Z2237,Z2237⟩,⟨(R u57 Z3002 57),(R Z7317 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4635,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u15 Z1572 15),(R (R Z5745 u62 62) u103 103),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u78 Z2393 78),Z6953,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨Z3341,Z7453,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3632,(R Z7644 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1018,Z5183,Z1018,Z1018⟩,⟨(R u38 Z1935 38),Z5985,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2684,Z7110,Z2684,Z2684⟩⟩,⟨⟨(R u4 Z341 4),Z3809,Z7789,(R u4 Z341 4)⟩,⟨Z1179,Z5378,Z1179,Z1179⟩,⟨Z2154,(R Z6677 u47 47),Z2154,Z2154⟩,⟨(R Z2880 u64 64),Z7225,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4388,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1363,(R Z5534 u103 103),Z1363,Z1363⟩,⟨Z2266,(R Z6875 u47 47),Z2266,Z2266⟩,⟨(R Z3074 u64 64),(R Z7353 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4667 u62 62),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u1 Z1663 1),(R Z5765 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,(R Z6989 u47 47),Z2472,Z2472⟩,⟨Z3415,Z7474,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3683,(R Z7679 u47 47),(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),(R (R Z5220 u62 62) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2030,(R Z6284 u47 47),Z2030,Z2030⟩,⟨(R u53 Z2726 53),(R Z7135 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3860,Z7838,(R u68 Z379 68)⟩,⟨(R u96 Z1217 96),(R Z5413 u62 62),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2178,Z6736,Z2178,Z2178⟩,⟨(R u57 Z2917 57),(R Z7248 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4533 u103 103),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u96 Z1431 96),Z5562,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2295,Z6906,Z2295,Z2295⟩,⟨(R Z3233 u64 64),Z7400,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z869,Z4719,Z869,Z869⟩,⟨Z1770,(R Z5788 u62 62),Z1770,Z1770⟩,⟨(R u128 Z2492 128),(R Z7019 u47 47),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3479,Z7513,Z3479,Z3479⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,(R Z7578 u94 94),(R u65 Z20 65)⟩,⟨Z942,(R Z5088 u91 91),Z942,Z942⟩,⟨(R u4 Z1833 4),(R Z5830 u62 62),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u114 (R Z2608 u113 113) 114),Z7062,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨(R u65 Z206 65),Z3733,Z7723,(R u65 Z206 65)⟩,⟨(R Z1124 u94 94),Z5276,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2082 u102 102),(R Z6493 u94 94),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u53 (R u38 Z2756 38) 53),Z7182,(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩⟩,⟨⟨Z464,(R Z4196 u91 91),Z464,Z464⟩,⟨Z1288,(R (R Z5470 u91 91) u124 124),Z1288,Z1288⟩,⟨Z2221,Z6800,Z2221,Z2221⟩,⟨(R u57 Z2949 57),Z7285,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4610 u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5715 u62 62) u103 103),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u38 Z2350 38),Z6930,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u128 (R Z3311 u124 124) 128),Z7435,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3589,Z7616,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),Z5158,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,(R Z5852 u62 62),Z1871,Z1871⟩,⟨(R Z2660 u113 113),Z7086,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u15 Z296 15),Z3787,(R (R Z7760 u47 47) u94 94),(R u15 Z296 15)⟩,⟨Z1156,(R (R Z5310 u62 62) u124 124),Z1156,Z1156⟩,⟨(R u121 Z2123 121),Z6581,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2820 53),(R Z7205 u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4310,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1335 u94 94),(R Z5493 u91 91),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2241,(R Z6839 u94 94),Z2241,Z2241⟩,⟨(R u57 Z3012 57),Z7330,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4639 u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1588 96),(R Z5749 u103 103),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2433,Z6967,Z2433,Z2433⟩,⟨Z3355,Z7457,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3641,(R Z7648 u94 94),(R u4 Z144 4)⟩,⟨(R u53 Z1036 53),(R Z5191 u124 124),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u38 Z1942 38),(R Z6061 u94 94),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u114 Z2693 114),(R Z7115 u47 47),(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u4 Z351 4),Z3828,(R Z7800 u47 47),(R u4 Z351 4)⟩,⟨Z1186,(R Z5388 u62 62),Z1186,Z1186⟩,⟨Z2162,(R Z6704 u47 47),Z2162,Z2162⟩,⟨(R u128 Z2893 128),Z7232,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4396,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1367,Z5543,Z1367,Z1367⟩,⟨Z2270,Z6886,Z2270,Z2270⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7365,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z811,Z4671,Z811,Z811⟩,⟨(R u65 Z1694 65),Z5770,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6998 u47 47) u94 94),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3422,Z7479,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3707,(R Z7689 u94 94),(R u68 Z164 68)⟩,⟨Z1079,Z5228,Z1079,Z1079⟩,⟨Z2035,Z6329,Z2035,Z2035⟩,⟨(R u53 Z2731 53),Z7150,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3866,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1223 96),(R Z5417 u62 62),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2184,Z6746,Z2184,Z2184⟩,⟨(R u57 Z2926 57),Z7257,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z618,(R (R Z4546 u62 62) u103 103),Z618,Z618⟩,⟨Z1450,Z5567,Z1450,Z1450⟩,⟨Z2320,Z6911,Z2320,Z2320⟩,⟨(R u128 Z3242 128),Z7411,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z891,(R (R Z4724 u62 62) u124 124),Z891,Z891⟩,⟨Z1788,Z5795,Z1788,Z1788⟩,⟨(R u128 Z2497 128),Z7027,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3493,Z7518,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,(R Z7585 u47 47),(R u65 Z24 65)⟩,⟨(R Z967 u91 91),(R Z5101 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1838 4),Z5834,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2613,Z7070,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z213 65),Z3739,Z7728,(R u65 Z213 65)⟩,⟨(R Z1128 u94 94),Z5285,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2091 57),(R Z6524 u47 47),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2783 117),Z7186,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4245 u62 62),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1302,(R (R Z5478 u91 91) u124 124),Z1302,Z1302⟩,⟨Z2225,(R Z6815 u47 47),Z2225,Z2225⟩,⟨(R u121 Z2978 121),Z7295,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4618,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1564,(R (R Z5729 u103 103) u124 124),Z1564,Z1564⟩,⟨Z2375,(R Z6936 u94 94),Z2375,Z2375⟩,⟨Z3323,(R Z7441 u47 47),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3595,(R Z7627 u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),Z5168,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 (R u38 Z1881 38) 53),(R (R Z5866 u62 62) u124 124),(R u53 (R u38 Z1881 38) 53),(R u53 (R u38 Z1881 38) 53)⟩,⟨(R Z2665 u113 113),Z7096,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R Z328 u79 79),Z3794,(R Z7779 u47 47),(R Z328 u79 79)⟩,⟨Z1167,(R Z5326 u91 91),Z1167,Z1167⟩,⟨Z2131,(R Z6644 u47 47),Z2131,Z2131⟩,⟨(R u117 Z2834 117),Z7216,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z546,(R (R Z4358 u91 91) u124 124),Z546,Z546⟩,⟨(R Z1339 u94 94),(R Z5502 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2248,Z6850,Z2248,Z2248⟩,⟨(R u121 Z3036 121),Z7337,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4648,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5754,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R Z2450 u79 79),Z6976,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3373,Z7463,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3649,Z7655,(R u4 Z151 4)⟩,⟨(R u53 Z1043 53),Z5204,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u38 Z1948 38),(R Z6129 u94 94),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2699,Z7122,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z365 68),Z3833,Z7819,(R u68 Z365 68)⟩,⟨Z1198,(R Z5395 u62 62),Z1198,Z1198⟩,⟨Z2167,Z6718,Z2167,Z2167⟩,⟨(R u128 Z2900 128),Z7236,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4414 u62 62),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1398,(R Z5548 u124 124),Z1398,Z1398⟩,⟨Z2279,Z6895,Z2279,Z2279⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7377,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4700 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z5779,Z1712,Z1712⟩,⟨Z2484,Z7004,Z2484,Z2484⟩,⟨Z3462,Z7484,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3716,(R Z7695 u94 94),(R u68 Z168 68)⟩,⟨Z1090,Z5234,Z1090,Z1090⟩,⟨(R u38 Z2042 38),(R Z6392 u47 47),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u117 Z2737 117),Z7161,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3881,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1231,(R (R Z5429 u62 62) u91 91),Z1231,Z1231⟩,⟨Z2188,Z6758,Z2188,Z2188⟩,⟨(R u121 Z2930 121),(R Z7262 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4564,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1472,Z5571,Z1472,Z1472⟩,⟨Z2325,Z6915,Z2325,Z2325⟩,⟨(R u128 Z3246 128),Z7418,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z901,(R Z4731 u62 62),Z901,Z901⟩,⟨Z1799,(R Z5809 u62 62),Z1799,Z1799⟩,⟨Z2502,Z7037,Z2502,Z2502⟩,⟨Z3501,(R (R Z7528 u47 47) u94 94),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3538,(R Z7554 u47 47),(R u1 Z11 1)⟩,⟨Z917,(R Z5071 u62 62),Z917,Z917⟩,⟨(R Z1817 u103 103),Z5818,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u114 Z2599 114),Z7044,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u68 Z173 68),Z3724,Z7707,(R u68 Z173 68)⟩,⟨Z1099,(R Z5267 u103 103),Z1099,Z1099⟩,⟨Z2073,(R Z6453 u94 94),Z2073,Z2073⟩,⟨(R u117 Z2744 117),(R Z7170 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3886,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1256,(R (R Z5460 u91 91) u103 103),Z1256,Z1256⟩,⟨(R Z2212 u47 47),Z6781,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2937 121),(R Z7275 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4582 u62 62),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1490,(R Z5582 u62 62),Z1490,Z1490⟩,⟨Z2342,(R Z6922 u94 94),Z2342,Z2342⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7425,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3577,Z7599,(R u65 Z29 65)⟩,⟨(R u4 Z976 4),Z5148,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1857 68),(R Z5845 u62 62),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2645,Z7076,Z2645,Z2645⟩⟩,⟨⟨(R Z249 u14 14),Z3759,(R (R Z7738 u47 47) u94 94),(R Z249 u14 14)⟩,⟨Z1135,Z5294,Z1135,Z1135⟩,⟨(R u57 Z2100 57),(R Z6549 u94 94),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2807 53),Z7193,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z490,Z4259,Z490,Z490⟩,⟨Z1316,(R (R Z5485 u91 91) u124 124),Z1316,Z1316⟩,⟨Z2234,(R Z6826 u47 47),Z2234,Z2234⟩,⟨Z2999,Z7303,Z2999,Z2999⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4629,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u15 Z1569 15),(R (R Z5736 u62 62) u103 103),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u78 Z2384 78),(R Z6943 u47 47),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3335,(R Z7449 u94 94),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3613,(R Z7640 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5175 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5871 u62 62),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2674,Z7107,Z2674,Z2674⟩⟩,⟨⟨(R u4 Z335 4),Z3803,Z7785,(R u4 Z335 4)⟩,⟨Z1176,(R Z5366 u103 103),Z1176,Z1176⟩,⟨Z2147,(R Z6664 u47 47),Z2147,Z2147⟩,⟨(R Z2857 u103 103),Z7222,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4366 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1347,(R (R Z5507 u91 91) u124 124),Z1347,Z1347⟩,⟨Z2259,(R Z6866 u47 47),Z2259,Z2259⟩,⟨Z3068,Z7347,Z3068,Z3068⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4664 u124 124),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5761,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2465,Z6983,Z2465,Z2465⟩,⟨Z3385,Z7470,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3677,(R Z7670 u47 47),(R u4 Z156 4)⟩,⟨(R u117 Z1062 117),(R Z5214 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2001 u47 47),(R Z6224 u47 47),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2722 53),(R Z7128 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3854,(R Z7834 u47 47),(R u68 Z373 68)⟩,⟨Z1212,Z5402,Z1212,Z1212⟩,⟨Z2175,(R Z6728 u47 47),Z2175,Z2175⟩,⟨Z2908,Z7244,Z2908,Z2908⟩⟩,⟨⟨Z595,(R Z4516 u103 103),Z595,Z595⟩,⟨(R Z1415 u32 32),(R Z5557 u62 62),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2292 u124 124),Z6903,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R Z3209 u94 94),(R Z7392 u47 47),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4714 u62 62),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u114 Z1752 114),Z5785,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2489,(R Z7013 u47 47),Z2489,Z2489⟩,⟨Z3470,Z7503,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3546,Z7574,(R u1 Z16 1)⟩,⟨Z938,Z5079,Z938,Z938⟩,⟨(R u4 Z1827 4),Z5822,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u114 Z2605 114),Z7051,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u1 Z180 1),Z3729,Z7719,(R u1 Z180 1)⟩,⟨Z1115,Z5273,Z1115,Z1115⟩,⟨(R (R Z2079 u102 102) u103 103),Z6471,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u117 Z2751 117),(R Z7178 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z440,(R Z4181 u62 62),Z440,Z440⟩,⟨(R u121 Z1279 121),(R Z5465 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2217,Z6791,Z2217,Z2217⟩,⟨(R u121 Z2944 121),(R Z7280 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4596,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1498 u94 94),(R Z5586 u62 62),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2347,Z6927,Z2347,Z2347⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z7431 u47 47),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3583,Z7603,(R u65 Z33 65)⟩,⟨(R u4 Z984 4),(R Z5154 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1863 68),Z5849,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2649,Z7080,Z2649,Z2649⟩⟩,⟨⟨(R Z277 u102 102),Z3763,(R (R Z7756 u47 47) u94 94),(R Z277 u102 102)⟩,⟨Z1153,Z5303,Z1153,Z1153⟩,⟨(R u121 Z2117 121),(R Z6561 u94 94),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u53 Z2817 53),(R Z7199 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4306 u62 62),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1329,(R Z5490 u91 91),Z1329,Z1329⟩,⟨Z2238,Z6833,Z2238,Z2238⟩,⟨(R u57 Z3003 57),Z7320,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4636,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u15 Z1573 15),(R Z5746 u103 103),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2395 u102 102),(R Z6956 u47 47),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3351,Z7454,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3633,(R Z7645 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,(R Z5185 u62 62),Z1023,Z1023⟩,⟨(R u38 Z1937 38),(R Z5989 u94 94),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2689 u50 50),Z7112,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R u4 Z345 4),Z3823,(R Z7791 u47 47),(R u4 Z345 4)⟩,⟨Z1180,(R Z5380 u62 62),Z1180,Z1180⟩,⟨Z2157,(R Z6680 u47 47),Z2157,Z2157⟩,⟨(R Z2881 u64 64),Z7227,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4392,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1364,(R Z5535 u103 103),Z1364,Z1364⟩,⟨Z2267,(R Z6878 u47 47),Z2267,Z2267⟩,⟨(R Z3075 u64 64),(R (R Z7359 u47 47) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z799 78),(R Z4668 u62 62),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1680,(R Z5766 u62 62),Z1680,Z1680⟩,⟨(R (R Z2475 u47 47) u64 64),Z6990,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3417,Z7475,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3684,Z7680,(R u68 Z161 68)⟩,⟨(R u117 Z1069 117),(R Z5221 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u38 Z2032 38),Z6301,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u53 Z2727 53),Z7139,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z384,Z3861,(R Z7840 u47 47),Z384⟩,⟨(R u96 Z1219 96),Z5414,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2180,Z6737,Z2180,Z2180⟩,⟨(R u57 Z2920 57),(R Z7251 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z613 15),(R Z4540 u103 103),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u96 Z1432 96),(R Z5563 u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2316 u47 47),(R Z6907 u94 94),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7402,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z885,(R (R Z4721 u62 62) u124 124),Z885,Z885⟩,⟨Z1777,Z5789,Z1777,Z1777⟩,⟨Z2493,Z7022,Z2493,Z2493⟩,⟨Z3488,Z7514,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3551,Z7579,(R u65 Z21 65)⟩,⟨Z956,(R Z5093 u91 91),Z956,Z956⟩,⟨(R u4 Z1834 4),Z5831,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u114 (R Z2609 u113 113) 114),(R Z7065 u47 47),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u65 Z207 65),Z3735,(R Z7724 u47 47),(R u65 Z207 65)⟩,⟨Z1125,Z5278,Z1125,Z1125⟩,⟨Z2083,Z6497,Z2083,Z2083⟩,⟨(R u53 Z2757 53),Z7183,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z465 u14 14),Z4200,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1291,(R (R Z5471 u62 62) u91 91),Z1291,Z1291⟩,⟨Z2222,(R Z6803 u47 47),Z2222,Z2222⟩,⟨(R u57 Z2950 57),(R Z7287 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4612 u124 124),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R Z5723 u62 62) u103 103),(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z1523 u14 14) u32 32) u62 62)⟩,⟨(R u38 Z2353 38),Z6933,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3317,Z7438,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3591,Z7619,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),(R Z5162 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 (R u38 Z1874 38) 53),(R Z5863 u124 124),(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨(R Z2661 u113 113),Z7089,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u15 Z301 15),Z3789,(R (R Z7763 u47 47) u94 94),(R u15 Z301 15)⟩,⟨Z1160,(R Z5311 u124 124),Z1160,Z1160⟩,⟨(R u121 Z2125 121),(R Z6589 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2821 53),Z7206,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4328 u91 91) u103 103),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1336 u94 94),(R Z5499 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2242,(R Z6842 u94 94),Z2242,Z2242⟩,⟨(R u57 Z3013 57),Z7332,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4642 u62 62),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1594,(R (R (R Z5750 u62 62) u103 103) u124 124),Z1594,Z1594⟩,⟨Z2439,(R Z6968 u47 47),Z2439,Z2439⟩,⟨Z3357,(R Z7458 u47 47),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3642,(R (R Z7649 u47 47) u94 94),(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),(R Z5192 u62 62),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u38 Z1945 38),Z6065,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u114 Z2695 114),Z7116,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u4 Z352 4),Z3829,(R Z7805 u47 47),(R u4 Z352 4)⟩,⟨Z1189,Z5390,Z1189,Z1189⟩,⟨Z2163,Z6713,Z2163,Z2163⟩,⟨(R u128 Z2894 128),Z7233,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4408,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1394,Z5544,Z1394,Z1394⟩,⟨Z2272,Z6889,Z2272,Z2272⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7367 u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4672,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R Z5771 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2480 u64 64),Z7001,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3424,(R Z7480 u47 47),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3708,(R Z7691 u94 94),(R u68 Z165 68)⟩,⟨Z1082,Z5231,Z1082,Z1082⟩,⟨Z2038,Z6336,Z2038,Z2038⟩,⟨(R u53 Z2732 53),(R Z7155 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3868,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,(R Z5424 u91 91),Z1224,Z1224⟩,⟨Z2185,Z6751,Z2185,Z2185⟩,⟨(R u57 Z2927 57),Z7259,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z619,(R (R Z4548 u62 62) u103 103),Z619,Z619⟩,⟨Z1469,Z5568,Z1469,Z1469⟩,⟨(R Z2321 u47 47),Z6912,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u128 Z3243 128),Z7412,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z895,(R Z4726 u124 124),Z895,Z895⟩,⟨Z1789,(R Z5800 u62 62),Z1789,Z1789⟩,⟨Z2498,(R Z7028 u47 47),Z2498,Z2498⟩,⟨Z3495,(R Z7519 u47 47),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,Z7586,(R u65 Z25 65)⟩,⟨(R Z968 u91 91),(R Z5113 u62 62),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1848 68),(R (R Z5835 u62 62) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2623,Z7071,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z214 65),Z3741,(R Z7730 u47 47),(R u65 Z214 65)⟩,⟨Z1129,(R Z5289 u124 124),Z1129,Z1129⟩,⟨(R u57 Z2093 57),(R Z6533 u94 94),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7189,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨Z476,(R Z4246 u62 62),Z476,Z476⟩,⟨Z1305,(R (R Z5479 u62 62) u91 91),Z1305,Z1305⟩,⟨Z2226,Z6816,Z2226,Z2226⟩,⟨(R u121 Z2979 121),Z7296,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4621,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u15 Z1565 15),(R (R Z5730 u62 62) u103 103),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2377,Z6937,Z2377,Z2377⟩,⟨Z3325,Z7442,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3596,(R Z7633 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),(R Z5169 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1885 53),(R Z5867 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2666,Z7098,Z2666,Z2666⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3797,Z7780,(R (R Z329 u79 79) u103 103)⟩,⟨Z1169,Z5331,Z1169,Z1169⟩,⟨Z2136,Z6653,Z2136,Z2136⟩,⟨(R u117 Z2836 117),(R Z7217 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4361 u62 62) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1340 u94 94),(R (R Z5503 u91 91) u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2253,Z6851,Z2253,Z2253⟩,⟨(R u121 Z3037 121),Z7338,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4653,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5756,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6977,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3375,Z7464,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3651,Z7656,(R u4 Z152 4)⟩,⟨(R u117 Z1053 117),(R Z5206 u62 62),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u38 Z1950 38),(R Z6160 u47 47),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u114 Z2704 114),Z7123,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R u68 Z366 68),Z3835,Z7821,(R u68 Z366 68)⟩,⟨(R Z1203 u32 32),Z5396,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2169,Z6719,Z2169,Z2169⟩,⟨(R u128 Z2902 128),(R Z7238 u94 94),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4415 u62 62),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1403,(R Z5549 u62 62),Z1403,Z1403⟩,⟨Z2281,(R Z6898 u47 47),Z2281,Z2281⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7383,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4701 u62 62),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1736 u50 50),(R Z5781 u62 62),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2485,Z7005,Z2485,Z2485⟩,⟨Z3463,(R Z7486 u47 47),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3718,Z7699,(R u68 Z169 68)⟩,⟨Z1091,(R Z5258 u103 103),Z1091,Z1091⟩,⟨(R u38 Z2044 38),(R Z6409 u94 94),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u117 Z2739 117),(R Z7164 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3882,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R Z5430 u91 91),Z1235,Z1235⟩,⟨Z2189,(R Z6761 u47 47),Z2189,Z2189⟩,⟨(R u121 Z2931 121),Z7263,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4569,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1473,Z5577,Z1473,Z1473⟩,⟨Z2330,Z6917,Z2330,Z2330⟩,⟨(R u128 Z3247 128),(R Z7420 u47 47),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u114 Z903 114),(R Z4732 u62 62),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1805,(R Z5812 u62 62),Z1805,Z1805⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7038,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3505,Z7533,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39916 ok39916)
