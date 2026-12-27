import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s30358 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506533) (lf 90117) (lf 90117)) (node (lf 3288670245) (lf 138546787516444) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 9371900865823608832078) (lf 15638143177) (lf 15638143177)) (node (lf 7584194637) (lf 6493992592248802672672) (lf 7584194637) (lf 7584194637))) (node (node (lf 2885902347) (lf 139646432673799) (lf 2885902347) (lf 2885902347)) (node (lf 97318524477583) (lf 117659824472116) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901283135817486237712) (lf 936838890701586468) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980549845) (lf 6789194543922755797030) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161240211) (lf 1135019265209892940) (lf 14161240211) (lf 14161240211)) (node (lf 8120639513) (lf 138550948364346) (lf 8120639513) (lf 8120639513)) (node (lf 1108004270019068054) (lf 17181016076) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3195139) (lf 140749837156408) (lf 3195139) (lf 3195139))) (node (node (lf 10478020867438799962132) (lf 13825064988) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1441185969646010416) (lf 918836586618650682) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 140752589619360) (lf 103364025614356) (lf 140752589619360) (lf 140752589619360)) (lf 3522869))) (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 11677679662) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386436) (lf 1144027563506466894) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449731119) (lf 6936804522011184791584) (lf 7449731119) (lf 7449731119))) (node (node (lf 13758472331) (lf 927840488210939956) (lf 13758472331) (lf 13758472331)) (node (lf 62125695688721) (lf 7600977391653600460852) (lf 62125695688721) (lf 62125695688721)) (node (lf 5839167571) (lf 5903597691702104670220) (lf 5839167571) (lf 5839167571)) (node (lf 13872496543863466164312) (lf 140748629196838) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1237015) (lf 117655797940229) (lf 1237015) (lf 1237015)) (node (lf 94905178124557991190806554) (lf 125358150811726) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103972048137830297584074776) (lf 1153018271159943182) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3162383) (lf 882809986878046270) (lf 3162383) (lf 3162383))) (node (node (lf 104463940632718) (lf 1026922976333217820) (lf 104463940632718) (lf 104463940632718)) (node (lf 55531042086981) (lf 954865383637680186) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008067021611172) (lf 84672461881366) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3260741))) (node (node (node (lf 1351813) (lf 3506557) (lf 1351813) (lf 1351813)) (node (lf 12684976293) (lf 7600977388355065577518) (lf 12684976293) (lf 12684976293)) (node (lf 1062963875027648652) (lf 117655261102166) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 958547) (lf 7674728328156437577760) (lf 958547) (lf 958547))) (node (node (lf 5435957263) (lf 14362386518) (lf 5435957263) (lf 5435957263)) (node (lf 12550824083) (lf 954862084565925940) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486623764) (lf 7010483400919983849484) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 14020088513050675347516) (lf 1153025970023153712) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825475609) (lf 1144037459580928096) (lf 3825475609) (lf 3825475609)) (node (lf 33539064504349) (lf 14362214486) (lf 33539064504349) (lf 33539064504349)) (node (lf 12765696389844703002698) (lf 140747018584078) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162395) (lf 140750642462788) (lf 3162395) (lf 3162395))) (node (node (lf 12013838499) (lf 1026933971449659420) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 9298167921729048674362) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454227497) (lf 104463671476246) (lf 62129454227497) (lf 62129454227497)) (lf 3260753))) (node (node (node (lf 1646727) (lf 102263507337244) (lf 1646727) (lf 1646727)) (node (lf 1062952877562298508) (lf 1008901980485795886) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 131405532684431) (lf 139646433362010) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056403) (lf 7674638258362913259556) (lf 2056403) (lf 2056403))) (node (node (lf 14027202705) (lf 17046683655) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447589) (lf 9371954894725486215220) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775721031) (lf 101164465455116) (lf 52232775721031) (lf 52232775721031)) (node (lf 141304358953199) (lf 1153024871048380472) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 50031738724379) (lf 1008901980485435420) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705583) (lf 15301804132) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913288357932668993614) (lf 8560009907512451268628) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3227943) (lf 17181638744) (lf 3227943) (lf 3227943))) (node (node (lf 125906229469349) (lf 1144031961552699420) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047028807) (lf 9371900864724097204300) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 6936804518712649908250) (lf 614443) (lf 614443)) (lf 3490139)))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 7046832169) (lf 1144052852273938460) (lf 7046832169) (lf 7046832169)) (node (lf 6107553867) (lf 963883578008715342) (lf 6107553867) (lf 6107553867)) (node (lf 16980484325) (lf 7674584212968361459744) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 927837189676056622) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 12080578612) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858316945) (lf 140749837197368) (lf 114912858316945) (lf 114912858316945)) (node (lf 16443416757) (lf 6936804525309719674918) (lf 16443416757) (lf 16443416757))) (node (node (lf 46732801187861) (lf 1008919575154917454) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416614552) (lf 117661435084876) (lf 12416614552) (lf 12416614552)) (node (lf 1777753) (lf 81373390077966) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 855787289602146364) (lf 3514795) (lf 3514795))) (node (node (lf 12819112091) (lf 15033171996) (lf 12819112091) (lf 12819112091)) (node (lf 1441184869865881632) (lf 7896134307331279798330) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 811075) (lf 1153025968144105492) (lf 811075) (lf 811075)) (lf 3440955))) (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 3959775267) (lf 11677925422) (lf 3959775267) (lf 3959775267)) (node (lf 114912724082885) (lf 9371909876321398472788) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718415) (lf 828750298675085344) (lf 17114718415) (lf 17114718415))) (node (node (lf 9961448974183116652550) (lf 1008905279020367877) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879702697) (lf 9371864822732938641460) (lf 11879702697) (lf 11879702697)) (node (lf 6107586579) (lf 78074720927756) (lf 6107586579) (lf 6107586579)) (node (lf 1024123) (lf 101166881374256) (lf 1024123) (lf 1024123))) (node (node (lf 1252047976952643590) (lf 125353251864666) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 103916399648939) (lf 139651802185806) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709622509769) (lf 1153022669206519822) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326223) (lf 1153040264614051902) (lf 3326223) (lf 3326223))) (node (node (lf 10625756950164750401552) (lf 1144016568389681180) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 117111747289283) (lf 8412679170193105797178) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040927431) (lf 6789140491931134230550) (lf 16040927431) (lf 16040927431)) (lf 3227975))) (node (node (node (lf 319495) (lf 3408255) (lf 319495) (lf 319495)) (node (lf 11879620749) (lf 927837186790375470) (lf 11879620749) (lf 11879620749)) (node (lf 44535523106831) (lf 1008923971792142422) (lf 44535523106831) (lf 44535523106831)) (node (lf 974899) (lf 108862389141536) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 15033171973) (lf 3288604689) (lf 3288604689)) (node (lf 33538661834773) (lf 963869282344288308) (lf 33538661834773) (lf 33538661834773)) (node (lf 117112149942421) (lf 8560009903114404757516) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445872513900345131196) (lf 936845485825196080) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10805780631) (lf 1144039658604183652) (lf 10805780631) (lf 10805780631)) (node (lf 8389107765) (lf 15033172058) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825607806998102042) (lf 6789095454835348815892) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3522845) (lf 13288325190) (lf 3522845) (lf 3522845))) (node (node (lf 801734203301724323) (lf 116554273030172) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 118211393167559) (lf 9371972912422530613306) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642281) (lf 118757322850326) (lf 66528037642281) (lf 66528037642281)) (lf 3490133))) (node (node (node (lf 1646725) (lf 113254932381701) (lf 1646725) (lf 1646725)) (node (lf 34637904994343) (lf 1144009971320176686) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071971074416623758) (lf 1135030259722092640) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2007157) (lf 101166076067876) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 102263507779642) (lf 1812111379) (lf 1812111379)) (node (lf 103915996881045) (lf 1135006070466281524) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151174) (lf 846753702068322316) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445881521099734106302) (lf 1153025970560024632) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12550627467) (lf 918833285130780700) (lf 12550627467) (lf 12550627467)) (node (lf 17114325167) (lf 16912449648) (lf 17114325167) (lf 17114325167)) (node (lf 53332689952801) (lf 6789194534027151147028) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 2097246) (lf 3244331) (lf 3244331))) (node (node (lf 10846892702916925472774) (lf 8053800988) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973352521) (lf 963882478497087564) (lf 5973352521) (lf 5973352521)) (node (lf 1941707) (lf 846761398649716762) (lf 1941707) (lf 1941707)) (lf 3318163)))) (node (node (node (node (lf 548883) (lf 3457393) (lf 548883) (lf 548883)) (node (lf 12416524455) (lf 810743596478529582) (lf 12416524455) (lf 12416524455)) (node (lf 13758980291) (lf 113257214591054) (lf 13758980291) (lf 13758980291)) (node (lf 2072813) (lf 7674593220167616217120) (lf 2072813) (lf 2072813))) (node (node (lf 11476885643) (lf 1026916381478387758) (lf 11476885643) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 7600896326860307644468) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085556881) (lf 16845881406) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800663) (lf 846767995719483430) (lf 8523800663) (lf 8523800663))) (node (node (lf 83418980840616371656237060) (lf 1135020364721520718) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1531963) (lf 13691125836) (lf 1531963) (lf 1531963)) (node (lf 66526963769431) (lf 6789122473134578204686) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211529) (lf 118759872987196) (lf 3211529) (lf 3211529))) (node (node (lf 10403111055) (lf 16912449564) (lf 10403111055) (lf 10403111055)) (node (lf 13624713411) (lf 927843785336537146) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280644) (lf 114359142055956) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 7600896323561772761134) (lf 1400995) (lf 1400995)) (node (lf 114912724033677) (lf 1144030862041104468) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913457) (lf 7969840204539308245024) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13892722831) (lf 1144013270325116980) (lf 13892722831) (lf 13892722831)) (node (lf 3959857203) (lf 8265069185507607035956) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 7231790286609372577804) (lf 14430134467) (lf 14430134467)) (node (lf 2072827) (lf 7674692308155511570480) (lf 2072827) (lf 2072827))) (node (node (lf 963853893275631750) (lf 8926462042) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227824150620029082) (lf 125358553464916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008925627905638600) (lf 104463134605326) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3277077) (lf 140750239809598) (lf 3277077) (lf 3277077))) (node (node (lf 1335331) (lf 1026932871938015260) (lf 1335331) (lf 1335331)) (node (lf 125908377215173) (lf 9371909862027747311674) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040648871) (lf 96767089967126) (lf 16040648871) (lf 16040648871)) (lf 3391821))) (node (node (node (lf 1368199) (lf 3539327) (lf 1368199) (lf 1368199)) (node (lf 12684927117) (lf 9371873826633658515502) (lf 12684927117) (lf 12684927117)) (node (lf 100949364581849158054887438) (lf 1135024762163953750) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 111830139851395718072385586) (lf 1153035864554209312) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715087) (lf 15301910628) (lf 10805715087) (lf 10805715087)) (node (lf 33538661720085) (lf 9371909858729212428340) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704470204565) (lf 90169349013516) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089087) (lf 17181311024) (lf 2089087) (lf 2089087))) (node (node (lf 12416393365) (lf 138547391594616) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021045) (lf 16912449626) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690001999) (lf 6493974571253223391252) (lf 53332690001999) (lf 53332690001999)) (node (lf 3457315) (lf 1153040265822011472) (lf 3457315) (lf 3457315))) (node (node (lf 88255274414891845003001860) (lf 116556286296092) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893165251) (lf 1144016568390189114) (lf 13893165251) (lf 13893165251)) (node (lf 893027) (lf 1153049058022850582) (lf 893027) (lf 893027)) (lf 3178841))) (node (node (node (lf 1384601) (lf 125353251864604) (lf 1384601) (lf 1384601)) (node (lf 34637770711055) (lf 9298185929530488422446) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434573) (lf 138546787582064) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121131061) (lf 7674701308757696561188) (lf 8121131061) (lf 8121131061))) (node (node (lf 10134659219) (lf 1135009369605242938) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 113262180548666) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 1153025967607234572) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304359002337) (lf 936849883871707192) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 33537319477275) (lf 98962086723612) (lf 33537319477275) (lf 33537319477275)) (node (lf 4228358177) (lf 139654889193596) (lf 4228358177) (lf 4228358177)) (node (lf 1585320401457250336) (lf 96766955749396) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3309873)) (node (node (lf 11745435815) (lf 123152819290140) (lf 11745435815) (lf 11745435815)) (node (lf 14027399367) (lf 9371954907919625748556) (lf 14027399367) (lf 14027399367)) (node (lf 1958059) (lf 114359544709146) (lf 1958059) (lf 1958059)) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (node (lf 15637749925) (lf 112161863598126) (lf 15637749925) (lf 15637749925)) (node (lf 927853687049044106) (lf 1008919573745631310) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584211023) (lf 7674638256163890004000) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887580933094851559428) (lf 1144009971790233646) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8781505959233624260750) (lf 837768494254080052) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1008921229322190992) (lf 14496325720) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 66528440295513) (lf 114360350015526) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 810731505810817156) (lf 116557159006292) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550665770) (lf 116562057658446) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526963769417) (lf 91268994875406) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326217) (lf 127555966140476) (lf 3326217) (lf 3326217))) (node (node (lf 87971266216078) (lf 954865381221548060) (lf 87971266216078) (lf 87971266216078)) (node (lf 945866985711370435) (lf 7896161328929044070458) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 134705812644005) (lf 127553281785876) (lf 134705812644005) (lf 134705812644005)) (lf 3547567))) (node (node (node (lf 303109) (lf 3391869) (lf 303109) (lf 303109)) (node (lf 12550758563) (lf 8264979110216524578862) (lf 12550758563) (lf 12550758563)) (node (lf 936861435992506508) (lf 1135023662652391508) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13577312605488510795824) (lf 7674701306558673305632) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1187857) (lf 13825515598) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 7896161325630509187124) (lf 12550840499) (lf 12550840499)) (node (lf 48933972369477) (lf 82472767504396) (lf 48933972369477) (lf 48933972369477)) (node (lf 1711436586065756268) (lf 1153024870511509552) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5972893719) (lf 1026943869269082208) (lf 5972893719) (lf 5972893719)) (node (lf 1548349) (lf 139652204838996) (lf 1548349) (lf 1548349)) (node (lf 1008925627905540248) (lf 114358739402766) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3227927) (lf 1153035866970128452) (lf 3227927) (lf 3227927))) (node (node (lf 3422871587) (lf 1144026463994478620) (lf 3422871587) (lf 3422871587)) (node (lf 8412670170696942895236) (lf 102262635184186) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135255903748262) (lf 1153022669743390742) (lf 135255903748262) (lf 135255903748262)) (lf 3457359))) (node (node (node (lf 79791760605869320014184452) (lf 229381) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 846773498378748044) (lf 8412679163596036030510) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 131405666967751) (lf 123152819290202) (lf 131405666967751) (lf 131405666967751)) (node (lf 2007219) (lf 17181179936) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 983047) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740181) (lf 1144013269855060020) (lf 101716973740181) (lf 101716973740181)) (node (lf 9002984002601856041108) (lf 7010555458514021908492) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884496544902529086) (lf 7674692312553558081592) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14564139161) (lf 918829986595848220) (lf 14564139161) (lf 14564139161)) (node (lf 1564735) (lf 15033368672) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 7231844334202947633172) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260709) (lf 140751447769168) (lf 3260709) (lf 3260709))) (node (node (lf 12148056227) (lf 1008923970718318620) (lf 12148056227) (lf 12148056227)) (node (lf 1646665) (lf 8412643151291691417676) (lf 1646665) (lf 1646665)) (node (lf 909387) (lf 8560009910810986151962) (lf 909387) (lf 909387)) (lf 3359067))) (node (node (node (lf 1138699) (lf 8926461980) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122137102) (lf 102266661453876) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62128917192781) (lf 16845586458) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852564565) (lf 11006623780) (lf 7852564565) (lf 7852564565))) (node (node (lf 10403111059) (lf 112159112249420) (lf 10403111059) (lf 10403111059)) (node (lf 3825639465) (lf 123157785346106) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 1153035863212032012) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304291885280) (lf 1153040264211398712) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 18143888187405) (lf 98964099989532) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094107697) (lf 918836584605384762) (lf 4094107697) (lf 4094107697)) (node (lf 141302345441441) (lf 8560117993903508357140) (lf 141302345441441) (lf 141302345441441)) (lf 3309875)) (node (node (lf 2751782949) (lf 125352379449372) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 1144026463994773580) (lf 14564270277) (lf 14564270277)) (node (lf 1126030764565676202) (lf 127553684439066) (lf 1126030764565676202) (lf 1126030764565676202)) (lf 3375461))))) (node (node (node (node (node (lf 155653) (lf 3359083) (lf 155653) (lf 155653)) (node (lf 3825541157) (lf 139646433361948) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 963883575995449422) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 6789140497428692369440) (lf 8389501029) (lf 8389501029))) (node (node (lf 9597722763) (lf 11678031918) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155279) (lf 12080332852) (lf 105015240155279) (lf 105015240155279)) (node (lf 101553901350691461298454544) (lf 936845486160740400) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16980549813) (lf 96768163708966) (lf 16980549813) (lf 16980549813))) (node (node (lf 7748434236364146507923) (lf 954876379626373198) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511308765289616048152) (lf 139650460008506) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076770979996205891734) (lf 140746884366348) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227907) (lf 7674701321951836094524) (lf 3227907) (lf 3227907))) (node (node (lf 10478020867438799912972) (lf 14227767324) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1441185969646010400) (lf 9298077849736501100602) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 140752589553824) (lf 846758100114833428) (lf 140752589553824) (lf 140752589553824)) (lf 3309881))) (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 3154468899) (lf 123156980039726) (lf 3154468899) (lf 3154468899)) (node (lf 100344827885064449117683724) (lf 963886874530332756) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2089199) (lf 7010591498306157215776) (lf 2089199) (lf 2089199))) (node (node (lf 13758505101) (lf 927840488345157684) (lf 13758505101) (lf 13758505101)) (node (lf 7583703081) (lf 918833286070501428) (lf 7583703081) (lf 7583703081)) (node (lf 6107603027) (lf 6493893502061884063756) (lf 6107603027) (lf 6107603027)) (node (lf 13872496543863466164280) (lf 6936804530807277813808) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1252013892092182534) (lf 117656670634070) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 105016045559987) (lf 13825343566) (lf 105016045559987) (lf 105016045559987)) (node (lf 123709622509781) (lf 6936804512115580141582) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211535) (lf 114361960628286) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 102262098051100) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 9371900854828492554298) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1062977070777794724) (lf 6789122477532624715798) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3342661))) (node (node (node (lf 1613957) (lf 3539325) (lf 1613957) (lf 1613957)) (node (lf 11476967565) (lf 8265060175009817395246) (lf 11476967565) (lf 11476967565)) (node (lf 1695823) (lf 117655797973078) (lf 1695823) (lf 1695823)) (node (lf 958515) (lf 107762877497376) (lf 958515) (lf 958515))) (node (node (lf 2214731789) (lf 737285) (lf 2214731789) (lf 2214731789)) (node (lf 837768498751226002) (lf 954862085102796852) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12544308434414017740820) (lf 7674566187574735667212) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141304224719037) (lf 107763951239216) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5972959257) (lf 125353251962980) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860085) (lf 14362280022) (lf 68723570860085) (lf 68723570860085)) (node (lf 12765696389844703002650) (lf 5903633724897170210836) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195163) (lf 1153049061109858372) (lf 3195163) (lf 3195163))) (node (node (lf 11476983971) (lf 113257214492700) (lf 11476983971) (lf 11476983971)) (node (lf 12027628456416746422278) (lf 9371954898024021098554) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500738633) (lf 1153025968278323222) (lf 66527500738633) (lf 66527500738633)) (lf 3342673))) (node (node (node (lf 1187973) (lf 102258473926663) (lf 1187973) (lf 1187973)) (node (lf 1062952877964951692) (lf 1026916379263713326) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1071971074416656582) (lf 139646433427546) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2056371) (lf 96768029491236) (lf 2056371) (lf 2056371))) (node (node (lf 7674638256168252850316) (lf 927843783054671879) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103916265447573) (lf 1026919678603984948) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232775720983) (lf 1153022669072302092) (lf 52232775720983) (lf 52232775720983)) (node (lf 141304358953151) (lf 7674701319752812838968) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10404224881745549475850) (lf 1026916379263352860) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12819325103) (lf 138553766936676) (lf 12819325103) (lf 12819325103)) (node (lf 1843297) (lf 1153009475469443092) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 140751984640088) (lf 3260711) (lf 3260711))) (node (node (lf 15369412773) (lf 123151745499164) (lf 15369412773) (lf 15369412773)) (node (lf 5436416069) (lf 963882476483821644) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 101165404979226) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539291)))) (node (node (node (node (lf 286731) (lf 3375473) (lf 286731) (lf 286731)) (node (lf 7046897705) (lf 98967723868206) (lf 7046897705) (lf 7046897705)) (node (lf 6107521091) (lf 9298122896727891165262) (lf 6107521091) (lf 6107521091)) (node (lf 15906676941) (lf 90170691190816) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403045515) (lf 954858787440328750) (lf 10403045515) (lf 10403045515)) (node (lf 105015105904783) (lf 138550545711156) (lf 105015105904783) (lf 105015105904783)) (node (lf 123709085573321) (lf 140754334187576) (lf 123709085573321) (lf 123709085573321)) (node (lf 1135041811574325428) (lf 101166210285606) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 83417800140907063963435012) (lf 1026933973664432206) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716906541208) (lf 13690945612) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287348821) (lf 82472901722126) (lf 53332287348821) (lf 53332287348821)) (node (lf 3547567) (lf 107764756545596) (lf 3547567) (lf 3547567))) (node (node (lf 10805764239) (lf 15301640220) (lf 10805764239) (lf 10805764239)) (node (lf 1597507) (lf 927843783860142138) (lf 1597507) (lf 1597507)) (node (lf 811043) (lf 107762072190996) (lf 811043) (lf 811043)) (lf 3473723))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 3959775243) (lf 138550143057966) (lf 3959775243) (lf 3959775243)) (node (lf 114912724082829) (lf 1008922871206723668) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718383) (lf 1153022670414479392) (lf 17114718383) (lf 17114718383))) (node (node (lf 9961593089371192508422) (lf 1026919680013271092) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11879702673) (lf 7822347327737772490804) (lf 11879702673) (lf 11879702673)) (node (lf 14430150867) (lf 6789068428839538032652) (lf 14430150867) (lf 14430150867)) (node (lf 1040507) (lf 828759094768107568) (lf 1040507) (lf 1040507))) (node (node (lf 118207768879251) (lf 7516930053) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916399648923) (lf 117661971955796) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709622509721) (lf 103363622961166) (lf 123709622509721) (lf 123709622509721)) (node (lf 3178773) (lf 12751454270) (lf 3178773) (lf 3178773))) (node (node (lf 15100813465) (lf 927853678659469340) (lf 15100813465) (lf 15100813465)) (node (lf 125907840311491) (lf 963872582355566650) (lf 125907840311491) (lf 125907840311491)) (node (lf 16577798343) (lf 6936714444521079078934) (lf 16577798343) (lf 16577798343)) (lf 3260743))) (node (node (node (lf 581639) (lf 3441023) (lf 581639) (lf 581639)) (node (lf 12685025421) (lf 8265069182209072152622) (lf 12685025421) (lf 12685025421)) (node (lf 52232238784527) (lf 9298167937122211463254) (lf 52232238784527) (lf 52232238784527)) (node (lf 811091) (lf 114359947362336) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 15033475168) (lf 5436088337) (lf 5436088337)) (node (lf 33538930286629) (lf 8265105214304626065460) (lf 33538930286629) (lf 33538930286629)) (node (lf 134704738771141) (lf 1153009474932572172) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153060609606975676) (lf 118759067680816) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12416393367) (lf 1144039658738401380) (lf 12416393367) (lf 12416393367)) (node (lf 8389107741) (lf 15301640282) (lf 8389107741) (lf 8389107741)) (node (lf 53332690034775) (lf 7674539170375017906196) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211553) (lf 17181491270) (lf 3211553) (lf 3211553))) (node (node (lf 1351717) (lf 1008922871206674460) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 1135009369001164858) (lf 13893181639) (lf 13893181639)) (node (lf 15638241449) (lf 10067099670) (lf 15638241449) (lf 15638241449)) (lf 3539285))) (node (node (node (lf 1253521) (lf 116553869918213) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 1008901981559586862) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071970524325265550) (lf 1144037459111051360) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389599349) (lf 1153022670682914852) (lf 8389599349) (lf 8389599349))) (node (node (lf 3422724115) (lf 102262634921989) (lf 3422724115) (lf 3422724115)) (node (lf 6936804533563976614036) (lf 1144013269855240244) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 1153024868095590412) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153061709118619838) (lf 107764488110136) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 102264984453258) (lf 927840484519739420) (lf 102264984453258) (lf 102264984453258)) (node (lf 139650796044462) (lf 17046683760) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332287299617) (lf 6936768486617095995412) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359023) (lf 17181769832) (lf 3359023) (lf 3359023))) (node (node (lf 1324080283297005574) (lf 138546787336220) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 7047094345) (lf 9298122895628379537484) (lf 7047094345) (lf 7047094345)) (node (lf 1941675) (lf 1153024869035114522) (lf 1941675) (lf 1941675)) (lf 3342687)))) (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (node (lf 15637749927) (lf 8264952088618760306734) (lf 15637749927) (lf 15637749927)) (node (lf 13758980235) (lf 113257751461966) (lf 13758980235) (lf 13758980235)) (node (lf 1941709) (lf 91270202834976) (lf 1941709) (lf 1941709))) (node (node (lf 13624369291) (lf 95666438012974) (lf 13624369291) (lf 13624369291)) (node (lf 8781442908838841073806) (lf 7822257255745224917044) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1008921229322191048) (lf 140754334236734) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2089207) (lf 104464745218086) (lf 2089207) (lf 2089207))) (node (node (lf 117108257235091) (lf 1144027563976278094) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638710399003) (lf 13691191372) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769429) (lf 7305631307199385174030) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227913) (lf 972880879913992252) (lf 3227913) (lf 3227913))) (node (node (lf 12819062935) (lf 17046683676) (lf 12819062935) (lf 12819062935)) (node (lf 13624729795) (lf 927843785873408058) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280612) (lf 1153035863748902932) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375425))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 1532075) (lf 7822257252446690033710) (lf 1532075) (lf 1532075)) (node (lf 130306155323533) (lf 1026937271326900308) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454063665) (lf 103364830920736) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13892706443) (lf 12483338298) (lf 13892706443) (lf 13892706443)) (node (lf 3959840803) (lf 927840486801653812) (lf 3959840803) (lf 3959840803)) (node (lf 14430134419) (lf 81373255860236) (lf 14430134419) (lf 14430134419)) (node (lf 2089211) (lf 7969840213335401267248) (lf 2089211) (lf 2089211))) (node (node (lf 1677910037) (lf 138547391594586) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150619963546) (lf 14227996756) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8265118743802991411352) (lf 1153025967741452302) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3293461) (lf 1153049060707205182) (lf 3293461) (lf 3293461))) (node (node (lf 2617548835) (lf 112157702848540) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 1008908577555562554) (lf 125908377247941) (lf 125908377247941)) (node (lf 135255904026822) (lf 1153018271696814102) (lf 135255904026822) (lf 135255904026822)) (lf 3440973))) (node (node (node (lf 1630343) (lf 8926216199) (lf 1630343) (lf 1630343)) (node (lf 15906349221) (lf 9371900848231422787630) (lf 15906349221) (lf 15906349221)) (node (lf 100949364644900102929465358) (lf 1144031961552912470) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023669) (lf 118757993938976) (lf 2023669) (lf 2023669))) (node (node (lf 11879456911) (lf 1089648) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337380) (lf 1008905279020679220) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098997070630109380) (lf 1153011673955860492) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69826975096895) (lf 140749300285488) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14563877013) (lf 139646433427461) (lf 14563877013) (lf 14563877013)) (node (lf 16980091067) (lf 17046683738) (lf 16980091067) (lf 16980091067)) (node (lf 69825498701911) (lf 6789122476433113088020) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178789) (lf 13959413840) (lf 3178789) (lf 3178789))) (node (node (lf 10773348927599102173188) (lf 1135023662652096540) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 14430036163) (lf 9372080998813587701818) (lf 14430036163) (lf 14430036163)) (node (lf 893003) (lf 6493974574551758274586) (lf 893003) (lf 893003)) (lf 3227993))) (node (node (node (lf 1646745) (lf 125351036682247) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169894) (lf 1135002771931398190) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192783) (lf 16845471756) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389566565) (lf 104464611000356) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403094675) (lf 1144016568994218042) (lf 10403094675) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 116560715481146) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 107761535320076) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304291885280) (lf 1153035866164822072) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 15944730714125) (lf 1008905279020367900) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228325425) (lf 7600977394952135344186) (lf 4228325425) (lf 4228325425)) (node (lf 1585320401054597152) (lf 6936804515414115024916) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3162419)) (node (node (lf 11745419427) (lf 1135030259721961500) (lf 11745419427) (lf 11745419427)) (node (lf 14564270279) (lf 9298185946023162839116) (lf 14564270279) (lf 14564270279)) (node (lf 2056395) (lf 1153035864151556122) (lf 2056395) (lf 2056395)) (lf 3473761)))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (node (lf 12416589993) (lf 113261375242286) (lf 12416589993) (lf 12416589993)) (node (lf 1679437) (lf 9371954909019137376334) (lf 1679437) (lf 1679437)) (node (lf 7584210991) (lf 96767761055776) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000833945388945089052676) (lf 12080685108) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 837768494790950964) (lf 1450033) (lf 1450033)) (node (lf 1008921229322158224) (lf 2056286) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 66528440295481) (lf 118758396592166) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 954846693886673028) (lf 117656670388310) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94905178124558541550665754) (lf 117661569302606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526963769369) (lf 1153012773601722382) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178765) (lf 17181409340) (lf 3178765) (lf 3178765))) (node (node (lf 104464343318678) (lf 963872580610506780) (lf 104464343318678) (lf 104464343318678)) (node (lf 1613893) (lf 954865381624414266) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 17181081620) (lf 128108474179749) (lf 128108474179749)) (lf 3178821))) (node (node (node (lf 565253) (lf 3416479) (lf 565253) (lf 565253)) (node (lf 12550758539) (lf 837765195719196718) (lf 12550758539) (lf 12550758539)) (node (lf 8707800064226900869260) (lf 1144030862041350228) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312604388730732592) (lf 104464342564896) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1140973581) (lf 13825531982) (lf 1140973581) (lf 1140973581)) (node (lf 12148170915) (lf 954862083089530932) (lf 12148170915) (lf 12148170915)) (node (lf 48933972369429) (lf 6789095450437302304780) (lf 48933972369429) (lf 48933972369429)) (node (lf 14020088513050675347516) (lf 7674701315354766327856) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214797333) (lf 123154228707424) (lf 2214797333) (lf 2214797333)) (node (lf 4094124085) (lf 14362034262) (lf 4094124085) (lf 4094124085)) (node (lf 1008925627771322520) (lf 1153035863346249742) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3277079) (lf 13154107460) (lf 3277079) (lf 3277079))) (node (node (lf 3422904355) (lf 963883575726948380) (lf 3422904355) (lf 3422904355)) (node (lf 8412670172895966150788) (lf 1135009369000984634) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 103364159832086) (lf 1908841) (lf 1908841)) (lf 3178833))) (node (node (node (lf 1187975) (lf 1089564) (lf 1187975) (lf 1187975)) (node (lf 1062952877965000868) (lf 963865985285799982) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 114912858267791) (lf 1135030259721961562) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056439) (lf 140748226543648) (lf 2056439) (lf 2056439))) (node (node (lf 14026940557) (lf 16912523388) (lf 14026940557) (lf 14026940557)) (node (lf 103915996995749) (lf 8412724202890844700724) (lf 103915996995749) (lf 103915996995749)) (node (lf 1098995421161226388) (lf 7674638245168773726220) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14093884496544902398014) (lf 7969840217733447778360) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269787) (lf 954858784151683100) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 138553498501216) (lf 4228341807) (lf 4228341807)) (node (lf 69825364451407) (lf 7674566191972782178324) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309861) (lf 1153049061915164752) (lf 3309861) (lf 3309861))) (node (node (lf 15369281699) (lf 1026938369496236060) (lf 15369281699) (lf 15369281699)) (node (lf 4899528773) (lf 927853680941187148) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 90170288537626) (lf 909355) (lf 909355)) (lf 3391835))) (node (node (node (lf 1006739467) (lf 8053293063) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155307) (lf 112162266251316) (lf 105015240155307) (lf 105015240155307)) (node (lf 62127843418129) (lf 16845635616) (lf 62127843418129) (lf 62127843418129)) (node (lf 7852564533) (lf 127554355527716) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013723795) (lf 1026932874152804428) (lf 12013723795) (lf 12013723795)) (node (lf 3825639449) (lf 125356808634426) (lf 3825639449) (lf 3825639449)) (node (lf 135804116066455) (lf 118756651761676) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249059040) (lf 12348801080) (lf 17249059040) (lf 17249059040))) (node (node (lf 33537319477269) (lf 1135006070465789980) (lf 33537319477269) (lf 33537319477269)) (node (lf 4094107681) (lf 8265060181606887161914) (lf 4094107681) (lf 4094107681)) (node (lf 141302345375905) (lf 1153022669609173012) (lf 141302345375905) (lf 141302345375905)) (lf 3375413)) (node (node (lf 3288670247) (lf 1135032458745249820) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 1135019264605880396) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 17181130778) (lf 1941613) (lf 1941613)) (lf 3391845))))) (node (node (node (node (node (lf 90119) (lf 3391851) (lf 90119) (lf 90119)) (node (lf 7046766629) (lf 138546787581980) (lf 7046766629) (lf 7046766629)) (node (lf 5302231115) (lf 8265105228598277226574) (lf 5302231115) (lf 5302231115)) (node (lf 7315693645) (lf 6936714450018637217824) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403029131) (lf 837765192095219719) (lf 10403029131) (lf 10403029131)) (node (lf 131404458762415) (lf 123157382692916) (lf 131404458762415) (lf 131404458762415)) (node (lf 101553901350691461164236816) (lf 16845766704) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16443547861) (lf 8560081975002093977638) (lf 16443547861) (lf 16443547861))) (node (node (lf 1220629) (lf 963883578881130574) (lf 1220629) (lf 1220629)) (node (lf 101716906541208) (lf 113263388508236) (lf 101716906541208) (lf 101716906541208)) (node (lf 1108004270018969750) (lf 1153049057351761932) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3260675) (lf 7969849227131725791292) (lf 3260675) (lf 3260675))) (node (node (lf 10805797015) (lf 14362001436) (lf 10805797015) (lf 10805797015)) (node (lf 1441185969645944864) (lf 9371864826031473524794) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1153045214162190496) (lf 1153024868632461332) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3359035))) (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 3959808043) (lf 125356003328046) (lf 3959808043) (lf 3959808043)) (node (lf 12249124497688531386380) (lf 963886876006727764) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958095) (lf 7674674284960909033504) (lf 1958095) (lf 1958095))) (node (node (lf 918813498284261508) (lf 954862082686615557) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7583703057) (lf 8265060178308352278580) (lf 7583703057) (lf 7583703057)) (node (lf 6107619411) (lf 7010402336126691033100) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543863466033208) (lf 7231952435987167510576) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10256777027746147745798) (lf 117655797940231) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105016045559979) (lf 13825409102) (lf 105016045559979) (lf 105016045559979)) (node (lf 119311441764553) (lf 7674674275065304383502) (lf 119311441764553) (lf 119311441764553)) (node (lf 3244303) (lf 1153035866567475262) (lf 3244303) (lf 3244303))) (node (node (lf 2214830105) (lf 102262634922012) (lf 2214830105) (lf 2214830105)) (node (lf 97926681079912863791333380) (lf 963872580879171642) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099005867796758692) (lf 7674566193072293806102) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3162439))) (node (node (node (lf 122887) (lf 3359103) (lf 122887) (lf 122887)) (node (lf 12684976269) (lf 9298077843139431333934) (lf 12684976269) (lf 12684976269)) (node (lf 44535523139599) (lf 1135024762163773526) (lf 44535523139599) (lf 44535523139599)) (node (lf 974947) (lf 8560172043696106668064) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 1089626) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 9298113875234985246772) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 87970325725196) (lf 119311307530437) (lf 119311307530437)) (node (lf 141304224653501) (lf 108863462883376) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5973155865) (lf 125353252028516) (lf 5973155865) (lf 5973155865)) (node (lf 68723570860061) (lf 138552827412566) (lf 68723570860061) (lf 68723570860061)) (node (lf 12765696389844702937114) (lf 6789077440436839301140) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3277083) (lf 114362497499206) (lf 3277083) (lf 3277083))) (node (node (lf 12013854883) (lf 1144027563506122780) (lf 12013854883) (lf 12013854883)) (node (lf 12027664485213765386246) (lf 1026922977138868282) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66527500738601) (lf 114359276273686) (lf 66527500738601) (lf 66527500738601)) (lf 3375445))) (node (node (node (lf 1253509) (lf 112155286536197) (lf 1253509) (lf 1253509)) (node (lf 1433647) (lf 95665028546606) (lf 1433647) (lf 1433647)) (node (lf 936862535504150670) (lf 1144052852273938522) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1728691) (lf 1153018272636338212) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 954865384510095418) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 1026919679140855860) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 7010609501709550452748) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304358887615) (lf 104465953177656) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10404368996933625331722) (lf 12080021532) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 140200551866543) (lf 139653278580836) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690018385) (lf 7674584206371291693076) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309863) (lf 1153049062452035672) (lf 3309863) (lf 3309863))) (node (node (lf 8412526037914533249156) (lf 125351037190172) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286981) (lf 8265105227498765598796) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 1153022670011826202) (lf 1958125) (lf 1958125)) (lf 3162463)))) (node (node (node (node (lf 548875) (lf 3408241) (lf 548875) (lf 548875)) (node (lf 11342766245) (lf 6862999539014284247086) (lf 11342766245) (lf 11342766245)) (node (lf 6107521035) (lf 9371909873022863589454) (lf 6107521035) (lf 6107521035)) (node (lf 1941733) (lf 6494001599448057430048) (lf 1941733) (lf 1941733))) (node (node (lf 11476787339) (lf 963865986695086126) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 139650057355316) (lf 105015105872015) (lf 105015105872015)) (node (lf 123709085573265) (lf 16845865020) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523817079) (lf 8560118003799113007142) (lf 8523817079) (lf 8523817079))) (node (node (lf 83418980732527781374738436) (lf 113258624057422) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416516248) (lf 123158993305676) (lf 12416516248) (lf 12416516248)) (node (lf 66526426882133) (lf 84671925010446) (lf 66526426882133) (lf 66526426882133)) (node (lf 3383707) (lf 1153029269363392572) (lf 3383707) (lf 3383707))) (node (node (lf 12819112087) (lf 917532) (lf 12819112087) (lf 12819112087)) (node (lf 4765294659) (lf 8265069188806141919290) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 8560172037099036901396) (lf 1876069) (lf 1876069)) (lf 3506491))) (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (node (lf 10994520702000933650442) (lf 139649654702126) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 112713566560397) (lf 116555749474388) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040714415) (lf 7010609512704666730528) (lf 16040714415) (lf 16040714415))) (node (node (lf 9961593105863934074886) (lf 98964972896308) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 97318457376912) (lf 7896134304032744914996) (lf 97318457376912) (lf 97318457376912)) (node (lf 14295916739) (lf 6936642381429482881036) (lf 14295916739) (lf 14295916739)) (node (lf 1007707) (lf 8560118009296671146032) (lf 1007707) (lf 1007707))) (node (node (lf 14429659287) (lf 8926396506) (lf 14429659287) (lf 14429659287)) (node (lf 105015911276699) (lf 14227816532) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622493385) (lf 846754801579950094) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195157) (lf 127556100358206) (lf 3195157) (lf 3195157))) (node (node (lf 15100813457) (lf 112156226453532) (lf 15100813457) (lf 15100813457)) (node (lf 125908377182403) (lf 963872582892437562) (lf 125908377182403) (lf 125908377182403)) (node (lf 15637995687) (lf 90170020102166) (lf 15637995687) (lf 15637995687)) (lf 3342663))) (node (node (node (lf 1171591) (lf 3473791) (lf 1171591) (lf 1171591)) (node (lf 15906349233) (lf 8412643134799017001006) (lf 15906349233) (lf 15906349233)) (node (lf 52232104501263) (lf 9371954913417183887446) (lf 52232104501263) (lf 52232104501263)) (node (lf 811059) (lf 936836689732173856) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 15033171975) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286613) (lf 963869283820683316) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311307415701) (lf 7231862344203410636812) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153060609606910140) (lf 11811930160) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14563877015) (lf 138547391594608) (lf 14563877015) (lf 14563877015)) (node (lf 68723570810909) (lf 917594) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690034767) (lf 84672327663636) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244321) (lf 140750776680518) (lf 3244321) (lf 3244321))) (node (node (lf 55528894308389) (lf 1026937269984591900) (lf 55528894308389) (lf 55528894308389)) (node (lf 14430052551) (lf 1144016568390123578) (lf 14430052551) (lf 14430052551)) (node (lf 128108407095464) (lf 17181098006) (lf 128108407095464) (lf 128108407095464)) (lf 3359063))) (node (node (node (lf 1384593) (lf 116553869918215) (lf 1384593) (lf 1384593)) (node (lf 34637904994319) (lf 9298167915131978907694) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712209) (lf 9372081019704308629600) (lf 1712209) (lf 1712209)) (node (lf 8121131109) (lf 7674692301558441803812) (lf 8121131109) (lf 8121131109))) (node (node (lf 1812127763) (lf 102263507845178) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759972) (lf 1144013269855305780) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511405016791359471638) (lf 104463000387596) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1153061709118554302) (lf 1153029269094957112) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 18143888236565) (lf 954862082686615580) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228358201) (lf 16912449656) (lf 4228358201) (lf 4228358201)) (node (lf 1585320401457315920) (lf 7010555462912068419604) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408175) (lf 140753058463838) (lf 3408175) (lf 3408175))) (node (node (lf 1324083581899038726) (lf 139646433181724) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 7047159881) (lf 1008918473160212556) (lf 7047159881) (lf 7047159881)) (node (lf 2056431) (lf 104463939911706) (lf 2056431) (lf 2056431)) (lf 3375457)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 9371756733043346669614) (lf 11879653541) (lf 11879653541)) (node (lf 13893198019) (lf 1135020364117262414) (lf 13893198019) (lf 13893198019)) (node (lf 1957999) (lf 6789194540624220913696) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 95666438078510) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 7896044232040197341236) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8265082710607389065360) (lf 114355853836368) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114783959) (lf 1153025969352065062) (lf 17114783959) (lf 17114783959))) (node (node (lf 117110136283283) (lf 1026937272199315540) (lf 117110136283283) (lf 117110136283283)) (node (lf 33539064487963) (lf 138552156323916) (lf 33539064487963) (lf 33539064487963)) (node (lf 66526426865737) (lf 7674566188674247294990) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260681) (lf 1153040264479834172) (lf 3260681) (lf 3260681))) (node (node (lf 12819062927) (lf 918836583665713180) (lf 12819062927) (lf 12819062927)) (node (lf 14161600707) (lf 9298086856935755857978) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 118757188632596) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408193))) (node (node (node (lf 106501) (lf 3219847) (lf 106501) (lf 106501)) (node (lf 1400971) (lf 7896044228741662457902) (lf 1400971) (lf 1400971)) (node (lf 130305886822541) (lf 116556286525524) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510992464) (lf 846764697184600096) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13892968591) (lf 12482723847) (lf 13892968591) (lf 13892968591)) (node (lf 3959840787) (lf 927840487338524724) (lf 3959840787) (lf 3959840787)) (node (lf 963886882651390098) (lf 666609716973174796) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2056379) (lf 103365904662576) (lf 2056379) (lf 2056379))) (node (node (lf 2214797335) (lf 139646433181703) (lf 2214797335) (lf 2214797335)) (node (lf 9224218816401005428890) (lf 14228062292) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1008925627905638552) (lf 108861181181966) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3162391) (lf 108864805060676) (lf 3162391) (lf 3162391))) (node (node (lf 2885984291) (lf 112158239719452) (lf 2885984291) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 1026922976333479994) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135255904026790) (lf 6936804516513626652694) (lf 135255904026790) (lf 135255904026790)) (lf 3457357))) (node (node (node (lf 204817) (lf 95666437472284) (lf 204817) (lf 204817)) (node (lf 15906152589) (lf 963865983809404974) (lf 15906152589) (lf 15906152589)) (node (lf 114912858300615) (lf 1135024762164019286) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056437) (lf 10738188320) (lf 2056437) (lf 2056437))) (node (node (lf 14026940559) (lf 983045) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025198314593337364) (lf 98963563429940) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 972894631594852500) (lf 91268860657676) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 69826438225983) (lf 1153049059767681072) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12416458905) (lf 139646903238776) (lf 12416458905) (lf 12416458905)) (node (lf 16980091061) (lf 125359358771296) (lf 16980091061) (lf 16980091061)) (node (lf 69825498701903) (lf 6936696429023057936404) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195173) (lf 127557308317776) (lf 3195173) (lf 3195173))) (node (node (lf 11342749859) (lf 1144030862041055260) (lf 11342749859) (lf 11342749859)) (node (lf 14430101703) (lf 7896134317226884448332) (lf 14430101703) (lf 14430101703)) (node (lf 892971) (lf 7674566195271317061658) (lf 892971) (lf 892971)) (lf 3277145))) (node (node (node (lf 1646761) (lf 8926396444) (lf 1646761) (lf 1646761)) (node (lf 91277957880799342247591950) (lf 1144009971320356910) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62127843434513) (lf 16845537300) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389566549) (lf 1153035864822644772) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013707411) (lf 927853682350473292) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 117660227125306) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 108861046964236) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249059068) (lf 118759604551736) (lf 17249059068) (lf 17249059068))) (node (node (lf 33537051025429) (lf 1026919677798285340) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228325409) (lf 7822338323837052616762) (lf 4228325409) (lf 4228325409)) (node (lf 141302345441489) (lf 7674674278363839266836) (lf 141302345441489) (lf 141302345441489)) (lf 3227955)) (node (node (lf 783718705347707014) (lf 1144037459110920220) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638012103) (lf 112158240014412) (lf 15638012103) (lf 15638012103)) (node (lf 2056363) (lf 118757591285786) (lf 2056363) (lf 2056363)) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3473779) (lf 1597573) (lf 1597573)) (node (lf 15637815465) (lf 116559910174766) (lf 15637815465) (lf 15637815465)) (node (lf 42336231399437) (lf 1135020364117442638) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735119) (lf 792721501656055840) (lf 8523735119) (lf 8523735119))) (node (node (lf 9887797105876965343236) (lf 837768495663366196) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62125695688745) (lf 9297996781644673400884) (lf 62125695688745) (lf 62125695688745)) (node (lf 1008921229187940496) (lf 2097251) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 66528440164409) (lf 11140841510) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 954862087049461892) (lf 1026938371710943318) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178124558541550600218) (lf 13825163342) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103971162662587912732344344) (lf 7674638246268285353998) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3195149) (lf 140750105591868) (lf 3195149) (lf 3195149))) (node (node (lf 104464343318670) (lf 102260621656092) (lf 104464343318670) (lf 104464343318670)) (node (lf 46734143692867) (lf 8265096210403906191418) (lf 46734143692867) (lf 46734143692867)) (node (lf 134705543946405) (lf 140747421237268) (lf 134705543946405) (lf 134705543946405)) (lf 3195205))) (node (node (node (lf 1155205) (lf 3441021) (lf 1155205) (lf 1155205)) (node (lf 12685025451) (lf 9297996778346138517550) (lf 12685025451) (lf 12685025451)) (node (lf 1062963875027697804) (lf 1008923970718351446) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974965) (lf 855771896439357472) (lf 974965) (lf 974965))) (node (node (lf 2214731791) (lf 14228168788) (lf 2214731791) (lf 2214731791)) (node (lf 12148170899) (lf 8265096207105371308084) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 84671790792716) (lf 48933972254741) (lf 48933972254741)) (node (lf 1711436586065756220) (lf 104465416306736) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 3825410069) (lf 1135030259721961477) (lf 3825410069) (lf 3825410069)) (node (lf 4094124061) (lf 123159664394326) (lf 4094124061) (lf 4094124061)) (node (lf 52232909905947) (lf 9530228750) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293463) (lf 127556503011396) (lf 3293463) (lf 3293463))) (node (node (lf 87650737709102135901454371) (lf 113255738097692) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8412670172896167501956) (lf 1144016568389943354) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66528037642341) (lf 846759199626461206) (lf 66528037642341) (lf 66528037642341)) (lf 3211601))) (node (node (node (lf 1253511) (lf 229383) (lf 1253511) (lf 1253511)) (node (lf 1062946280492531852) (lf 963865985822670894) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 131405666967695) (lf 1144037459110920282) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023635) (lf 7674593222366639472676) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 17046683653) (lf 11879587985) (lf 11879587985)) (node (lf 103915996995733) (lf 1008905280094470196) (lf 103915996995733) (lf 103915996995733)) (node (lf 1098997070629994644) (lf 96766418878476) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 14093884496544365527102) (lf 103366441533496) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 50029725442067) (lf 963865983540641820) (lf 50029725442067) (lf 50029725442067)) (node (lf 8523341883) (lf 139653010145376) (lf 8523341883) (lf 8523341883)) (node (lf 69825364418639) (lf 87970862596116) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326245) (lf 14496284760) (lf 3326245) (lf 3326245))) (node (node (lf 12148088997) (lf 117655261069340) (lf 12148088997) (lf 12148088997)) (node (lf 5436416071) (lf 927853681478058060) (lf 5436416071) (lf 5436416071)) (node (lf 811083) (lf 91269800181786) (lf 811083) (lf 811083)) (lf 3440987))) (node (node (node (lf 1812045835) (lf 139646432673797) (lf 1812045835) (lf 1812045835)) (node (lf 97318524510351) (lf 113261777895476) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192777) (lf 140754333990944) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852433461) (lf 17181212708) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161207443) (lf 112159112429644) (lf 14161207443) (lf 14161207443)) (node (lf 8120639541) (lf 12483166266) (lf 8120639541) (lf 8120639541)) (node (lf 1108004270019068102) (lf 9396011020) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17249042656) (lf 127555697705016) (lf 17249042656) (lf 17249042656))) (node (node (lf 33537319477261) (lf 12482723868) (lf 33537319477261) (lf 33537319477261)) (node (lf 4094042145) (lf 8412634134196832010298) (lf 4094042145) (lf 4094042145)) (node (lf 140752589619408) (lf 7010609506107596963860) (lf 140752589619408) (lf 140752589619408)) (lf 3391797)) (node (node (lf 3825541159) (lf 1144039658134208540) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 1144026463994839116) (lf 14564335817) (lf 14564335817)) (node (lf 7584194661) (lf 140747823890458) (lf 7584194661) (lf 7584194661)) (lf 3424613))))) (node (node (node (node (node (lf 548871) (lf 3457387) (lf 548871) (lf 548871)) (node (lf 3825606697) (lf 139646433427484) (lf 3825606697) (lf 3825606697)) (node (lf 6107537483) (lf 963883577471844430) (lf 6107537483) (lf 6107537483)) (node (lf 8389501005) (lf 7010501426313609642016) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476770955) (lf 918829990421299246) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221903) (lf 12080513076) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085573325) (lf 16845832248) (lf 123709085573325) (lf 123709085573325)) (node (lf 16443547829) (lf 1153018272770555942) (lf 16443547829) (lf 16443547829))) (node (node (lf 46731190542357) (lf 113258623877198) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416614568) (lf 116561923440716) (lf 12416614568) (lf 12416614568)) (node (lf 1108003719927611542) (lf 7674512145478718750734) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3416479) (lf 104466221613116) (lf 3416479) (lf 3416479))) (node (node (lf 10805797007) (lf 737308) (lf 10805797007) (lf 10805797007)) (node (lf 1441185969377509408) (lf 7822347331036307374138) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 827491) (lf 104463537258516) (lf 827491) (lf 827491)) (lf 3391803))) (node (node (node (lf 1335435) (lf 3408249) (lf 1335435) (lf 1335435)) (node (lf 3154468875) (lf 11677859886) (lf 3154468875) (lf 3154468875)) (node (lf 12249124496039062568972) (lf 963886876543598676) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958063) (lf 101165807632416) (lf 1958063) (lf 1958063))) (node (node (lf 1171471) (lf 954862082686615559) (lf 1171471) (lf 1171471)) (node (lf 11216124826914795094032) (lf 918833288083767348) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107586627) (lf 7674485122781442850828) (lf 6107586627) (lf 6107586627)) (node (lf 13872496542763149099064) (lf 7674674293757002055728) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1252047977019793414) (lf 1144031962022789206) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 105016045559963) (lf 138552290541646) (lf 105016045559963) (lf 105016045559963)) (node (lf 119311441764505) (lf 101164599672846) (lf 119311441764505) (lf 119311441764505)) (node (lf 3260687) (lf 118760007204926) (lf 3260687) (lf 3260687))) (node (node (lf 6509830173) (lf 1135009369000722460) (lf 6509830173) (lf 6509830173)) (node (lf 97926681115941660810297348) (lf 8265105217603160948794) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099008066820014244) (lf 87970996813846) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3211591))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (node (lf 12685025445) (lf 7896134300734210031662) (lf 12685025445) (lf 12685025445)) (node (lf 52232238784583) (lf 1144031961552732246) (lf 52232238784583) (lf 52232238784583)) (node (lf 974931) (lf 7674737335355692335136) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 737287) (lf 5435957261) (lf 5435957261)) (node (lf 31339638579237) (lf 9371900851529957670964) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307530389) (lf 720652912501719052) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153060609606975724) (lf 114361021104176) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10268893333) (lf 1135032459349426276) (lf 10268893333) (lf 10268893333)) (node (lf 4094074909) (lf 139652339056726) (lf 4094074909) (lf 4094074909)) (node (lf 12765696388194831515674) (lf 82473304375316) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3490077) (lf 1153035867104346182) (lf 3490077) (lf 3490077))) (node (node (lf 12013887651) (lf 963886874261880860) (lf 12013887651) (lf 12013887651)) (node (lf 12027664488512367419398) (lf 1026922977675739194) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 66528037642313) (lf 1153035863883120662) (lf 66528037642313) (lf 66528037642313)) (lf 3424597))) (node (node (node (lf 1384581) (lf 112155286536199) (lf 1384581) (lf 1384581)) (node (lf 34637904994347) (lf 95665565417518) (lf 34637904994347) (lf 34637904994347)) (node (lf 1071971074416656526) (lf 9371972933313251541088) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1126035163149123762) (lf 7674674287159932289060) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 1543675923) (lf 1026922978548154426) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 9371972909123995729972) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232641372183) (lf 103363488743436) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153061709118619886) (lf 855785090578890808) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 12550627475) (lf 837768490630152220) (lf 12550627475) (lf 12550627475)) (node (lf 17114325179) (lf 983152) (lf 17114325179) (lf 17114325179)) (node (lf 53332690018337) (lf 90169885884436) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162411) (lf 15570108510) (lf 3162411) (lf 3162411))) (node (node (lf 1368103) (lf 7516930076) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 963882477960216652) (lf 7047028805) (lf 7047028805)) (node (lf 2056429) (lf 103364428267546) (lf 2056429) (lf 2056429)) (lf 3244383)))) (node (node (node (node (lf 286739) (lf 3441009) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 7822230230848925761582) (lf 11879653543) (lf 11879653543)) (node (lf 13893214411) (lf 1008919572671840334) (lf 13893214411) (lf 13893214411)) (node (lf 16980484301) (lf 6789149504627947126816) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624270987) (lf 95666437832750) (lf 13624270987) (lf 13624270987)) (node (lf 131404458745999) (lf 7527109350565335220276) (lf 131404458745999) (lf 131404458745999)) (node (lf 123709085556937) (lf 138001326522428) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147479) (lf 103365233573926) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980840614172431630340) (lf 113258624122958) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716906541208) (lf 125358016593996) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287348809) (lf 6493974567954688507918) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 936852082894962748) (lf 3178761) (lf 3178761))) (node (node (lf 12819112079) (lf 983068) (lf 12819112079) (lf 12819112079)) (node (lf 13356277955) (lf 8412643141396086767674) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 1153029266679037972) (lf 57731139018789) (lf 57731139018789)) (lf 3522875))) (node (node (node (lf 1597603) (lf 3506553) (lf 1597603) (lf 1597603)) (node (lf 1433771) (lf 7527109347266800336942) (lf 1433771) (lf 1433771)) (node (lf 130306155323589) (lf 116556286345300) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856913489) (lf 7674692299359418548256) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 113809185431691) (lf 98964972961844) (lf 113809185431691) (lf 113809185431691)) (node (lf 1466419) (lf 927840485325258804) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 7010429357724455305228) (lf 14295916691) (lf 14295916691)) (node (lf 1007675) (lf 1153022671488221232) (lf 1007675) (lf 1007675))) (node (node (lf 14429642899) (lf 7516930055) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029098) (lf 123159530176596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709622493337) (lf 7231979438893234110478) (lf 123709622493337) (lf 123709622493337)) (node (lf 3227925) (lf 17181425726) (lf 3227925) (lf 3227925))) (node (node (lf 123156108083344) (lf 1008918473160097820) (lf 123156108083344) (lf 123156108083344)) (node (lf 117111747322053) (lf 9298122885732774887482) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577847495) (lf 91269531746326) (lf 16577847495) (lf 16577847495)) (lf 3375437))) (node (node (node (lf 1237127) (lf 3506559) (lf 1237127) (lf 1237127)) (node (lf 15906250893) (lf 9298086850338686091310) (lf 15906250893) (lf 15906250893)) (node (lf 100949364644900102929465414) (lf 117655798153302) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 679987) (lf 8560226086891635212320) (lf 679987) (lf 679987))) (node (node (lf 9731956877) (lf 15033491552) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 963869284357554228) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771093) (lf 7674584201973245181964) (lf 134704738771093) (lf 134704738771093)) (node (lf 1139548161054703804) (lf 127555160834096) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10805780629) (lf 139646903238768) (lf 10805780629) (lf 10805780629)) (node (lf 12685107381) (lf 983130) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701915) (lf 6051252713483388846100) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326241) (lf 118761215164496) (lf 3326241) (lf 3326241))) (node (node (lf 10773132748219717271556) (lf 116555749425180) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 118211393151171) (lf 1135009369001230394) (lf 118211393151171) (lf 118211393151171)) (node (lf 909421) (lf 140747555454998) (lf 909421) (lf 909421)) (lf 3424599))) (node (node (node (lf 1646737) (lf 125351036682245) (lf 1646737) (lf 1646737)) (node (lf 34637770743823) (lf 9371954891426951331886) (lf 34637770743823) (lf 34637770743823)) (node (lf 53331750412365) (lf 1144039658134306916) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121131093) (lf 103365099356196) (lf 8121131093) (lf 8121131093))) (node (node (lf 3422773267) (lf 102262634921991) (lf 3422773267) (lf 3422773267)) (node (lf 9002857885867424759956) (lf 112162668904506) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 855760901323079692) (lf 119311441748167) (lf 119311441748167)) (node (lf 1148555360443678910) (lf 114361557975096) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 18143888236557) (lf 963869282075574300) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228358193) (lf 17046683768) (lf 4228358193) (lf 4228358193)) (node (lf 1585320401457315872) (lf 7674638249566820237332) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3457327)) (node (node (lf 96218610196643) (lf 1026943867054456860) (lf 96218610196643) (lf 96218610196643)) (node (lf 13490512069) (lf 9298167931624653324364) (lf 13490512069) (lf 13490512069)) (node (lf 1958091) (lf 107762474844186) (lf 1958091) (lf 1958091)) (lf 3408225)))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 1138821) (lf 1138821)) (node (lf 12416524453) (lf 102266258800686) (lf 12416524453) (lf 12416524453)) (node (lf 13893197963) (lf 1144027563506221134) (lf 13893197963) (lf 13893197963)) (node (lf 8523751535) (lf 7010555469509138186272) (lf 8523751535) (lf 8523751535))) (node (node (lf 1155085) (lf 1135002772535476270) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715618958) (lf 837768492777685044) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 941365585509941392) (lf 140751447810128) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023639) (lf 107763280150566) (lf 2023639) (lf 2023639))) (node (node (lf 117110136316053) (lf 116557158940756) (lf 117110136316053) (lf 117110136316053)) (node (lf 32439015923739) (lf 139651667968076) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426865689) (lf 7674584203072756809742) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293449) (lf 12617236540) (lf 3293449) (lf 3293449))) (node (node (lf 12819030159) (lf 927843783054671900) (lf 12819030159) (lf 12819030159)) (node (lf 14161633475) (lf 9371873833230728282170) (lf 14161633475) (lf 14161633475)) (node (lf 134705812644037) (lf 9932881940) (lf 134705812644037) (lf 134705812644037)) (lf 3522881))) (node (node (node (lf 172037) (lf 3375485) (lf 172037) (lf 172037)) (node (lf 12550791339) (lf 837765194242801710) (lf 12550791339) (lf 12550791339)) (node (lf 1062963875027697860) (lf 1144030862041284692) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13577312605488510992432) (lf 1153024869437767712) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7600842263877932630150) (lf 13691297868) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11289668610479358230546) (lf 9371873829932193398836) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1744981) (lf 1153002877862707212) (lf 1744981) (lf 1744981)) (node (lf 2072701) (lf 846773493277622320) (lf 2072701) (lf 2072701))) (node (node (lf 3825410071) (lf 1026943867054456837) (lf 3825410071) (lf 3825410071)) (node (lf 9224227823600260169882) (lf 138552693194836) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 977398781112287384) (lf 1153030365788028942) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3211543) (lf 1153030369411907652) (lf 3211543) (lf 3211543))) (node (node (lf 3422855203) (lf 1135019264605519900) (lf 3422855203) (lf 3422855203)) (node (lf 8412634141899923931268) (lf 102262098313274) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135255501095078) (lf 101165136543766) (lf 135255501095078) (lf 135255501095078)) (lf 3490125))) (node (node (node (lf 335889) (lf 95666571690012) (lf 335889) (lf 335889)) (node (lf 15906349197) (lf 8265105211006091182126) (lf 15906349197) (lf 15906349197)) (node (lf 114912858300559) (lf 1144031961552978006) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007251) (lf 127554087092256) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 1089656) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447603) (lf 98964100300852) (lf 103916265447603) (lf 103916265447603)) (node (lf 1098997070630109332) (lf 6789194529629104635916) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 14093884496544902529118) (lf 7010609525898806263864) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14563942553) (lf 11677319196) (lf 14563942553) (lf 14563942553)) (node (lf 138551150198964) (lf 15033303136) (lf 138551150198964) (lf 138551150198964)) (node (lf 52232909938767) (lf 7010483405318030360596) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227941) (lf 17181573200) (lf 3227941) (lf 3227941))) (node (node (lf 125905424130211) (lf 117653784674332) (lf 125905424130211) (lf 125905424130211)) (node (lf 7896134315035445444742) (lf 8265069198701746569292) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909411) (lf 87971265249306) (lf 909411) (lf 909411)) (lf 3342681))) (node (node (node (lf 7379454317793767374980) (lf 8053293061) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122169870) (lf 1135002771931463726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418185) (lf 828747000475746330) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389566517) (lf 118758262374436) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161191059) (lf 963882479369502796) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 12482986042) (lf 1515577) (lf 1515577)) (node (lf 135804250415255) (lf 114358605185036) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304291885280) (lf 972878680890736696) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 33537051025421) (lf 98963563118620) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228259873) (lf 7896125300132025040954) (lf 4228259873) (lf 4228259873)) (node (lf 123709622460577) (lf 101165002326036) (lf 123709622460577) (lf 123709622460577)) (lf 3277107)) (node (node (lf 1384489) (lf 125351842578460) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 1135019264605814860) (lf 14027399365) (lf 14027399365)) (node (lf 1663147) (lf 10335535130) (lf 1663147) (lf 1663147)) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3506547) (lf 1138823) (lf 1138823)) (node (lf 15637881001) (lf 117659421818926) (lf 15637881001) (lf 15637881001)) (node (lf 44535388872717) (lf 1144027563506401358) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735087) (lf 1153018272367902752) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887797112474236461060) (lf 918833288956182580) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 7583703087) (lf 9371783757939645825076) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 2097403) (lf 1728595) (lf 1728595)) (node (lf 66527500640313) (lf 17181229094) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 954862087250813060) (lf 117656670568534) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 94905178115550791936065562) (lf 123159127523406) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103972048106303450790821912) (lf 96766553096206) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3244301) (lf 107764890763326) (lf 3244301) (lf 3244301))) (node (node (lf 104464343285902) (lf 1008908577555300380) (lf 104464343285902) (lf 104464343285902)) (node (lf 55531042054213) (lf 954865383100809274) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008067021611204) (lf 1153049057888632852) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3227973))) (node (node (node (lf 1220741) (lf 3473789) (lf 1220741) (lf 1220741)) (node (lf 11879669901) (lf 9371783754641110941742) (lf 11879669901) (lf 11879669901)) (node (lf 1062962225558880396) (lf 1026938369496268886) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 958563) (lf 1153025968949411872) (lf 958563) (lf 958563))) (node (node (lf 3288473615) (lf 14362001413) (lf 3288473615) (lf 3288473615)) (node (lf 12550824099) (lf 8412670159695316156468) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486623812) (lf 6493974566855176880140) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1711436586065690684) (lf 855780692532379696) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 5972893717) (lf 1135030260326170720) (lf 5972893717) (lf 5972893717)) (node (lf 8389107771) (lf 125358687682646) (lf 8389107771) (lf 8389107771)) (node (lf 52232909840411) (lf 17181032462) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 17181474884) (lf 3326231) (lf 3326231))) (node (node (lf 11208532131) (lf 1008919572671741980) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1008908578629353530) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 1153024868766679062) (lf 62129454227529) (lf 62129454227529)) (lf 3244369))) (node (node (node (lf 1384583) (lf 1105948) (lf 1384583) (lf 1384583)) (node (lf 1062952877965000844) (lf 9298122879135705120814) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 113813078204559) (lf 138546787516506) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023603) (lf 91270471270436) (lf 2023603) (lf 2023603))) (node (node (lf 14027071633) (lf 17046741118) (lf 14027071633) (lf 14027071633)) (node (lf 99517816152213) (lf 9298167918430513791028) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 6936804511016068513804) (lf 1761367) (lf 1761367)) (node (lf 115457101795695841518534718) (lf 846777891324133432) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 50029725442059) (lf 95663551791132) (lf 50029725442059) (lf 50029725442059)) (node (lf 8523341871) (lf 15301738596) (lf 8523341871) (lf 8523341871)) (node (lf 12913153249393756520526) (lf 720657310548230164) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3162407) (lf 127557845188696) (lf 3162407) (lf 3162407))) (node (node (lf 15369314469) (lf 117655797940252) (lf 15369314469) (lf 15369314469)) (node (lf 5973286983) (lf 9298086866831360507980) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 96767358402586) (lf 811051) (lf 811051)) (lf 3473755))) (node (node (node (lf 1812062219) (lf 139646903238684) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155303) (lf 116560312827956) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553310987325458780586000) (lf 936838889090973732) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980549861) (lf 140748494979108) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013756563) (lf 112159112495180) (lf 12013756563) (lf 12013756563)) (node (lf 8120639529) (lf 12483231802) (lf 8120639529) (lf 8120639529)) (node (lf 972895731106496662) (lf 127552744914956) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3162371) (lf 17181376568) (lf 3162371) (lf 3162371))) (node (node (lf 33537050976269) (lf 13690830876) (lf 33537050976269) (lf 33537050976269)) (node (lf 3825606689) (lf 918836586081779770) (lf 3825606689) (lf 3825606689)) (node (lf 123709555343520) (lf 7674692292762348781588) (lf 123709555343520) (lf 123709555343520)) (lf 3424565)) (node (node (lf 7046766631) (lf 8053981212) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 7896161339924160348238) (lf 15638077641) (lf 15638077641)) (node (lf 8389533805) (lf 1153049058291286042) (lf 8389533805) (lf 8389533805)) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p30358 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x106401284b4a163014c27f50af9e020dfc72d50ad831e1612855cd3304d63a527b3cf671cf2163c79d50a99af605b46f250a799da361c0bc8e3aa14b105c0598094a147055c0d750a187e60fe41cc509f82da05e465e509d82b20c1284dcd9702f233f2011c05f0046079284ccd8b1bde05cc67946c18d521b02422c6a91089425e33986030d771aa435d509588123dd27b9cf7307051af635486bc9eff08947bf5093847a17e27e7c4a50ab2150a422c6bb1f9e21123dcc8130f711e162ac86d68d831b043c250919086423e385838089df13bc333508d85620b4a845c2c30ccd42263b7878a9f433e84328476b908e1daa843cf970f25421601f804309b214242b647d98fb2211c3f6856c8fff204c3ff40ab808a02aa389c8230e2601623a7c7c303521e443a7506ba0d60162836c05920da073a841c7fd105620f2649c3751925420627a819e8fa31f4439ac8330e69206641d88190ca11cb641a872c9837039c0924c05980a152c2a6854f181930166028c1b0aae3132602c5590ab63012607cc0f0aba30f283fcc470aa2305a83ec5530aaa300a83dcc6d18b6156462550798cf6206e415881b0ca11df641d877c8fa7208c3e9472190661c8283bc7d310461d32831d07720c6311283bc5590aba305283ac35d16011c7641a871ca0e7037c03b50718e3a20d439b506f873612fa836c7550e211c5602c87150fa941ae38988230f7d1d5e4118756929725244a58076a0d3035403b50679ee60e02832c15900ed1f863488559094a150c3f087f70f1a213c18e85db0dbd418e2ad8c0aa0c304dc0a284eaa0bf3dd433a85d30d71417618e878f0a91137610081ce89ab135432b84dca0b70e541c784d2a0b301cc24d505785820afc801478f8f1e1e643f146e98d661a4c31186e8a0ab15c47cacf950fb108a611481ce9fa71ac47e946dd8d5a153c1ae86dc8f9f20ac3e750539e72163c73a50519e82163c73f504f81c201da826c7990f1d412e2f485e508c615d427f4845908a1e1436cc6ab0db2192418c50499f2e20da823c5630df94116252854b0a81410e3f68570a0831ad43648659065d3fe63fa8ff8a07f086c187503d881e10da81dc3fb00ed1d064198740a0731c5402c47838fd21e0a81bc4a509d540d6291902a8e1b1c3436b4fd58c2e1b5a403c34b1e39178e40385e290731a5437347078e0e20e23edc4710c711c36356884510921c3438388370fb63f542e986bea06708dc2fc50318d6a08dc1b2862b0dde197c19b502f816a119a816c3b3086d403635687f5201a3fe2815c4ab0a0140a632c866509ad409e35a823706ca18ac197865f0ddd40963c98384a01b1f6436b870d0c7a4032811c8470fb13fe635685450a8617647fc50218d561b7280fc7ef0ae1407630e86dc8feb1aa442288490e1a1c1c41b87db20391c2638487f4a03b15142a185d30c821ae280dc6f31ed114d634084d68a6314c40398534895b12b425780308a0b1ad41b386ee89ff141432e84fea033105c20a8030a02f18941ea90158d2e16e2809c40f1fd54046109820d0b41200e38688030bc5403e38487e0a01b20dc35c500b8c0e40262ad86ab200e1ae441b870d0fb221147c550078ab6102430e86ab0c7a190436b84990a81401641d87daa007104c2088030a0031b5c24cc4990fb53ffe0498397020200c27fec3530c22096a7fdc27f05593fe632386d69fef1a442ae86d68f6b204c3da4ff58c1e1b327f9c46d08cd3fc631b8fef907220ec4064fed9ee2202a7f5c6131f6d3fa620386ab10921c1c3ed88450e1a20dc35c86410a813f8e2f48fe30b420f2c32985b29fcf185c7f2c6ab0db13f8e2f4840f082a16842d186850769362633f86090b4133c671f8d8902f233c27f0c0b5046e0d8c14a4fdf846e0a527eecfcf10893f6e112827286130c242f14fd981b20ab27ebc5e30fbe204c4034fd58d5a150432086bc8daf1aac36b4fd38d021b1a7e8c7d91f9f211c41b476f90261dba7e6c0510c4e07d27e5c03d01ee046238ac8090e290bd6020820d037e0792175c2eb0cb20bd27e4c0dd035d3f1e028820f04fe07d27e2c72d106a1d2a07bc0f701ea199a7e1c2b9065d3f061f88459092d3efe32f866509f93ef601f815100ed3eee2d885f89c8b014c1c9840f07ad39067208e4507c6393a720c3eb07ce39027dcc3ef07e210da7dbc6b5046617e27dac6251f67103c2fc4fad845e3eb27d8c051042201da7d7c0f302313eb631382929f57014c1fa80769f531acc34986669f4f0294309825a8eab20d43aa47a590661e92247c48f00ed1b0638688370d813e9635886090cfe1b227d1cfa30d8220dc3868785102e0c642ef86509f4717442ea865106323e8640d882b0f113e7e078811c9f3b01ac2994f9b834e15ba7ccc62d08d53e5e42387849f2b211c3f644998e0e2122249c49300de12627c9c3cf00613e4623785709f1f066c14181989f1b1ce441187249f171aac30e84090dae191c2a0479790a20e14385c70b0f2d3e267b887ec9f0f1afc2ea83189f0b078c7c1c3b30b4d3dee18d86431ef53e06424878790761e1a7bfc2b106313df6237856c9ef70c742ea86ba900b1aac3ec87db0e1a1c1c41b88490d72173c36b430990762012183c30900e20c1a7bcc5110d1e3dde33882fd0d493dd635684a30a813dce3c98f71908e21127b7c6810d9d) (ReplayFast.packedGroup 6 0x2f128c4c3430ff9461e30f9020a30b19d435e51838d061b228c0c22f052945fe11785f8a2fb128c2a1517b8c560d943775179874216528bbc1e305e545d615c90b91f8545ce1958666a1b31a1c86c51718d723f7436d516fa1720cd28a7c6eb0dda197c8a7516d890e45ae207911d8c4a44728b4c5dd0a81459e1a287e182c21f828b2c50d097d458e0f185a0a2c30ae419847f58fea1b6a8afc23b066545762dd85b49f0b1a147c2515b869a19dc35e51598ed220da8abc7130e49455603a80710a75454e33590c0a2a317dc12f4ae9a2a22ba41a08bcaa2a30d341a28a98a29f17c4197514d89ae135434283b6a29712ac26b514982aa0c328a3c3a909a545161a586bea28701ac24e514184a617e2876c4a121d944fe396870ea27b078c89dc60d0b4d44e6035853aa26f182c1dc51358ba61ae2899c62d0bf144c6348850b0db63e242b7512f84660cba896c2b90ccd41ae35b86fc890341ac24051178d1a445a895c6030ce61ae2894c2331f85449e11c9125847612b2891c1d904b544862518820a23f11b488ec3d508c5446e33a86910a16444e889856e8dcf1a4c31186e6a233056c19b51178cd6443e40285410ba6176435c8fdd0dad208633a8821100a1504424910ea22b14442b751138fde1fb43838f710d72173c36b51119ee21504887c5d90dad443601382c2a21716ec1df85b2a21316ec28486a0a20f3f7435d5105871e0f5a60dc66d094a143460d51038c461a4c1f984010b6544063ee8540a1ff188c34985b90b6643f610985cca1f712ac26950f9876e134a87bc21303e943d616c8118a1e740142a050f1874643be3d18058a1db143427450eb8c1219fc36350e9846e0a62868c60921a1306e1d08c1aa1cf1c1c41350e5842e0c32871c1590a7543863f287dca1bf08dc19750dd81ee0462857d0af1da5211e30288469837306c41950db890e160a86cc1e305d9435e7e886ba904340143838820a1ab049439a8704a1a71a142cf50d18cfe167a867c3b30956148c34284d2a19b121c816c40f0c1640b2865c487081e118a864c4070fd5431e7ca856ea18b1644861c4bf0f922002860c6070d71417e30586850766167a82ecfd10d793f8e1128fe2a08b181c7c38fe99fa21ae27f1c3450d763f3e824831c9f9718a441c4fa78a223d8a7d1c60f0d8d3e2e289856c9f0f12947bfc4070a813dee2048540983712fc3e387dc908f0e842c8483b8a221a82232c5ef08c91bfe37f8704906b14343504833880e3dd2415c6af20b90c2e10b830a90531aa47d148238d523e1a3f0c6af0fc12086354905e903f053c7e5481d807a3e9a40bc6a91ef5204e3128fe2902317fc7f448098ab63e2a3fec6af1efd1fee0238c1a8fef1aac7e74229807208a23f5c6ad2089137601c84dc863b1abc18e45918b0e1642085c0370215074601c81d0839f00e40e743a580760e921d1c03b07450e9e01d83a6813b00d404e4099806a026204dc0350135027e01a809e824b011c0924129808e04a2093c047024d048e0238122821f00dc08740a9808a02a2056c045015907ae02481ea83d301240f44111806e04420e9c03903a507b602481ec821b00dc08643c380960f0a1e2c04b07890f0602583c0878f012c1e346db8d561b6a3d8c83b0f611f3641d87fa8ed3211c3b447c1908e1f3200ac80900291e8640487a08ec720243b1475990121d62393c8090e4d1eae40487c08f5320243d5471990461c62381c8230e051e7e411879e8ec3208c3b0473990461ce2397c8230e5d1e6641187a88f031e643c047498f321d223e4c7f70f911ede3fb87b68e8f1fdc3a345e39026178a0dec81303791fa640988108fcb20ac414477f90561dfa3e3c82b0f8d1f5e41587fc8f231e443f547a38f221e8a3e1c7910fad1eb63c887c28f3b1e443d647518fd21d423b8c7e90ee11d963f487648eb71fa43ad4701906a1c023bcc8350f391d0e41a87428ecf20cc3b3422d906608b237fc8330dfd1dde41987e48ebf20cc3af4651904219423bac81f0ca11dce40e86508ed3205c32842b78eee0ada3b3c773056d1d463bc82b68e331dd415b422d8ece08b238bc769045906f63a881bc80b31c6402c47118e2e0162387c71100b11c163878058802b1c1400a47038e060052380c701002942fe1d086050cf2109c04b82610396165280ec6ab20390c66357831886431abc190431b8d5e0c6a18fc6af063d1ae635486b88d7f1aa435f46df8d561b7a2a2c6ad0a89152635685488a831ab42a045438d5a150a2a3c6ad0a8d164e2c385928b2b161c2ca48398d6620e285ec20d1f993dbe3588f6e9ffb08cc7fe4fe18c5a3f827fac6b11fe93fde30e8ff69f871ad47e14faf807e3eba0fac05103e90f5e02983d68dd71acc37546ed8d661bb2373c6b30dcd1bbe35986ee866f1ad419b46cb8d621b2a052c03d0149047601f811c823700fc08d4119807e046205bc04d016d3e7e01f8f9e8263013c098411f807e047a0f2c04103c90ede02183b6876b010c1da43bb80860eea1dcc04307710ef602183bc865f1ad419743318d6a0cc2199c6b506650cd635a83348d9f1ac436746cd8d621b32364c6b10d911b1e35886c68047010401146ff8dfe0052047c08d011e17e285dca77053e31c285cc23b0472199c85bc4b1096600c275cce371dc20dfc75c50b5805a009420c50b3872e)) (q (ReplayFast.packedGroup 6 0x41b60d9906ca673034c14182aca66f007c02d80a4a66b086c1865333810602da998c73b02494cbe039932ea54317f4950532f80ea0c3a996c14f023d4cae09293298fa21472993c0f302394bce0a392f28903111c24053259f2e1dea991c02501494c8609a8124a63f0c7c98ec5e10a8d431630283a12189215e252854290ab215442b8076a6370fdc1db531982a2047a98bc3f701b610c424e531590921e1c18d531386ba2be2988c15900ee086c10b825c981f1b446028c0ea61f087c182530d80da06ba985c7e3209a0c6a984c4090a894c1e0b091aea60b0ffc981c0e109354c0633f86cea5ff185c3468fe4a2c71a1c8b152fd8ab2153c5d352fb974a154c5d947158e2a147297cc5e50bd60a5297bc1c505854bd6306859ea427053490952f381e20462978c4af02614bbe1c783b8a5db13e427d8666a5d71d2c396810aa5d303c40a38130a5cf1a047d152e583ca0bd410c85b4a5c70afc11c832ea1ef16e487b85b2a5c3169c10c859e948311e42398a40a5bf184c13052dd82a63eba949c66d25254b6e06c80e108754b66027804d03414b5e06e90a2a5ab12942a448218946156c410528da51a2092969c69723294b461a89182a32b12ac8ca52cf86f61a92964c4a525914b361ba86a4a5971294887c691221d4b2635c8fd11ef54b1e31485049f173e547c550e7a1ce1a82962c02b03e938e670c8e3906e63892961c3d50d2e13f23c2c6910f094b06306825ea57f16f43504f838d0a3e0a95ec62908c54aee15e80f705e54ae67f285db063112ee3bf87e510360b5425d86a4a56f1a8c95ac7e5101d423617e908ca56706ac29585848ee7178c3b948018ffe1f7a3dbc7b710014ac61fd83b6a55f0e6c21052ada01e210435f52ab9fa2150a954d08707014a9e30b860108f218d2952c5bb20bd4a8e3788fd2a543185c34685bd25063f92892c66524e6449419a503d890e40f27c2c6131f094a7e32f82eca53b4a3c426529b85d2135294cc5ff22894a5e32f83348f9b1f3440651efa3de212a94ac4ab0a714a4e2de8590a3271ffc8c952919ee23f92408c6170a9e204436b528f8fd218da946cf710dad4a2e33b83430d754a267f686d6a50f0ecc26d5285867e1afa8b1c60d22c545d635a9174a5073fb431a52818cea1ae293fc493093a0354235412b8056009409591d6a4fb03dc93851b9859e073a722c3d71c8a46e293dc13101fb03f407d8666a4f3103c316924e80230044004844901560f043cec79d0e5149de25e927581ce043a220c4410bd210e23a7c0cb0e9e11fa939c2bf04720cd2938c14f023549be30685a0a4db0ee41da860b1f6549ae39a8122a02b40542985269806a031c38252678bd617dc21e52658056009c0b544698f3a1cfa232c46508d11dc631186ee854f1c443b882a6a4c70d7c1ad8b02a4c3038424e525f81b6126a92ec07500e214e28d6c0712359496e091800f03d149660aa81aea4af194c32e84d6a49b055c926925580de06ba929c62b06d21bb2928c5e50bde10f2927c61322fd49360ab8538a497492c2a585511491492e52a854d148d49267cb92478f260e0a922c6331ed9490e0ac830ca4831cd43fd471b80f6027438d8721015148fe06e82ad00e206ba91ec0d721453fc62ff8ff0a477038424d923980ea0ab291bc5ff246b19dc1a486ba8dff0fac319827304f2088c11380c10dfd48ce2f485f704b548c630886830d9d48be21584330bf148b62198496a457080c01c8047026e40e202bc21f231d015602a80570d3e0c0a914c4c50996199a913c43101b6489601480a481ff03fc0429223865605aa910c72f0e49487e07f8666a43b039c086521b8382079290cc2df0231485e10681f48b37166c2e65215899a046a909c4f502614846079811aa41f29bc2ad8a60a41b0214052475f83d61d7c3a947338eb61cca905c1b303d5482603d80ab0136481e38e8722a40b18342fc82430b41480e3ad873ca40301ac29c46d99ee23e5c36c51ff8d5e47f42f1878b109a1b628fec6450c9a47ee7f291f99f020c628fbc08701b602927c9d0b723ae13f40978f929fe33fc435c51f5a03246e28f9c13523ca03b43928739024940ee021903aa3e302d41b551ef8fca1a8a88bc559222d19ee33c867b0cda2b0a8f6c5cf1fc947ae3248318a3d302fc05e8e18a3cf0544171830ea3cb01fc05551e38196030468751e18e72048a8efc15105e5477603980750619474e03691d2a3b701b4035830ea3b34764576867d187547663378671158d475e85b8500a3ab197c3328500a3a701ac18651d1844a09da8e7c7e5109547360d981cea38f3e242b851a38466471c8d151cb82a6047a8e4c2330665471e32c8334a38b3f7435f51c385820cd28e0c34b069225da8dfcfdd0d7946f62858109094213028ddc72d0e6d46e631285f8a36f187c36f51b582120b525f3c46f17cd46ce1029038a36319ac35e51798c0a45e28d7c2b106760c6a8d6c06b0559109e2038426a3570424261451fa072147a8d4c61f14d5469e34686daa34b056c19a451f8faa147a61ac7f10add309661a8c250a26313a61ac5110a1630d28d1c61106a61b228d0c1e704f1467e30386bea33b0d2c8c2519b8c8e17642a05199972211bc5bf51978be20cda8cac6890ccd464e0e58592a323189434b83d50b65463e20085cca31b1784190518b8c06) (ReplayFast.packedGroup 6 0x151a9dfd3bf0669519e30d8636a8cb209c3be82d4a55f4abc2cf546387220ed2a13c363284d5186347850d0d49517e70d8d7102da377aa2ecde31c4e05b46bb545b9aee378c0b98ce0a8a7511c5b7543fa87a514ca1f835904660ccc197912902d22dc432c861127da4d3490d806d042a029412f545980a60f4c018545780ea14daa29d43d28a551567eb8546a8a70d4c37a54518126021421e4eeb9dea35dc25e8eeaa87f50fca27c353260151362518546a897097c9c69180a893013c026819ea88f0bf45464eb386e63acaa22c1091ae1510e2e582150b410e5e1cb84b4a883318c610855718ad50fe37a943d86b21dc2a1dc6ad09462062a1cc2fd151550de18682f0a86b01c4108811b05e150ce05a819ca8633b2c6b884bd1d8540be316902ea85f08dc1b18336a1e71e14252855921e62122a16c8031015464e2de866d0bfa4a7497f829b109a464c12d542b87ea173294fc653253d448e1189122a8532bcc1ae8b38a84f08dc7e15425853e4a72a11c0b108c950862de92fca83f1a3459a541d8c0619cc2c952fd8c364bf2a0dc613087d50660208067007e019418682eaa82f477c176449183b20722247c491091d47be8f792fea82b087c2e6529d8c2e17f497f85bd25394f0e34b93c2a7ff20dc2ed93fea8270fd41eb53c386d6189c8f883d5258616e423584b303e640623cbc61f053e1e5c81052b78d56187c11283610bc61e2c3ef83210c9e151a945d2b70c6d462601382312699410630882332081441e8838fe4a0934a2c8249188a2df1ad48b74fc582763f129abc3ef26ad4df61ed937ca43f04dc90f534b80be4d2a898c553226142e635a90b8a5fb17fc9e152fba5fa4bea008c0c1002104ae032812aa3fb175c8fe54078c46501a9f5c13927d541ce0279072a6bb04f49ae537381824dcaa08c0c501394dd60609374a6f70fbc9bd42e782a20b9a904c0bb241149de09c9276a373080c8dc522d81b648b20dec58b03794e160ab9384a76f104c9db521582a648522cdc2190b3547360fc91cca52717f494951a386a6468a8f4c0c123d1478e06691e28ff704cc3fd540f829e4842a06c0451a7d4bbe1f792eea667033c99947718d261dc289ec6872279502e3078f6ea20b0fbc88250bd837e42f2a04c62d016a0a62a03c69321ed4aa619d829f255142461a4829f212248da9e7c2bd279d50160bc8d72a11b19c484654038da21bea954c35b25524d8aa00d04d10861af29ffcf9706314ff60b08544a3070d548c153fb8ab615129fcc5d30a894fde24c86dea7eb173c2ea91faa7e708bc87b53f1880214ea832c21b20c94fbe1f480cd0e09169634285a4a7db183c367532586764c92264c4c909a2199a9f5c4e501da04929f4c44b01594f9e2f48466a7cb086c8d6830c800f00ec3cf8713000e0e8a9f1c5f10bee11aa982c3d526094f8606f81aea7bf055c2bb853aa7bb0a2c2fc53db8bca17c412d53d981be428a9ebc1530a754f5604980910bf14f4e06f849ca7a3024c20c53a581b64e929e7c2bb00614f3610e85cca42f06fc90b532585624d8c99282d4a797181c2038420a0e70524839512d8d6a44b29e4c2bb057a40629e3c40508414f167f78638a7870a7c31b53a1a3ca03b49d052018e421cd4055800902450a5e037920085230a5c2f88290a783186c13b53018c124c029dfc5eb0d9d4ef63098436a777076c0e45137a26e10f221cc439087a182c97753b9907e1ffc2ca53b781424ed611a8094a68f039c9a3521d826648729d9c11b25a604623ead0390faa14829d8c3b527360e442315357a20a0e3c936521f86064d5c09141018202487a7c1c60b1f054c36038930ca75f182c2d053ad848617e29cac44727294eae0d981e8a75300ec1f19038a74f0fcc03b537380fe4dca9d2c43101494e8e8ab91e48e571cac085530f82b24c3a935c401273d098e26f932084b309642f582628e5749ac39553a19f1a048a9cfc15726d94bae97581a8a73b035c052539b871e0fbc1da539987f214ca03ec07d01354e5e34a9364a72b0f741e053578f061cf29a3c13326ae4d1a9c9c07b017602aa9c8c3f307ad4e3e07c8130a71b020c06780a4a71708647d5538981e204c29c3c6290dd94e161fe85770a712076042881c803300640108076838307041615383802e007c03b538181ee046a9bfc391076d4df6025838d21e14dee1c783d726f318942da5377820205aa043c087011217e29bac44b01554dce22480aaa68b00dc9a2521581e648529b8c6810d954dbe2558506a6db00f406b8076a6d7115c22e85f8a6d30ff42ba849ca6cf0f6c1c683c10f4f0e8c3bc87a6a6cb18a4377536386760d6c3fe536186d207d29afc66b0d7548c61aa9230850f117c23085f884fb09f414385f8a6bb03a4167810aa0b301ac82c459b87f6166a83bc1a920ee14729adc02f03c946ce01c8139008e0fb48d94f9d80de3e720e8c1f9036607429acc21f042e16829abd1bb02194d56035806f0a6d3f160d48fc502190b9e173830ea6a700ec1f29038a6a301fc054534f8d0619fc0f2534d84b6098406c80a4a3e702f48f9534b809a016c14c82ac813f107c063809ea69304cc9a3c0e702454d1681c8731021949069208704a687010401e8260a68301f404c525580e6495299fc14701e2046a99ec3690ddd4cee0a780d7035d477e18391df0619))) (q (q (ReplayFast.packedGroup 6 0x2bc215bcfd70cea17fc35c883d0fca518441b883f0fd2158c07588430e16408c3e3876f28424bf414f861b0b76171c31c82b70836128c33a8563212a1504205869906960e24065816d08fe130c3df879f07491a664cb919113350ade0dc844b04eb188c34987710b6a0d648d041b98836158c38c80cb287a0e1a075c41b0cea17fc35c8837204620f43e3883f0fd2128c2a385430bc2100c2ec85dd0816102434c80eb0d1e1a6c34e8ff10c6a12fc15283e30e3103ae251841b0cea17fc35c88372046151c2f085d90bba102c20480eb0a86100c41e87e50f9e1f1c41f87e9037220d47f886350f761a820dcc41b094616f42e3869f08f612fc26083a50f361e9439a83c3269213b2075c2fd0cea17fc35c883d0f8e20fc3f4876f106e1aa4a1092fd053e171c34f869b0c7212fc2608769074a03ac3bc87a1056e1ef40dc847f018209d234cc675083617fc35c883d0fca20fc3f494610d3211ec7f886350d4e1eee15285150e3111ee2dd847a8d3319d42ff86b9107a1f94a3087c7107e1fa43b788370d52508497e829f0b8e172431c85610f761f9c3b4879f0d320e9425f47bb8e32158406087e704ea1d840dc81ea8f2b188c34985048edb0d2c4b2471988fe15843bb87ba88f7188c359847b249e28c48c88a3488f7188c7f5440d9fae103423d87190466056c33a85ff0d7220f43bf83070eda25fc3ca8a7a8edb08cc0ad86750bfe1ae4421870b107a1dfc41f87e920621db44ab8a0b0f2b0d2c17e810905aa0d9c15783368edb17fc14f861b0c7211c43b6834b0f2a0bf453e8693258d1e567548edd0712092ca3f476d92ca0bf4a1e909088f7056c33a85ff0d7220fc3ff847b29222bbc25b94db0d662bec50b94a1227a1834315822f28e1103633a85ff0d7220dc8119485081a12dc183897f14f60bf408494c8881b19d42ff86b9106e408ca428aef069e409c20647198cea17fc35c883d0fca1c643158a7905fa518457a869526791c6633a85ff0d72210c3858a1714f20a7c1a482fd287a0e02206c40d02b6524450b847b82b6524416286750bfe1ae441b883d0f8e20fc3f4876f09461aa4a1092fd053e186c2dd863922c62df431186930b6a11ec23881e7171e1dc48c88359175209cc13c868f0a1a177c040822301561da4260872501d61c62206c6750bfe1ae441b9023107e1fa425194850a8e17842ec840d145e508497e94c116f9103641f948f06b21b8c3728a190fd21dbc97e829f22ba09ca0d2c161067a0d6c112861b29d6538c3c6876d0f2a2034807827323a20e041c285470a8607f405e81a50ba6103431c863726ea53d61f59156a9e70dd40c0543f81ee0472845c02d005e422a7ebcfd7287e2dba9e3c471278d18be1d086790b0e101c30087ff0f6a178c423862f084153c60b094eaa9df05b41c154ed86ea386aa75c35b044a0c72a6ec2fd29b91ede3db8426a9d31ddc2b054e7867a0d6c11294e4a11b072c84654e582c2535c3c7831c906b19bc41a54e3a00a1e1ca70c54729bf178418e54618cde51828b2c4a122c94c7e98f877aa9bb0ac48da54db87424a4aa6cc08502d5535e0b09484a63f408c7cb931e906b1a3c41a54d58c920b52a69c10102d5534603994cf80e21732a66c5fd0b7a18d2a65c4710c691f3630c85bd0bfa0e8423892930f9a18d2a63cedd26323602a23c211052150fe7eb84b7287e531ca238307151a264c0848b5302c253266f193271aed531e7eb92310de950fe7eb943f16055316993933f0335530e2da942b0b7152ee0b984c29faf50fc37894bb1fae2db2a5fc76f0fd209cc31b915d83ce45727ebcfd7296b0da43b84fd78de23f5c4c8816116a13f5e37894b516d252fc33794971456089418e878b0f1a1dbc80793c1014e3f5c5a854c18b76458a7ebc4a31fae151c58a8409296e2c9a248c2bb092152fe1ad8a2aa96b1bc419e89909faf128c30d82250d5e1804a428fd70c8a1934a5a54bd8c461a4c2da54bb8de22c02a5cc50d098152de314948aa96b1abc3ee87e3103641342ef8320897719bc25d54b387f20ed2a58c13f0fa952be25184090a8d3f5e2038fd6a95b1a4c9b2449184621242a55c5e90bee0982a45c40f291552a6306913d28e25282a53c40910554f7620793dd291510e622083ef08715296020803d04b1528e23384030bc5528689e916307f60ed25f9c6010bfa2fcaa4fc487293b103c21e51778d0e45daa4ac3a1100109de3109095089609da7ebcfd7290951b66c08ce702f238caa1fd43f28da0d9ca4a549b82fe38caa4cc3910831525e5b4829f14555256378948f28720c1c772549382a24842a48c23305720d3c19a548f869e44a2a46c4090a911f6e30c87daa87350e45b6548b890e119aa44cd711bbe05cc66e5487885a10d42fc546da8da1bd22cac67907421654a42c4a32901520e6f18e2728ff05bc6705477858204741838d72a8db18441a994770d064fb4a13823305720cd4a3a81dd096e51fc908946ca903101c2a3547f80d646b4906825ea8ef0d4ca29830728ee3b72a3ec3530466184419a86590d9d51ee04380a4a8f305ec0be8caaa8ef264c1a38a8ca8eb4d340428260900317f42de92930f9a18da2cac8010b2951ce207902ea8e30e442fc546f8bca17bc21b546d861a0bbaa35c3f9077151a6307903c8b2319e42fe85bd09460e8420385911002) (ReplayFast.packedGroup 6 0x1e8e0d3847929ae3e542b941b98f021d0441881b88f4311cc2a68f8b0c751e7e9f88401299d0d961b290de8f37188c2d947778c2245fa3b1c29f28cd1d461fc83bc8e870d6c19d82fd24924d8a3a0c6950b151cae3f487f28e471c3c95a87228e1f0a7c387469b8a2619bca6d85bd0d361ffc323882d0d411c8e357835b044a0a7c30d8639101a20543c383090e12191420592cf0ae51c6617e92a88e2f1f64419470f8c3618e2381c0430082169a318c66f0b121a9c3d986308e030d9c9cb46ff8d2a13f234dc66f0742430ca6d469985fa2a1231dc54d212918c62dd92ae8b1718ac99e45898cde1f1c3f286a70d4a16ec323906f0b3d158617e8a788a2b4cbc87144ed894252e2199c50d106a0ccc25f44b98536097a23dc83720465214251883d0f8e20fc3da94bb084d11d67cb840a88a30fb43ea440d890e15fa205c5df0c9a0c621dfc0eb1d510e96305843a873f05cc662439d8c5a119a199c5bb0736167a180c48728e50ad611b8363066509e615c942e801f3f5c35b800f0de9057e024804504f1003e7eb800f02be50f415a8b4c856f10142f142b58cea0cfc35e8837045a263213bc6210bc5057e7eb800f02be50f413b42b3a3ca0504a7a42778cea0cfc2ff86bb106e263c1168b4e82bf50f40af427582c252ba0b2c6a109724a4a0afcfd7001e1dc41b48675067e17fc35d883702be0594510822d9f2e408c25181eb82c253820b2c675067e17fc35d88430e1620dc7cb883d0f8e20fc3f48fe3044a0a7c97e8319070a0e0434f864f02da13020afc9570cea0cfc2ff86bb106e3e5c41f87e90ede057c19f8225053e186ca7591d125fa09cc18c807f0b920acc15a816503d61d8c3a241ed80a2014c2dc41bd8bee09720ddc1e90ec61cea0afc675067e17fc35d883d0f8e128c34c883720463e5c421870b107e1fa43b7815f0c32089414f82770c71057e19f829f0c3653ac8e892fd070a0e0402280bd23ca171c2e4830122ad003e0078b67001e057c57e41b995aa310417e946082bf003c7eb8367291e19d48e086bd107a20dc3bf87e52046041ca47823328c22a1c5a6898d168204249cb82d516460abc88c94ae820f0bf4543400f801e1e5457f40eba9da3af2040c367291d003e7eb800f01022bdc17e82f7020e20fc07541078fd2041ca478a82820f0d945108a8328420ae41a790d9169502060078fd715ee50f4075883f0fd20204349917b144103ae2ff935f0696261a040d42125fa16ec8488a8322c62d2a02cc5ff2501004e1b9837f1c75003e2068fd70f2a003c2b180eb020e0c0417f82fd05ee19d425185ff0d7220dc41f87e9107a106c421870b20461f1c3ff86b30d5222d4311877106b206e400986370c7617642eb8f7502be032c1c283390696259c02c869d0ed20abc07790d915f6507413a81b70ece1d4a02cc675097e13041cd8105227a0bac0e5941d15f5004e33a84a30bfe1ae441b883f0fd220f445a830105fe0bf43e386990836210c38587cf0d5216f42e3869f0d3612fc26080e900b2188c34985bb0b660efc2e385bd083617fc35480810c72175c30c876908f613b4091873d0e6e1d443bc80130749020631186930b7616cc1df877106b211d4065847b070a13b41a5872a80b3016438887a301020e920dcc30105fe0bf433a84a30bfe1ae441b883f0fd220f43f2841b20461f1c15281b9106a057c84a8541080617649278635146a447c518415f8cea17fc35c883d0fca20d425187c70d3220fc3f481bb0a2a1a8425f84c10c920f8c1cf839d0c6a176c30c815f0fce15820afc0e90e5e1d5c3b0810b03a607b40af81bd0e0506ee29f86750bfe1ae441e87e5106a128c3e38699107e1ffc41b86a90e0a016481c87130e221c3c3bb87a30e621d6c116869d29d2186413a81bb0b12162c1d284c301d2042c0af870083771da440180ef03761d9a13ac6a90b0e50743b481b7039d08b629f86750bfe1ae441e87e5106a1f1c41f87ff106e128c35486a1097e130432280e90216057c2b0861910061c5c00981b5283a0e920dcc67509461a642ff86a90b7a171c34f86310e0a016425f87a3074a16240068013081608b4401410786020bfc17e8675094617fc35c8837107e1fa441e87c70d321dbc35492fd053e186c2e3869f0d3618e426080e90d2616ec31185b503ce186c3b8827506b2011406086ff0e2202062c480130ea21da2007cfd70cea128c2ff86b9106e20fc3f4883d0fca158c07587c70d32106c8119461056e041c35186a70c8a145428b800f212a15042ec8ff10c6a0a8c152847f0f7e22d4389400f9fae19d425185ff0d7220f43e386990836210c385883f0fd21ffc41b86a90a7e1dc41ac81b90c323fc431a880305460a9404088b527de01643a0822d0f46003c00981b502c650741a583a5070605b426141b98bfe1acc22881b90c751146228856305460a94a74870488a3238c93c8884820f19d42ff86b9107a1f94a3088372046041c84a847a820f17242e385bb0cea17fc35c883d0fca5184251883f0fd21f1c34c88430e161ee42b1853f08f6186431186930ee216cc1ac83bf020e18e41c0838708ea0d241a584510982145c0d4874d10c61c4a228c0e902764baa083c6190b92171c34c82a50c661144022935100fe1c9439187130e86145c26080e9020e058a34cc0370076130a23dc47b081e)) (q (ReplayFast.packedGroup 6 0x1bdc1ae8c9d0d563c6c19f89ef25fe31a24f7c4a31096212440d83150a291f2e0dc8b0c834b06943e58c5d1786319c1aa89ee98cf06e45f884b70df63e9463383a10c221b243418ae105fa0cec78648b597e212dc9808edd18ce4cbc1d083bd1e151f2e57c88b50f960d540d247cb834a45fc57c86830fce1f2c78d4f0d9dc23c3499783bca2ff06948abc7e70d9506960dc866f22ae0ce40d28bf118ba2f0c63686bd106e408ca6b89f4834b069457c517b896e14c459e850d1ec1455e2b99156a2d30d2c19e8bc0a2bb366c7b084bd1e7d455e37e8f1aa233035c92c41b9a23206e45429129868e26220f5c34713e906e60f5912906a6446434c830703721bec77047bf8f7e2b7c1a389f2a2534464183869903721bdc77f511f8ab6425288cc1eb0372446430790e2a23326240f581b90dee22845ad50e38df64b42861c81b200a45a20f5caf921c6430c0f58b568ca31aac32850c395f206e437b8c9f0d1a0d74861836b24f22d245ad8821163d438e0dc8b5c8f771abc3c387baa18f156489050c38dee3cba848c61f1fc942364248fe4a0df20dc7b892fea06702fc9d050318c2e17fc8835025933e12ec4b94fe3a52220da7ebc34b0d7907ae1ae84bb25fe212480287871fae2b4c25189730f9607aa7ebc1b90df6183c8c14f8b89323dea25dc35d0d1a1aac17e82b106763e2c25d8f958f123e52328cf8b0ca2206c8268f9590964ae27c5c5df23f930f61af8a3893df2b844f789f4971f067c0cd808b016d2a4630f835f069646fc7f2409d80f602ec04e4a3187f214ea471ce591dfe0dfc76848c986b629ba442c6b30c5640ca3f8c06f247106e636881b90fe2232444288e313120c1c34c8af906a63b841a38a8492d712f477648e3896e2b7c4f982fd119b042477f93191b35221646486b3119a22144718988919b2b7462c89ef13e123263f886d1037206945ad860f25a22be2451ce591b3605e468047f191461fc435b86d103720c443e583571e35228e36881b9034a2be44c488a1869620561a78f1a834b1b440dc8b5713122d24251925303491fc634c86d1037219bc5ab85ff0d7220f43f2946115f22cf43ecc6950fab0d9c37547cb86760cf44b947c9860e1a6477f47bf86960d244b947bd84660cda1b2c4a10a1a0d923ddc40b10311d0e34a85048e470fdc1de457396b60cfc57c45158946401438394850a8e44d45f741b9801e041c3de81b90fcd0d9633782fd02120d1c26087cb0f921e044178722837320540d386fd0cde12dc1b2851515aa0bf408483470fb22edc3a194dd0372299228aca830a2619bc17e8109068e15cc323864f28ca1a921b2c6fd06ca2a1c25b82fd02120d1c4f787d915f90d9628981a70faa128c37e86b30ae6145493c88a311421d041b28aad1522152c353c1610f7515ce0d385130cde0bf4084834709821f2c3e387c90e161fc441786a70ae514560d38513096e1efc17e85148f7f144c0d387d50dfa183c35987bf1192158453e82330c523eca464c51311911efe3df8a0a902b261c4c686fd0d661e8440a862b24f21ddc4b5840305fa1d044dd87eb21c251821b2c6b30c561ddc1a98364902b1e8437e8965119a25f41a98814919b0bf49548956902b25f41198367065e197c96389808fcf1ef400786fd096e1f9c4f18ad3110a0bf440a47e78f7a003c3f388cc93df0cf40b084a30cde0ac498f94dc91c719bc251833d150a0694a6e92790ef62c7c8118274919b1ef400786fd1312233457c8699060e12dc1198a8502120d1ca3b8d73264e0cd228ac9ef23b6145492c8e5286cb415c1b248cd86a62be2464c307096e27ba3eac54d218e18ea3dfc33d06b60a7c11690248d4f0e2431986a68f670da49b241a591922334511829f03491e8e37186e50e2f4f54a694701a3a64962318d45921ed16261b39128820f003c37e84b70f7a1f5428981070e2e1c042c481a70f46069c19e85130cde11e42b987f10efe537454145898a261acc4d6897108f21a6c30082fd25520cec4f2895f0cfe182431585890eee1ecc20186310842209c1cd877d211a169a38bc513096e2b544f382fd0212069c5c747018e2e1c023d1cc3d15451c5e0d38513096e1c5a391d4d50d491c5e1838a8305fa27ba380c99d135a1a6ca2789e4820f144c25b8701020e1c5c38087bf13651c5e3808513096e1c5c083c1a7060e041c4f7471792ee0bf418388e31df615a44f747018a2612dc3808a310a2619bc23c84070c021c5c391854b0f4626143a089568e03144c25b8701146325fc0d38a30987b0bf40848b8f93de4c6428a8d9494630c1c4f782fd14f527be77a8e2712cf428c0ab806f0a751c063d084a30a2619bc23c84070c021c5c2a58701034e15cc3f987f10fde1ed43e39005084a13040b994848e0312dc38088e3860e238a380c96712de1c044b548e385fa3bd4777853109261c044be47d58faa22d63f388858cde278c62c8ad3067a0bf495494dd14c21e0441894610e8230f23f3c3070d32262425b81612992042454247d596ae12dc37e87d5135e2a945bd82fd0fcd1f563ea86fc90c70d4c89747d5896e1a643ea89e315a620565d987e782120d1c3ecc353298d1f5657c86110d320c1c1a982330d9e1f5432c91a50b211f569808edd15b60d1c4f747bfa96a2634a738a268f7b003c3d247bba18e45f23d2d2310df9) (ReplayFast.packedGroup 6 0x54c617e86710d4554be30b90f2aa5b14447bb552b8aa61a447ea552986be1e5aa93c55720895496383912aaa47102430e90f2aa431a3436b551f8742363a0e3c5f9038e0b0aa8ec54f2241546e1fe8464aa330d2c8e2525b896605aa7d1c6f11f4541b68e787848ec307e483647398e721d8492d551780f602a2a8ac0d30559544e1fc8043009a034c832551186a653fa8dac14f1f5d44fe1bb8ee8906304fc074913e8e631cc408747b7908e0e843db4781801e06923a2c781106251820b1c3472369005600a874502c544ce11b9132aa1f12942ab8f7aa61305842a69308a5373e0c1d9929aa9df53bc16a550d8d2e1c5aa85c0e72689526e0bc949aa84b0d7ca1253e981824fa2965c54f259500461ee80108257017409552af8d224aba8bcc67922f1542634a86eaaa0f19d486047778d621dda423c679108d2fce2ff8bf2a0830d4c82055058af24b5aa81cfab00ee0134232550180da1732a7fc6111edd53f65c780d3033d426e84d8e54892b0ff424a532582124c923cdc6930f35177e3ee87e3103641342ef831ea9f7144c7b054f98c461a4c90b85b4a9ef128c2508c46a9eb1824381513980de44e2a76c0b51f3153a630c84730c6953961cd85bb21a15376811863aa9ab089418c47db8c021f6aa66c61908e65332504c33d067e282295cc6972571533e37d8fa4985730ac2888c2285a70cec16954c9846207d24bdc33d067625eaa63c38f076d46363c390052319530634292f4a97702c407154b98c963dfaa3fc4730c7151de23c86010c7151ce30b8634a8e311cc5fb4f918aaa3e427e7c827104a1c1c7b88fcea65704e499541178d12134c26b83af022d519e0bd8d46a8cb135c26d852d076d46368c68548856f181c15b544f8bde10faa25c6af0c3e08942f154038d061b2a3aec7c30eb94afe33692bea7871f947ca4aa188f22a8280ec555203947f635891fca56b0fe426d4f8ba56a156c7c553a1882e119a08bc11700ed4e76117944aa6eb148c2be51838c22460a975c62d25d54cf6288856c8bb34134428878d201e12942ac86df0bb2152298fc5230b0144fe89f810ea63b153c7bf52d189564b4298cc4ab0a4648e2975c0b505254b4629192c2a59f0584a4052c18a2606927bec5551ef94ae61ea8506a56f187455952b58c3a156c36f52af8c3a157436f52a9845e0a4a948c6370c6a4fbc3504f0da16e400c78680308757182c80183ab0061492611992c0a4731a5c28043ab875610da199c66f06650c563838adf062a1af20b2c7e50cde161c0b251ffa7ea441a2e8c4a30ba147f6316877682cb059440d4fe39fba44aa40cc10906820b522ebc027280d174640c85d10bae3f8c35c51fb825a14ea276c66f09d947062f291c0a3db17fc35c51c1a4a210fc1fb849a9f7b086c7de51598b0e456489551bf8212365a8d2c043007a10fa885c4050c6a442c22751a1825a4fc28bfc14b026145ee1128774a2eb4c7419041658cde16f40b248198d52206440d8849107a3f3a8abc68d1fa944d630f91098fee12643c250f78d060d448ba50c38c2e1e1285fd3d502d5423635686d71096430c424433389420cca812c08527393e861b0861f044a47ea163c593058e1a8a401c0b50c5a40bc2fb82948eeb1884202880284ef102413b45dd8946042433782b102c20d043ba85470bc217747d0831ea00302d40cf4fe98be2097a7e7d1ed0d713c36a2c8f0b87560e6264ecf711f2e4ae2633d19122124b0a56fd0050e0e44d4a264ab19082456a552cfe92129284e7e786bc919f1bf43744775856219bc3ee87e3201e1f1c3bf904d09820b5418f869d0bbe1dd2466c68f0a1a12843e787e509d2442c41a48b58bfa178a3f3c7e71549205638c89608fcf2b742388ab08f931a5433342db85b6199a0f5c6fd0dd506960f586d1034a1bec3e447cb87aa1a5c31290f68a2b0d7c51141b986be42420d2c1b903d61b440d283510d063c320dcc1eb0da2069437b81b9069e1f220dcc7e70f9607ac36886f7193a1a340d2866f037208cc50990c115be0bf41838efe83731f9c3e581b903d61b4437b8c9d0d1a06943378233291e5244509835902b6430428a88491fca187ca138a6c8fcf12dc0f586d10dee069462d87e7102a2b4c17e88cd13c51f9e1a589e283d72d740f58f0b069e06920f5cc670fce233c57082fd037207ac45a47e7919e1f2c0d287e71f4a2d2420382330c22468c0ad94850fbe1ffc3da90bf16a9319e467868318ce3c3637d86ca98cf233c3419156919f233c6338f0b860e1a643f38efe98cf1bdc6368ae115b70d2478d4a1389461ab441e88371036408c15791a52909233e46781a513df0d64a4748cf8f9606943378b49119e31b430386b9106e5244811815b2909233e0d281b9020e0d9c7974773a00220ca0d2caf9034a1a341ae84bb119e319c3b9833914262b4c25189ef2049284e3b98355119d27be0b094e529c6176c8464773834a233c63384bb06ba1a3433789ef0946101c7858fa50c221b243418adb0b0e18143b98a13045e464c56e47738d56089430f92b723fe0c543b94f0ba806069260dc559183527be25d89ef15a5319e25d81b9154a0d540dc84bb154a27be34194030d95233e0d2835d0d1a1b4433786f71e5e2d244f7833916b6232c46786bd104245ec41e8b1f27861f94884919093df19bc0dc868d0da2)))) (q (q (q (ReplayFast.packedGroup 6 0x16f494994950ff21ffc7b8882d1fca0dcc35146878daa29140da8a3d062a180c343868d0cd20cfc1ae9097220e20f430e87e5149a2c7236aca45147a0c5434386d51066156c895883716220cfc1ae822d13012c460da868d062a44ac41e87e51499293e19f835d220d29160da8a3d062a19a45228c671681291651e8687106615641ae833f036a28f418a86030d1a19a48838617169928f64198683147a15645a281b50daa20cc51e854f034a156c3418b27148a45b458a4a459066156c3418c71164d1a1e3438b11147b1a0c5a8468796222cac36a8833036a1a0c2a7855b0ab2069451e8b830d0e293c5224687836a1b54419854f034a15642ad86870d06195c5f58301164d2fae1b1823717be2fac7f0940923224b0c107918e97072c44419855b0d062c9c5c18c718daa128c638831497072c4441985590d062d1251ec1b50daa20cc2a781a50ab2156c25183150d0628f45ca8baf06022e0c638c6690cae464496185bb0a12431252aca550aba2922588c1b516561b5441983150cd219646338c710a9e156c0d28f751f9e50bc0ad948516220c045914fcf836a0c543348c67144d3dd60da83150cd2319c57e4c718cd20c540da8b4d18cf180c2de912b189f185c346883f107a20dc3f487e51ee218dc351837325fd2db6a6d90832a0d2cae0da868d062a2cac627495b8b7a532a36ac1b50d1a0c543448bfb0daa2db41a58b2b12b52db636a831517f606d43468689212e20dc7b881b914392cae7f181b8901f43f42dc46d597f606d441983150d1219a45b68c670daa180c3468b2b08da2ccc2de8635101e20343f287070d460db484b4b2b816a11941ea8b2b0ab22cb2633cb6d062a2fec0da88330d1a1a24633833f212e20f43f28b2d0ab229345954c6796da2fec0da88330d1a1a243348c1b173615645cc8fcf1499306e1b1948e96db20cc3448b2d0ab62c62419c1b518360c544198fe322ad20ce4198689166517162e28203283920ce0da8c1b062a180c346866918ce1b6c41981a5250220f43f28b6c906706d43468c1b18ce1b5c30f861d224220cc58e83011441319e18a8fe31835315662a85750aee396a62acf590af2393260dcbfb036a20cc18a86830cae313c5158c1b17ea2da260dc68d258214341808b4516a22c9caa08849200a306a627c1b50d060c54a128b68983714249618b27212a2d425fdc6830d122cda52fd023222120ce52f86830d122cdc0da8a5f0d1a0c543418b1516a220cc60d87730fba2d1430e87e5149a2c9a52fca5f036a1a3433483150c0627bc8b84a5f862a06d45fd86030d1a1a243348a5f22422bda5fdc68d067e2fea52fc68d0da250a48b84a4f949e45b452f4c39879e118a5fdd097106e3dc41ae86da97eb1a348ab91cf257d2db63468513259a444a552c83d2255298e0b0854f1ff129661af918693ff0cfc4d2496381b24832466d0210db6176c8f54821844a09da261c4a30742130a3aec6570ca6141a0dacb4f16ce20840da875d0a9e2d623aec8cd062a258c895875d107d258e41088cd062a1a2489588371ee2507c7ea475d9042233418a87e912c61d7423688cd10420c54895883720463dd42018b31223a2d0a4b1c821119a185c18a86030cd22a9459886350b762c948c88b42836b208418a86830d12194c4b181b5187231c42fe861713fe315434885590f0a1dcc4268bfb0ede1fa4312830114ee42ec1af87630b7616d480981e71fb62f3a4ffc683036a1a2461c89630a7e27fc8b68bfa93ff128c18a86690cae431428492c28a7f16ec8c841b59042158c18a82c50cd2180c52c912b166214fc4ff81b5162527fe5fa83a108f627fa29fc53f22da258a29fc82114b22cc418a912b106e3e5c7b89023107e128c30189630ac6161c1628669189e298c30b830114ba14fc5d6862520252cc634890c694c7313c0da8be894b31a2459a453f86c2512c7f290210c9214fc8ba496390420c543ae88cd8d062db23aec60320122c922e0c617204116fea9b90c0836b20f43e3883f0ffe128c35483a10c5e45e442384c3097e06d42e085bf027e073c3ae852090432dbc34488210dce003c59a48218d06553a18ac687062a2d822e8cfd11fad0c5634486871662553418a81a50d1a547218ac315106e3dc441e87e5119a5534346953f0d0e174489088210ab2258c52681b914b12936334865718cd174618a88371ee22334aa6868d0d0e17424b1c1b9149917460dc8a62862b2334aa6868d2a7e1a1c33490e72a863f5c4d0896313ca187c1b083150ba1550e309953f0d0e19a432a82331f6a3f5c4e0882113c9439ea838fd713612336aa6868d2a7e1a1c466954516412336a9f954d0d0e439c59f88cd107a541caa148cd8ca6189c46685591695439eaa6868d2a7e1a1c334865722da4b0c8c88b0f0a1216ec8739506aa9b5534aa981a52aaf003c373555587ea08642e651a1a3224b0c8d092b8aaa7553434195518ac6553e37e86e6aa9b1a1c5b254c3a42e0774a615485a90a3f44a83554b879e141a18acfe5062a2122aa4c5f10ddd551e00786fcaa8b20845a5554386022c3aa8ed53f2a3a1a1c5a555418c3a156c36b53f78ab24fdc3fb553f8d061a1c5b1553d907e1fa497e553b8da2003a889c6750a261a348895539853e1f6aa9bcfef0e1d54d617e8380a5c31a141d9844125c2123aa99c40721e5) (ReplayFast.packedGroup 6 0x17fc4a14d9f927616ec0208f83127e445c6cf91911239367e2dd85bd12a3464448f493f925a16f4494493b8b7641ac0208f8316b225144a886731276464449192cb126124ee835895100823e0c4a2890f0c06402449846b980ce01a40208f830b9a016401f803d1a0a367c35c8b59128a2d9c2fe861720d6254449888790a9e05cc80646b98082019c0348f830b9a00fc6cf803d1a0a41ac02c893f127625344a1866b0c061ae44968875106e153c0b98fe2927f41ac02c9517127e512c4995517989e016294ac065007e010c0349294a0d7019401f803d008601a434092e709aa136c22084ab0aea14e202cc05920d6237a94ac4d5252a136a83cc58720f141ae835858aaa2b4154864550b834e4154a8747038bf6180c2ff8703128553d62ff86be9c07380c1688e20a9bf235c17e889aa997199426d497b867e25ea985c6810df941ae01f80430f03194c32e84da873f4c2c2a143179aba0e7c6eb405991be494c46b88d3117a1e0445e806700d20c5c41e805920d6532c2e6506b917a0c5c41e805900ca01a42b1853b0a26537c2de8f5e862f22f43f283170b7a41aca6f48f191ce52c447854df91a2532ea5888daa0d7158c83543178cde0c5c3a088c0a95f0d4ca575207880647f203dc07b0176481ca8b494b923a1564494492791ee156447c4913929615744854907923615744834905920a15642ab8912920b249c2ad8904a98f00fc021852309a952c633f94f4a95f08bc30893428533014402685f70bde0a62a4ac3ef298d50be0b382c1285d4d76140820f2a291cce8dc873326b93f367e6918103e9524e8e580ef2701523635886b506ad3e7e7cf9485898e133c33349cba3b6272aa25c54f1ed950de197816aa86b0e341e041bb8376048aa14c0e91f89507e1f0903880fb05bc03e534582da03a49a2541d843e40ea55ec1a51579504e076932aa81304cca8553d980ba06ba83ec57727b1303e83e8c0ea40f481c04c53ff82a60ff429c53fb829e4f8228ec51d258214829fac1fd03d13fbe31b8fef17054f9e1938356a773180c33993b922554e9e0ac830d00ea14ea9c5c2e3060d4d7e2b186faa59b1c1c84b41e583ca0972948c13f0e294a3e2bc90a29cdf0b341678e6ea50344e48ffc3fd093547e625585230a6941a61fe9068a3d719ac54851db834a2d628e1ce591eae15a47b451a59cb23d842b58f56a3433b4479783771cb146362f293e6a3130fec9d85187a5821a928bdc4ab0a69445e2529116a2ef39640bc816f1b3648446fd51758ca6195c8634f499ea634f42248f489e8f121c2324d3b9a7611347a351719eb23d342248d40a24318a4207846aa23b1874a9051138c461a4c0f6511187e60ff42314c4f8cd617fc30b868d189e44441b6836f25154446627866b0bfe185c34692ff23de21341bc928e989f17fc3358c4f26bd1e5e1a381a70f2d443e1a68b82a20f43245db952b177943f6020938aa1db43b42a9855918b143b6624854f1881439e30681db2311431e02780530a0d43162438440a177184c81e5095a3fa0daa841c4e109ca373a22ac3f11f82125c22a85f8a0ff014c9d350378bee17ac8d250138c221b3a7f1d0231ff13f6e8ed9258908b187c42245d98d2217620b1c67d02c53f5e383915a99cb05e467243218ab212942ec918d064221242ed86de9f9f20dc81194809eeb12947bd4c71894a52321cec40f07392fee3bf8f9497d71b8c0804bd389421a4432848b58d2e0f5431292b90cce16e407e92f69053105c059846a90430d742ac8691094a0cf40b085490bb2537a360c5871169193606394b088eb1abc35d883f106e11d4410464b8d820c7a322c64b0c7e19143268828908b21145e9864323f12f4e7f2863d10892e0e2ff86ba96db403c42787e3209a23361ae88cc965716e42da839328252c4615f8239066d2a9607782f305de085c8a44a3d8c5228f2526c3ad09b5291637d92e6947b1bf43764a09894a156488749a988124fea4adc11d264e470a470c6fb0d9920ee1a79491057245dc86c8f8529251d8632786470c820cfc1ae93f523fe4ffc35d475f941226a41a58bd28d13301483f468781de019c020803f00ca50da341c20d286913a623c86010e1d08b61a2822c878713a481b83c308d2048a2e2c54b0aa230520dac36703d503be0da86870d06551c37380ee8a2f06cc3af91cc862b01243b041b58a2e1a245798bfb01de06d418a86890ca6162c301833f26be171459947678c9e15222e2c5bd107e1fa497e8a1c8a2f0204077c0ef0d121a1c59c43178d1e20ea0dbc61912b50596357917a81df1a1c5b58b11062a291418a8b11154a0c54588912b0cd20c5451e8b110c061f5c2c981b5252600ec5268b2b16da1aa4343883f106e408c5c181650d4606dc2e28b2b149a0c540da8b1116da180c3548a3d0d0e161c162866911c22c5c5a980ef22da2ca2077c6a10a2e1fa430c8409295e4a442f180ef062e1d9a5c1c8372046191c58b916d16522d4c204854702b652444c9816116052cae52683151622180c51e8687036a1a2432b81a5250220fc3f494e923422ca2526c687149a2d1a588c6830d0e2dc2526c6870d062dc418a81b5147a20d4522d525104d10de2fb8436947b06d418a85bd0d0e2daa419c6570ca614ac0968500905b1a3c87647f98c4a0f5495c819108d51b561d0868d0c2e)) (q (ReplayFast.packedGroup 6 0x18c033806908ee225442a85cd0b220a84443459180b2224c44785910b1e222a2c8c5bd0bfa00fc02185910f6e0e840b98d8c88ef11dc43c829d007e010c35c8919120a22bc08482a12a3e23fa150c61100b2018c01e804100ce40dc15046b9853a163e3088fd288ef01640318067055a19b423b829f053a010443a8611120a3ff47e988ad11d2245c17e932488ef0a74a58801d00ce01a42e684770dce253a23bc5bd1da90a76a58801d00b2018c03380690de222644a48955129e0ab42e6829f0b7a3b3a00ec47711ae007414e89050b1d0a7602c806300ce0ab423b80411ff9007646b805900c6019c1568477053a007402094250d723ff447846b9853a235ca12847729621c6448288aa8b1f1a3414e88e9115a10741a0887488ef007446d441d85623e82133c6130bfe00f4020804304b252ac14d843b08da4f148f6401d80b2220c00e88d30bfe22cc133834510b5007600e839f80b2018c01e804100ce184c11982a1855a097200ec29d06be234c00e88b711ae41bca83401d803a22f214ec0591105099e1b08844803b00744658267106e3dc446988c51fc6235a133c26711a647b4895866b008223fc7c1894484cf010c133883f22a6430435c889f227a2512133c06300d20074469841b093a00f414e84790d6e1b443798cf900863ce420e80411cea325c30b82a10bfe1aac02c87e90bc618d431c85bb0b1e16944a2889104ce4bfa150c4790bfe213442487e90e0e18e435f829b0672529214ec01d119500ce23c8f56803b12dc01f803d00660074020804300ce01a414e82a10e0613541cf84771f0611042e6846d090e15d462a83d71eda39fc6818d9d1e8204ec7a6820501864df223bc03f00861354284829d05421c0c1cf88d30c2e010447f866b12722fd42dd85a511f50a863428669053a234c01f803d0082010c26a94c70a120a845c18339073e11dc47f903725bd11de3428bf5122623ea1cfc03d0086249c86288108543234c41e88370fca3dc4150868d257e252c8ab42a191a6185c491878512610a76469829d054219a48f642a1853a234c30b82a12a6647b4335893085431c0c860866b12450a7646988371ee20a74334863d0e063f9c1af88d30c2e01644469533111d0a762b188d10d0a22e441e87e5107e1fa425b88d30bfe185c02c8033111e24c4429839f127e1a3426f86370c6a1a84351829d054211dc0a287149173234c30b95332016230496888b891a320dc7b888d30c2e1c0c468439f906e3dc44698617073d2346468839f873e246a468c8d30c2e54cc4604845844a211244fc66b0cee22ba44ed0672041218630b86368dab011ca0446b98ce643021cfc78511890166469822f00b20e7c46b866b007a010402186170bfe1ae412e934305360ce45c1883f0fd218dc2dd85bd0b46234235cc059073e235c335860d18ce23421cfc6b900b200f402086d511b61ac4430891911fe08bc96f94af12620ce41aa927910f223b425188af121e05841ae82b10ab60e7a430c8db295e1ae446d94b10daa241c44e889f05fa019c032830f007e01a447388e511d2173443085bd021235e244fc059097622f244ed4b100b200f402088ab113e08bc309825d295e22b414d88f91139241e46d890586aa506247cc35d253923de7b8893a8dab236ca5888d111ae23dc02c86790daa234a47bc6b9117923d625e8f3a8e0700fc02184ab0a46136235cc8f711ea1c0c35c80590da2019c0348905120e1bd42e68f6b11f2402c88b891d0b7a247c8c8890c923b242c968891c920f0104021900c920b0104021900d11ee23d402c893f125a313c49948f9928e16f44a648f7807e010c35c84d50a1252c48fc805911ea1c0c462840711ee250ca97891c91ef234c02c8bf50ab2230247ac6b9298e248c381805916ce185ca9989308e071ae402c803f007a0104021806700d21c0c47f8f83120a2512381c6b900b2241c48988fb29621a14480870311f2445c80488f725a223d249cc68d007e010c26a94c70a1223dc350906d11f1244e25b86d100ca018c01f803d00660074020804300ce01a47c184d50882531c2368575090e17344a1891d07ae244c6818c551eda36747a08f4d0276030c2e4937c920f1ae402c803f007a0104021806700d2163445b890589aa1104a638575090e173440890511ed920463688905120d1ae640886b9116d20466cf89390b1a204449f8d049e87011c86a4d059272163435c80590da2018c03380690b9a127437d803d008634147a1841f1eb53df615c86869023204446549519efa3e2488e481180b224e46cf854f1faa20444a84fd58c0a185c2de84792506455a4a8c94d0d024a52408c0590a9e24e46cf866d0d1a1634033806920164114408890d0b9a25426cfc9390d7201643688b591b3e23fc2c680630082010c033806916ce173424e86f308f2414c7ad4d9f8d7223fc02c8b590d0224c42a7840716ce185c23c90f3124612ac84287ef0fda40147b8931d0c8e3f5249cc041008624e48068944927301040218d9f201a24e26cfc0410086367c806c6852275367e6cf86b900b223ec4a186170c0211e431a880b1ee224a47f1c54f22ad367e02080430b761694468493b8aaa447235cc0590da241ac37b906b11b6016435c893b00823e0c6cf8fe300823e0c49f4fe380b23f8c301900911713f8e02c890b2012) (ReplayFast.packedGroup 6 0x2e0a23ac33f08e9246e0d38dd68ec70d6c19f82b28d530cfca75904d00ca210c32086bc8c8b3e349c94445870a421c3fe42b38c8a089435485ff0c360a7c35f883f106e210c3b787e90bc63e5c38593c104e61c3c3b194eb070a0e04060844503fe0aca48cc4110731245e2ff91c52a5524562ab870c90470cfc1ae8fe510921e1c38386bd0c86208a2dfc4710b7d244e0d581ad00ed2446327831e921f1afc7e8950e90771834119834f2922078c41d9474921b413442186be921704e409f8d46802f005c8344909802e41fa483c01725c1045e00b8116920b005ca814903802e3c32318c0170c610eae00b83aa9203005c87b48ff802e5162247c017091d23f600b907291f7005c9e448f9802e4f3a478c01720c923b600b931091d3005c89348e7802e4492472c01723e9237e00b8f9291b7005c8b748d7802e475a469c017216d234600b90b89197005c7ff48c5802e415a460c017203122f600b9002895b005c2564813802e204a45cc0171f6122de00b8faa8063005c0184077802e01da44dc61f11351f2635987c891670a5c9b448b1802e0ff482748af826e048a3cbc35f0f2d22b62a592c8836b1a540da45bf8c0e16fa083c6d1020d00fe1f4803e9157054ca4943218d220c8218ac039062906de2fe81b68d13158c344489f834a2cba44dc69127ed220e33988828d0703bc34148998d6a44ca44bc5ef1655225633b910e912719bc8b2451783f2145a33cc6d12aad130e33c84c28c5f19f431746058cea2b7a2cac6050b2922462a9911a911f0f6ca1a488d83f24eaa445c0ef22590bb607782ec85e703bc17942ef81de0bba345c0ef0d1522260238dca910f18b49ee48838d52456243fc5ef23810b4e15882d290334b04615462f856220622eec6ad0bb909de356827681d71ab43174013802603aa04dc68d23dd006e028934a801b03bc95d40078c024f1a002c41f000e1c7c04d8005001a006a43cc13301ce139c4089330807f159401f4875868a284a438c017076612bc2569003014210fa42dc67d2379215619c952890a7107c721473383661cca129c25304820a1a178c0ef05e1211621f843d07ee035424d471b855a099438d482982a65214a4948118e4e1ea4055800d07811ede2fe85ff16c50e9e1c683db074d1dd60a890f48e9f00d406387108e0713340a98a308d6f029412780868d0f1ad415c92d28c6f02d4316836321d1188600b862d0d2e0f542dc94ed105207cc80c90b7025e141a03ec0c300f916962ae8bf48b2318643f487b908e2442a28ec145019a1c5223bc26d04d63a4a1cfcd1f1a3209a4698430588f243242a590230fda4cf215bcd8502f233aa14ec029005a05aa137c26f1c7e0dcc715426f86fe44fa133c139026e3bd2034c1390249019e23c8471171901963c6904d201e210c2a380638ba61afa02cc37d1a4609ac74440439a22383c1358e1480831e3ca40403f827e138c28e87d10ff500f67918ced083e3c7a00ec67521ae513200dc03b083e0f8c878401780b2220c00b801d1165005e00d8017067e0d6c46b866b0d0e0abca0094d4803b3df400b401b853a236a00bc0590036019c381803f002e007402088fc803b007400b889b053a00f4480804180b2018c03382ad053a0e7c2c8403daa7a48da00ec059002e1adc44d829d112e224c44488870cee18641cf835704cd005e01e86b700b2005c444890d0c360a744888607113600740208043246e0a7c41f87e90c7218dc23c85bb1212003c487890328421694485403d8dce1c0a00bc70300b2005c44984710c320a7444b86071136006c033803d107e1fa431a803f8b7611da01ec6072469005e00b83590ee21c0a00bc74f007e0a744a686070e06226c01e8043209223a400b844b06ce33bc20f8f20802f005c03180590d6e02dc03283670e05019601e80431a5e107c652403f8e9e226c03180690d6e106c24b801700b202dc032803f00ce0adc1378d07059e0c14692426f8e9e0a744a68607113619dc354806300d21adc20d84970c4209b413787b70eea20dc86047b780b2018c03382ad1905188614e894d0c0e018c03486b70836125c381889b209223a41b38f22856f0a744a68607113619dc354862100c601a435b841b092e1c0c00b8059016e010463f8d17218220fc41b82b702ca09bc47483671ce11d3e03180690d6e106c24b8703002e016405b801b0082019c238874f18fe320468b87b71ce24d8472e82ad04d639823dbc60104da09bc3ed877510151d3e3a7805900c600fc03382ad053e35ba3a7c89b00b2018c03382cf0e9e0ab414f8ea68e9f0194033830e8d6f1adc381c01d11bd1ade46986b700b20a7c44146b7853a1adc46d46b9859e380235bc8d311360d2402c923710861c2c35b889505fa0e041ac94ac8d6f226c91b88430e1620fc3f485ff00ce0194187834900b2018c1568443053a00fc01e804325fa1c3c1f594df1d5e35a47528cd707121bf40bc841f0276158c3a7459186ae52922c7c4a50a8d11de0fa94bc85431844363429d853a52c402c801b00ce01a40fa86230d2617342da429d803a0a7448288b0853b007443f82c5053a25040d3806500c606bc0338955061e0bf4713429da96211dc14e82a10b1e2452150d4b108ee24a443882a111f652c402c88910d6e018c0208067055a3ff4a7388f088ef0a74a58805900ca))) (q (q (ReplayFast.packedGroup 6 0x374c6a88e151c021ccc70646b99aa21ae470a4d159c9a34542268e469ccf35d416682cb1ac9389671282cf1c1110662fc9487083137566ea8d5a827704ec9a24e4f8cee2e0a6bace671aea0b4476c4da3a01a392a658c037007600d46584d438d0a076c26d91130959330e2ba88b2994f329c6614aa19b46350c09b8d528fcf1f9c2398aa09b4b04d40a08db6994f03246534cc3994e03340628cc29a1735141f58dab0e2532fe0238d0a8dab32846ae8cbf1c9e38941058da488fb15a423e8d970daa372a796cebd1e5a18cc7914e058d322d626d5cdab1c0917ae32c94ca886f17ac21b506d819e020c7df500d9c3618cc72b4ea7819e020c05b90670b1539ee03685cd0d26188c2dc86850729044690e81109c5f0e5489d90fe9bab38447128dd50e66382270cce7b1db20df47534da99c3238941bc8e2e9a3b032468e4d6ba01a34726b4cd6906f635aa088cda90221351609d8d448b43094412b82450b424dfc2fc506b8d661b8c1918666a01b03348064efd843a400a73dc37b06fe3ac2720c39307ad369672086d51b49381673482051df936ae101820b1cf50146028820f00ed36a66d58da905a236d2701ce03059a0b3c7024cbf88da32846d38e57197e389a6d5c2cd059e36aa685c0451a15368e09e813b0266368a692c04d1a4941a605c8ca1009a01da656ccab06f632b2687c1b327e9336e076921e997f0fac10586d4994f329c06180cb19b5329e65f80c71c31328e6518d0f017632fa650cca720d2031c0608ca0a0d3330c05d8d14994f030c06580bd194d3aee75383751d75419e37a90658dc6066a6a2c141026a351282bcecd0ad23b1a829c4e726cd34768f491e31a393e263e48f88a0a306647f1819ca09f085410d82f09947030c05e8ca29adb35a46b683751aa141262008538a08b0d6c57f4fef8bfe19ac7f750378bce17cc21e501981de3ea2535c29b1d720df41bc8e2a9487444c80c480f8cbe0fec0f688f9071e0eb44074a41948229ac521501983b212b2806c0bf1a29400e88980769fff014c1f780769fc71acc09886e301f93f5605f80c519410e5688283d7072a136a7dfc58b016d012e025941e9f63036c24e4ae18aa6152c4f64acb95962b827d5c5390a76137c25b8fa18ff646ec90e4f9381a206ba7c8c54f0aaa2c727c6c6b31f131ac437b4ead8d661ac42b186f7193d3a36330865b0292055c280479d88924dcc3ce888e9d0b03bc16f86669d033a14740820903f63a32740ce851d0207fc7564e8583fa082c1038e849efb0a0410781f49edb457c0184f3b96ce11e42398bdc801309ac0044879889a21e279ccf571a02107c79f4d37a2e2112c2238d369ccb080c1038e64800b0f8c0024f218c5230e278fc54f13ad3c3635782250c3650b43874ed5857225f2752c3a9006139d615c897d0cbe39d41ad858b12ad3a261c78fbe9ceb0d744c94e718d222612633cc671275108630087e90f6a1084a7286349cc319f48d54e5d917a3faa71fc3531fe938b630685f885b703bc16d4e238c4e1dda707c6ad08f2101c31c880d200a52e41844017809a005a703c0ed07d2504c96081389bff196433284d28003011c90080ab00021c126cfc14320ed363607393208a67055c29941bb8696297c41b81ba888b0d6c19d84449afb39cc77282cf1b0d0c860b083208f1f058418f878f0fed35e671d8d8702da37b2161c027058535be4ec855913c5357e52b855914c1355e1588af89a5f2ec42a58bbc920b508c4824d2581a601da672c10119c9348e30b92b69a3339e477d82cf1b2d345e67e8df702e6365a688d2d90342066c0688076858700941614d078fda15ba682c051042601da677cd9d02da396a675c1010cce3396886816a99af05fc0be8d5e998312342458076986717a42f2804d00a611aa565cacb0a9e154c5644acb95a615645654ae195c22b642a58ad0937715642ad89ba96572cac6608e2d02fe355a595cc3302f62caa535ca6b08e2292a666c47908de270a4f8c9f1135e11c44df4caf99d2360c0bc8e34994b197c1974b7380ce46645df406780ce2dec2398b72992f18cc6ff4c3d807600e401a8ccc919330f44648bc2987b30f41b08a22981f058488449a982c226a2602cc05181d320e7118e07059e355a640d383003205aa607cc0f0d123172488c787200a05849fe85430bc224421a8c0ef05720d449df4c7f8ba619042a04c67909e1c247c84c5588f2471a61ac341083930ce6728d7c9857155c239950a97eb0b040b3833097a719bc8c34b2b9aae05f46574ae58d5a515256fd01103e928c63e38c34942719f41588bd292ab01cc8a149518432087c178494f8c0e4ab4864494d856241e24a5d2b509ad25262a58c62928f0d747f28f81235d19ee33d8ae50cfa30ca4a2c2312775250e11794c89283086c10b8258927f0bb415d81f492730ed41db868509ad1f4621883b4827304e429087d100d124ce346854f0dad1ce62aa89508b83058c08494f283771afc35e85cf0c7a1c32054c54f0b821b6c810900f2335002e08284d6801307ec39c87250152002400581ba926323c4a23492d82a613349cc492986ce453a493c19b23e20662491c361236d247e10a82ec8b83153c42785c1234e2d9a18dc64f063511d61ad847490eb058443a46a982c21aa248ec225067e186c14f85ff297e1e2c41f94d50c86) (ReplayFast.packedGroup 6 0x32f221fce33198a05dc6eb4111803218a43598111081e184c93c9111087e17e429c83b3075208d4118807100ba173401892c52979044634987a5116600645f593650dfa1e8c6588401209201c42e68cbf20325444664907f037a47f4088896112f2205482b829f12b2257c182895c902b25cc40a899e92f32d644f489df12f2152c68c49619baa354414f895908f22582088d45f0222427c0d3829f06fe28e453081611a910446088829f1c0104460888e111ab6145a658c01926ca1bf434086110f4a36a46588f2d04fe4de2658c6291bb206f412e91111a9608d41188cb09bb30bd49bc4da980324d9437e94c11b12076c0ef879b26c24dea685c6290d660d5c47c804d00a6342a6b2d2bd08ca52ac10a8d249a9718a493f92bc9a1711ac0cc85e90729333e37e86810c221b3c04382451f66029223bc477073d33260ac932f0a7132fe34086110d9e18a4359859b20e6105c6a14cb180a6525425684da995b103ca0d4beb8af24932526ce191b511d360e282588dab27c4a2f863319910eb61078051055624fa1c8d22926fe0e4490d841311f10e560808327217d04466b28e0902f2333a045c685099a07142d34027a97a0f5c01781f480331acc01384cf099a006430685a70d26071200cc3ad004e133c80986fd0af204441d68027099e404c263815327121acc00c808b1d4e096483381c582a603dc90c882881173ebc04581c504663f0c371888a803315e429685750222009c0a99389075a06647d780190b1202140e2c0f302d5006612c8e6701c6077403b938300321b8ca244111875a009c26790130dfa009c26384cf0a5a4f343b88fa9297a07147e34027875a009c08893010df90446013910321fe4c2c1ca4027875a1acc297852d004e1a14306839502221a4c88986230f36172c2dc90030daa097c12c823521091b5630680870146439c52690b5128638b2088c52d004e1a141ca860d0a5e0eb434991130c461dc43cd85cb0b7201dc06c890721ce3f1a013c0270af214b429781110daa43fc1eb802d1c5d1b869de80a48dab1acc9c6906d26661b843c0842d249d04c6372819c8223009c2bc852d0aea14bc2b183ad096e3584349862321fe0e5488283d701de32c4016802f25ca04c412c93cd207e52f4550820f1a4a41a436a81a90e961d3438e872d197e04446568d992682342c6a540278a5a14bc1d686b31bb202140138685072a1a4c889879b0b96040403b8a4d0146439a013c52f075a15e46ec8efd271e3904042852d004e028c5f59233085a1e0400c820d112d3fae72b8f1902f636625f5c5790aea1acc7f5924f277a05ac2658beb171d009e29785791bb23bf4296920d004e01b42e6877126c252f277ec6e10dca41b471e4e419bb214b429780d9047e093c77e8e409bb314b41d68dd91cce1a4c3b8836720ed421e2f491509fd308cc1b38ca50a09006600c850502d5009e017802700560edc0b587810a09399e2f28fe89bb314b429783ad0d661a4c88986231bb21a14306810127aa293448390e6949b12b45264dd98ee24f3487f94bd07ae083c502c02f26c127fe4ff8a049ac33584a36817d02f632ca6b0cd5d293633126a2c367033d33368818e409543351455049f193e2333423989aa9993399c6b08cc902e63762842c59b1a8541fe306894304b941de359829d07ae43fc342860d0e2d41ce1209140a0df48a4220500d87f20eda7f1d0511dc705347f143ad875a48c434086b3201a1b8c7718fbb82a64372771d00d1dc60eb43788297214618443408fbb20a31b94359819906d2023c05b501986d23cb2806cee3075a1bc414b90a324624034979819aa01b0eb43788ee3052e428c340819b1f77053429c92f112953cb68d687f10a713b8e1d687710f471844a8886810d661e8a1d6c3ad0df9391e836819c9c5f04c40cc45d79d4e06621d6c3ad0bae133c26382dd1f51175e26384cf0a5e046407a8fa8875b14b42eb8251075a0c1c07782d71c5e131480c45a1810a4dda1d6c5d704a215e4296852f0b4203bc17883951c5e197c87f906d1f060eb499b88f9010a41422d0c5a10bae094412282570a5a1acc1ab86930c461dc42fc8323112e48a41098e2f0d0a17322d0c5d704a215e429785a101de0bc432f80ff20da41422d0c52d0bae15e435983571c8e1314265906b0b421b84914906d065606722d0c245290e1682720c6b3297a1e6c7208fba9c8f175c1ab85eb04ae092c7238ebf86ce1ef2723c7810bd615e42ba8e471c4939ee1bf83771dc5175e29686b30bae39ec987941505ae1a4c914913c9cf7175c296830701de0e543cd4e6d8c2610f2733d09f1b31175e29687710dca399c2eb8e6d01de0e5487f81e30c1a44f4178825d046a203a2ebc52d0a5e1acc77e8247049a08f49e68e7b055617e43428f83227616b42eb94989ccf1dc4296879b072a03bc7334e6d8ee2399e1b383569c8f1acc9f386e5064e0bc416d93d526ed38f69c7819e9c4b3cb4712900d1c7138961bb83be9c2b38541b9837f1c79385675f83751c3929363428a4d00613836342926e9c070a7c5054e01943211e45114dd396b611cc593425584aa4eb26bfd0790f1106f62f481bc9aa70a7c5204d4f898a422c1db4445853e11121ccc031095a0e62395c72b0c710b2e7018d4f1aa60b2c6aa4d759cce35d46bf82cf1cd9356e7128d5a9aa3)) (q (ReplayFast.packedGroup 6 0x90c3098131004e08a418c918f0d26188c3b882db072e165c2cc8437a4664ef21cbc6b306ce1c5a18cc0190486184c29885750f36333488284368453006429882430af204c405186130452100429b8771029a414216dc3691fb108a600c853102621dc437885790486028c30982290d163f8a114c7710dca00642988575045204c412180a10d660b6c32b8659063238b49de823107f20eac29b814d02050c6612186130bee333216dd2f5085a481213fc1751bad090e00c81311986090c9aa827e8487006404c935502621acc16d918f0c46090a16dc01926aa04c43cd9225272109fe9c686291165090e306947a845748cc23341a984aa0baa098c0190352054c09841a9804e006429685790da2358400789828217386c71983791c4d00be0bc89f0804f14b4378802f004e095c3b886e50dc64f9c07784c6813f054c9084027803214b4114802f26aa15e42ba80270c26499c736949f08820fe4476809f0a5e1a4c3b8827f112d027e2208e6d08220ee430992670d6609742cd859d03b622f408086e31c49009e00c852d013200bc37880270802463c3b8809f227a4f9a04fc7710c461a4c9cd83b5140a16e2013c0190a5a00bc9aa85790352090c00c852d005e027c0858099004d06a600c852d0af200bc04f810b01324d540a681a9004d027e00c83f9013e053429b409980ea0262013c5750d261dc42c5819508ce009a114c06100ba14da0d4c62b0dca18a45c7410b8de21acc2f485ef02161a2c34985050e2d042e2f785e922c6167c9f386530ddd027e29685790aea00bc00c935507f21d449cd83b528c64af48b1860d0de24f9c14e8885171d00be00c852d26aa15e4359802f048a095c08584010a6e1dc40a6809f1f6a4142085c52d0de215e400c86b3021622ac99f9066821714b4378802f013e042c12b824504a200640d482290cbe03ac17842298de2006434593550af21acc11486e51dc6521c85d9050845315e49b28e46835314b437883570af206a40a68367033506a600c8131a20614da085c257048a0944359916324de168c1ab8659290e1b943de409f805e095c296801926aa15e4359938d014a04c4043402f8a5a1bc401780ef0cb23afc1ab402f8d2600ba04cc0710a6d00be29685790aea0064017861324a2527c22086ef07f23b8c29b806b20a100be31180190d6614b437886ef0a0a3b8c1ab8099080214dc038918f294244f4a54802f27364fca04cc52d0de20d5c377835900321acc45585790aea158c19c91630ea208a404f810b194e06f46d19111059614dc0ac809882170c64297409f858a091c83982e105b6329c6d18aa1072e0b2c0d480e50e961c74396810b1b16364404f8cb2845314b4378835700321acc45583390e66162c37785790aea00642978ca71b460b2c8b183590de215e400c809901d70564a2b924281330b142b18aa105e236ac0d482af1daa1d2c075871d0eaa08ac114809919a11cce35990730a5a1bc400c835721660b6a297c7f1235a14da296c0190a61131e35983950ddd009e88180270f3513166b88e631bbe3aa43998e82875b0ddc772431984fe52f2075cbf306321e2c82688430d7e27ac4db89fb01d6274a16cc24d21250b2e84f8d4d02de32ca129cd5d1c1633147138dd71c2605cc39942438c561b94314938f171d07162ff890e82230d244d340578bca17c416d825c80331acc00c8629022215d402b84cf098e13340e290bb266e4e3423386931f5223ec7dd41c580ae133426384cf022214b429786b304861a4c7d4874d038a3eec16c913b075a4f34a5e424380ae131c2678242815f02bc41442438d661a4c7d480af85ba3eea02bc019022215d42b18beb0c5212dc3598057015e0284a5b840f0c26432c93c93bd009a17e426284cb071e1dc41228243047e08c47d48195006223e4072830704a625946ba82cb01963f141e8cd6906fe0df46b94253860e517c70182cb06fe0d1c6f0816d1ae502be02b8019022215d4314938d08ca119c3498771082e029403680d9015e48cc4ae9379037e4d82057c057003204442ba8629271a119c20b80a500da17a4232852d07a21dc434986f117d61acc12880af0b9a1a142d38ee312bd02be2ba852d0d2618a423386f110264dfc2f591d305e2258202bc1110032015c309949e80af04442ba801912b2015c349852f0a5a094c95e880f12e60964aaa859b21fa02bc6a14973843a3492407c253257a013431486b3101e52542f5897301de0bcc0ee84db00ee02bc521497392e6349410794bc92e7096417a94bc901f1a1430694c121ce38b49bd822f15bd094e22f8d65210d015e349895902221bc429685750a5e006431486b304a625cc95e907307a24b1c1ab880f2562015c2f582f0901f38b489e8235101e48a24b9c41708be43fc2e58d25210a06f2129c11100322564378852d0a5e1acc3cd83d126f2094c963835701de458ca32866505e2474c45c49598032044429685750a5e18a423284670d26444c20b8959210e52ac10a895d00ee4de4155921692b304442ba80190ee21a4c3788beb12b23b8c0778961a58e0d5a4afc4c5245241ac685495d8b36350caaa49598c52119c2f487710d261acc4ac80ef072a06624acc77127ce0662088c6b3003218a414b8ccf022122ce9d080a4822304440a99389099e2fac35987a51f5e41947dd47a382fa) (q (ReplayFast.packedGroup 6 0xf9c29384b700ae0e7c90a8faf099e02440c2907d1e7233e427985f481230f9c1cf84cf0a4e3ebc04885e789ee17d2048c39f07ce149c7d782dd05d203cc0cf832702d6024412e85e727650e7e1f385250956015c70481850312384403680df0b46173434b8da326de16b47d6839e9c2338240c283e70a4a015c26f849b12b9382602b88a3137e42ba4aec3991a7e3da42258f5687cf027c02b895d04a2091489c920d1b363bfc7688e7d040e0b3c8518c9f1b36137c72c8e090b464a0498b922f1c0211641f34e09a7e21e7c0a6858d1b9a074c07392032641380609684f52a3614ea44fc89f16b1257604f805709be3804221895d1c0706141cc4e0180ae4a044ae8dd982ae34369f885a292bb027c322c05711463964680807b1da10e666808d9b1a7e373432287fa85b7228c1cc426f84de2574760405780ae065416d487f81aa47fa282c6b106a6534a02bc05703120b6e3b886fa80cf13bc232405780ae054c3d28fae80af015c44b908108ca34dc16d88971baa12ac26d806701fe3e24914406785b612ac44b8dd514a2015c0718f8d0df6162c377887f0a0a019c686450593e2141479142db85b60e5634a86fa85b734dc16d8f8d0df61bf4372839485b7015c8408dd508ca0b6a6eac4f7033d0b6e16d8d378d861bf216dc057033e04b407c84f114a214ec9f8816b07f2021422082da8a0b199c73a8ce485b70b6c2824057912e015c524d3970df5225e37d86fd0d661a5437286558d860e56362839480af124c1fe925f1492067c27b80570caa196444b86ef1a6d015e0cf84f701f2292425583fd24be294437d86b30dde015c3e44a4987fa29249404a518d6a45ca524c53b0df625541ea912093db27b42aa854f149127b6534854d14a127864f089bf937e27b44e2854f137927b62a6855513d926fe4fa89bf0ab6278a2cdd49d24a2179c2cd4dd1881e51bc231407b853e0dfc03d8d269b8f0d3c0b545f585d202bc2f385f504b936ce20793bc92c33d649228ed28cc7198c05740099b9e36746a08ed31d4204cc0044755846208a21ccc7551a7d071e3318399038d1d4687583f912c21d42409cf831a0a463c0e488129b573cc478083731da536a67978eff06e63b42667c465199d368e3429286932b0d7c50c4969932a1c644b44d939c520de471a49e19c2a3aac77383771c51275e9ac830c937727844dd89bd0aba275a4f0c9e113da155c4e24bf197e251026bac28f0516521a5f8cbf10ab615646044bf1982615746214bed9fce3fb44304be597e22fb42ac8be49adf1b14358938d085a09147118fb5266535b60b68c7883bf077c7064d6b9e1e3bc41bd8e4c9ad34ba40cc4d6585560aa403b4d5b809e06621ccc3a924520afc1608329073200c2570cd5b13ea2b844f04d5b9ade2b8478f4d51a47a345a13fcd5104fe35740b88d4c84ff35440bd827e9aa33604719816d1bcd350e6fb8d9702da395269dccfd1bee05bc72a4d39991a05c463c4d378d861bca429c85319893476125810128a2488c8374d0d9a1a392a68cc41727690b6e12182db0c66368c686cd9102f233da684c0df26d132a694486388a5f342465481731a190e7e1cf852e9a173964680816f1bf533e67ab8dcd1ed23d2c79f844720a533669919270999f3ce466489aa9487290c7a24ccd8f0214c2664cd371a7645c2661c35704a20bc243cc629081e257a1f3cd9b1ed639647688d3f1b9a3da47a583e7019221e265fc1db0b4d32de30892a2912f48a444b42db85b6395a658c29f1da10ade15b8e3685e70bcc0ac82ee902b20545ac42f385de439417947e7859e1f9a651cca30d020d5a00cc0190dcd328e150835697eb0d9c3ea86ed0cbe465a5f5c5ff278a2e0a4acc95919452b7e203801c94d705f40bd8cb687cf0f9c1f08f369487113469c4a419bf6366c0b98d00947342248e8432d865a1acc6724a0591f20bca0e0ceff1e5e0dd472c40578be2179412e8057038127ae0b482bf0061019e5208067053e336470b81791ad9019e033835b1481267e33b88ac92f333e40bc8d92805f39646808f57005e366a4b0c4410c1e43ac21e84110771257e30982450bf1257670f83751d5d25660648fd49287184c12f48ed9ba236cc3198dc6916718cc79948978bca513a442cd1d1ad5204e02f8228901f250c90b825c8a5f3b1c29780bf1a71002605f80088f4702fc2964755a41234023a6ca6b1d72387c1bd8eae8e97396478d81711bf514be2978ec68e67133c057468b8cbe040a2fbd18f0b45175e0528257010d168e7ab8ed10c663daa2cfc3fd09390c5e14f93c085970b2c18b44779b3639640b68dfa873f2904013c477073e009c75e459d9b2233dc0b98df08b371104933840f07f249b41c784628b333b741bf8eb48b2f33fc0bb8f188a5f37147778e991a7214b609b80088a0b27c421f44c79f7e0662262c4410052104c89b443f9c7239ec75d43998826025218cc43f0632339c0b78de6863305c43d142db9b3205e467f421f843e490a121ce1b19ba05e46b84229917a3a941cc4131a5c62fd47b640eb86e63ad2013c2711d05006600c8131048614c42bc86f1004e054c908933f0a6e0fe485d85d6804f00642988579013204c412186b30da2009c314840f2916432c85d80eb26ae1dc493c8255047e250c0ca800f143a0a7ca2f84c4804f006429885750132) (ReplayFast.packedGroup 6 0x1ee07080570552092c47f87410df201ec96b8f571a0227c40e0815922ed01ee47f87410df20aa402b824b01c20a0c15590a30e3600bc04f807a8e3700bc64f88aa8553038402b82a901a6428c38d82830e82092c22095130df2070238dc0d30fe24ccc26280b685531bf402b80e1083623fc12582a90556428c6808d3f19421c6a47fc05711c746b43f8853a85b7112c2238d1284f709ec14285f8847b0a0415640e180ae0ff498180e1047a498420788e308b6117405a91ad05b614ea471d07d033d038602b83fd26060384459c6d5202d0b6e9b7865b05b108f602b83fd24c24c0c0a682db11c613c435884f70cce103c27a88b30c1e08f41aa835326d641f4672819c91c71a0429d48b391c60d4c47f836a85b741f402b83fd260625649cb86f9009e4984221841b01c2093411e824b13964dac45982da939723c463e8c931915256602b83fd2606498420784f511c623fc37c824b031a13dc221841b032e064c058836b064652447cf82da91ff1acc7e586e505b1238e1418f98916713dc99f84cf193e02ba43cc9ed149509a6855826904da346a418c8ff26dd20a61f18314902b05e4671481381da4c823fcd08108c91f9e510854f14591f46973875108811e962a68f528cc7198c414479f8cd63fc2002c0c70009198e32c86628eeb059c4f546d5841e3fea322c0f50ee918c62ff94e88bef07e490545f5826649d22f3c0d719b1166e20a8f208a5f0fdc3e844c788223c2a1e1c64f078511f630d94be887f078ca61443d806e20c20ffc1ff241501661bf80588833152ca8543958d2e18c21c8cc751ada31ea129c8b31e49019e232806708ce014c47d405780ae094c255839100ae0c1c16b8c9f25a50e4669b86fb0f920b5c1834253a74e015a120c19f289203e401840fb8d6202ba03dc4f7033101c6122936a80af01c491e88e30dfa01c402b86b10d8601ec07d86fb0d2a02bc25586c30d8a1ac426d8d6f0df61a5425584db247a06740e386e506ce021c3d282452116106207dc6b100e21bec34a80fb271a21e483640fb8df6015c038923d033204b427a93f10f35024606480cb1d8d01ee038923d00ae0ff492f8fb101220ff48fd807100ae06641fe925f08ba3ec421586b112bd01c6038807b01f612dc26784cd04823ce464f80af09e613dc67c42418dfa1ac42678395015d03ee03d807102a6343437e807b01f601c40a98d0c81f701c41ca86b1115501ee038805707fa01ec9e9859f092603540cc84f709ea4cfc26780af016317b42f9846a80f701c403d84cd016232b443f40b180f6015c038907d099e066427b85f525e501ee03883fd27ad01c607d807b00e2015c129852527a6149c0d782410161094e07d807b00e212ac6d18253214601b42fb4253a0fa03ee03d88e280fb1a0487586c709b64dfc2f2949508c501ee038805700fa01ec07d90a304830f54a1140fb80f6015c038807d038e02cca5d8ca70596149429384ab096e34dc37d8f8d0dfa136c3e4869526ca162c96386c5218e527403b81f701f6065c1e78287292a23e4120901107220b2c40a847d04a5071e23284f5033101ee37d877100e201ec37d86950b16071c02b807d0a4a149c0c6843d0b3a354ca44443d93e20e4203dc1c700e2015c16589f100fa10fc038805700fa01ec0e382cb13e214942938197072336447d58dc480f7071c02b807100fa0b2c4f88e4b1d8e01ec67b41c780ae01c403e85250956110493390371b46071c85186fb0dfa01b402d86950d8a10f41c8825c838f01c402b807d08820ea426584ab1b46071c02686fb0dfa1a542c587c90d8a10f420980b711f201b490d81bc838f149437d819909ea43fa03ec525095601f40e38d09093a016c06a8199033a13d469b86fb0d660d9c6a587c911f622d20e3c48921460246048845b0df603ee34a9365032e4dba048c19909ea448437d407d8a4a12ac048887f0936124c0ce805b1a6e1bec37e84db0f921a540cc86e50d8a10a407d87a5038d01c602b807100fa376416591c3139502c67ab8a4113e101f602b807d20fa0ff48fd819a80fb01c402b928109be131c0c780b1032e167c20d8dcd1bf639646cd8d011b1a41c403e44c780ae4a0483e8e0103310f9e76383731ddd01c64b3807084731674225852e81230ff4047c0df093501c602b8071033604b49f884f701222924165887f0472278492886ee80e31bf404880570d8a023c05a86fb0dca01c42cd8d37232210043cf93b12276485c80b40718d620ff422d936b0a7601c4a649014811f1ac40cb86fb0d2a1b9489c808f098d08e636a843e8123015c0cc812d0df6440c29d40578122061c02b8195234102461f38057012208e434082570d8d08e611c809107ce14942f38fb107aa11922f3c3e70956103c3fc4239812202141f38527047203cc6e38fae84730f9c292809124be015c2f3923d0471179e07f82511b363bfc73e8f5705e21f9a11cc3e70a4a024492f808501fe149c02b8645009e03e427a822902d608e412880a30bcd191607f819f064e330a2f3c8130b4502461f38057012219142f381891b51179e26785271f5e179c4ac92150a4e3ebc1748c3d099e03cca068443033e0c9c0b58079193e373472c8d3f1dfe3b4479f80af026a02ac10384f30e4a1c4c1ed8f4a8c8b015c048844309be380c322439f8cd62e0a048c0570dce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27644f9911713c50a5e4028339052e1bcc3a8925d0f7e509c1568cc6900b493414b86f324ba201480d8c051a1611dc9ff892d02a624246a58464900b2d640ad8805249a0a5c3a88be515d2301435a86f3052e497493c82ad196229ba3a8c75119b120166268805189633e463448058d1a19ac8d88805106e3fe47b8915718b131366268c6d18ba46c425292aa8ea32d645ad866b068a1d4266ccb5920362ba483d871b0cd62e0c41b8f7116ba0d7466c4d53a22e2cf26a5cdd12719090605a8093048134dea758a228f7719f43dd4d33855e034a67bce4b1be205bc67b4d25a01e210484b4d1d86ae09fa3fecd851c6e05b46f5405786c2015c3fe4d1b8cbe49ea689c35323912ece5d38b7b1f0e2eca67ec0b519f9343630b91a895a7393c3868ad28b830ac42e091ae9a130d4c8094d0386ba4c548104cfd8c5a35948c04cf98d22185c88486d718fe316a677c557183133961ae8f8a99af426c72a8d97049605ec78b4be58df23da42cf920d17ca228c90a8f38996b0d5c15d81d905e130f66778dfc901330f44044caf996a32ba643c37f190d331e7b48ed1198e2ba24e5c9cb1e35331e14f8a6e996b335c663817b196933664ac8fe6999f168426d4cbf9c7a067211dc665047532b619e8bbe994f09149174ca19e56324e76683731df514b67608dc31a663ba42968e948d931a043644c8b99be35cc0b98de098ff17fc8e2425384a63b0261ecc3d1dbe0dfc75b48e9895a14d211dc8e9066d025611d80949587389c6ae82cf1c152ae67588f0306e63b62289cab90a26142c5674ab995721444561430f92820964172830e98fb0fdca314c7589aa0fdc8a64c6ba35a18b48d6924f12a930f61be837b1d5509ae75b8d2d04d63a42470c8e10df12fbe974827e97af12b48a3803095d343b46354a6f9abe29ba53ec6f31e39138627083df0a412926a998bee877b183465f4003877a0eec03a935a8003480400087050e4a000c8f0494d9cea0bba447cf611b9a13947a544699bae394c6d3894d1c92390c076888f08d201a251bd2fb1a5d27ae67e8cfb0ace33124f0c65d09a516ce2dd85b282fb39640be8d00939739640bd8d9a86872ba44bb8a010686268a4d7c0db241901be037950092f32b1c2858ad092bb1a3494686a291c719b4351437191c60dc24acc691167925366d38e4909ca394a491c1b9146523fe0dc8a3691c7184447047bb85620cec3dd48b3959212ec62148978d5e253240dc5130e7115ae40a856b0ace15a47a748159ca639542b28e4a9013364c70e4573846200c22b5cf530ad63d721b8c5730df239643fc86f910123c6c7b48c0517ca0dc41be837b1e5e3b4477f8363235a1fc410d903f24c234947ec883b08ca525479c48099ed23c6c35a8c0506fa0dec93c8ed127ca3bfa2b9c5730dee1fe672c8f610ace3da23e8cd57103515ce2b9879b8dee3c6a3a8cba7178628245d947338ce20ac41ae86508e374bec5e1449581aa12522f5cd9d1a0605e472d459b98f605bc63944139bfa340c0b98d9c877f028411443b79b0e37b40b98cec875b1ccc8e542c386be3dcc0dc401380260b0c71343238d1a0d7415893c31eed0b6637b91c28587004c1d683be85573cc41b98f0085530f741f18f3485270a4c70d80c519890a4e06480c319b908560f78292838f0bf453e41c1809a014c23240fb8d7e31fc35e40e1833e0c9c0cc40638ec20d742a780a916da21242a0870700c5034e1ad94d4815f401c35e8837204601f67b8880880cf24441ae88490151015e7c08922800b038400280d300ce01f4069805725ae001403386810a4e12ac29286b101c21b1437d86950b364e5c3e480af0496225c2f5949d076e071c12389731b1101f6973868109561494363807d0bca17a407d84f308c5056640a8d7a81a7001403386810956034c3e480570ee20c8c31186b10d2a1ccc2f5815906aa0b64161949882b30014358806701a61a5439986810956015c96b852501c2183c0ac8da31a3a1bbc9e681c1033213d43cd40d380ae4b5c002806701c21bec97391c30496034c2668f391619034e45189f11ca23d644bc89be80cf0014070805725ae238c125835523961d0437d87d100cd01ee313871680cf1d4479c91c3114626ba017c3cf0061001600280e100ae4b5c01787f901a602d4156820f202d00be02b8005005e034c459402f80ae092c96b800501c211940e3805307e613cc9f38327005e3f2c03385271aca0daa033c00501c2119427a805725ae071c26f809f12b900be07786f90dca1acc033400580ae4b5c03d85270a4a00bc0268005032a06446b294fc800b015c03d85270a4a00bc692821503ee013406988f100a225cc96b86fd01c20aa41258005033613dc27a85b6800b034c25b8283032e02dc7068029076e34047ab8e591e7e369468580048553034c026824b1cda359420980b68383034c141824b0e3602da017c0e100f61bf402b92d70382092c15482ab01de00bc64f91c3099a02bc79c84f319922f5a155c527291a0d5c7d793e7065642046ea92291146333a154c24b25ae12ac15580ef055237540cf8a51025e05ac38dc4131cd90aa612592510a4e1494193824d1cda17cc85f802105510aaea46835727ce0cac6ea906e8383015c96b86fd01c2470c0e042a984963594928883906d507060cc84f519922c7a0acc24b24a1) (ReplayFast.packedGroup 6 0x2d0a245c33d06ba1f82233cc0d182e308455b868f0bb9115e34685dc887f19fc19943cb8812156c0b08766863b0d7434682b10ce20bf4a77894683871a3c43841bd8d1a251a0afc15f16021334a5a8699099a057c33c815f0b22133434c8629063a1acc373869322261dc40e181ad0af6063c233918d08ca51ec1e5891308ae421c1ab843f0379115e36a821d2979070e18e862916d2006434986b3102e123424585d708b6115ca0385b921fe070c71645d78bae17ec5f781988bf726bc6b080f3217e26bc93285fb0c1a03bc08c92e5235a09622ebc35701de17ec2eb86a88bf7056c14e87170bf6183498d84d3093e28ac58a8b5116c6089430d84070b0e2b9240bcb69003215fa33cc679166d1aa66b482ca89db340478d817f1b3513360af84cc87eb0fd44b944cd96e22d4483a833d0fc22d12190c35d064107c60d589131aca07c4954415f8d32164440b815f099a2bfc57e89e323da20f43e387e515ea1a3c27644cda96a057c57f8afd142e186c14f879f0b7616f457d94f91c19057e0af94b7090e0c042668345113619ac45f8a270d522d3245fc0a70da200645c1883f0ede0c5c50e9547215a4e1a18bc22506b60c5a266c31d02bf52d40af431d8d66121ca5b81c1016636cc1d486930ee2063c0ca857f2452133447c8d1c82bf0d1418e88c3121e287c3358b83107e1dbc1ad861b117e057a461c92116cd0c761a2831d233e20dc811892d169a230c46382b314410c7650c822506b60c74585489b91aa2d9a40bc81716d6205c58188170b221a645a385ff11360c045a98b1702c212947e79144913728b446e8934902f226c57e8345102e2d3207cc0f902d524561af8a1689db2bcc28684ed11264afc084839b15f644f453c489b922a2bd444d86170f0a2bda48ac345146a1a441ae8914946b0d1440b8b3a93eb1a343488bac93c719d43358ba083771a442ac84a5037523fe47f81b9146923fe348878511fd24d61a2822506b60c74630893505650c761a284a502c2019418e4925867a1d9e5b687671a05205e0b087618ec20d7403288171fa20c6a410c34b015d1e363c580d28b231e3441085911601247619e94f08b2352d45a2877106b228ac19e822516a22c9c25281610b2120863c6882115ea2d04a5a891c92430d1449289210566297248ec6230d26163c50f490f98821aa452d415f853e057c1594821923a243c5db8b671722543c1a58820921f17fc1a58af1121e2bda48ec78d13c62d9c5918b4d068a24724f1d4b50c461a4c2ff834513c6243c2c78a2091b32d3ca878b2491ab0d1446a88d9056628a24f1c58f1435208680788412361126624c91568f1b1e345a38b45104231045d58c07068a02ba410c5ff10422e948048b8890430d1458d80af16751e363c68b710ebe20845cb8bcd0bfe243c5de48218ebe2ca44108c6116ce24762ab866b0ba120862ff890f16a51e363c68821172a2f2c5e7855d22ae2124802950f1775208619e906316da20845a8478d923a1e342ff86172a321e147fb8b8a8f1b2e445db834b0f1924761ae83450d22459c48a8c110c3a208a48acc7f1fcd233e2ab89d891372124383929890e312940b0855713e6276202bc34100ad20ae3098870858f1f9433885fd0b7a0b1c83c47d196a62ca45b28d252a1d1e36348861d12291e262ff94f5121e20dc5948f7121851a660d289888b1f0d6c48e4297a58e197c43141a596b20694597858f2a220a5a2c8c557294d0a5e59e82970b1e1a4c2c887b316b21a3c5a484a515f22d24356833d02c2233c3c4878d201e52045ac81a5165e1a4c31186b30d322c322c8c2970b1e1a4c31187d106d22d642c88b490aae2c7a3e8c771052d1a663078b590d021c5c91883070d322a1463b86710fa116460d285911692129457c88cf10561e3480789e28b230ce4656833d173a2e34a058bb316f616443ef482b82c20d6c11294f110561e2c2e9840918320a7c23e45d18ba2226a4acc16106370c6ca7048cf9692058469b489b82c24fe4402471b894a155c38d8f7a8b1f0a5c2c78367119d002e24f800b05a9163e5ad82970b1e0da446748058d7620dc81181610a8a150c2f0864f0c95163e14b916915f22d5c5ac866b0bfe1aec41b90231f2e163c5a4864f02c250f4a704103822a040a2c7cb4902c220143258a570bc2163a402c2250c9605845a4443b8c26095421d42b386b60aca3dfc1f311c90a5e14b89888e37403c558429796ba2cf414b8b568e1b103c44c4297913e0a5c5228617161a54cc5a442978e360a5c386948f29220d3c1ac836302b6064c37c8d0d12b23f9442487070f7e312494c8c4a8f7f1efc1a58a6d1136316a3dfcf151b7e138c78e470d967a1efc5ab89590e361ad438689590f7e185c4029279180a1b5c424870715a62d6a402c80516911c366868b490ab21c345ad48058ab21c34524471b8e3627d48ed8b9c8b2318042c847bb89421eea38dc9f5100a2f0c38d8ba70d222efc30b86d7109240145228bb293eb2d7419e8b49167a4c4c3f045df894a177c3fb478f82c21e3c2ed910893e70ac433885de8bb305842ec93068bbf1abc2ef49e394c2295c52589d982c231c2496c4a5259d20165ae880516b10a5e14b801916ad05f60be8f1a92130abc178480596b6354c5a442978a620a5c34087518df60a82379c62d28f50a5e5ac829713ea)) (q (ReplayFast.packedGroup 6 0x2bac1a581c486671c6c1998c1e869b48dc421870b107a1f94236834d0d1e0bf47bb83890a12068c2c24333869a1e22190c2c3052b2d4414a8b5286030d2c41d87d0852b010437a8295163a0d2c1a7883b1e3a0c042ae8849259a30fa14ac29516a50c067fb8b3a852b2cec58e8a83052a3fda163c2fd169d0b0e1a580af03762c6a14acfd7109109d60078be083bf189c14a406ba5e63ebc0358b8e82bf4e34906806b197d010634c815f008203e43788cb723062bd41838afd00322bcc57f850d0ac23be207cc04102ba057c34c80f915e9070e1a3953481f318440e191831fa609d407c8bd1153e0d945d140f983be03e213aca9717360d945dc41c395ee070c58181dfa3fa100c879861715f9070e30880f911e62f445e68a3f001e1a3c30d829f174653fc9188a9f0ce20bf40e18b850c024a2c2dd85bd1792434c6c481df0762094412389130486479c75441c3a8d243341cd8801179103e625289f50ab20b0c0e18a3b173e187c0dc877301f209d45bf41c38c2212942ac82c313ea185c47f884b10921f1c3f290051efe03e4077827516ea2e045178333284a2df207cc559094a21248028f7f10961f1c07c81c328d20e6c4498e6115350b0e4fa94ff24620ce41638b6714762a640dc82fd1096212416187e5200a068c7bb8f7f0a1210345bf42c7a9fe0ce491889f50c221ac430b88ff109240147bf8301081e0b1ca4f43018c2e2e045478a2f132a0bf414f889c83872e045478a2f0a1a265484891cf1eed03e65cf8a331742248c549835f053e21441a382fd211d026680080f92865010634c815f037a01045a380410d32057c0ae8355060212dc19e81c30c22460c19083cb090e51a4a4f90db038215f404c83f9273d0c860b0832129ad0f2e55483cb17f90d5634c8041001e0c06020869902ba057c0e18b6f24621a3c252843f060251a41cd835515d62b1c50a90cd0c360a7c4008ae686ab1844a4f86af05620d5461b8a75219a4d8c6bf8c6e86ab103c3588355078510fe54683cb8d1e0cf4252816113e624b458b40418082057c21f81c3094605845a1868d067a0d74a7188491fce2d02020c15f0082070c21f8b4106ba0cf41e5443f8916070a1e5c16125fe212480287870635010634c815f02ba070c30886b116ce185c9188041081e527c6078c2706ab53fc163c62512bd01060b08c0f17d22b3c1ae8947235e191c02041c383862d3213ac0ef06aa4fb20e1d23104ea070c4598c46838709d425081c284eb0b1c61182c7188e48c45648c4305621a3413a42c7858e2cb21e1cc3b158e1c64529431d91464b7468542c7a462070c323864f169e2d4c13ad4ff067248c430b835d193a1dec3c985fa83872d3c3478b5315060d04399415d82be1a640de815c82c7403c427911c82bb058c57e81c302c6057c0ae8b9717a22ec45d184a1177a155c7bd87dd0f8e1f94449839b0a1a1a3c41a92bf0b7643445e4415d82c6070c13a815d17122e645d6855b0932447a0aec4a50ab227d430b8785109240147bd86170f0a2124802884b0fca1f3c3e384a50ab22e1c5c9866f0a1a518441688350fee224c846906107c20e340ae83c284eb058c0af81c304ea2e945c5860f1fee212c3e387e517362ee428685a5087e2ed213ac15f02c6070c5c58af50c2e3fdc42687ff15de10145cd8bb929b613345da41c382c6070c5c88bcd17561874348855d0dae21248028f75176d070e0af816315e22bdc0e1827517a21024a058bb10d1e155c2528355058e2a7a13ac15f281618640b1855b13ea1b5c42587e504ea2eb418e953106aa2a5218ec5bb0b7a417c5d442c78d5a44043eb87e5058e54c49528bc884eb102430c90f28387102430c81c317a22e145d884712a1e1f7c3f48421036e2f220e1c4090c32156c4fa86d7109a43cc3f484090c322ddc5d68471036e10845d4416382be1a640b181bd8de21b9a0b1c15f037a48c418e91d902c630346148c57188e2b44a7b85dd04ea04243ee87c70efe130434e862e82c7070c233833d02c6058413a83218fba1f8c3bf8749209a1704546416395b2318c1588162863b0c7422b83211166058413a855b201e213c1e5911d159d0f2e3f1904d0e921f743bf83410b810c8630e85d8863b1a4418e832109422a0c672859086432aac55d861d07950c7618e834105620c8433e85d70bbe1a441ae8679255d177e25d8c128baf1a440b085de86430ac41908c2c8b23122c557431d863a2d1c19e85d682c70bf43a2816283872b1c61d8c3118020d040e1431d8c2e164418e85d9079622ca2ecc3cb18450c7630b831d181e176425d8a828bb3176456b431d8aba1a4430b831d119e403c42786a8863b185c6178abb067a0d741588c9d0ef61e4c18e45918b22115e5ff8aad1812115c60146a986ba1b7a33cc7bb109117661a0835d142506f60af81bd16d648c45b3868d067a176430e835d1fca212c42488510efe4014385831d15aa233c56645d99822301c559835d0bb106f60af81bd246253fc19c8b470baf2ca45a98b6f0d1e21c454641bd82be48c40de43cb82c210242ad8924837b057c30b94ff0672175c0de83cb167506f66018c09155a05840de45d7a9fe0ce430b85910aba3fdc425884910a21dfc802870b13b2175c2fdc31d1505175e2ae8ff7109240144ec8b4e8b23185c6078b1c899b11c4210448d8d1a) (ReplayFast.packedGroup 6 0xe26011801b0ac6406a02bc05704661ad4011801b0ac6184c1c48fb518090e26011801b034e184c02b82330d6a115c7da83891681115e309805704661ad47da80230036158c0d3834708ae15c423381bb122e2d32233cdd316d1115e3f787ed0e0e3dc48ad952b16d1015e1a380230036158c1ab879a8047015c0d2802301f1111602d93d8887f05cc6ca43cb8a6238c21d8c35f14150e1e2b185130a623d721b8c53106e1019e34682fd05620d7464e924680af015c546805716d6015c5a38057034e019c5a98b1704bf152c23c951480cf015c0d3856300ce152c1c38a451671019e5a9805780ce2a0412f856300ce2b2c30b8057076254cc53d952b109e1c247cd850b034e29fc505885528150ec6a95884d0fd2185c0d38a1106be54a414f833928ee2a8ca0583ca80af54ac42787090c2e158c0338acb00ae069c5418c2b2a664454553860f0e1a2ad203ec60f0e19019e0338b4100ce01f41b2c54f167501f602b80670f2e0d9450f8617034e2cec584807d0c0211e458d8fe10536115a1c4cb3b00fa2c6a1b2c60f00ce015c0d38797167601f450f870d1635019e033825f8aa61a440d38b4d094a297c3f6911516cd019e348952b10961f94a968067034e0d9458940678c1e54ac42787090aa61e5c0d3838700ae158c2b88473148a185c59690f30806287444c8b1880af015c5a3805704be158c5668bab188243b41a3806684bf015c2b1861704be2a545658ac9067a244442486dc84bf015c12f8af480fb11cc2b887ef0fda401403e425f868e185c02b82b11676153c0b08d0283e725549f04057834e158c02b825f03e62bac54f8aa915962b6419e84791222407a0f9c05704be069c0f9805716d6015c12f83890a962d4a1c4c1a7068e2c5c23c85710fde24445a9425f80ae4d7c0d385630d624b9c12f8a9f158e25e456586a715b1097e0d384450711015e9af825f0762154c1a381a70d22158c02b8467094a297c3f6857108de2dca02bd35f04be015c1d8425f8aa64b9c21f86b104bd122e651937083e734bc5e68b8503e611e4821446f95fa154c30b952906ca43cc9038a2e88cf2edc1b28b7880af154c1a381a70d220ac4245835d00ae32743c987ed070a0e0c17d82f90ae215bc23380cd0a1e24ac49782a688cf0d9458544578e5615c2222c1a708ae49e4237844518c2119c61b446f94a629a4233c54b070d115e0d38689070e30c461b8c2b1801097e2a98347034e115c233927904be54a41c38a3288cf119c7fb952b1721119e42588490f8e401442d8b9b2a1e2e1a22bc34709160d745098b2c887f069c348843f152e2a4c252850b14be341a21fc1a709160d741e5d13115750ec60d383b109162a641b28a8e87632b541b28aa2871334bc5d1838790b6142c51843658aa63154a95435586aa2f5423c8c0686ab11cc5f3434d8aa211cc99e434189263c3a199c563066611bca38433389263d4a14bc367052d0b1e2a5823685871a64020824d06ce1bc49c3425f8aa61a4416184a514be097c3e2885b173d0b0e5db8c3514c9097e3488341056230d43c78a6483e73dc481191071709075676981c39d423c046a087a31b9d010e05993b68047008c021417986e63c220afce1b1bbe05bc66e40599aee389c0bc8ce080870d4c119861129fe256c02c8fa52082468c71f83630312056ca3a804303960c1c16382490e9901661a9805906c6437c32c901280b351f4190816706a608cc02c81f329fe256c308815f27da358432c80a310c60d640218ffd05361b548d687f11fb2072429b805f1cba15fc30a84311fca21443858cd7060e2fc419981c31dd629fa0afd4750086057c6578b2b06be097a021d217060e0d640ca81d5049220245f883330086097e52a85590ab6291a0eac1f3060e097c657829b17e20ccc0ea82c30f260d1c7b88d231fc90cce0e3855b046d0c861a9818920261964431405986a653fc02c4023849a48c4126802300810b1e183945316a60b0c1a38aa9158e165457342c399be5014710429983364bcc16540238c2208cc1a986b50c4a17e4011942f06c60a6497188e48047184411983530d6a3ed431285f9082e4d3490b802280b3003c59c4043808601641e8817b1d4507561c394790701008e31286111f6e105c20a835328fa404c98081670ca6008c01893790b720754a15424d852a071634c8041038a006c12686f5291e20eca48835906c606242c1846d090e2dc40f982c314e629dc9508a708587187c0dc884d0fd20b0c6288c5f2a662fda161cbf30e1d093637a801b1142010200dc01b049a1bd45a2830728723c042ac8b50849b2dc400dc6f505860d2c0e28041003606ec54081f30082071400d867714122a441838b43143e0bf41264237858e2a0a00dc01b150507ce348848c80372cec5a686910cee0d2c2ff8617112a40c441f83590fd20c0411b942f1fc218dc316829b003618e4236902f03e62302161cb6b0d3201040e286f505860c1ca29833306422a32199c34b049b0934770432186422d1a126c62504661ad4a1783631fc218dc00d824d0f7d0c862ff883f0fd22dbc516829f069a1c3a180c35f14410a563ca8040838b01043ca81c516e207145a28295038a548c59342c3a2b62bac576866b23d9071614a86f5038a0b0c0208301069e2d1c2ab880686030c0460641c5852a0c845a38333156e))) (q (q (ReplayFast.packedGroup 6 0x1bc411c8107095614047b78299800a2a1a0f2c01b000200fc9cb818d0d2a4b1c3a082988037000401f9397031206340c78695258e0794378801b0473259c1ea84fe820f183c0f9918c80371bc418386950d6612ac340850120fa48f48c6846700361b3a021c3f1093500fe02180010e821a5435983070ee206240c7818d0dca0acc378930d24aa0ccc99689670a02195c08386c50472035ca3d895f04a210ac216913b0b9a00fc11b82971c0a15347a98f6708e62b8a01fc03f1df508e634a89670a0212cc3329255265a4c3491f8d17101e52f42e68945072a4edc0f98238820f1b3c3078a89020e29fa199c2b30de249540008771031a06241b380430d2a1acc25586810a02055c86e84db1aa20be40028ad51566153456e42f98d02502c9808d4e85671dc40c68367008600043a0869505331b440bc825f8532097a11cd45b04720a5a14cc0572a8e2b1454988a7114a0acc560425faa8e283a021c6b30ee20d9c0c4818f031a1b9418381e50de2097c996896705320be411b8355008646fa17cc6c5265a3beca2d803f01ae329ca3d403f9aee36dc01f8ef485331bc41a38edd046e0d5408480431b0500fe01f8eee84bf1dc41b38189031e06340f286f100020c1c34a86b309561a04280923d08ce097c00dc0050035097e1a3843501ea322a0f2c30700021d0434a86d106ae0d1c0bc932d03ca3b74007835483cb48fc6dd8d811d6a34ac76e8e6f0f46485c7474179a06a1bf207ac23700870bf45ac854d1649006e5b382fd28b5000600086e7003500060f2801b01ea158c0218179067a0ce400086b304be0a64813923f06ce472481282c78466184473390870bf10a6654d8a95152e2a3c1828a9884bf006c0bc833d0002097c1b38a7884bf03d42b18043000205e419c940b0a2649347ed8f2706da3bd20bcc17903cb03d400081a706662a020bcc17901ea158c9268fdb034e00041c28a81046e152c12f8f5c82f3006c07a856300860a6492684450d8a1b0c00086b3058e079417c83690dc6063c372923f08ce05e49db84d51a2e23a41d783a9079608c4722912124960a7ca4442f989321062163c563249a3f6c28983871dea0b1c540429981ea069c00082f9053203d42b180011fb649340d38385150208dc2a58f1304bf1444553825f16cd0a6602180f5034e158c000829928163f6c9268387070605240c681af01ba115a1c1c38315010be617c8a80886b37a46c1817319d10f2e56a854b15990a662b1940b0a260f2a14bc1c7156905e60bc843509a9008e0b98d808003006c373800101ea069c1838e27034e0ccc0114001803600040c4877083cb183c8da8189261a14d492b84d50b161bbc1d9923f0be20d4c93285a103c9010e82380f480672fd4020400180361b9c1838033068e006c35980f50ac6069c00082970dfa183c36182990dc61b9424692f3075a50fc07b90dd0332205402e905908b64dac0218754891b0b2ca2e895f081e123214cc19b05324bcc128824b28ba320c1b986b8852f388417c8022849b0674836829881eb006c0d286f104990006183803300361acc2b1924d09820d9c37186e500020d5c3618467099a035c4af81af081e0a5a000c4c100361b8c2b180330d66000499693fb029e06bc08c80d701ea132422040018982063400d836706d2158c926830700660d1c823940b0a16110c00080231db9142e1a3848d1dbe3b6c6b98383249630940848b990e32309a266cd1728b60b1c01142978ac6123482c829688331acc92b841926ca1bbc0d085ef20da2112260c77100351266979814f1f260682246c2fd16ce008c11b8c2b164911be6bd8de502e6338a0bcc4d7010e05e2233c14f21b9115e06f8f9d1572159476d8eb31e0910660a4927a82f312b4118948709a900ce00d803302f2069402086f106ce1f5437686530bca1b1a1c4c2fd1ded0d5617e8b3482f30e240bc81a70ac6124c1aa8e4b1fb6008c777438982f2158c0d383891fb60e1417e82371e7610645924389834e0cca0bcc1a7060e05e401183858ac6389c92681f3052f3bec77a85651ddd05e600d8033034e0a5a000c3070ac648fc0bc818f031a0e0c75b8edf1e2634b444480011b790e0e183854b046e3b6c2718db482f30c1c1c1854b1d6e05e476f4383860e08dc76b83831db50be61838e35058e388214bc2970886158c199924d05f20bee34987b285f30c1c2b1923f070a063c0c683891df6372c7668f5d1a7a2224000c2fb05f2143c05f800087130c1c2a582371dea138c6db4385860e32842a582371dca3bd41c1c511208a299a199c3071caa0b1c7134033849a069c01983830ac6124c1998c4506aa1e9460543338b8a0ccc60a8c1d04be2f7a1c1c24d0ac600cc249838306aa1bf47ab4383849a456c41b9023107a1f940198f7911b100ce1268563003628f41b4836706ae00cc0d38563068e38cc91f94971d6900ce00d824d0ac628f41b3835706b2110c0d3834722b6210c385838507060bec7198189031e06346f38d2b206636ea011c2fd1685006e0198a8d00662d1c011801b00660e242a58c6522b620f43f28f7918c50e26011801b034e00cc1c4915b10821c2488a8b6e871300cc0118b708067008c0198389151606ec541438980662a0202bc33d06962a72019c0230036069c02b83890aa6153c5f185630df243b472c81f30065) (ReplayFast.packedGroup 6 0x47e401e81ab03ae08da0efc35514fd075e00d83070dea0944125835319fa4bdc12680271bda35f40b08a0c80b30c1c01e801b00b2345c04c945a833b08bc1ca825c80b3006c02880010dea47e40c6805903160914125835303be0932084c1c701323d2202cc3071e560264772403d80a215e4000818509fe0f54028818500024c6421a857909fe52342bd801b0dea1b0c3628321007a4e6c928950c807b014400d86f506420a7436286c3030a000498c8435030e0624a46857b08824f4402c829b048e169c01e8e23049900f6220803d1e4634c479582750896097a02cc05100361bd4190829d0af611049e8818500024c642bc84ff060e006c37a8051030a061c0c480010d2e388c38b824d0b620162044c05327360fbc1c78fff07720eac2e581d680b33af46988ee51b821e8c74940518212000404980510aea016400d82cb1a86036c20c8089271a121c183945d0133115c11b40899a860b2c0ce830728ba08dca29855b038e1034052808928fa425202cc01b0df6014400d80010aea016404c92f3264e3ebc27f84ab10661bd4269930127da525204cc05900a215d40008d6101325364010823881330004028857500b235844d7809903261a5c280865727da106204cc05100b235841198167135e10cc00d83870de90166000805901274bcc03dc697065901660008059064e4f9c36286c3291a006c34b807b06d5016602885750002006ca24820d06ae47e41838239214e426c02c824d046e514c2ad81c70132024c8fe42398d2e08e2106c01b0656218c37a41d783ae4eba0f2c66509660e120cace3b02de33b2071ccfb02de394a028c109003600042bf8523239614a429580511ac20b2c07186f5291a1b141a9819506d60a146b28021217d065600d8d610dea0d4ca2490a71aca0932071c0010afe014429191cb213614ac294841903ca0c1c1658d61064e06540718c810d8a006c02c823706d6514c117855b04ba071c10692ea83cb00042bf852300a20c1c8e581e4839313cc2774051800215fc29191cb00360a64028824b04fd01462bf85290a56036402885230496483411f824f04921bd480993010ca619648ba93cd03920b6c1c388bd03264ef4977875c85b7148c016946b086d0a66000857f0a46472c14c82db060e517216dc2db000215fc29191cb05320dfca2f4299860e004c0ca819305b61064000801b086a4c04809875d088e00042bf852325de472c1e588851542137c17a95551d023fac14c8047149a0f441f5924087870f0c52142db8832006c2168451060e00042bf85232396350ca2e82db033251f411b91f108af071c2ad945285b704bc0cb921308ca0b6c0e3c1c71649114621a83070215111e7fe923327b61ddc1b54437a8de16d221ac0850832000436186970a0910b618380128833006c37a43cba8ce36ea1e1c447089634d216dc2db1a29010e06a8042875f1a7c2284395a30242f4148422ba7b608aa1c1c8d311be1a2c018432da06a047217cc6971061010e22d8042853300dc01d83d11ab108e60428238852f4bfc5b0425f97b62f6494e8bdc849b1bec07a8b6b001e0f0c5d14243a42e42f47ef4239a4ca235c097816a82f34d64977412b868e0cf453c410980361bea07ac35d1229015e1a3805680d7000425586950d6609fc9798501099e3eea00dc0010e821a5400d806b258e042407a86f1060e04ac08e8243034e389c11b817924ca1f2a0bcc27f0596375c125816128be2a6414f8a0c825703d403580010d661a5496384ab0d0222d207ac00100d6042434a92c70e821b4407a825e8213000434a806b0c524e5c00d86b302561bc40bc811d0472195434a811d060e0d1c0848edc84730c1c13f82cb28ba092c128945f06fe2b0a0bcc12b0de2000434a806b258e006c35984ab0d0233ac340800109561a54359832d09560c1c29a827f28ba001417e8b668257000434a806b258e1b441ab83470dfa03d411c406b80d604ac0bc801b0de2090c0d383071c4e395414b854d046d090e55e8b5882f304ac03586d12a8e29fa095c0010d2a1acc25580f50d020cb407a86810de20004255806b0d2a1acc095836709ae252c26d829905f104ae07a8681000212ac00d8383048503d600084ab00361a540bc92f30dfa148c37f857f09aa1dc41e98c75032610c4165406b803600043a086950d6601ac378824d023a03d43b883670dca064c09586c30d8a1c5a095d3011ac20214095913925024554156920d20260a74932934f28d610da1c3c6cf1ac219641c2c085286d03d60008695049a047403583070de2006c07a4109868e0d5417e810916b2069c6aa424d80d6000434a86b309561a04126832da5e63eec280424d80d61a0400084ab0de2006c34a87c9049a0cb41c1c6950d661bbc2f28ceb14a21b3a126c30701eb350c07a945c8487000434a824c80d701ac12181930ee10cce1f487148567148c814424380d64bcc00d824306ce3472121c01b00021a540ce906d059501ae37e80010d2a1b440bc806b06ce0d5c1a38239801e0c1c1aa8edc82571a5492d8500823b047c08e91cb025501ae183801b00021d0434a819b00d6067ca7e906d03cb090c853837300b1041e1f48520807f000434a803f25e609fc165835720da0d9c0ce403f80021a540cd819906ce41b41ab83188037000434a803f272e063c0c6801b03ca)) (q (ReplayFast.packedGroup 6 0xbe852802f0aee237a08ec05700d601ec0c68185239101ee004807b0496006c03592f31145024e7e084fc80af006c0358057030a0d5c979838480af000400d806b025e4bcc1ab80570ffa536415b408981120024125800100360d5c3ec806b025a3f24979803f047217aa044c001001201ac0968fc900f701ac979809280d7002400d800109be01ac03d808906ae092c3ec8138811301ec035800900020aac044923f25ae0d8c15a92e321be05a40bd407b801201ac06e8001029e01ec0d7406b8012006c035811d0496228a08ec06b0127006c4e5406b80360004035931f077101ae004806b0496523400d8001063a342c08482da80d70004004801b00d63f2c0498eff02b2381496e87f880d7006c073800104e21a5408e850125ba01aa0acc233056a0cd48d682c10231039e0f28efe8113006c04484ec815b006c209823908dd00fe01f80ad04963b82049c35700ae1e6a004c0930036039c00492f3030a2902004c0e702b20d5c000801b0fb2024c00484df00f604e677f81e5088629040c3839881cf05641ab800100361f64049800901ce4bcc0c2818d0f7a0acc77f945303be07947f081391e5d039e0ac825704a20d5c000823300361f64a468009012606b40d5824f01ce14a483e8eff0036000426f8e651cfa366c6e68ed11eae00e4167813d008e1fec066873d0e761d6c81c91cd07d63a7c6828f6a81cf00042b1801b09be15f412e84ff04ea115481e81e51df235ec6dc8eeb1dda039c1f2932a83cb02647b441d781323bfa0acc09300360564979818507090566049800900360aac0448159236a13b20acc00100360e14996852304660562044c001035a06ac00d824f0466075c291907d070a06240b3902525c60cbc0f286590cbe431c044850683af08cc0ac8189194a075a155c01b00ae3c6a13ac4312735093e9968271065a04642918653004a15f49d284d2846f0fa413a420d82b206240b492e3065e05ee32f81f082b313fc029824e815b056471540938792024c9f3801b04dd024e000801b0012024c23b403f9c5605ec6bd400980361b9c01f92550036000426f8009030a06248da8187041a3c047578db91dd235ec69487fb017e09b439d8727015a4fa4221808f1de50836004803f0312006ca298e05046e153c6d5400980363bfc004800106ae523401f930d003608e47698dfd0556137c0c6818f06c6373c0ea813701da07d490b812503621a5c73f873d05ea1d6c8dc8d9c801300fc9868445003600042068057064206140c491b5030e05a40b392e3225e3f3432f8291041a0022190c40d00ae08cc00086b5007e4c3400d83cb056a49cc8e48335095607d40c6818f0cb2197c28081d508ce48f411c8320881b006c53e82391dc100fe01f801b081a0f2201fc01b000210647e5803e8833006c20c94531c0a08dc2a790ae8833006c77f440da7ce09ba1e8d0a91c550f2e00d932d07090f2600d874c803b102400e43c5803600041dc847687630ec415b43b98d2e04721d8ca6b199605fc6b143ad9e623ca42b28f248757416408c439d8aca0e1e3198f64870b366c6fd81751e3509d609b8f42833b4be40ce42718cae198432e84ab287d0026004827504d309a47608e8704e234821c1c58106ab1fe444f43319b9a3a7c77f8ed10f4634fa127d297049d03d607a945286430c840bb817f1a910c86655817519750bd608e83ad20550b6e979932725ba12ac280865f09560a6634b8666850b12ac26d427590f227b4907425f871a0f6c3d383c484bb04248a54089814202240b1424f8a02042433288da849b3b746f1817719c1071ea298555038d08e611b94530a9e381210ac0f524c628b201ec4ab0a05006e00d86fb0002024c01e420d8062234caa5402f838200bc23241f189fe014c46b403d803600f437d413186623a2409841d7831206140f285008213194c32b850080a3030422591e48047339c0118de6807b00f4028801b0dea4c0400091f90af215ec18381d725de13fc0c2818b08ca042476e8d7702ea378a0ebc05100361bd400091f90af215ec0eb81df03e20f5427f818b08c9075e02883070002006c37a91f9007a15e476e8d7702ea378c0c48187030a3b9427f832103ae09320f8c3071dd602646cb88f51eb9058e45e93bc82730dcca2283b080b336647af84bd1e7900f602885790002016427f805302720f24489801b0dea47e401e81ab02c60d4c0f8818f016a09341db41f189fe0f3c1e48053034234641b583830c5a08bc6b2821482c7000402881390af2016427f803d291a058c9c6846108be257a0b1c05100361bd4362948d035a15ec0d0835306d60e7437941398002158c028857b0af200f400d86f50d861b148fc80590272000426f8563035606b48fc84ff060e058a0ebc053079a189c0f841639b6e3bbc6f18d771dea011c13387fb01da00dc1f4932b0e6a3bac9778fff288607dc9f78ea88273006c00084df046e514c0e3809903be3d4c6cb8f5d1b96447c07383e902c604e202cc00100a2006c37a91f9007a06ac2bd804f0316063402c84650792075c11c83b683af013c028857b0316016423280010792244c0fb8443060e00f42bc81d7041908e61a98cfd049908367778de31aee3bd46938037027e0fa402280c12745075e0008051291a15ec0c5805900361bd4361846525da0f240c6812f009e) (q (ReplayFast.packedGroup 6 0x193c2a68436837f15347bd40fda4ae452c26a84fd0d0a5252058c3c31e91005e22891910802405c10986970c4a07b40df92b9029a01dca1181bf257205348c893f10d2e18940f68401202e084c03b8489002e463c93f80b10d0a105420b866701fa13bc01882bf116906fe8c884ab27e212ac25986572322405c34b862503da0a24231916b231217a446081bf0b4e5342144c6610cae464480b862529a22554207860b08d617e4144845688a34644200901704261a5c31281ed0a563304482441393fe0d2c19e8bce87130a7c4ab42fb85f61144000898d06b6140c3788451000218a420987430711140e31486ed06ce1144000841289b700044c6438980320c1c0008699130e25944c2898f0a9614441c44451a4620d6a209c95712fa263c38c8964881b0cfc1a5897c86b7029c1ad92530e821bf42b182c313190d6e0538b690f2a029c57e80a7081a0d6c1128b4d16ce19ac43a898c881b289c053d551296a18a420984db014e288ca5a84510826136c9688629014e1032228c6290826136c053850306d21142281c6290826136c28180a7853e029a281c6d10dce551c50e44518da24e1caa394b51439029e19f85ff0d5e186c112835b0a061aec31f864308a2034c053878b0fd2178c38784031fe5140e112861b0d5e20fc41b876f0fd23e5c9e0870f0816029c23694a289b71b9c37e84db0ac60b0c4c844ef81de23e433342318c2608c42fc41c1809a014c0e0912102f5136e31488390da21bf4aa384da89db11e42038f0c89b74b4459b4413aaa21e5426d86d10d261b9c2c586fd2a8e25f420992d1232228cc5d085bb0c360a7c3cf44db8f2a2c02267c00112f91336255923880df405c8c8806f1a09002e346800a8987181c56f44c18ca6278225fd329024d12661f49268891b0b74333448b8002255a237c0011405119e27185651c0d117e162800086030c045a9439387fe3412025c20b00950a3e01483930dc1040608094d88333493c9c6416b83360664999828b051e48ba042c0f3010a523c0b544578c4a405c2fc901129910c864ea89c706422722019c03301f110d62bd93fa884f083c21a410982121fea1f5c04f2161081641e87c7107e1ed43ff84a30c0e19d41d09179108e130c9e58427097e08141f5864c88ab12ac34087c888a30d6c51c80d288930d9c0008449034909de19f822508ea18fc32182770f19112634a890081f303e40e2400b84de1424158833b1f2a1dfc33882fd00161942223c66b0d1a40c221fc189292110de19f905d0a8110d690b893e885f05846fd44198d020a841e88987085a0f4428492312a2210644bb8b6704de268a20cc3d1085a263ca8892310a460f447388509083225bc137899a88331064861442d87a210a637889928833212c3f28f7712c903e6000835101f1104e16181c484bb053c0a4825c881b0b0c4ab43d1a462000211ac2350ae50f2e21784290bf10f26060844910210f160cc819b06d202da1dcca0313ba273c59889e6870f03bca0b432f918230e4018432d86ba2bda18bc763008a0c5a194c4ab0dfd0c8e41d89e48643282433b867312da20ec4e6402f81de0ae4017431d868a201217ac35f12ad0b6e2ff860713650b3e346898e856f2f348048b9084e3058413842b386ba25f2155c6170c3a270a033c33b00cd09d62a98fa684e30cfc3b0423980ea08e201fc0a3007d018e19f806284df0cec191424f885231f2120c6011c1d08e602f893083cb182c48341df936a0e844fc41d7aa761bd20e3c9fb067e26820cfc4bd021d05ee030805b09390566010805d0235047669c8c7a80d31cec0344109a37617d207ac0ef1a3502b60b78cd4813333ec21f8df481130b8c009407b8d1a47aa035d2e70d0243ac87c4057800a006201fc61309125272017c8d1066d006e1c38f5080030c1c00040098a5213fa000c00900360004308802f2a12410402b803f0356026403d81850d8e45d4084852919fa01ac77f407b80ae002400d802f2082026401f81ad0c223f4c99680012a121ac477f806b23fa49e45208417014901ae07a8f2e807f000400d80090c223f4c01790412a121ac4a62847700d601ec09794d9217e33c4316803e80f7015c004801b00d6436c01786111fa6531400090412a12067c800938d007e33c202bc01b00120004308807b00ae259c0568185011102b6000801b0012184403d805712ce00bc08e844524aa4c34a8480ad26da04b404441398aca3bca02bc01b000200bca84800900f6531409c904100ae0a749328159007e09048fe41599e6208e4774403f81ea00fc137413980360f4411c8c3c823b46d424c407b8012006c0179041091500be00d8009005e06248d186110d62000403d81ab1fa606b408f80991f960dac443862d28f6290204cc01b0dce0262073c0370076363a04cc01b01cd01ee00d8009005e0634308800100f6259c044c1090d8d01ee017801b001206248d1848a805f0024308801b00f638fc1a991a3005e258c3a6407b803600040358fcb06d60024308801b1fa618b400086b1078a42fc010862080d7006c373801b03ae0024308801b1fa600047808e5b215e0dec1dc8f1d049617aa02bc89f034e396c0e38e2a805f0ec436493268013000400d80570fb2022403592f3025e013c004807b030a062c0c687bd1622197c08e824b065200bc23780990825) (ReplayFast.packedGroup 6 0xe6c1c7800d084608d413040158ac6269c4d282410cd616fc4ab4007930211c420d8067000e04ec0b284931312005434d898300ce53fa00ac165131208840db8305002a4c044e6401593121534300829b10de21cc4ed8c950e82255c276801485371a044c486190ab21fcc4c4854d0ae2068c304841b130a0d046b5874106fa474c9ac82ad1d9108864c487a1036f4c044f241658de23e944c586f10aba1b2a09dc007037a001c0338981080a1864238841b0926262409d89f90cfe182421087df0fe627a42a681bf219215b42b8849f13be14240d186950a0235ac09689d6827726240b287e9027505964c487df0b0e21ec43b86010276202c0db874112ae27a40b2854d002906de4ef90c913d104ee300841b05121c3c14d89570c460da4308939c800f019c4c08471000e04eca7f89d082774c044fc8587140e1aac20286190c020e8409d8423012e15bc42686110fd2178c31c8221097104ee2ba87ae800f019c4c08471000e04ec0db86b1080a18044be856f109a1ed43f484250fb6025c14d82c6836f4c0480980ef0d0206da09dc4291f4a4dc42d0400780ce533c4c48981000e04ec4e6881b13f904ee34d94cd13aa23dc405400788e226044c484b7000e26044c494cd10163dc449d8992800f101430c860113fa21bc439868d1276155439c8c67109a105c28c851b01921ed43dc87e9000e113c95383a70b9243ba033c4710836019c361813b09263d5a09dc1bd0275157634087cd130504ee033898108e204ec340867f0aba16864fe87cd13a91576340867f01de06dc151c35312f906de1ae92a1139a12ec4ba413b80ce19fc20d8a070ade21343f481b680cf019c4c4813b0ea2015c9188d090836124c2388f4f0a224b044c287410aba255c4cc871912d904ee03389890836124c4c084710f4a27a2033c98f0672260430c84710c0216842d2856f109a212c3f4877f0fb618d415182a50b8e217491889650d1a19c417e82b100ce12ec4a3813b05a9169621482a08b4334244be459582b602a22c9d4b512ad16462a589bc8b0b161491b447188e226022c2c8370aeb3dc42b745738a9e261a2b7c617130e1e144c28987059e06e4aa089570ac312244c044bf87d2138c25f409b8ce20d7417e809a8abb12ac26692f301f913a63b4882517a507a60f487650e9d0e2600b92c286a312bc1608666856b263c17e8964815302a415a835100010ad6689836713250706000899281530d4c1a88001131a0ad41a8800112ae0d7c15a8351000212a405481c128161a0420c838912fe134c1678f6f26024efc30094950bca197c2d98bec815312a4a058989015221343f484e912fd02a60548986895312a4599451d895200044e74347868e3b72254c4a906a6404c32c836710c512a6254923106a6404c32c886300020d8c4ab89d5284a2742254d23106a64c0400089cc894f19bc338866d157d06de4c5898d131e25fc0db8980848309043a0869884831d042b184a7048201044d244a7a4a61d043788bcf175e494c3788241134e158c26f80408483494c378835b0ac61d04120866b094e265ca93899c894f158c02042418082266a113c215088d088e20c91ca802b180423c870f101a401414f861b080e09047bf85450446089c25384a900290d062b184430a9a0d020e6c66d0b7a17f4346884d10961ffc3f487e5112e4a4c2c9947310c24afc47184a507ca073428e4261812e098220ec56321da31842a58c52870311cc984854d20a90a9e0008ae084df19b4346835d06760ac417e806704de107464e82d302861e4c41281cd070254c406485c3054d1566203847908410b4e158835d06762fec169401787aa005a2abc05f249d150686490e11ef1147e918830689df050c28f401f803e13ba224c01f089108d600f8234865f007c197402f803e00ba098c01f0261058e00f81628a6f007c489423b803e08ea29ac01f1f79148600f8bd6877f007c1df4513803e3592287c01f1409143600f87748453007c114450b803e3972282c01f1981140e00f941c895b007c415448f803e22c2244c01f0c4111ae00f939e83cb007c0f24117803e045a22bc01f1205114600f848e888b007c47d4437803e23e21f5c01f11e10f0e00f936c8637007c93541c1803e239a0bdc01f2075056600f88d280ef007c4654061803e231202fc01f1179017600f84ac8063007c018405b803e01da029d3ff1999013e0b085ff228a20dc8118f97063501363b8836906ce188c34983d106b62bc450d858f164d00860408000803f00840268053003e119445d4021803e014c02680b0803f007c42f805d00b6017c030800125b2523c640401f90be017402d8053009a017c030804f088a007c24d817b081e0004a7681c127c6320419382ad00421be44e5885f00b605f440e82e50e99008602d805f003e018424d804f00ba217c6408c330382438c000401f8ac61114027885f00ba016c02f8061000203bc6408437064e007c24b93ed038a0f0c1f581591395007e00f885f00b6014c0268f47014a30cc00080ef0ac6017401086cf1ac207141e1811a888b0624027c85f00a6013c22884450ac615dc2bd84ff006511162228451809a356a0aec36702b910de02e805b009a013c02f80611a8a320220bc61719510fae2ba83ea882b3d8c8418f4c8787148c1f542898c3251fa0f6c4090c86))))) (q (q (q (ReplayFast.packedGroup 6 0xc6400082e902fe01240cb8173026e03b402382c50ac601e204cc56300b2520c18c8049004602640008197058a0ba40b9817f008e03b409b8079820e03540ca84df024a1cf43b28121016e01e409180ad0daa057c14980ea832b057407c40eb840600e439b873b0e3a40e41ec8497083650440754123826e048c39e875b2399041e02c804900460c642b1859b020e15fc07c86970cc50486132828d1a1e02b2083c57f0b061b8c33140eb86fe331204cc0592906016418c8049004600040cb82e902e605fc09b820305f60164011831900020ba40bf80390092065c0b980ed008e0b74077949f0ac6166c07c84df024a1cec39a809919ee15fc0a981c90a46046c01694b3055240e493480ea81334dac19291f080b3063c024c04903160482024c0590092041c0118099032a07a407181f9290606cc1ba8cc483f308448f341e98092016401181e905c6084484e41e9820e012402c809926ba004a0d9c04900b2041c04c948302ee05cc07688af0e6a04dc023849919ee03540d9820f047906ce08380590132004a0bbc203040e05fc123815e81d7032c6624099804603440a7928f035e00042b180ef05ba015404c80b38cb619842804099829e031414c40598002016402480b30502109a02cc0230092084432282e700020b948ef404980460004090814f00920164172933504b1016601180010242062c024916101a2041c059950500b20262059c0b3049902660a78099035d02ce139817701d63c1a04cc56309fe010202cc0490132093400080230242053c06882c5016643f42cb820b0d3e062c66d8058816701240118121000203bc17681eb253e1994938818b20b6134c21b83ef016614041eb4049804604840a780d100020b14083928f05d20b8c0c581af086a158c02a84df09fe01247458daf1d36397c66a8e99008e03b409b8129040607a2024c049036639a46708db71dea3bbc0fc80ed04ce04a40f4c735093106ce024856303fa08dc1278dad197237246e28039036605141f480c703d20ccc1af800e849f07f411b804901da04dc90f81290e7a1cd43b282ad0d3e093c13983f519fd0ab62fb8e76849f1a7c24c83e707ea3d5211bcced1b823c9c7918035018e03b411b41218046000418c859b020e04840b982dd01de48c40a386fd0dea158c02a80c50f910486090819a820f008c6858d0102ee3c6c00082c505d20b8c73e818b1b9a3bfc0a780ed115e36a439e8fc90eb6158c02a81071efa473474f40ad815a384a0f0ce4302de33ca0bfce0b02de33420b9ccb902de369a083c14f01a206bc0c5802b263249c2062c65d09564e0204cccfb02ee3c4202cc0591971019e2008d0480b305dc6dd40238596062c0688a4100ce4a3c04c818f1b0e345c01184ff00aa158c2b281af24b249542ce945b06e652248d680b52605008e165818b01a22904011806719664a3c04c890b1a8e03b4091873f0f861cec3d58d1709c61cd402380c50ac606ac2bd859d018e12fc1f49269020e07dc7ff88b71b16016420f85c909090316165818b01a229040118067251e02646a38d17031e361c92c925508ce516c2ce837308b64c0ca44406794820b2c0c5802301a205cc94780991972019c0c780011a2e0b142718109096e12f484c83ef27360e3c97780c524b2119c139859d08b64c0a062c60b01de15ec29b84c526b2078421b82f080cf008c0b98cf505960344520928f013231cc09093eb0e6e1cb40c780011a2e13fc16285f524ee12dc84c80550ac615940d7925924aa1674139824f18d64c0a02ac00129220102011c2cb01a232f46a6818b1b42008c1828098804704fc0828097059603440bf802302e6063c0009349076e345c162873d09c61e0c084805502aa06aca2d92c106e60c0c6ef8203048e376a02ac105012e0b149a487370e5a49dc84c873d0f061cec023813f02fe008c1658173006e06bc2b18055018a516a02ac3731bbe019c6fc820b00aa0eba062c2e10a06376c6fc91b3018a0ab2182d28f14810ab699a8dde85374dac999427399ba33b41b98ce0847f1adc11f922e84c30fcc29c424187ba0f22110c05f074907ae15e82ec83cf0e341ed83a283c713dc8ca41c78d2a40d20dbd33f25e6134416e92ed25d105ee1fe85770a650596913852e81fb12ac07e4067843a05ea026c65f05ba4372017c69503d5007600e8741144500765ab898900ce00741a5802f08922be2017c339131200042c48bc0803b26240008067009a1a5457c844911160d9c5ad84ab005e2d242ff8b2f02b60072033c98902ca06dc3c587e9044a1abc30d8001113e0bec58f953916922c3420480670d822d520dbc91d169105965ad835b131217fc1a2890d13120d1400086950d6634cc8ca8b2f0cea2c7c23a8b4880cf502c02b929a802b144c11786131286096c05181dd00b50036003800d132617fc00a85bb0b7a458c4d886930c46184c03389a1027709dc2c9406781de523c1cb9490802b186433585ff0c6a20343838b8301021032006c9930b261864335829f17d60d244b240079302001c006899113261864300900b13d219ac3468c4f0b0a293c2de897106462672006c0072a9e11c44c080070f2a00542c986b30d26188c3b88359053e089435784050c3218043ed847d101a202c3c587b106121dac2c3840b04e6071c19c897b03ce183489e81e30b72) (ReplayFast.packedGroup 6 0xac0c59231198603d4039814d003d00ae2b1818b0296477429c801f8ac64e3430980cf0ad601c424d40138046002400080430316011c024804b291e48c4041938d025a04bc029801f00f2004c332802b02b101e691886950dea0e0a009c0230012000402180470316092c077866705ae004a00fc18b24624e3404184f1242613dc00f84c70822428448c853b0862160c87f86f480a703bc142914b09560ea427b801e80970004a4780ef0106033c9c680f1028e4cfc16e92e9018a078c3e481170a4208540f784908093008c02180090002062c023824b011235e2021c0230012011c9c6819b00a602d40258ded19223704795804300aa158c0248c051e4618ac653404384a239cc7958dc10106033c03c923d009213fc0218f2280f3092c75e8dc11922000407782c50356023403c8298805700ac248811b0d060c34661407989be324406281591b0e06c43fd920309b9012e02980b5008e066c01180090002523c918824b04a2020c06780790ac606ac02a874100960b1418682110dea3a7c28b8e7c8097008c06780830002011c0cd8009049648c4a478053016a01e42b18055011a1d040d182510672025c178810503061d244218091015a02640258dde8133026464940ada3622dba04cc32d00b205848d88b92812341d45b8408d8cbe199421b85070a0215dc00a4079a47a06bc92c814f198632d432f858b03e230146494053808e066c01180090002523c91880cf2666014c03c81af24b2053c661865f26ca085203cc56300f20152029c0470336008c0048245271a184c6f68c911b823cac03882871e46014c024d23d08ce3c9a00ac38f051d0026011804723920054004808d00921acc10a8c90811b008c00a80092666062c02391c9019e118431482151bda3c1c0ba8d87029e06bc029c56300aa13fc2bc8f2e80934e34999840f000203bc3098083019e08c412a80490ac6121c0d5903d219601541c78fff065e014c0f5811502f101260d79259029e06a200ac11d0091002600a8023271a000491880472392033c0c5808d0be61acc63c8c91191a326c00483130ebe06ac74692fa811b4e343098001011a03bc04180cf0332155c2088053029e03dc0d785630d2e0152029c001057a143c17781dd22910056011938d0c26033c2f685ef0c5601240c58009029e06ac47083848013000430981af002a158c7dc800900a9012602480010046011c8e48e3b00a609fa024c0010046011c8e481a31a7209fc024805380a6066a046d12305021242029c0ef019e4e349748147267e03140298015266601e69cb821480a701d42928116809337b40b88f06808f008c04180cf0002063c0cb92312922014c1b58023271a01240c780010c260a0c145804704b609fc172810b02e21662023c0230092063c9c6819700f202d40b58d7505060a340008251008e02346d38db102da351c1bf82e31b6d023600082c5011a386c7218e4b1c160f8c0668315026e04cc71382e31ab9023600082c5012204d40468e631d8e20a4761408d82da0004162808d239a359c171837f1cd102363a987351026137c0d38098808f397c7418daf1c263a5c74e8e99040203240238135275215a439d809909be204a03cc023031e000408e839118f6092c1718c87190901260118083019e00040c7819724620124029c35b078901260118c79031e375c0cb8da1026a011c6fb800129224e341b589271f1e0a346ba816b1bbe02446ee84911bde058c6f881fb01ca15a49d480990e76098a011c023009232f400080531bae0c6406182e905c6376c6f1814100f2065c6d0808d01320dfc6ef84df04060b14093873d0e761d943ad922b07b202b46ee81ff03a237e42c693cc815b3df40d881ce813302dc0ca408d8092014c48d40798092014c6eb802300020c641718de306ea37b2029c02301a2053c0d78023009231e40c5800101de158c02a80531bbe01e434a931924f901e603c818f1bda524410a40798316063c6f6814f09be368413282811bba4c6493880e502524cd439e8de30eca0db44468de705d2376a02cc55b0659014e0118049031e37b4000804b86de0dcc6f382e31bc50126011805906324e2c06380592906014c071814500f2008c024859b032e05cc07683191a760264271812519ee1cec3d480cb034a27ac2b38035008602b41ef808d00ea0ffc99c804a811b03540cb849d0936110c22e846907820f2c1c5808d000203bc16e801f01ee132425a40cb832e032a063c05900a6038c03c8049032e026467b80c70197010c27f40c780b2012402980791a7606943fc86e30df248c4153404b9cae0a4c025409982e6119c69d405380f20164a4180490046054c381819702e603b409b81e101320ff429d84b7008602b41c683db00a6137c09287370e761de43d481e70782106c221849480a7016401183190e06166c02986628133008c02c859b0632198c0a98079013202b42798260813301640118049032e05cc03c94830132139c69d409999ee0c6438181e107c6110401d8137008e02646628853018e2c240028d3b02ee120204cc137008e0c6406588130e7605dc9d4407980b2520c03c8098815b39240b78cf480f3158c03c80ad016f0b0c07c40ad8bd201e402c80230632000416e80ef0bca166c056857f0392118a056c0590092065c03c845b2096342a03cc0590046)) (q (ReplayFast.packedGroup 6 0x48c41a98339010e045c024811b021a128c1e88965023e26941ae82b1023a269208fd23112ca046c25d897c823748c40e04117822e002c20c857c822f045c91883d112ca002c17e80cd1dfd045e1e881170d02046c043800b023e1c8c0388f3e823f002c71f411b82360f444be411b810e48c408b86810382046c236811f07a22744435886d12ca0d74950826e823f002c0869231022e18443668339038219a400089650562128c1ae811d859e194208dc681023a046c267411d87a2273208dc00112ea12ec4fc411780160a82016c00b246200b208ac12b1e3501b603a806d092d043691881098002261a043d0eb0017002c2164081800e26d2005c00b07a2263a005c081131a48c4183808705fa002c1a340818212002c98092310c220d7404094250b7a464c04d822f141504260059231099e404c32c8611260208cc431835923260202005d2310d860004084835d010e12ec005898282131b0c68484ce80e3077c4e84045835a06ac6ef818b1d9a347c0228ed10af615e47638ecb0182112c02887250e521eb476685630a120fa424187d30e5e3b2c6b88037027e03a438981091d8650c4038845f021904260fb805b07f63ffc7678ec50b92138207ac6f5001e1bf2050c63b0141019635e86bf0c82190c2ea8065063d02d624881f0810f48c4021400f8de21e5400780870ac603d44c640878de21e5400780b50212021c4c3835b132226042ff813a816b003c3ca86f10ac602d44d180f58082148c04340b5821225f4043c35b0d66158c000804101de1a5425581c706521f248a5905b079a10dc07a87710c46063405a8319010e15fa007c6d1001e1e5457986d10de2003c31186930ee20da459b8b330b1e2872085c2bb092207641768211070d021e91680868213148c00c41078c0627da07cc001056903deaa48336805b088c2be8581029e00b499640f581de1232078c439273503ae04f82f281cb26b400389e681c715442c8408196be02044c58b551696000407780e301e220dc81187b716c603945b282fb1642543c59f8741144a09dc3ca8afa81c703945b28fa301c502060728b6505f62c844c581a70002020457d83811695039607280eb106e262c91880f196c61edc8a240e381c62d2a075cb4b1ee20a5c1ae8afb06be289481180eb16421024aa0855b0c8e15240ad827901c903ae7b890c3167e0a5c1af848914490396000898a81c72c3c2038b6116be03945b2861721e62cfc0718b631042313c29f8b2081cb2c3c5af80e505f600043a08b21144a54e44068787123a020457d40e58ac60a52071c3d1131503661ea801708ca13fc0c5857e81ab086c48f401380262632066d183060d032601d89ef060d00ee159899280730bd44c94035806e366c01c803501aa334c06482e905be033401d90d9230624dc9dc893c819300e401a80d519a6033406488a9048e44a478d40d5819a032401c82491cf9033601c80cd05ca39f2064c0cd007239f406482e926761d32064c03500723b4466980c919c50336000898881930ba41bc8f1a818f457426a8441019102862ff84090c32153431884730512543c229844f0ada15c410480bf07c213ba035c4ab0f9101564a68964808700044b240278212117c7d04015808603549398233066a197c160802706c6063c02a8015031a52440008965247a41f42bc91a3014208ac03540a1a47a15e406c92170661005606b82330c260284285907d04b600c485e80cd002a16da02ac0d504660cd432c90130466009c0c6820d031e0d8c06a949100020d9c19a865900861ad432f881f058249cc06b80c70c260284285896512ae096c01890bd01b201544dd8ae1090e00547a3405580aa09aa063c23301aa524419a865900861ad432f881f2052031a035cadb00d5031e1198027031a083406a949100020d9c02180e301ca1be40eb80c681cb08cc106949100022b84a48800104660cd432c86b50cbe207c06b80a5018e00a4061915c81c73da401380d529220d9c11983350cb2010c35a865f103e000437c81ab12ca3c5c6cb805505a20c2c73c40d982aa0c2a06ac189004f010c8e4818701ae08cc40e8395291e00044ab8243004d033e77c81391e01033610c831a80ab365c1668efa8087010c06680550dea3b4437a8f1b0dea0de477f4043928245241198943019a250402a86f500860ec4921830d0b0225548d28988819b399c7f440cb819630442a58c06819715442a68c40810b02148da409d87a21e0400080ef050a02742b181c50faa010204ec001058a135425b907d247a428c79c80d11a7e366c5208d01013a061438f8dcd0e5e17d2064cf39160d031e19089d2818b3f0c0c48334818752cc1da83f70af902de34884a514be20dc35f85cf0ba643ca05ac193263102b62b78fdd250901ae4db8007140100b634092310d62437401683f7098100b69188119023e00b4257806a81330854797409782da50a2027c345009d023619f88cc8117022c45540898cae0312041c0d9047d013632c804c80f30b0c0ae407382ae0972038c13f033d015635a82c680a701b411c401d803a1a62025c6b506a10126253867a808f0d2c2e8404382a20c3a015c95f28f5008e3ce8f4a803f366c1668efe8027001c4bf4009804600241258043031601240098c7b06ee3212009c0490046010c0048001008e523c025801300aa) (ReplayFast.packedGroup 6 0x3b449c68033096a37ec69f8e7d017e08040288f6108be01b41ec83e512723cfa036cd9b1ec204fc01b938d1a7e5034382843d0e4245748f28165273602c2028ca41070a092c768847704a2035c05280331cfa08049c68d3f017e366c01b8dfb1ed20094014940d02f652cc7ab8f3f07c601443928713026604f46e6917f1dfd00ce5208477013a01b41fc846b00664972036c47714820e141289029006644641788000804701b4011852301f9008e26f806d08ee035c0528029070a09441258ed1271a50342b180c301ce3cfc6fd8d9b1a7e39f407480bf040202046e680231ec245741f29290804737ec26f84770aee13d40118f5681031fec099873b21aa4ea49a983d900e73d5c9ef8f6080db4e3401984df00da4cfc2f38dcd193e3da46fd8d3f1cb2160445591f309e611347a540338ac600ca036c5230afa160406f91f700e602940148025023203bca4890fb07ee4c6c02d9163043a0e4c0368fcb25d60dac04c4035848e0e52016cdcd0027020426f8f6100263cbc0c68193032e160472c8dfb281a34fc5ac8035017a4b0404b8d9b005a0fa41f683df1eae3dac7a593051da20dfc1be8eff27163c6a016ce590286367c38a874b03ee0bfc8f38efe802702041ac810f000203bc00f889f0956135c44f812d005a004c28a835d030a09e457c401faa1216040c2801f1bf5043e1ac9509010204b400981851bf6007c4c44081825a158c7b087f91ed215949f08f56808b01145c88bab176e19cc30188ac805f0d2c19e80808007000c01740a78006029a086c0030825042600181c481eb000c5ad40e380060d0a066c00319850306001954e8177000c3af40ab800606d2054c0030df1024e0018b008107000c5a8408180062eba03fc003132101c60018a2a80b3000c5b8405580062da2022c003179500e6001835680231394008401f825e062c0ad81ab035a158c7978d3f193e3da400f933f02320224016852301de134c2be83f7008a00e405f80bb1da2340404185350492092c218929f012500e60c58d3f00fe00e405540458ab6016413c830080731ca43c887250eae4cfc097811901de327c04484d307ee23f40fb8f691e5e00b4369815b058a137c2af853d007206dc27d92ed02623a1415780811cfa220c0e940398f323d8426f8f4b07be0f1a00fcf69031634fc26f8563003e02a42be80c10896014429184f50e4a1ca47a587990f5a0f749ca879d08fe0e2c79f841b0185007e797815b003e032401c80f91dfd007e00f85770af6062c0ad8563000200cc16280ef22963d8469f8d9b148203a409f824b02ca01148ae80bf04da043c9109350803f15ec0ad8385031a007c5fa86eb0cbe2a94038401f81923c6c00f80548153021c7ab409b801e1b9a033c15700cd01a62c0848f0b050046120801100d102460c38008810f000c07a40818006024203ec9ab000e270a038c003000225941ab8f1b12f60442021c00305b1002e2a78b4c800748c40218003001501361b3912e8077053c99f940f1a2100be01786f6807300e413c803a805b04b464f83592a12004c0c2802d1dfe514c1b68f1b009a4b4a016c30705c6500c78d91610ebd004e1ac8e5923420dd499a8efe801700044c7400380260bec16280011302004c001801d00160bf41628001060e01f40388f790aa2209c802802d0026000c00e82c500020bf4183807d00e23de44178709069a279a03ec003003a1d0403e854d130d01f64ab844300062634239829f1de248ec7554071858a00044c2402d881218ec2ca92d4801700b4162800100e2268c00589851ef220bc384807d069a265a03ec2fb0025002e01682c50002268c038801300160bec4cb400b8e82285c0008443001601f44ce87a1133100b61628001000600b44c4407d8956115434a80030d62502c02b83290a0245ec0db8dfe805b00b403e801300064b0417e82b10d5e0b1400086710e32255c3a08019130a1a3c2508c9909d100b6016807d858a136a016c01305f60cec33882b105fa0b1400080130e32255c3a089851ef2209c3be82d5104a1f04288868f01c600b42528108805b4d1c2754013858a00040018989010215cc00182c5000202044c4868d002654c44128f71005a0c440dc895712760ad4338895d0ac201f2016c03b0ae6469a009c2c500020ad4040868d0ce216ec00982d310b221740e5802d1b12262a009c2c500020204009861f12ae01f424482aa80fb0b14000897d058a000c00080810c3e255c30e8989130e26144c0854100fa25fa009c2c50002000c4c48081010e004c2888984802716ec00940878d1a3ddc41289871ee224ca009c2c50002000c15a80810d1a1ac48c88697137e1b5c42587e51eee2f4c2848013015212a434084ab0cce13f41e9850c8027464416280010006266437d92e70025020616281c080e30b1400080031311012637d8f1a805b09bc2de809a801702040038968800706f49188001131e48c408d8003022a00044b2800b1fea12ec1514003822a48c41e8811d005a045c08d810d010e002c28f82b51e36259402480cd05a239ac0018eed00e21a3408f40cd819a35ea08fcc8905920b44a1d8e6b104e000c4b586a4822b047408b811b24620434043800b0ac6147408a811e823b045c08d9231021a021c2b18353023a0f4408fc965133227344e8886b10da09bc0e6856e823b))) (q (q (ReplayFast.packedGroup 6 0x31ba003c00b00aa001c33a804b00a63184018835d00e61af453288371ee23e5c80e808d1822122420e4053800e012c005805500c62daa025c2fb00aa001c0189185106e408c02d400b80aa00c40058055000e19d40258bb705f61af45c894dd106d012e005804b02b60d9c3498053057203da029c00100aa001c33a86bd106e408c17d89e7094606fc4e1400b8096056c02a86750d7a20dc8118f7100a6001c0058563014d002e005949108dd016e5a684a3037e2c8a029c00700aa19d45db8bcd094606fc965854f17222eac2448a1714b22f32025cb4d0946015400386750d7a20dc811917d037e153c5b5800f85f62c8a003d1db00aa12dc025800702120ee2003c051001e494c1b38079000d012e02a803123b62d9c04391b1106e012c02892530fb20d640038b4d045a2bf2025cb6b096e015403d898c807f015403e896513ba26244e1867713ce22b402a403d8a8a215c2048c06807300e47c181db095a368a01cc03920be3e0c10c803d007e016c0a98098807b00e482f83ff205900e682f80390802026201ccf8303b6417c10c83b30d0a00e425684d302a602740f24039a0be3e0c0ed80391f0a0ecc342802900a6012c02f803d0b520464285905901c6088421d8251191d014e82f83b3083612dc34985ab25d202a401e8f4d1e82044c12f85390829012e025804c807b3e0c0ed83b3077e0eac11040399f0a00e434b83b309561a1402984d925e61ad482f804b0cce00f415f85a90a15014e35a90cf09563e0c82f82190766182c34285250a4e016c34b804b0cce0afc03084570a164b6c051862524a2492443f832b012900e67c290cf01c6014c01c804880a7433c06040258ff2123c8e140158e02024400a8025018602fc0ab81ad0a6e22e410b93db00a60dac0c792a8804b158c2948025001900560488015046603741f5932f05720312048c0bf0e02158c0ab809101ba0fac81f8529069e042400640ad8ac614dc29481088123087c05f87010af215dc183834f001a158c08485a316ce01545b580ad1699014e38085791e5e02fc10a80c90122014a061c0dd23ba0faa05fc09b0e0102f601891b0814b00c478d40a1848e0bc203dc0a5014200c403d80bd088e289c60d8000817b27bc00040b1810e3bfa050c0a501620284056c07b04e2285c410848915e102860528087165a467441b8f71107a1f9405880ad113e02f42c081a3065a2cb48ce88371ee202b444f868d0062111c7f2861d0142304205ec0010d1a19ac01885090a5614a435085bb22c60cb42238fe50c3a01bc60840ad8da2158c0d380ad01523964596896729f502c636881090ac602b4054853110323d82052c6d1016202f405281091686069c44840a5969e02f48ce867500021b444108271015a2e4c44f916d15de181c052847b073644f205ecb2d04e22e82058cb4f037620840008b43015a227c018949102b62c9459a84c322da2c4a056c6d10ac6153c053c0a91ed102868c8901707aa084c06c80170a0a13fc04381491cb102068b18b6480bb1f8c42180fa809b00040064043810e1602018c34b069210344b28339284e255ca48948f1076056c1ac804d059e06e442487072256279402e834b069210344b28339284e255c02682cf03722124383912b292205a408581670062523c0c9815b1076010c2ad91350c0a27344ed89c10a460f3c27f404d869601344c9405d8db61fd4424952513c901362068081008710341a4834b067e01744b289891daa0ce4a48948f009a02a40c480a10ff2010c8e9859e80bb103419c80a70b120174a479491031205a40b3810b0a1602b42d78228815b02a415c80eb06a901762c4948f2922222c0c48169021601740ac8370814f0d243b640a593c643045dc8bd111de23ac5d08bc716620812050ce5906f63bfa03fc16114c601967e88064801b003403f4073867e187c0398823106e18f435e407d8bfe041a006c007001a021c9298992801b25f419f898f06ba111c4c64007800e262404d899312fa255c19f8073106e46c44c74007931a001c03e897d0ac602a419f85ff015a53d443e888116a620fc41b88410ec61ee43f490230e1202844e28473001902864ab8c9f24f1001e03e897d0bfe0cfc056887d11022d4c4dc8763000e253c4ab8489130901f603e80a70bfe25f419f94f5107e20dc420876f0fd2408c38480a112ae0a7c18b828910d1028605386b30c561d04927898508061fac4de834d13d101f6368856312fa0cfca7a883f106e21043dc87e920461c24053807d000e03944f8886510ce003600680a0813b028c02d40998d0a0ecc1de84ad09a5025e14f8a2881030d9c0284073844a0d8430f86d880db401438380fa80a3003c3744037857a040a019c43f291d00a60658c5919de3122012c1a5021201042bc892880470e1423b8a410496035c9c68ed104a2095c052940d0052008c25b809d193e37ec6cd8d3f1cfa51ec07480bf0402117c0128157201a132c1fc83c30b1a4d640e98eff0eb204f439840259b3612dc7b0843d07d20f7c7ab8fc11e95008e520847701ae0294014938d281a0e14128824b1da237ec6cd8d3f1cfa00dc05f820108be00cc0118f61027e10f4388915d0eb60eec2c681d2804711dc0ab8a4101ae009401181ae80670f641da8f3f07ca0f8c0394025948211dc06b80a5004a00a41c282510496) (ReplayFast.packedGroup 6 0xc0d680150002001404d80ad03ba0bac178824b01fe168c00480670661003e0ab8003000229040c4818700a23cbc056807500660854289819c800b000c2b180050b02003c00c8108801f000c0028581000203bc98f852b0d2e004404f88a3139609444d780ff001e0094228810112a217b42da401188ee1d2c64f8662801f0ff404f88a3139603fc06d88b905e1001600185770002158c3738109002200140c48185030e4c648ea84ff281e0fc455285370672413c768829104d2025c01b8071044e28b2002c0030ac61b9c08480110d2e15dc0d681ab000200143308665096212cc0078aa500462904228842b086600ac11a89510c4e0a6c2db93b709f202d2002c5630212001428040118006158c37381090aee00040028577263248e48ea84ff09660fc43418536800b063400f4003808e004c0018011030a001400093fb03e61c0492a907d011e475427f80b3081e2a94178845920e5004e37d800500064e140088013030e06147b48dcd1ec23014271844327f60e62009d385031206140428f691b9a3d840098d9a8023001437d8003004a007400d93171ed237ec01093850052004400b8f608043137c9fd907d22ba366c013802c8037001437d800327f6290200bc1610a220d9462340119686154c4a44005805e009400e8ead00021bec0018701000a48fc7e4814f0292012c15e80230576017c309827d04f60682002c003005e000400b818f031a00449268967247a0014010810b00860be2008c003002e063c017802506d61bec1178035281a06347688701003a033c0088f910176016415285ff0d7e20fc3f4801b0b7653a47d685ad0075006e7688207007a006c4768039073a051427180ed1eb6435434f8952806b1bec23292eb0b5a168a008c6fb1eb2373c6a08f6303aa258400885ad1e99005e37d8ed100061c04012801d002e085401a8373019d00d691e90a301a2067200bc003261a009437d801d0002094c79283ad231e11e4239924d12ce3e1400b8b04805f0094001803524aa00ba01ac003030e06240c280010df6493400a92d7000a4c3491e90a3033a042c05c821503ea14b2017c003030e061437d802f006a332401dc4ff111e0172017c01d0006061400086fb0092043405d8275005e4754552814f001e48e201ac003006a1bec00e8ead03120614000829d24ca0f5c8ea923925a64c3402a8077007603c4063403580061c0400e8003030e06240c280010df6013491f8fc9205e00d40a7844505e101360678ed11006014c2d682690fce070a009c4e316864b040134003802601940438003000203bc02b804d000a272c079802529b1013629880190df6470c01293ff262e333a009c06100c9000e02b804d009e018c034801d034a0c9c0708003002501a6030804f809a0014027869911464ffc8e14065804a0072031c0570322018444f84cd0349018604387f880af015c043874a80af0184000834f010e00748e180570ff10186043847680ab4c3492a83c3029e015202ec4651635016e331927d0b01015e00293fe80ab44640664053800e3b441b98252809f015c37d401d803a2be40038b5901ea013c4648b4916ba1a641a2839f106e408c4d48489163d013e1a2839f106e3e5c8118959088e3172006c02500190136043817c809702845524047810e1b9a01ecdf3007a3b42012c025008b0c1c07c80b08087421c9da4025810e00cc1a782b9008603541198fc3070e09240be8363235a0094034898880870d3c00382331f863b441b1829f006d00fe003804d007e16ec2de8080807f01642ff80bd106e408c41e87e50cd602ec0268b03009e058401f86a30c8e19242a385e10c9500fe04380a5017a21043a388371f2e0bdc1ba837303023fbc76881050bb6091c484831e807b325c003403987d20fb47ad403789160d3c0388087014900a62b18a36804312bc01b400f8cc20222005c0790211001e0058007166600840078563131a000408480330a46010a010cafd001e2d3402a8b6b04e22632007c00f010e002c04d8b4d000e015401089cf104230da010c4430ac62d3402a80210212280c15589dd20161e1401889b3109200e4383909713ed008629180132631002e00580210e82289c005802100520ce417d8b4d00aa02ac57e8b57164607b42a680d3209a0172014c087014a0152010c0071666002c5b38021000200a45018055095602f45a688371ee255041c48b22804300844c6402996ce1a345b54021801600fc34385270a4a03bc05484ab09be001c5ab8697004200e464f8667057a00a40118d9b29b2009c45181851b9900a6306808a80432d3402a806f00420d14014803d183d00fe005868700162634255805516d60d2c961803c804301548c58020807b2d3402a80af183201fc5c84029881215341a2816100ca4ff2010cb4d056e0152005c0550d32011400583670d262d3417d802900620084023803f0d7e20dc811803d02b608ec4458b4d00aa25944ee899f138500fe005836705f60154a47803f00720b6a023c007139d01165a6800b05f600a402a8699000e00341a581a700da1fbc2b88047008a2e7c0258b72808f011c0b0864100ca150a025c0391789002e34c8b4d083a01540258a0318a600040548031129e3c6c00586030ce60c741a78bcc80971a645a6841d00aa2d0401880b68017001c61b8bf90072)) (q (ReplayFast.packedGroup 2 0x940188092801f3c6c00480030ac6011407782dd001e1acc3ca804100d61a5402d400f808a3c6c1a7800e80270014001856326ea0422007c003000a158c020800f26ea01ec0494011810601ec5a9400f807e2f42004c0050006160c2be8015001206141c28a41031a092c6d44009800600142c1857d001e) (q (ReplayFast.packedGroup 1 0x2400083110ac6010400292b30136004c908842f00210006007800900060014000800b2566026c009921129222bda005c5630212002c028400f801e) (ReplayFast.packedGroup 0 0x3400380870006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30358 : (runProg 6 (evenMask 217) (s30358,get4 s30358 0) p30358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h32 h46 h64 h78 h79 h86 h91 h96 h109 h110 h111 h115 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u51 := (R u115 Z2613 115)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u115 Z2544 115) 117) 121)
  have good : Claims4 f s30358 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3782,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z982 4),(R (R Z4899 u78 78) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),Z5716,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2756 53),Z7399,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4047 u78 78),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1161,(R (R Z5318 u27 27) u91 91),Z1161,Z1161⟩,⟨Z2053,Z6379,Z2053,Z2053⟩,⟨(R u121 Z2978 121),Z7567,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4506,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1413 32),(R (R Z5429 u27 27) u91 91),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2238 u111 111),(R (R (R Z6880 u46 46) u64 64) u110 110),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3319,(R (R Z7731 u64 64) u111 111),Z3319,Z3319⟩⟩,⟨⟨(R Z675 u46 46),(R (R (R Z4802 u27 27) u78 78) u91 91),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5529 u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R (R Z2503 u110 110) u111 111),(R (R Z7133 u46 46) u110 110),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R (R (R Z5214 u27 27) u91 91) u109 109),Z1023,Z1023⟩,⟨(R Z1945 u46 46),(R Z5751 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2822 53),Z7434,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u86 Z264 86),Z4270,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1192,Z5352,Z1192,Z1192⟩,⟨(R u57 Z2086 57),Z6716,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3073 u64 64),(R (R Z7631 u64 64) u111 111),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z493,(R Z4609 u124 124),Z493,Z493⟩,⟨Z1473,(R (R Z5458 u27 27) u91 91),Z1473,Z1473⟩,⟨Z2267,(R Z6981 u64 64),Z2267,Z2267⟩,⟨Z3382,(R Z7773 u111 111),Z3382,Z3382⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4820 u78 78),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1729,(R Z5548 u124 124),Z1729,Z1729⟩,⟨(R Z2608 u113 113),(R (R Z7184 u46 46) u110 110),(R Z2608 u113 113),(R Z2608 u113 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3878,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1107 86),Z5247,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z1976 u110 110),(R (R Z5792 u109 109) u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2917 57),Z7462,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4334 u27 27) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1280 121),(R Z5378 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2159 u46 46),Z6784,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3183 u46 46),(R Z7659 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z563 4),Z4670,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1506,(R (R (R Z5477 u27 27) u91 91) u120 120),Z1506,Z1506⟩,⟨(R Z2316 u46 46),(R (R Z7035 u64 64) u111 111),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3441,(R (R Z7816 u64 64) u111 111),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z845 65),(R Z4853 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,Z5570,Z1787,Z1787⟩,⟨Z2679,(R (R Z7261 u46 46) u110 110),Z2679,Z2679⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3994 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1127 86),(R Z5285 u109 109),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2022,(R (R Z5834 u109 109) u120 120),Z2022,Z2022⟩,⟨(R u121 Z2940 121),Z7506,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4367 u27 27) u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1325,Z5402,Z1325,Z1325⟩,⟨Z2194,(R (R Z6835 u46 46) u110 110),Z2194,Z2194⟩,⟨Z3242,(R Z7696 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z609,(R Z4777 u78 78),Z609,Z609⟩,⟨Z1568,(R (R (R Z5496 u27 27) u91 91) u124 124),Z1568,Z1568⟩,⟨(R Z2426 u15 15),Z7080,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3501,(R (R (R Z7845 u46 46) u64 64) u110 110),Z3501,Z3501⟩⟩,⟨⟨Z905,(R Z4875 u78 78),Z905,Z905⟩,⟨(R u4 Z1828 4),Z5671,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),Z7343,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),(R Z4903 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1885 53),(R Z5722 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2784 117),Z7405,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4210,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1167,(R (R (R Z5324 u27 27) u91 91) u124 124),Z1167,Z1167⟩,⟨Z2060,(R Z6529 u64 64),Z2060,Z2060⟩,⟨(R u121 Z2982 121),Z7578,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z459,Z4526,Z459,Z459⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5445 u27 27) u91 91),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2242,(R (R Z6897 u46 46) u110 110),Z2242,Z2242⟩,⟨Z3337,(R Z7738 u111 111),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z734 79),(R (R (R Z4806 u27 27) u78 78) u91 91),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5533,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7144 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1041 53),(R (R (R Z5219 u27 27) u91 91) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1951,Z5760,Z1951,Z1951⟩,⟨(R u117 Z2846 117),(R Z7441 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z302 u15 15),Z4285,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u86 Z1209 86),Z5362,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u57 Z2102 57),(R (R Z6727 u46 46) u110 110),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7639 u46 46) u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4626 u109 109),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1478,(R (R Z5463 u27 27) u91 91),Z1478,Z1478⟩,⟨Z2273,(R Z6991 u64 64),Z2273,Z2273⟩,⟨Z3390,(R Z7790 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R Z780 u15 15),(R Z4825 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1743,Z5553,Z1743,Z1743⟩,⟨(R u115 Z2645 115),Z7204,(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3882,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1114 86),(R Z5260 u109 109),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1984,(R Z5798 u120 120),Z1984,Z1984⟩,⟨(R u57 Z2922 57),(R (R Z7470 u46 46) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4341 u27 27) u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1294,(R Z5382 u109 109),Z1294,Z1294⟩,⟨Z2171,Z6791,Z2171,Z2171⟩,⟨Z3206,(R Z7675 u111 111),Z3206,Z3206⟩⟩,⟨⟨(R u68 Z577 68),Z4690,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1513 32),(R (R (R Z5481 u27 27) u91 91) u109 109),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2321,Z7057,Z2321,Z2321⟩,⟨Z3458,(R (R (R Z7827 u46 46) u110 110) u111 111),Z3458,Z3458⟩⟩,⟨⟨(R Z859 u113 113),(R (R Z4860 u78 78) u109 109),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1796,Z5576,Z1796,Z1796⟩,⟨Z2684,(R (R Z7283 u46 46) u110 110),Z2684,Z2684⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4005 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1134,(R Z5291 u109 109),Z1134,Z1134⟩,⟨(R Z2028 u111 111),(R Z5848 u120 120),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2946,(R (R Z7518 u46 46) u110 110),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z392 1),(R Z4406 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1331,(R Z5413 u120 120),Z1331,Z1331⟩,⟨Z2210,(R Z6845 u111 111),Z2210,Z2210⟩,⟨Z3259,(R Z7704 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u79 Z639 79),(R Z4787 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u79 Z1599 79),(R (R (R Z5504 u27 27) u91 91) u120 120),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2463,Z7107,Z2463,Z2463⟩,⟨Z3521,(R (R (R (R Z7850 u46 46) u64 64) u110 110) u111 111),Z3521,Z3521⟩⟩,⟨⟨(R Z938 u27 27),(R (R (R Z4880 u78 78) u109 109) u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1836 4),(R Z5677 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2740 117),(R Z7359 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3829,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),(R Z5200 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),(R (R Z5728 u109 109) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7417,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4230,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1176,Z5329,Z1176,Z1176⟩,⟨Z2071,(R (R Z6588 u46 46) u110 110),Z2071,Z2071⟩,⟨(R u57 Z3011 57),(R Z7594 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z466,Z4546,Z466,Z466⟩,⟨Z1447,(R (R (R Z5450 u27 27) u91 91) u120 120),Z1447,Z1447⟩,⟨Z2248,Z6935,Z2248,Z2248⟩,⟨Z3352,(R (R Z7759 u46 46) u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u65 Z1692 65),(R Z5538 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2581,(R (R Z7159 u46 46) u110 110),Z2581,Z2581⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5224,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1963,(R Z5767 u109 109),Z1963,Z1963⟩,⟨Z2866,Z7448,Z2866,Z2866⟩⟩,⟨⟨(R u79 Z316 79),Z4310,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u57 Z1242 57),Z5366,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),Z6740,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7646,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4638 u109 109) u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1496,(R (R Z5467 u27 27) u91 91),Z1496,Z1496⟩,⟨(R Z2289 u124 124),(R (R Z7005 u46 46) u110 110),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3417,(R (R Z7795 u64 64) u111 111),Z3417,Z3417⟩⟩,⟨⟨Z811,(R Z4843 u78 78),Z811,Z811⟩,⟨Z1752,Z5558,Z1752,Z1752⟩,⟨(R u115 Z2658 115),(R (R Z7234 u46 46) u110 110),(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z3672⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3886,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1119 86),Z5267,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2000,(R Z5812 u120 120),Z2000,Z2000⟩,⟨(R u57 Z2929 57),(R Z7478 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4346 u27 27) u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1305,Z5389,Z1305,Z1305⟩,⟨Z2182,(R (R Z6802 u46 46) u110 110),Z2182,Z2182⟩,⟨Z3211,(R (R (R Z7684 u46 46) u64 64) u110 110),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z586 68),(R Z4722 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1533,(R (R (R Z5486 u27 27) u91 91) u109 109),Z1533,Z1533⟩,⟨Z2406,Z7070,Z2406,Z2406⟩,⟨Z3483,(R Z7836 u64 64),Z3483,Z3483⟩⟩,⟨⟨Z888,(R (R Z4865 u78 78) u124 124),Z888,Z888⟩,⟨(R u115 Z1803 115),(R Z5585 u124 124),(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R u53 Z2722 53),(R Z7292 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4026 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1146,Z5301,Z1146,Z1146⟩,⟨Z2033,(R (R Z5869 u120 120) u124 124),Z2033,Z2033⟩,⟨(R u57 Z2950 57),Z7533,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4414,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1338,(R (R Z5420 u27 27) u91 91),Z1338,Z1338⟩,⟨Z2219,(R Z6855 u64 64),Z2219,Z2219⟩,⟨Z3293,(R Z7720 u111 111),Z3293,Z3293⟩⟩,⟨⟨Z655,(R (R Z4791 u78 78) u109 109),Z655,Z655⟩,⟨(R u32 Z1609 32),(R (R Z5508 u27 27) u91 91),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7114 u46 46) u110 110),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3550⟩,⟨⟨(R u115 Z950 115),(R (R Z4885 u78 78) u120 120),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R u68 Z1851 68),Z5692,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2745 117),(R (R Z7384 u46 46) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),(R (R Z5210 u27 27) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1919 u109 109),(R Z5734 u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2809 53),Z7428,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z249 u22 22),Z4250,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1181,(R Z5336 u120 120),Z1181,Z1181⟩,⟨(R Z2080 u120 120),(R (R Z6673 u46 46) u110 110),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3060,(R (R Z7619 u46 46) u110 110),Z3060,Z3060⟩⟩,⟨⟨(R Z487 u78 78),(R Z4578 u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1469,(R (R Z5454 u27 27) u91 91),Z1469,Z1469⟩,⟨Z2259,(R (R Z6967 u46 46) u110 110),Z2259,Z2259⟩,⟨Z3359,(R (R Z7764 u46 46) u110 110),Z3359,Z3359⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z4816 u78 78),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R Z1706 u113 113),Z5542,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2601,(R (R Z7168 u46 46) u110 110),Z2601,Z2601⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3874,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),Z5228,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1972 u110 110),(R Z5786 u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2883 u64 64),Z7455,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z334,(R (R Z4326 u27 27) u91 91),Z334,Z334⟩,⟨(R u121 Z1268 121),Z5373,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2138,(R (R Z6760 u46 46) u110 110),Z2138,Z2138⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7651 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4650,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1500,(R (R Z5472 u27 27) u91 91),Z1500,Z1500⟩,⟨(R Z2293 u124 124),(R (R Z7023 u46 46) u110 110),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3425,(R Z7807 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z825 1),(R Z4848 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1762,(R (R Z5563 u109 109) u124 124),Z1762,Z1762⟩,⟨(R u115 (R Z2665 u113 113) 115),(R Z7247 u64 64),(R u115 (R Z2665 u113 113) 115),(R u115 (R Z2665 u113 113) 115)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z3989 u27 27) u78 78) u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1123 86),Z5279,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2009,(R (R Z5819 u109 109) u120 120),Z2009,Z2009⟩,⟨(R u121 Z2934 121),(R (R (R Z7485 u46 46) u64 64) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4359 u27 27) u91 91) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1317,(R Z5396 u109 109),Z1317,Z1317⟩,⟨Z2186,Z6820,Z2186,Z2186⟩,⟨(R Z3233 u64 64),Z7691,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4772 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1553,(R (R (R Z5491 u27 27) u91 91) u124 124),Z1553,Z1553⟩,⟨Z2413,Z7074,Z2413,Z2413⟩,⟨Z3493,(R (R Z7841 u64 64) u111 111),Z3493,Z3493⟩⟩,⟨⟨(R u86 Z895 86),(R Z4869 u78 78),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1818,Z5657,Z1818,Z1818⟩,⟨(R u53 Z2728 53),Z7305,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3733⟩⟩,⟨⟨⟨Z175,(R (R Z4038 u78 78) u124 124),Z175,Z175⟩,⟨Z1154,(R (R Z5313 u27 27) u91 91),Z1154,Z1154⟩,⟨Z2044,(R (R Z6280 u46 46) u110 110),Z2044,Z2044⟩,⟨(R u57 Z2954 57),(R (R (R Z7561 u46 46) u110 110) u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4482 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1405 32),(R (R Z5424 u27 27) u91 91),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2230,(R Z6873 u64 64),Z2230,Z2230⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7726 u64 64),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z663,(R (R Z4796 u78 78) u124 124),Z663,Z663⟩,⟨(R u32 Z1617 32),(R Z5524 u109 109),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2499,Z7126,Z2499,Z2499⟩,Z3560⟩,⟨⟨(R u4 Z973 4),(R (R Z4891 u78 78) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),(R Z5704 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R (R Z7393 u46 46) u110 110),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3801,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z984 4),(R (R Z4900 u78 78) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,(R Z5717 u109 109),Z1871,Z1871⟩,⟨(R u53 Z2758 53),Z7400,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4194 u27 27) u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1163,(R (R (R Z5319 u27 27) u91 91) u109 109),Z1163,Z1163⟩,⟨Z2055,Z6469,Z2055,Z2055⟩,⟨(R u121 Z2979 121),(R (R Z7574 u46 46) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z436,Z4514,Z436,Z436⟩,⟨(R Z1418 u27 27),(R (R Z5430 u27 27) u91 91),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2239,(R (R Z6882 u64 64) u111 111),Z2239,Z2239⟩,⟨Z3321,Z7735,Z3321,Z3321⟩⟩,⟨⟨(R Z678 u46 46),(R (R (R Z4803 u27 27) u78 78) u91 91),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5530,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z7134 u111 111),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1036 53),(R (R Z5215 u27 27) u91 91),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1947,(R Z5753 u109 109),Z1947,Z1947⟩,⟨(R u117 (R u115 Z2843 115) 117),Z7435,(R u117 (R u115 Z2843 115) 117),(R u117 (R u115 Z2843 115) 117)⟩⟩,⟨⟨(R u86 Z270 86),Z4272,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u32 Z1200 32),(R Z5355 u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2089 57),Z6719,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3074 u64 64),Z7633,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4610 u124 124),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1474,(R (R (R Z5460 u27 27) u91 91) u120 120),Z1474,Z1474⟩,⟨Z2269,Z6982,Z2269,Z2269⟩,⟨Z3384,(R (R Z7783 u46 46) u110 110),Z3384,Z3384⟩⟩,⟨⟨Z758,(R (R Z4822 u78 78) u120 120),Z758,Z758⟩,⟨Z1734,Z5550,Z1734,Z1734⟩,⟨(R Z2609 u113 113),Z7191,(R Z2609 u113 113),(R Z2609 u113 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3879,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1108 86),Z5251,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1977,(R (R Z5793 u109 109) u124 124),Z1977,Z1977⟩,⟨(R u57 Z2918 57),(R (R Z7464 u46 46) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4337 u27 27) u91 91) u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1282 u91 91),(R Z5379 u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2161 u46 46),Z6787,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3197,(R (R Z7663 u46 46) u110 110),Z3197,Z3197⟩⟩,⟨⟨(R u4 Z564 4),(R Z4678 u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1507,(R (R (R Z5478 u27 27) u91 91) u124 124),Z1507,Z1507⟩,⟨(R Z2318 u46 46),Z7038,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3443,(R Z7817 u64 64),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4855 u78 78) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1788 u51 51),Z5571,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨Z2680,(R Z7264 u64 64),Z2680,Z2680⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3995 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1128 86),(R Z5286 u109 109),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z2024 u111 111),(R (R Z5836 u109 109) u124 124),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2941 121),(R (R Z7508 u46 46) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z384,Z4379,Z384,Z384⟩,⟨Z1326,(R Z5404 u120 120),Z1326,Z1326⟩,⟨Z2196,(R Z6838 u64 64),Z2196,Z2196⟩,⟨Z3244,Z7699,Z3244,Z3244⟩⟩,⟨⟨(R Z620 u15 15),(R Z4778 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u79 Z1593 79),(R (R Z5497 u27 27) u91 91),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2454,(R Z7081 u64 64),Z2454,Z2454⟩,⟨Z3503,(R (R Z7847 u64 64) u111 111),Z3503,Z3503⟩⟩,⟨⟨(R u86 Z908 86),(R (R Z4876 u78 78) u109 109),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1831 4),(R Z5672 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),(R (R Z7349 u46 46) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3826,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),(R (R Z5193 u27 27) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1888 53),Z5723,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2785 117),(R (R Z7407 u46 46) u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4214,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1169,(R (R Z5325 u27 27) u91 91),Z1169,Z1169⟩,⟨Z2061,(R Z6532 u64 64),Z2061,Z2061⟩,⟨(R Z2998 u124 124),(R (R Z7584 u46 46) u110 110),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z461,Z4530,Z461,Z461⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R (R Z5446 u27 27) u91 91) u109 109),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2243,(R (R Z6913 u46 46) u110 110),Z2243,Z2243⟩,⟨Z3339,(R (R Z7744 u46 46) u110 110),Z3339,Z3339⟩⟩,⟨⟨(R u79 Z736 79),(R (R (R Z4807 u27 27) u78 78) u91 91),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1659,(R Z5534 u109 109),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7148 u46 46) u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1043 53),(R (R Z5220 u27 27) u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1954,(R Z5761 u109 109),Z1954,Z1954⟩,⟨(R u117 Z2847 117),(R Z7443 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z303 u15 15),Z4290,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u86 Z1211 86),Z5363,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u121 Z2112 121),Z6737,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7640 u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z523,(R (R Z4633 u109 109) u120 120),Z523,Z523⟩,⟨Z1479,(R (R Z5464 u27 27) u91 91),Z1479,Z1479⟩,⟨Z2275,(R (R Z6997 u46 46) u110 110),Z2275,Z2275⟩,⟨Z3412,(R (R (R Z7791 u46 46) u110 110) u111 111),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z791 79),(R Z4838 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1744,(R Z5555 u120 120),Z1744,Z1744⟩,⟨(R u115 Z2647 115),Z7205,(R u115 Z2647 115),(R u115 Z2647 115)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3883,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1116 86),Z5261,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1986,Z5800,Z1986,Z1986⟩,⟨(R u57 Z2926 57),(R (R Z7475 u46 46) u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4342 u27 27) u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1299,Z5383,Z1299,Z1299⟩,⟨Z2176,(R Z6792 u64 64),Z2176,Z2176⟩,⟨(R Z3207 u110 110),(R (R Z7678 u46 46) u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u68 Z580 68),Z4692,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1516 32),(R (R (R Z5482 u27 27) u91 91) u109 109),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2402,Z7062,Z2402,Z2402⟩,⟨Z3470,(R (R (R Z7829 u46 46) u64 64) u110 110),Z3470,Z3470⟩⟩,⟨⟨Z864,(R Z4861 u78 78),Z864,Z864⟩,⟨(R u115 Z1797 115),(R Z5582 u120 120),(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u115 Z2696 115),(R (R (R Z7287 u46 46) u110 110) u111 111),(R u115 Z2696 115),(R u115 Z2696 115)⟩,Z3715⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4009 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,(R Z5294 u120 120),Z1135,Z1135⟩,⟨(R Z2029 u111 111),(R Z5849 u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2947 57),(R Z7521 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4409 u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1335,(R Z5414 u120 120),Z1335,Z1335⟩,⟨Z2212,(R Z6847 u64 64),Z2212,Z2212⟩,⟨(R Z3260 u111 111),(R (R Z7708 u46 46) u110 110),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4788 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R Z5505 u27 27) u91 91) u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2472,Z7108,Z2472,Z2472⟩,⟨Z3536,(R (R (R Z7851 u46 46) u64 64) u110 110),Z3536,Z3536⟩⟩,⟨⟨(R (R Z941 u27 27) u51 51),(R (R Z4881 u78 78) u109 109),(R (R Z941 u27 27) u51 51),(R (R Z941 u27 27) u51 51)⟩,⟨(R u4 Z1837 4),Z5678,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2741 117),(R Z7361 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1006 68),Z5201,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),(R (R Z5729 u109 109) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7419 u46 46) u110 110),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4238 u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1178,Z5330,Z1178,Z1178⟩,⟨(R Z2077 u120 120),(R Z6600 u64 64),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 (R u115 Z3036 115) 121),(R (R Z7601 u46 46) u110 110),(R u121 (R u115 Z3036 115) 121),(R u121 (R u115 Z3036 115) 121)⟩⟩,⟨⟨Z470,Z4550,Z470,Z470⟩,⟨Z1450,(R (R (R Z5451 u27 27) u91 91) u124 124),Z1450,Z1450⟩,⟨Z2254,Z6939,Z2254,Z2254⟩,⟨Z3353,(R Z7760 u111 111),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u65 Z1698 65),(R Z5539 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2582,(R Z7162 u64 64),Z2582,Z2582⟩,Z3614⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5225,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1966,(R Z5776 u124 124),Z1966,Z1966⟩,⟨Z2878,(R (R Z7449 u46 46) u110 110),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z322 79),(R (R Z4314 u27 27) u91 91),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u57 Z1253 57),(R Z5369 u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2125 121),(R (R Z6744 u46 46) u110 110),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7647,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4642 u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1497,(R (R (R Z5469 u27 27) u91 91) u120 120),Z1497,Z1497⟩,⟨Z2290,(R Z7008 u64 64),Z2290,Z2290⟩,⟨Z3418,(R Z7796 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4845 u78 78) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,(R Z5559 u109 109),Z1755,Z1755⟩,⟨(R u115 (R Z2660 u113 113) 115),(R Z7237 u64 64),(R u115 (R Z2660 u113 113) 115),(R u115 (R Z2660 u113 113) 115)⟩,Z3674⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3943 u109 109),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1120 86),Z5276,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2001,(R Z5813 u120 120),Z2001,Z2001⟩,⟨(R u121 Z2930 121),(R (R Z7479 u46 46) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4354 u27 27) u91 91) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1310,(R Z5390 u109 109),Z1310,Z1310⟩,⟨(R Z2183 u110 110),(R Z6805 u64 64),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3230,(R (R Z7686 u64 64) u111 111),Z3230,Z3230⟩⟩,⟨⟨(R u68 Z587 68),(R Z4725 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u86 Z1535 86),(R (R (R Z5487 u27 27) u91 91) u109 109),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2407,Z7071,Z2407,Z2407⟩,⟨Z3488,(R (R (R Z7837 u46 46) u110 110) u111 111),Z3488,Z3488⟩⟩,⟨⟨(R Z890 u22 22),(R Z4866 u78 78),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u115 Z1805 115),Z5586,(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u53 Z2724 53),Z7295,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4027 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1151,(R Z5308 u120 120),Z1151,Z1151⟩,⟨Z2038,(R (R Z6016 u46 46) u110 110),Z2038,Z2038⟩,⟨(R u57 Z2951 57),(R (R Z7535 u46 46) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4420,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1339,(R (R Z5421 u27 27) u91 91),Z1339,Z1339⟩,⟨Z2223,(R (R Z6859 u46 46) u110 110),Z2223,Z2223⟩,⟨(R (R Z3311 u120 120) u124 124),(R Z7722 u64 64),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨Z657,(R Z4792 u78 78),Z657,Z657⟩,⟨(R u32 Z1611 32),Z5521,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7118,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3553⟩,⟨⟨(R u115 Z956 115),(R Z4887 u78 78),(R u115 Z956 115),(R u115 Z956 115)⟩,⟨(R u68 Z1853 68),Z5696,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2749 117),(R Z7387 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),(R (R Z5211 u27 27) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1924,Z5737,Z1924,Z1924⟩,⟨(R u53 Z2810 53),(R (R Z7430 u46 46) u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z250,(R (R Z4254 u27 27) u91 91),Z250,Z250⟩,⟨Z1182,(R Z5337 u124 124),Z1182,Z1182⟩,⟨(R Z2081 u120 120),(R (R (R Z6692 u46 46) u110 110) u111 111),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3061,(R (R Z7623 u46 46) u110 110),Z3061,Z3061⟩⟩,⟨⟨(R Z488 u78 78),(R Z4590 u109 109),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1470,(R (R Z5455 u27 27) u91 91),Z1470,Z1470⟩,⟨Z2261,(R Z6970 u64 64),Z2261,Z2261⟩,⟨Z3372,(R (R (R Z7765 u46 46) u64 64) u110 110),Z3372,Z3372⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z4817 u78 78),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1712,(R Z5543 u109 109),Z1712,Z1712⟩,⟨Z2602,(R (R (R Z7169 u46 46) u64 64) u110 110),Z2602,Z2602⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3875,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5231 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1973,(R Z5787 u124 124),Z1973,Z1973⟩,⟨(R Z2885 u64 64),(R (R Z7457 u46 46) u110 110),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4328 u27 27) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1270 121),(R Z5374 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2140,Z6768,Z2140,Z2140⟩,⟨(R Z3180 u64 64),Z7654,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4658 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1501 32),(R (R (R Z5473 u27 27) u91 91) u109 109),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2294 u124 124),(R Z7026 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3427,(R (R (R Z7812 u46 46) u110 110) u111 111),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z828 1),(R Z4850 u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1763,(R Z5564 u109 109),Z1763,Z1763⟩,⟨Z2666,(R (R Z7253 u46 46) u110 110),Z2666,Z2666⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z3990 u27 27) u78 78) u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1124 86),(R Z5281 u120 120),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2010,(R Z5821 u109 109),Z2010,Z2010⟩,⟨(R u121 Z2935 121),(R (R Z7487 u64 64) u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4362 u27 27) u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1319,Z5397,Z1319,Z1319⟩,⟨(R Z2187 u110 110),Z6823,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3234 u64 64),Z7692,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z599,(R Z4774 u78 78),Z599,Z599⟩,⟨(R u32 Z1555 32),(R (R Z5492 u27 27) u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2415,Z7076,Z2415,Z2415⟩,⟨Z3495,(R Z7842 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u86 Z897 86),(R Z4870 u78 78),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1822 4),(R Z5659 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),(R (R Z7316 u46 46) u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4039 u78 78) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1157,(R (R Z5315 u27 27) u91 91),Z1157,Z1157⟩,⟨Z2046,(R (R Z6336 u46 46) u110 110),Z2046,Z2046⟩,⟨(R u57 Z2955 57),(R (R Z7562 u46 46) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4490,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1406 32),(R (R Z5425 u27 27) u91 91),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2235,(R (R Z6874 u46 46) u110 110),Z2235,Z2235⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z7727 u46 46) u110 110) u111 111),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z664,(R Z4797 u78 78),Z664,Z664⟩,⟨(R u32 Z1618 32),Z5525,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2500,(R Z7127 u64 64),Z2500,Z2500⟩,Z3563⟩,⟨⟨(R u4 Z976 4),(R Z4892 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),(R Z5705 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2753,(R (R (R Z7394 u46 46) u64 64) u110 110),Z2753,Z2753⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3803,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z986 4),(R (R Z4901 u78 78) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1874 53),Z5718,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2759 53),Z7401,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4199,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1164,(R (R Z5320 u27 27) u91 91),Z1164,Z1164⟩,⟨Z2056,(R (R Z6480 u46 46) u110 110),Z2056,Z2056⟩,⟨(R u121 Z2980 121),Z7576,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z440,Z4518,Z440,Z440⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5443 u27 27) u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2240 u111 111),(R Z6883 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3323,Z7736,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z732 79),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5531,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2505 u111 111),(R Z7136 u64 64),(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1038 53),(R (R Z5216 u27 27) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1948 u46 46),(R Z5757 u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 (R u115 Z2844 115) 117),Z7438,(R u117 (R u115 Z2844 115) 117),(R u117 (R u115 Z2844 115) 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4273,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u32 Z1202 32),Z5356,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u57 Z2095 57),Z6722,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3075 u64 64),Z7635,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4611 u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1475,(R (R (R Z5461 u27 27) u91 91) u124 124),Z1475,Z1475⟩,⟨Z2270,Z6986,Z2270,Z2270⟩,⟨Z3385,(R Z7786 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u32 Z770 32),(R (R Z4823 u78 78) u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1735,(R Z5551 u109 109),Z1735,Z1735⟩,⟨(R Z2610 u113 113),Z7196,(R Z2610 u113 113),(R Z2610 u113 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3880,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1110 86),Z5256,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1981,(R Z5794 u109 109),Z1981,Z1981⟩,⟨(R u57 Z2920 57),Z7466,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4338 u27 27) u91 91) u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1288,Z5380,Z1288,Z1288⟩,⟨Z2164,(R (R Z6789 u46 46) u110 110),Z2164,Z2164⟩,⟨Z3199,(R (R Z7669 u46 46) u110 110),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z566 4),(R Z4682 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1510,(R (R Z5479 u27 27) u91 91),Z1510,Z1510⟩,⟨(R Z2319 u46 46),Z7042,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3446,(R (R Z7819 u46 46) u110 110),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z851 65),(R Z4858 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1789 u51 51),(R Z5573 u120 120),(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨Z2681,(R (R Z7279 u46 46) u110 110),Z2681,Z2681⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4001 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1129,(R (R Z5288 u109 109) u120 120),Z1129,Z1129⟩,⟨(R Z2025 u111 111),(R Z5837 u109 109),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2944 121),(R Z7511 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z387,Z4382,Z387,Z387⟩,⟨Z1328,(R Z5405 u124 124),Z1328,Z1328⟩,⟨Z2198,Z6839,Z2198,Z2198⟩,⟨Z3246,(R (R Z7701 u46 46) u110 110),Z3246,Z3246⟩⟩,⟨⟨(R Z621 u15 15),(R (R (R Z4784 u27 27) u78 78) u91 91),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1594,(R (R Z5498 u27 27) u91 91),Z1594,Z1594⟩,⟨Z2459,Z7089,Z2459,Z2459⟩,⟨Z3505,(R Z7848 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z914,(R (R Z4877 u78 78) u109 109),Z914,Z914⟩,⟨(R u4 Z1833 4),Z5673,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),(R Z7352 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3827,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),Z5194,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1891 53),Z5724,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7411,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4218,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1172,(R (R Z5326 u27 27) u91 91),Z1172,Z1172⟩,⟨Z2065,(R (R Z6556 u46 46) u110 110),Z2065,Z2065⟩,⟨(R u57 Z3000 57),Z7586,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z462,(R Z4538 u120 120),Z462,Z462⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5447 u27 27) u91 91),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2245,(R (R Z6928 u46 46) u110 110),Z2245,Z2245⟩,⟨Z3341,(R Z7747 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z737 79),(R (R (R (R Z4809 u27 27) u78 78) u91 91) u120 120),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u1 Z1663 1),Z5535,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z7150,Z2560,Z2560⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1044 u22 22),(R (R Z5221 u27 27) u91 91),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1957,(R (R Z5764 u109 109) u120 120),Z1957,Z1957⟩,⟨(R u117 Z2848 117),Z7444,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4298 u120 120),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5364,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 Z2117 121),Z6738,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7641,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4634 u109 109) u120 120),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1485,(R (R (R Z5465 u27 27) u91 91) u109 109),Z1485,Z1485⟩,⟨Z2279,(R Z6998 u111 111),Z2279,Z2279⟩,⟨Z3413,(R (R Z7792 u46 46) u110 110),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4841 u78 78) u109 109),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1746,(R Z5556 u124 124),Z1746,Z1746⟩,⟨(R u115 Z2649 115),(R (R Z7211 u46 46) u110 110),(R u115 Z2649 115),(R u115 Z2649 115)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3884,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1117 86),Z5262,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1995,Z5801,Z1995,Z1995⟩,⟨(R u57 Z2927 57),(R Z7476 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4343 u27 27) u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1300,(R Z5386 u120 120),Z1300,Z1300⟩,⟨Z2177,Z6798,Z2177,Z2177⟩,⟨(R Z3208 u110 110),(R (R (R Z7682 u46 46) u110 110) u111 111),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4714 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1519,(R (R (R (R Z5484 u27 27) u91 91) u109 109) u120 120),Z1519,Z1519⟩,⟨Z2403,(R (R Z7064 u46 46) u110 110),Z2403,Z2403⟩,⟨Z3471,(R (R Z7831 u64 64) u111 111),Z3471,Z3471⟩⟩,⟨⟨Z879,(R Z4862 u78 78),Z879,Z879⟩,⟨(R u115 Z1799 115),(R Z5583 u120 120),(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R (R Z2718 u120 120) u124 124),(R (R (R Z7289 u46 46) u64 64) u110 110),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4011 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1137,Z5296,Z1137,Z1137⟩,⟨Z2030,Z5852,Z2030,Z2030⟩,⟨(R u57 Z2948 57),Z7525,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4410 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1336,(R Z5416 u124 124),Z1336,Z1336⟩,⟨Z2213,(R (R Z6852 u46 46) u110 110),Z2213,Z2213⟩,⟨(R Z3261 u111 111),(R Z7711 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z653,(R Z4789 u78 78),Z653,Z653⟩,⟨(R u32 Z1607 32),(R (R (R Z5506 u27 27) u91 91) u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7109,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3538,(R (R Z7852 u64 64) u111 111),Z3538,Z3538⟩⟩,⟨⟨(R (R Z942 u27 27) u51 51),(R (R Z4882 u78 78) u109 109),(R (R Z942 u27 27) u51 51),(R (R Z942 u27 27) u51 51)⟩,⟨(R u4 Z1838 4),(R Z5680 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2743 117),(R (R Z7366 u46 46) u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3831,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),Z5207,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),(R Z5730 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2806,Z7423,Z2806,Z2806⟩⟩,⟨⟨Z225,(R Z4242 u124 124),Z225,Z225⟩,⟨Z1179,Z5331,Z1179,Z1179⟩,⟨Z2078,(R Z6661 u111 111),Z2078,Z2078⟩,⟨(R u121 Z3037 121),(R Z7604 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z476,Z4566,Z476,Z476⟩,⟨Z1453,(R (R Z5452 u27 27) u91 91),Z1453,Z1453⟩,⟨Z2256,Z6940,Z2256,Z2256⟩,⟨Z3355,(R Z7762 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z745 79),(R Z4814 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u65 Z1700 65),Z5540,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,(R (R Z7163 u46 46) u110 110),Z2585,Z2585⟩,Z3615⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3868,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5226,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1969,(R (R Z5783 u120 120) u124 124),Z1969,Z1969⟩,⟨(R Z2880 u64 64),(R Z7450 u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 Z327 79),(R (R Z4315 u27 27) u91 91),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u57 Z1254 57),(R Z5370 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2131 u109 109),(R Z6745 u111 111),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7648 u46 46) u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4647 u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1498,(R (R (R Z5470 u27 27) u91 91) u124 124),Z1498,Z1498⟩,⟨(R Z2291 u124 124),(R (R Z7018 u46 46) u110 110),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3422,(R (R Z7799 u46 46) u110 110),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4846 u78 78) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1760,(R Z5560 u109 109),Z1760,Z1760⟩,⟨(R u115 (R Z2661 u113 113) 115),Z7238,(R u115 (R Z2661 u113 113) 115),(R u115 (R Z2661 u113 113) 115)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3982 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1121 86),(R Z5277 u109 109),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2004,(R Z5814 u124 124),Z2004,Z2004⟩,⟨(R u121 Z2931 121),(R (R (R Z7483 u46 46) u110 110) u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4357 u27 27) u91 91) u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1311,(R (R Z5393 u109 109) u120 120),Z1311,Z1311⟩,⟨(R Z2184 u110 110),(R (R Z6814 u46 46) u110 110),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3231,(R Z7687 u64 64),Z3231,Z3231⟩⟩,⟨⟨(R u68 Z589 68),(R Z4726 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u86 Z1544 86),(R (R Z5488 u27 27) u91 91),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2409,Z7072,Z2409,Z2409⟩,⟨Z3489,(R (R Z7838 u46 46) u110 110),Z3489,Z3489⟩⟩,⟨⟨(R u86 Z891 86),(R Z4867 u78 78),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u115 Z1808 115),Z5654,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u53 Z2725 53),Z7301,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4034 u78 78) u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1152,(R Z5309 u120 120),Z1152,Z1152⟩,⟨Z2040,(R (R Z6156 u46 46) u110 110),Z2040,Z2040⟩,⟨(R u57 Z2952 57),(R Z7556 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4470,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1340,(R (R Z5422 u27 27) u91 91),Z1340,Z1340⟩,⟨Z2224,(R (R Z6865 u46 46) u110 110),Z2224,Z2224⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R Z7723 u46 46) u110 110),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z658,(R Z4793 u78 78),Z658,Z658⟩,⟨(R u32 Z1612 32),Z5522,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2497,Z7122,Z2497,Z2497⟩,Z3557⟩,⟨⟨(R Z964 u91 91),(R Z4888 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1854 68),(R (R Z5702 u120 120) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2750 117),(R (R Z7388 u46 46) u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3839,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),(R (R Z5212 u27 27) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1931,(R Z5748 u120 120),Z1931,Z1931⟩,⟨(R u53 Z2820 53),(R Z7431 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z251 u22 22),Z4258,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1189,Z5338,Z1189,Z1189⟩,⟨(R Z2082 u120 120),(R (R (R Z6697 u46 46) u64 64) u110 110),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3062,(R (R (R Z7627 u46 46) u110 110) u111 111),Z3062,Z3062⟩⟩,⟨⟨(R Z491 u78 78),Z4598,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1471,(R (R (R Z5456 u27 27) u91 91) u109 109),Z1471,Z1471⟩,⟨Z2264,Z6976,Z2264,Z2264⟩,⟨Z3373,(R (R Z7767 u64 64) u111 111),Z3373,Z3373⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R (R Z4818 u78 78) u109 109),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1714,Z5544,Z1714,Z1714⟩,⟨Z2606,(R (R Z7171 u64 64) u111 111),Z2606,Z2606⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3876,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1104 86),Z5233,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R Z1974 u110 110),(R Z5789 u109 109),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2914 57),(R Z7458 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4330 u27 27) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1271 121),Z5375,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,(R (R Z6775 u46 46) u110 110),Z2151,Z2151⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7656 u46 46) u110 110),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4665,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1503 32),(R (R Z5474 u27 27) u91 91),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2308,(R (R (R Z7031 u46 46) u110 110) u111 111),Z2308,Z2308⟩,⟨Z3428,(R (R Z7813 u46 46) u110 110),Z3428,Z3428⟩⟩,⟨⟨Z833,(R (R Z4851 u78 78) u109 109),Z833,Z833⟩,⟨Z1764,(R Z5565 u109 109),Z1764,Z1764⟩,⟨Z2677,(R Z7254 u111 111),Z2677,Z2677⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z3991 u27 27) u78 78) u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1125 86),(R Z5282 u124 124),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2013,(R Z5822 u109 109),Z2013,Z2013⟩,⟨(R u121 Z2937 121),Z7495,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4365 u27 27) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1320,(R Z5399 u120 120),Z1320,Z1320⟩,⟨(R Z2188 u110 110),(R (R Z6825 u46 46) u110 110),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3235 u64 64),(R (R Z7693 u46 46) u110 110),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z606,(R Z4775 u78 78),Z606,Z606⟩,⟨(R u32 Z1557 32),(R (R Z5493 u27 27) u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2418,(R (R Z7078 u46 46) u110 110),Z2418,Z2418⟩,⟨Z3496,(R (R (R Z7843 u46 46) u110 110) u111 111),Z3496,Z3496⟩⟩,⟨⟨(R u86 Z901 86),(R (R Z4872 u78 78) u120 120),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1825 4),(R Z5660 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2731 53),(R (R Z7328 u46 46) u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4045 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1158,(R (R Z5316 u27 27) u91 91),Z1158,Z1158⟩,⟨Z2047,(R Z6348 u64 64),Z2047,Z2047⟩,⟨(R u57 Z2956 57),(R (R (R Z7563 u46 46) u64 64) u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4498 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1407 32),(R (R (R Z5427 u27 27) u91 91) u120 120),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2236 u111 111),(R (R (R Z6878 u46 46) u110 110) u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R Z7728 u46 46) u110 110),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z666,(R (R (R Z4799 u27 27) u78 78) u91 91),Z666,Z666⟩,⟨(R u32 Z1620 32),Z5526,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R (R Z2501 u110 110) u111 111),Z7128,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3564⟩,⟨⟨(R u4 Z978 4),(R Z4893 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),(R Z5706 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2754 53),(R (R Z7396 u64 64) u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3806,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z987 4),(R (R Z4902 u78 78) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1879 53),(R Z5721 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2761 53),Z7402,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4206,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1165,(R (R (R Z5323 u27 27) u91 91) u120 120),Z1165,Z1165⟩,⟨Z2058,(R (R Z6520 u46 46) u110 110),Z2058,Z2058⟩,⟨(R u121 Z2981 121),(R Z7577 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z453,(R Z4522 u109 109),Z453,Z453⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5444 u27 27) u91 91),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R Z2241 u111 111),Z6895,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3331,(R (R Z7737 u46 46) u110 110),Z3331,Z3331⟩⟩,⟨⟨(R u79 Z733 79),(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5532,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7141 u46 46) u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1039 53),(R (R (R Z5218 u27 27) u91 91) u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z1949 u46 46),(R Z5758 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 (R u115 Z2845 115) 117),(R (R Z7440 u46 46) u110 110),(R u117 (R u115 Z2845 115) 117),(R u117 (R u115 Z2845 115) 117)⟩⟩,⟨⟨Z281,Z4275,Z281,Z281⟩,⟨(R Z1205 u22 22),(R Z5360 u124 124),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u57 Z2100 57),Z6725,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3078 u64 64),Z7637,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4618,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1476,(R (R Z5462 u27 27) u91 91),Z1476,Z1476⟩,⟨Z2272,(R (R Z6988 u46 46) u110 110),Z2272,Z2272⟩,⟨Z3386,(R (R Z7787 u46 46) u110 110),Z3386,Z3386⟩⟩,⟨⟨(R u32 Z774 32),(R Z4824 u78 78),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1736,Z5552,Z1736,Z1736⟩,⟨(R Z2611 u113 113),(R (R Z7198 u46 46) u110 110),(R Z2611 u113 113),(R Z2611 u113 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3881,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1113 86),Z5259,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1982,(R Z5795 u109 109),Z1982,Z1982⟩,⟨(R u57 Z2921 57),Z7468,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4339 u27 27) u91 91) u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1290,Z5381,Z1290,Z1290⟩,⟨Z2166,(R Z6790 u111 111),Z2166,Z2166⟩,⟨(R Z3205 u110 110),(R (R Z7674 u46 46) u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u68 Z574 68),Z4686,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1512 32),(R (R Z5480 u27 27) u91 91),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z2320 u46 46),(R (R Z7049 u46 46) u110 110),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3456,(R Z7822 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z854 65),(R Z4859 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1790 u51 51),(R Z5574 u124 124),(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨Z2683,(R Z7282 u64 64),Z2683,Z2683⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4003 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1131,(R (R Z5289 u109 109) u124 124),Z1131,Z1131⟩,⟨(R Z2027 u111 111),Z5842,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 (R Z2945 u113 113) 121),Z7516,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4398,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1330,Z5407,Z1330,Z1330⟩,⟨Z2207,(R (R Z6844 u46 46) u110 110),Z2207,Z2207⟩,⟨(R Z3258 u111 111),(R Z7702 u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4785 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u79 Z1595 79),(R (R (R (R Z5503 u27 27) u91 91) u120 120) u124 124),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2461,(R (R Z7091 u46 46) u110 110),Z2461,Z2461⟩,⟨Z3517,(R (R (R Z7849 u46 46) u110 110) u111 111),Z3517,Z3517⟩⟩,⟨⟨Z917,(R (R (R Z4879 u78 78) u109 109) u120 120),Z917,Z917⟩,⟨(R u4 Z1834 4),(R Z5676 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2739 117),(R (R Z7358 u46 46) u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3828,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),Z5198,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1900 117),(R Z5725 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2787 117),Z7412,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4222 u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1175,Z5328,Z1175,Z1175⟩,⟨Z2067,(R Z6560 u111 111),Z2067,Z2067⟩,⟨(R u57 Z3002 57),(R (R Z7593 u46 46) u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z464,(R Z4542 u124 124),Z464,Z464⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5448 u27 27) u91 91),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2247,Z6934,Z2247,Z2247⟩,⟨Z3351,(R Z7756 u111 111),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z739 79),(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u65 Z1689 65),Z5536,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,(R Z7151 u64 64),Z2576,Z2576⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5223,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1962,(R (R Z5765 u109 109) u124 124),Z1962,Z1962⟩,⟨Z2865,Z7447,Z2865,Z2865⟩⟩,⟨⟨Z311,(R Z4302 u124 124),Z311,Z311⟩,⟨Z1235,(R Z5365 u109 109),Z1235,Z1235⟩,⟨(R u121 Z2119 121),Z6739,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7642 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4635 u109 109) u120 120),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1495,(R (R Z5466 u27 27) u91 91),Z1495,Z1495⟩,⟨Z2281,Z7001,Z2281,Z2281⟩,⟨Z3415,(R (R (R Z7793 u46 46) u64 64) u110 110),Z3415,Z3415⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4842 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1749,Z5557,Z1749,Z1749⟩,⟨(R u115 Z2656 115),(R (R Z7223 u46 46) u110 110),(R u115 Z2656 115),(R u115 Z2656 115)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3885,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1118 86),Z5266,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1998,(R (R Z5811 u120 120) u124 124),Z1998,Z1998⟩,⟨(R u57 Z2928 57),Z7477,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4344 u27 27) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1302,(R Z5387 u124 124),Z1302,Z1302⟩,⟨Z2178,Z6800,Z2178,Z2178⟩,⟨(R Z3209 u110 110),(R (R Z7683 u46 46) u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4718 u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u86 Z1531 86),(R (R (R (R Z5485 u27 27) u91 91) u109 109) u124 124),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2404,Z7068,Z2404,Z2404⟩,⟨Z3475,(R (R Z7833 u46 46) u110 110),Z3475,Z3475⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z4864 u78 78) u120 120),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1802,(R Z5584 u124 124),Z1802,Z1802⟩,⟨(R u53 Z2721 53),(R (R Z7291 u64 64) u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4025 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1143,Z5297,Z1143,Z1143⟩,⟨Z2032,(R Z5859 u120 120),Z2032,Z2032⟩,⟨(R u57 Z2949 57),(R (R Z7527 u46 46) u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4411 u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1337,(R (R Z5419 u27 27) u91 91),Z1337,Z1337⟩,⟨Z2217,(R Z6853 u111 111),Z2217,Z2217⟩,⟨(R Z3263 u111 111),(R (R Z7719 u46 46) u110 110),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z654,(R Z4790 u78 78),Z654,Z654⟩,⟨(R u32 Z1608 32),(R (R (R Z5507 u27 27) u91 91) u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7112,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3540⟩,⟨⟨Z944,(R Z4883 u78 78),Z944,Z944⟩,⟨(R u68 Z1848 68),Z5691,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2744 117),(R (R Z7373 u46 46) u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),(R (R Z5208 u27 27) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),(R Z5731 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2808 53),Z7425,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z228,Z4246,Z228,Z228⟩,⟨Z1180,(R Z5332 u109 109),Z1180,Z1180⟩,⟨(R Z2079 u120 120),(R Z6669 u64 64),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 (R u115 Z3039 115) 121),(R (R Z7608 u46 46) u110 110),(R u121 (R u115 Z3039 115) 121),(R u121 (R u115 Z3039 115) 121)⟩⟩,⟨⟨Z482,(R Z4574 u120 120),Z482,Z482⟩,⟨Z1464,(R (R Z5453 u27 27) u91 91),Z1464,Z1464⟩,⟨Z2258,Z6953,Z2258,Z2258⟩,⟨Z3357,(R (R (R Z7763 u46 46) u110 110) u111 111),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z748 79),(R Z4815 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u65 Z1703 65),Z5541,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2600,(R (R (R Z7167 u46 46) u110 110) u111 111),Z2600,Z2600⟩,Z3619⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3873,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5227 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1971 u110 110),(R Z5785 u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2881 u64 64),(R Z7452 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z330,(R (R Z4322 u27 27) u91 91),Z330,Z330⟩,⟨(R Z1256 u27 27),Z5372,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2136,(R Z6747 u64 64),Z2136,Z2136⟩,⟨Z3158,(R Z7649 u111 111),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z554 4),Z4649,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1499,(R (R Z5471 u27 27) u91 91),Z1499,Z1499⟩,⟨(R Z2292 u124 124),(R Z7021 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3424,(R Z7802 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z819 1),(R Z4847 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1761,(R (R Z5562 u109 109) u120 120),Z1761,Z1761⟩,⟨(R u115 (R Z2663 u113 113) 115),(R (R Z7244 u46 46) u110 110),(R u115 (R Z2663 u113 113) 115),(R u115 (R Z2663 u113 113) 115)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3984 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1122 86),Z5278,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2007,(R Z5815 u124 124),Z2007,Z2007⟩,⟨(R u121 Z2933 121),(R (R Z7484 u46 46) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4358 u27 27) u91 91) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1315,(R (R Z5394 u109 109) u124 124),Z1315,Z1315⟩,⟨(R Z2185 u110 110),Z6818,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z3232 u64 64),Z7688,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4769 u27 27) u78 78) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z5490 u27 27) u91 91) u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2412,Z7073,Z2412,Z2412⟩,⟨Z3491,(R (R (R Z7839 u46 46) u64 64) u110 110),Z3491,Z3491⟩⟩,⟨⟨Z894,(R (R Z4868 u78 78) u109 109),Z894,Z894⟩,⟨Z1813,Z5656,Z1813,Z1813⟩,⟨(R u53 Z2726 53),(R (R Z7303 u46 46) u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4037 u78 78) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1153,(R Z5310 u124 124),Z1153,Z1153⟩,⟨Z2042,Z6249,Z2042,Z2042⟩,⟨(R u57 Z2953 57),(R (R Z7557 u46 46) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4478,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1394,(R (R (R Z5423 u27 27) u91 91) u109 109),Z1394,Z1394⟩,⟨Z2225,(R (R Z6870 u46 46) u110 110),Z2225,Z2225⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7724 u111 111),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z660,(R (R Z4795 u78 78) u120 120),Z660,Z660⟩,⟨(R u32 Z1614 32),Z5523,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2498,(R (R Z7124 u46 46) u110 110),Z2498,Z2498⟩,Z3559⟩,⟨⟨Z970,(R (R Z4890 u78 78) u120 120),Z970,Z970⟩,⟨(R u68 Z1857 68),(R Z5703 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2751 117),(R (R (R Z7392 u46 46) u110 110) u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3840,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),(R (R Z5213 u27 27) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1937,(R Z5749 u120 120),Z1937,Z1937⟩,⟨(R u53 Z2821 53),(R Z7433 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z254 u22 22),Z4266,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u32 Z1191 32),Z5339,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2083,(R (R (R Z6700 u46 46) u64 64) u110 110),Z2083,Z2083⟩,⟨Z3072,(R (R (R Z7629 u46 46) u64 64) u110 110),Z3072,Z3072⟩⟩,⟨⟨(R Z492 u78 78),(R Z4606 u120 120),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1472,(R (R Z5457 u27 27) u91 91),Z1472,Z1472⟩,⟨Z2266,(R (R Z6978 u46 46) u110 110),Z2266,Z2266⟩,⟨Z3375,(R (R Z7772 u46 46) u110 110),Z3375,Z3375⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z4819 u78 78),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1726,(R Z5547 u120 120),Z1726,Z1726⟩,⟨(R Z2607 u113 113),(R Z7172 u64 64),(R Z2607 u113 113),(R Z2607 u113 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3877,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1105 86),Z5234,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z1975 u110 110),(R Z5790 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2916 57),(R Z7460 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4333 u27 27) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),Z5376,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2157 u46 46),Z6781,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7657 u111 111),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4666,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1504 32),(R (R Z5475 u27 27) u91 91),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2310,(R (R (R Z7033 u46 46) u64 64) u110 110),Z2310,Z2310⟩,⟨Z3430,(R (R (R Z7814 u46 46) u64 64) u110 110),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z840 65),(R Z4852 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z5568 u120 120),Z1765,Z1765⟩,⟨Z2678,(R Z7256 u64 64),Z2678,Z2678⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z3992 u27 27) u78 78) u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1126 86),Z5283,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2016,(R (R Z5833 u109 109) u120 120),Z2016,Z2016⟩,⟨(R u121 Z2938 121),(R (R Z7497 u46 46) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4366 u27 27) u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1322,Z5401,Z1322,Z1322⟩,⟨Z2189,Z6829,Z2189,Z2189⟩,⟨Z3237,(R Z7694 u111 111),Z3237,Z3237⟩⟩,⟨⟨Z608,(R (R Z4776 u78 78) u109 109),Z608,Z608⟩,⟨(R u32 Z1562 32),(R (R (R Z5495 u27 27) u91 91) u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2423 u15 15),(R Z7079 u111 111),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3498,(R (R Z7844 u46 46) u110 110),Z3498,Z3498⟩⟩,⟨⟨(R u86 Z903 86),(R (R Z4873 u78 78) u124 124),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1827 4),Z5661,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),(R (R Z7339 u46 46) u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4046 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1160,(R (R Z5317 u27 27) u91 91),Z1160,Z1160⟩,⟨Z2052,Z6377,Z2052,Z2052⟩,⟨(R u121 Z2977 121),(R (R Z7565 u64 64) u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4502 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1412 32),(R (R (R Z5428 u27 27) u91 91) u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2237 u111 111),(R (R Z6879 u46 46) u110 110),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3317,(R (R (R Z7729 u46 46) u64 64) u110 110),Z3317,Z3317⟩⟩,⟨⟨Z669,(R (R (R Z4801 u27 27) u78 78) u91 91),Z669,Z669⟩,⟨(R u32 Z1623 32),(R Z5528 u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R Z2502 u110 110) u111 111),Z7131,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3566⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4898 u78 78) u120 120) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),Z5708,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2755 53),(R Z7397 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30358 ok30358)
