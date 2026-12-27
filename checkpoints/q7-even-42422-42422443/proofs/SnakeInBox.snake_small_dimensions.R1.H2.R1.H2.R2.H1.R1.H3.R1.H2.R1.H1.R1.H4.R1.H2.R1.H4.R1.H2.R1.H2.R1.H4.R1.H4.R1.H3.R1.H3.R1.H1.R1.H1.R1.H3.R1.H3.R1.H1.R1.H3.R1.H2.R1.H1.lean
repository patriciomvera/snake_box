import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s36792 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227975) (lf 1153049060572987452) (lf 90117)) (node (lf 99517413499043) (lf 117659287601196) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182403) (lf 9372081013107238862932) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 7010555459613533536270) (lf 1892455) (lf 1892455))) (node (node (lf 1384601) (lf 3506545) (lf 1384601) (lf 1384601)) (node (lf 33538124849165) (lf 14227816532) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695823) (lf 1022420479438716948) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 1044956069761974292) (lf 7315497005) (lf 7315497005))) (node (node (lf 5570207763) (lf 15435874311) (lf 5570207763) (lf 5570207763)) (node (lf 12550824099) (lf 9371909846634584522782) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486623812) (lf 140749300326448) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 15571026104) (lf 8191291202118238208026) (lf 15571026104) (lf 15571026104))) (node (node (lf 86871821664394) (lf 8926216268) (lf 86871821664394) (lf 86871821664394)) (node (lf 9224227824150619963546) (lf 1144040757645852726) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16913244372) (lf 7674485122781442850828) (lf 16913244372) (lf 16913244372)) (node (lf 3178773) (lf 990899681972748336) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597573) (lf 3260753) (lf 990900782826569796) (lf 1597573)) (node (lf 10847144912192706764806) (lf 125356405981236) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 127008023060679) (lf 1144039658134208608) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243881) (lf 990896381156114446) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13624270987) (lf 3473789) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577741) (lf 15435874394) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609439695047) (lf 1022425977131155478) (lf 122609439695047) (lf 122609439695047)) (node (lf 2089199) (lf 990882088041611286) (lf 2089199) (lf 2089199))) (node (node (lf 10182981044251920580612) (lf 86870479077406) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103915996995733) (lf 7896044227642150830124) (lf 103915996995733) (lf 103915996995733)) (node (lf 1761367) (lf 1022425979681292348) (lf 1761367) (lf 1761367)) (node (lf 141304224653501) (lf 7010591500505180471332) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 17044242358287) (lf 117656670388310) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100906021037) (lf 963872581281824826) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701855) (lf 990893082486964236) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178785) (lf 8560289146082511536176) (lf 3178785) (lf 3178785)))) (node (node (node (lf 565253) (lf 3440987) (lf 1153040265822011472) (lf 565253)) (node (lf 11879653543) (lf 17046683702) (lf 11879653543) (lf 11879653543)) (node (lf 7047028805) (lf 1022418279878557708) (lf 7047028805) (lf 7047028805)) (node (lf 1007727) (lf 6789140490831622602772) (lf 1007727) (lf 1007727))) (node (node (lf 9961593089371192508422) (lf 11543830572) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12819243151) (lf 16912449648) (lf 12819243151) (lf 12819243151)) (node (lf 53331750412361) (lf 1022408385884373028) (lf 53331750412361) (lf 53331750412361)) (node (lf 974899) (lf 7674692293861860409366) (lf 974899) (lf 974899))) (node (node (lf 118208171548823) (lf 963869285229969460) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424633159703) (lf 9298086853637220974644) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976631495) (lf 1022435875822960708) (lf 122609976631495) (lf 122609976631495)) (node (lf 140203773386943) (lf 140752253648932) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122608365592719) (lf 139646433230855) (lf 122608365592719) (lf 122608365592719)) (node (lf 69823216672799) (lf 9372080998813587701818) (lf 69823216672799) (lf 69823216672799)) (node (lf 122609909481630) (lf 1153043559793541132) (lf 122609909481630) (lf 122609909481630)) (node (lf 3457325) (lf 990906279579484216) (lf 3457325) (lf 3457325)))) (node (node (node (lf 598033) (lf 3539301) (lf 598033) (lf 598033)) (node (lf 11611234467) (lf 786508) (lf 11611234467) (lf 11611234467)) (node (lf 5302231115) (lf 1022413881966198798) (lf 5302231115) (lf 5302231115)) (node (lf 1859787) (lf 7010609506107596963860) (lf 1859787) (lf 1859787))) (node (node (lf 139277) (lf 14228168788) (lf 139277) (lf 139277)) (node (lf 7583703057) (lf 8412553054010376405022) (lf 7583703057) (lf 7583703057)) (node (lf 14027391120) (lf 1022424878693253158) (lf 14027391120) (lf 14027391120)) (node (lf 7852564533) (lf 140752253534230) (lf 7852564533) (lf 7852564533))) (node (node (lf 5973155865) (lf 126452763508790) (lf 5973155865) (lf 5973155865)) (node (lf 101716906541208) (lf 1144013269855240244) (lf 101716906541208) (lf 101716906541208)) (node (lf 12691792317210438467608) (lf 140751447810128) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3211529) (lf 7674674293757002055728) (lf 3211529) (lf 3211529))) (node (node (lf 11208532131) (lf 113260301500446) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 963883577471844430) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 1153003977508569102) (lf 1859747) (lf 1859747)) (node (lf 3522875) (lf 990899682778054716) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286727) (lf 3375437) (lf 7969930293024530235454) (lf 286727)) (node (lf 125905692598437) (lf 126455380754476) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276495052932) (lf 117655261151318) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108203214782563847118798886) (lf 1153018271159943182) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1138699) (lf 3424627) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307602444) (lf 14227996756) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232238784527) (lf 1022431474555158548) (lf 52232238784527) (lf 52232238784527)) (node (lf 138554371768492) (lf 1153049057888632852) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 12013707411) (lf 16912449541) (lf 12013707411) (lf 12013707411)) (node (lf 33538661834773) (lf 1144001175227154462) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311307530437) (lf 1022420481854636088) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007707) (lf 1044956070164627482) (lf 1007707) (lf 1007707))) (node (node (lf 837756402512576650) (lf 8926396492) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4094124085) (lf 102260621803578) (lf 4094124085) (lf 4094124085)) (node (lf 16913244372) (lf 7010438364923710062604) (lf 16913244372) (lf 16913244372)) (node (lf 3293461) (lf 7969885249331675054128) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597575) (lf 3473749) (lf 8560226106682844512324) (lf 1597575)) (node (lf 1384489) (lf 139650057355316) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 1144052852273938528) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282160193960214593576) (lf 8560226076996030562318) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 15301640288) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122609439662223) (lf 1044959918186889238) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129454063665) (lf 6936768487716607623190) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117110136316053) (lf 94566926090284) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973625493) (lf 1144008871808434220) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775720983) (lf 1022439173821022268) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153060609606910140) (lf 8560118002699601379364) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 52231030431771) (lf 117656670568534) (lf 52231030431771) (lf 52231030431771)) (node (lf 138551150198956) (lf 102261024571450) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825364451407) (lf 7674692288364302270476) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326241) (lf 7674692312553558081592) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1613957) (lf 3162463) (lf 1153043564356943952) (lf 1613957)) (node (lf 12416524453) (lf 117660227125306) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 1022425976460066828) (lf 13490512069) (lf 13490512069)) (node (lf 811051) (lf 1153011674492731412) (lf 811051) (lf 811051))) (node (node (lf 113810124972175) (lf 442375) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819161231) (lf 7822194193255813709854) (lf 12819161231) (lf 12819161231)) (node (lf 62128917192781) (lf 1022421580024102948) (lf 62128917192781) (lf 62128917192781)) (node (lf 111830139851395718072385586) (lf 7231979443291280621590) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 963853893275631750) (lf 1026919680147488820) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104703966975552176150) (lf 9298122882434240004148) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 999917878962176198) (lf 140752723673156) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 9445881521099197104318) (lf 8560081975002093977638) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 999903581552459918) (lf 125353251962980) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325151) (lf 1144027563506122828) (lf 17114325151) (lf 17114325151)) (node (lf 53332690018385) (lf 8191020979543525720078) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522869) (lf 990910677626060856) (lf 3522869) (lf 3522869)))) (node (node (node (lf 79791760605869320014184452) (lf 3211625) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1532075) (lf 16912449612) (lf 1532075) (lf 1532075)) (node (lf 5302214667) (lf 1022425976594284558) (lf 5302214667) (lf 5302214667)) (node (lf 1663147) (lf 1153024868632461332) (lf 1663147) (lf 1663147))) (node (node (lf 663569) (lf 14362001415) (lf 663569) (lf 663569)) (node (lf 97318323159184) (lf 86867459014686) (lf 97318323159184) (lf 97318323159184)) (node (lf 6107619411) (lf 124809335062566) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 1153012774407028762) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416393365) (lf 102263507484730) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550665770) (lf 113257214492726) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311441764505) (lf 1022439175700070488) (lf 119311441764505) (lf 119311441764505)) (node (lf 3326217) (lf 1153022671488221232) (lf 3326217) (lf 3326217))) (node (node (lf 12013887651) (lf 10603986974) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 1144027563506221134) (lf 14161584323) (lf 14161584323)) (node (lf 64328477483045) (lf 7231817309306648477710) (lf 64328477483045) (lf 64328477483045)) (node (lf 3408193) (lf 1153030368875036732) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548875) (lf 3359055) (lf 1153035866567475262) (lf 548875)) (node (lf 8412526037914533249156) (lf 12080037940) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687899719) (lf 1144031961552912470) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071984270166999238) (lf 8560117990604973473806) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 5033271307) (lf 3309943) (lf 5033271307) (lf 5033271307)) (node (lf 103915460059301) (lf 14362083414) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644899552838074382) (lf 1044959918052671508) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211023) (lf 7231817313704694988822) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161207443) (lf 17046683653) (lf 14161207443) (lf 14161207443)) (node (lf 33538661720085) (lf 8486529181489698734110) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510599237781) (lf 1022431476971077688) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056379) (lf 1153049058291286042) (lf 2056379) (lf 2056379))) (node (node (lf 4228112411) (lf 113258758144078) (lf 4228112411) (lf 4228112411)) (node (lf 68723570860077) (lf 927843783860142138) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690034767) (lf 7674638245168773726220) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227927) (lf 1153030368069730352) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 3178841) (lf 1153043563551637572) (lf 1335443)) (node (lf 7046766631) (lf 14227767350) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489704943750) (lf 127558583541864) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241481) (lf 999920073085534222) (lf 15638241481) (lf 15638241481))) (node (node (lf 95117487743115) (lf 3506559) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709974640019669132) (lf 17046683744) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8191291231262545068174) (lf 1022420479841370138) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488510795824) (lf 1153018271696814102) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 954862087049461892) (lf 1026915281966759980) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 828761849185206420) (lf 9371981911925203976236) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 103367511432038939215151174) (lf 1022424880303865918) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884496544902529118) (lf 1153024869706203172) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 105014032031895) (lf 125353386082394) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228341791) (lf 1026922976333529146) (lf 4228341791) (lf 4228341791)) (node (lf 69825364418591) (lf 7674701295563557027852) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260709) (lf 990896383974686776) (lf 3260709) (lf 3260709)))) (node (node (node (lf 319495) (lf 3473761) (lf 1153043564893814872) (lf 319495)) (node (lf 15637881001) (lf 126456320278586) (lf 15637881001) (lf 15637881001)) (node (lf 14027399365) (lf 1022439170599796748) (lf 14027399365) (lf 14027399365)) (node (lf 1941731) (lf 990888684977258516) (lf 1941731) (lf 1941731))) (node (node (lf 13892706443) (lf 622597) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176731369614) (lf 9297969747952281223198) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 101553901283135817486237712) (lf 1022435873675477028) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859795) (lf 8560145016600784257046) (lf 1859795) (lf 1859795))) (node (node (lf 204823) (lf 1144013270325116980) (lf 204823) (lf 204823)) (node (lf 3825655861) (lf 1035926877187604532) (lf 3825655861) (lf 3825655861)) (node (lf 999917328870719638) (lf 1022439174492110918) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162371) (lf 8560118003799113007142) (lf 3162371) (lf 3162371))) (node (node (lf 253969) (lf 1144039658738401380) (lf 253969) (lf 253969)) (node (lf 516157) (lf 125351037239372) (lf 516157) (lf 516157)) (node (lf 1585320401457315920) (lf 6789077437138304417806) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178809) (lf 140752253812792) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1646727) (lf 3391851) (lf 1646727) (lf 1646727)) (node (lf 1417261) (lf 13825163342) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 1044959917650018318) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389533805) (lf 7305793440084505690132) (lf 8389533805) (lf 8389533805))) (node (node (lf 14026940559) (lf 737287) (lf 14026940559) (lf 14026940559)) (node (lf 3557187619) (lf 8486430102297896402974) (lf 3557187619) (lf 3557187619)) (node (lf 14295916691) (lf 1022420481317765168) (lf 14295916691) (lf 14295916691)) (node (lf 13798732086115580952630) (lf 7674674281662374150170) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 50031738740763) (lf 102263507599418) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124557991190806554) (lf 117655261069366) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564368537) (lf 127558584336488) (lf 14564368537) (lf 14564368537)) (node (lf 3260685) (lf 8191201142220318539824) (lf 3260685) (lf 3260685))) (node (node (lf 55528357437477) (lf 138549069316126) (lf 55528357437477) (lf 55528357437477)) (node (lf 1613893) (lf 1035941171509903438) (lf 1613893) (lf 1613893)) (node (lf 107598382910851810972958756) (lf 8559982882616152113166) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3490115) (lf 8560226102284798001212) (lf 3490115) (lf 3490115))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 999920076306759742) (lf 77978150488493595035746308)) (node (lf 30239321546787) (lf 116560312827956) (lf 30239321546787) (lf 30239321546787)) (node (lf 98531217821732469624815622) (lf 1144040757645852762) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 990895281644470286) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 3375485) (lf 10403029131) (lf 10403029131)) (node (lf 97318390243469) (lf 138552827412566) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967751) (lf 1022408384944848918) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718439) (lf 8559982887014198624278) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220629) (lf 837756396002066437) (lf 1220629) (lf 1220629)) (node (lf 103916265447603) (lf 1144001175227334686) (lf 103916265447603) (lf 103916265447603)) (node (lf 990910679573217428) (lf 1044959920468590648) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1711436586065756220) (lf 7674638258362913259556) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 6375596055) (lf 116557293027412) (lf 6375596055) (lf 6375596055)) (node (lf 68723570810925) (lf 9371873833230728282170) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701911) (lf 6936804511016068513804) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162395) (lf 1153040263674527792) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1089541) (lf 3293529) (lf 140752253927494) (lf 1089541)) (node (lf 3825606697) (lf 15301640246) (lf 3825606697) (lf 3825606697)) (node (lf 5973286983) (lf 1022401787203895308) (lf 5973286983) (lf 5973286983)) (node (lf 893027) (lf 5682272796012252938260) (lf 893027) (lf 893027))) (node (node (lf 94567664820356) (lf 10603446279) (lf 94567664820356) (lf 94567664820356)) (node (lf 11879669903) (lf 139653278580836) (lf 11879669903) (lf 11879669903)) (node (lf 8781650092016033906830) (lf 1022435873004388378) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958547) (lf 990893083158052886) (lf 958547) (lf 958547))) (node (node (lf 47832447049751) (lf 98965106638900) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638441930791) (lf 98962489573428) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441748119) (lf 1044959920871243838) (lf 119311441748119) (lf 119311441748119)) (node (lf 115457101795695841518534718) (lf 990906278237306916) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 122608365592731) (lf 126452897726560) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341855) (lf 1026922977138868282) (lf 8523341855) (lf 8523341855)) (node (lf 122609976598687) (lf 990910674673270796) (lf 122609976598687) (lf 122609976598687)) (node (lf 3227943) (lf 7674728341350577111096) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1368199) (lf 3391845) (lf 1153049062854688862) (lf 1368199)) (node (lf 3959791659) (lf 13825065036) (lf 3959791659) (lf 3959791659)) (node (lf 15638077641) (lf 1022399588314824718) (lf 15638077641) (lf 15638077641)) (node (lf 1958115) (lf 7231952420594004721684) (lf 1958115) (lf 1958115))) (node (node (lf 1140973581) (lf 13825064965) (lf 1140973581) (lf 1140973581)) (node (lf 3288703017) (lf 7600896314765679738910) (lf 3288703017) (lf 3288703017)) (node (lf 114912791167120) (lf 1022413883576811558) (lf 114912791167120) (lf 114912791167120)) (node (lf 8389566565) (lf 990906277297782806) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410069) (lf 116557158711350) (lf 3825410069) (lf 3825410069)) (node (lf 3825639465) (lf 9371972909123995729972) (lf 3825639465) (lf 3825639465)) (node (lf 53332287348761) (lf 120960238510160) (lf 53332287348761) (lf 53332287348761)) (node (lf 3514795) (lf 990906278371524646) (lf 3514795) (lf 3514795))) (node (node (lf 794641) (lf 98966650126366) (lf 794641) (lf 794641)) (node (lf 499761) (lf 139646433361996) (lf 499761) (lf 499761)) (node (lf 811075) (lf 7305586271203111387150) (lf 811075) (lf 811075)) (node (lf 3391803) (lf 990896384243122236) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646725) (lf 3408241) (lf 1646725) (lf 1646725)) (node (lf 33538124898317) (lf 13825343566) (lf 33538124898317) (lf 33538124898317)) (node (lf 100344827885064449117683724) (lf 1022407285298987028) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315693645) (lf 8191291198819703324692) (lf 7315693645) (lf 7315693645))) (node (node (lf 936845489248256140) (lf 1106016) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3959840787) (lf 9298113863140357341214) (lf 3959840787) (lf 3959840787)) (node (lf 1744981) (lf 1022435874480783408) (lf 1744981) (lf 1744981)) (node (lf 15638143161) (lf 1153024869035114522) (lf 15638143161) (lf 15638143161))) (node (node (lf 10404368998033136959498) (lf 1135009369605242938) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 103916399648923) (lf 7516979254) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696389844703002650) (lf 140752723886174) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211535) (lf 8191210149419573297200) (lf 3211535) (lf 3211535))) (node (node (lf 88255274378863047984037892) (lf 102266124582956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 116555749474388) (lf 55531042086981) (lf 55531042086981)) (node (lf 1062977070778040516) (lf 8191093037137563779086) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3260741) (lf 1153040264479834172) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 7674728344649111994430) (lf 155653)) (node (lf 125905692565667) (lf 11543461932) (lf 125905692565667) (lf 125905692565667)) (node (lf 954873085387358340) (lf 117654187360342) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 65427989127239) (lf 7674638246268285353998) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1646745) (lf 3539313) (lf 1646745) (lf 1646745)) (node (lf 90671650296583557193433100) (lf 14227865684) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 52232238784583) (lf 1022421578950361108) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980484325) (lf 140752253517844) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812127763) (lf 15436144742) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 86867861782558) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486623764) (lf 140752723509296) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 140753059381432) (lf 8560226083593100328986) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 102265185853586) (lf 8926265420) (lf 102265185853586) (lf 102265185853586)) (node (lf 9224218816401005428890) (lf 138546787516470) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810644) (lf 6051198665889813790732) (lf 1810644) (lf 1810644)) (node (lf 3195157) (lf 8560172052492199690288) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1138823) (lf 3342673) (lf 8560181070686570725444) (lf 1138823)) (node (lf 15503532199) (lf 126455917625396) (lf 15503532199) (lf 15503532199)) (node (lf 118211393151171) (lf 1144040757645852768) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454227529) (lf 8191210130727875624974) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11476885643) (lf 3506557) (lf 11476885643) (lf 11476885643)) (node (lf 103915460010125) (lf 917594) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813078204559) (lf 1022431474689376278) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958095) (lf 8560027923010472411158) (lf 1958095) (lf 1958095))) (node (node (lf 83418980840614172431630340) (lf 810742499852582956) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 837764095133827116) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106587207) (lf 1022431477239513148) (lf 48934106587207) (lf 48934106587207)) (node (lf 141304224522429) (lf 7231952429390097743908) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 34636696870935) (lf 117656670437462) (lf 34636696870935) (lf 34636696870935)) (node (lf 139100905971885) (lf 963872582355566650) (lf 139100905971885) (lf 139100905971885)) (node (lf 52232909938767) (lf 8191183108030599725068) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211553) (lf 1153043562209460272) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1155205) (lf 3473755) (lf 999920077514719312) (lf 1155205)) (node (lf 12416524455) (lf 12482871354) (lf 12416524455) (lf 12416524455)) (node (lf 5973352521) (lf 1022420478901846028) (lf 5973352521) (lf 5973352521)) (node (lf 909387) (lf 7010501419716539875348) (lf 909387) (lf 909387))) (node (node (lf 9961593097067841052678) (lf 12080685108) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 16040583345) (lf 17046683760) (lf 16040583345) (lf 16040583345)) (node (lf 62127843434569) (lf 1022413883442593828) (lf 62127843434569) (lf 62127843434569)) (node (lf 811091) (lf 990895282181341206) (lf 811091) (lf 811091))) (node (node (lf 118208171532435) (lf 98964972716084) (lf 118208171532435) (lf 118208171532435)) (node (lf 93694038668630720082395158) (lf 9371873829932193398836) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122609976631447) (lf 124809335308356) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153061709118554334) (lf 1153043561404153892) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 855771350710796430) (lf 139647037456480) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819325087) (lf 113256140750924) (lf 12819325087) (lf 12819325087)) (node (lf 139652943757470) (lf 5534689832924518449166) (lf 139652943757470) (lf 139652943757470)) (node (lf 3309873) (lf 8191291218610912624696) (lf 3309873) (lf 3309873)))) (node (node (node (lf 335897) (lf 3408231) (lf 335897) (lf 335897)) (node (lf 12550774955) (lf 15301640268) (lf 12550774955) (lf 12550774955)) (node (lf 6107537483) (lf 1022418280012775438) (lf 6107537483) (lf 6107537483)) (node (lf 1859755) (lf 7674692292762348781588) (lf 1859755) (lf 1859755))) (node (node (lf 3288473613) (lf 14228185172) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914660876304) (lf 837756399626174494) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1728595) (lf 1022425978204897318) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 8560289131788860375062) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893333) (lf 8926396470) (lf 10268893333) (lf 10268893333)) (node (lf 1531963) (lf 9372080995515052818484) (lf 1531963) (lf 1531963)) (node (lf 12691792317210304249880) (lf 140752723771472) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227913) (lf 990893084902883376) (lf 3227913) (lf 3227913))) (node (node (lf 12013838499) (lf 116558836432926) (lf 12013838499) (lf 12013838499)) (node (lf 97322144410151951708749891) (lf 9371909873022863589454) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1876069) (lf 6493947546356924235790) (lf 1876069) (lf 1876069)) (node (lf 3309885) (lf 1153029269363392572) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 548871) (lf 3391821) (lf 990906279982137406) (lf 548871)) (node (lf 125906229502117) (lf 11543642156) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276696404100) (lf 1144031961552781398) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 108203214782563297027211302) (lf 7674674275065304383502) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1006739467) (lf 3506547) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292645) (lf 138552693194836) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232104501263) (lf 1022435872601735188) (lf 52232104501263) (lf 52232104501263)) (node (lf 1957999) (lf 6493947550754970746902) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 16912523388) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286629) (lf 86868935573534) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311307530389) (lf 1022421581366280248) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007675) (lf 140752253567002) (lf 1007675) (lf 1007675))) (node (node (lf 1302559) (lf 963883578881130574) (lf 1302559) (lf 1302559)) (node (lf 4094124077) (lf 102261024456762) (lf 4094124077) (lf 4094124077)) (node (lf 16913244372) (lf 8191093036038052151308) (lf 16913244372) (lf 16913244372)) (node (lf 3326229) (lf 990900781484392496) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204363) (lf 3490133) (lf 1153035866970128452) (lf 1204363)) (node (lf 2751782949) (lf 12482723894) (lf 2751782949) (lf 2751782949)) (node (lf 8486430125394151096454) (lf 9371981942711529554020) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257893) (lf 1153035863346249742) (lf 15638257893) (lf 15638257893))) (node (node (lf 9887652990688889487364) (lf 3408255) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488486564) (lf 15435874400) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405532684431) (lf 1022407285701640218) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488510992464) (lf 7010555464011580047382) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 810731505810817156) (lf 954857687928700972) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996881045) (lf 1135001672419639340) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254343) (lf 1044959920737026108) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153060609606779068) (lf 7010609514903689986084) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 52228882882575) (lf 8926265434) (lf 52228882882575) (lf 52228882882575)) (node (lf 138551150149804) (lf 102262098313274) (lf 138551150149804) (lf 138551150149804)) (node (lf 52232909873183) (lf 990895281510252556) (lf 52232909873183) (lf 52232909873183)) (node (lf 3178789) (lf 8191201146618365050936) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1153049061915164752) (lf 1105927)) (node (lf 15637749925) (lf 12482986042) (lf 15637749925) (lf 15637749925)) (node (lf 14027399367) (lf 1022431474018287628) (lf 14027399367) (lf 14027399367)) (node (lf 614443) (lf 6789194534027151147028) (lf 614443) (lf 614443))) (node (node (lf 13892722831) (lf 1105974) (lf 13892722831) (lf 13892722831)) (node (lf 855780697633505422) (lf 9297933719155262193694) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62128917192777) (lf 1022424878559035428) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056419) (lf 7674701301061115166742) (lf 2056419) (lf 2056419))) (node (node (lf 963857191877664902) (lf 1035926879402246196) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 93696104730989123407757334) (lf 9371909858729212428340) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 999917878962176150) (lf 1022431477910601798) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1148555359906676926) (lf 1153018272770555942) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 999903581552427150) (lf 125351842578439) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139650796044446) (lf 6443188300) (lf 139650796044446) (lf 139650796044446)) (node (lf 6510338137) (lf 5682272792713718054926) (lf 6510338137) (lf 6510338137)) (node (lf 3359031) (lf 8191327247407931654200) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1187975) (lf 3260777) (lf 1187975) (lf 1187975)) (node (lf 1400971) (lf 17046683724) (lf 1400971) (lf 1400971)) (node (lf 13893198019) (lf 1022431474152505358) (lf 13893198019) (lf 13893198019)) (node (lf 9224444023323630321834) (lf 7674701299961603538964) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5436219409) (lf 14362402902) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 86867861667870) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 1044959919260631078) (lf 6107586579) (lf 6107586579)) (node (lf 7986798679) (lf 990888685379911706) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563877013) (lf 927843786745823290) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665754) (lf 1144027563506122806) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384969) (lf 1044959922616074328) (lf 14564384969) (lf 14564384969)) (node (lf 3178765) (lf 7010609521500759752752) (lf 3178765) (lf 3178765))) (node (node (lf 8338730055520019054755) (lf 125354929586206) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 1026933971449806926) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 7674539167076483022862) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522881) (lf 7969930291925018607676) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286739) (lf 3408207) (lf 990910678028714046) (lf 286739)) (node (lf 8412526040113556504708) (lf 102266661453876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687948871) (lf 7516979290) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071984270166999206) (lf 1153022669206519822) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1812062219) (lf 3449251) (lf 1812062219) (lf 1812062219)) (node (lf 95119232770189) (lf 125358687682646) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300615) (lf 140752723279892) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523735143) (lf 7674539171474529533974) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013756563) (lf 17046741118) (lf 12013756563) (lf 12013756563)) (node (lf 64325524299797) (lf 9371972897029367824414) (lf 64325524299797) (lf 64325524299797)) (node (lf 119311307415701) (lf 1022435875017654328) (lf 119311307415701) (lf 119311307415701)) (node (lf 2072701) (lf 7674593222366639472676) (lf 2072701) (lf 2072701))) (node (node (lf 6375596059) (lf 113258624057422) (lf 6375596059) (lf 6375596059)) (node (lf 4094074925) (lf 927843784262795322) (lf 4094074925) (lf 4094074925)) (node (lf 69825498701915) (lf 7969786150348663422988) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277079) (lf 990906279042613296) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3211609) (lf 8560226107782356140102) (lf 1597587)) (node (lf 3288670245) (lf 14362001462) (lf 3288670245) (lf 3288670245)) (node (lf 1646665) (lf 1022395190134030348) (lf 1646665) (lf 1646665)) (node (lf 15638241449) (lf 140752253468686) (lf 15638241449) (lf 15638241449))) (node (node (lf 774698310208405636) (lf 3539327) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488437388) (lf 126459138850916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781587041621250719886) (lf 1022424877887946778) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488242360368) (lf 6936804516513626652694) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 954862087250813060) (lf 1035922481221517356) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 846776247694688404) (lf 837768493180338228) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 103367511432038939215151126) (lf 1022431477373730878) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544902529086) (lf 990896382632509476) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 122606218076311) (lf 8926396506) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341883) (lf 102262098362426) (lf 8523341883) (lf 8523341883)) (node (lf 69825364353055) (lf 1153025967607234572) (lf 69825364353055) (lf 69825364353055)) (node (lf 3309861) (lf 8191210153817619808312) (lf 3309861) (lf 3309861)))) (node (node (node (lf 581639) (lf 3490145) (lf 1044957174105440350) (lf 581639)) (node (lf 8560118009301034123428) (lf 12483166266) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564270277) (lf 1044959917515800588) (lf 14564270277) (lf 14564270277)) (node (lf 2056429) (lf 8191147083631627206676) (lf 2056429) (lf 2056429))) (node (node (lf 13892837519) (lf 1089612) (lf 13892837519) (lf 13892837519)) (node (lf 1071961176731336846) (lf 86868935229470) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 101553901350691461298454544) (lf 124809335046180) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859763) (lf 7674737329858134196246) (lf 1859763) (lf 1859763))) (node (node (lf 3825410071) (lf 102263507337270) (lf 3825410071) (lf 3825410071)) (node (lf 31339772813353) (lf 98963563479092) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 1044959921408114758) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 990895283255083046) (lf 3227907) (lf 3227907))) (node (node (lf 6509813777) (lf 126452763590758) (lf 6509813777) (lf 6509813777)) (node (lf 516153) (lf 7516979276) (lf 516153) (lf 516153)) (node (lf 1859683) (lf 6936651389728249266190) (lf 1859683) (lf 1859683)) (node (lf 3277113) (lf 8560289150480558047288) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1187973) (lf 3457387) (lf 1187973) (lf 1187973)) (node (lf 26941055131661) (lf 13825212494) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 140752723230734) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194637) (lf 7674728321559367811092) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879456909) (lf 1106010) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 927828392173748254) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 1022421580829409328) (lf 14430134467) (lf 14430134467)) (node (lf 17248887001) (lf 1153022670011826202) (lf 17248887001) (lf 17248887001))) (node (node (lf 50031738707987) (lf 102263507648570) (lf 50031738707987) (lf 50031738707987)) (node (lf 105016045559987) (lf 1144031961552699446) (lf 105016045559987) (lf 105016045559987)) (node (lf 977398781112287384) (lf 17181728988) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3293453) (lf 1153024870511509552) (lf 3293453) (lf 3293453))) (node (node (lf 55528894308389) (lf 139648580960286) (lf 55528894308389) (lf 55528894308389)) (node (lf 55530505150531) (lf 9371981930616901648462) (lf 55530505150531) (lf 55530505150531)) (node (lf 107598678076771388835266596) (lf 1153006176531857422) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178821) (lf 1153035866433257532) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 140752253861950) (lf 1138821)) (node (lf 10846928731713944436742) (lf 117659824472116) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 98531217821735768226848774) (lf 138546787516506) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243941) (lf 8191201123528620867598) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11476770955) (lf 3391869) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577765) (lf 139652339056726) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858267791) (lf 1022418280549646358) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 1153006177068728342) (lf 16040911055) (lf 16040911055))) (node (node (lf 46732801122323) (lf 837756396002066439) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716973740197) (lf 6862999537914772619308) (lf 101716973740197) (lf 101716973740197)) (node (lf 972894631594852500) (lf 140752723574840) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1711436586065690684) (lf 990888686051000356) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 4228112399) (lf 116557158940756) (lf 4228112399) (lf 4228112399)) (node (lf 11658900734477227950124) (lf 954865383100809274) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 53332690001951) (lf 7010591487311040937996) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195163) (lf 999920075367235632) (lf 3195163) (lf 3195163)))) (node (node (node (lf 106501) (lf 3342681) (lf 1153043563685855302) (lf 106501)) (node (lf 7046832169) (lf 15435874358) (lf 7046832169) (lf 7046832169)) (node (lf 7047028807) (lf 1022407284762116108) (lf 7047028807) (lf 7047028807)) (node (lf 893003) (lf 6789077440436839301140) (lf 893003) (lf 893003))) (node (node (lf 1171471) (lf 10604306462) (lf 1171471) (lf 1171471)) (node (lf 12819243175) (lf 15435956326) (lf 12819243175) (lf 12819243175)) (node (lf 1712209) (lf 124809334964250) (lf 1712209) (lf 1712209)) (node (lf 958515) (lf 8191183113528157863958) (lf 958515) (lf 958515))) (node (node (lf 84022336846697872777953286) (lf 837768495663366196) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638441930775) (lf 98963563315252) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110881991) (lf 140752723623998) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304358887647) (lf 8560226089090658467876) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 105014031999119) (lf 8926396512) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576148511) (lf 9371972912422530613306) (lf 34638576148511) (lf 34638576148511)) (node (lf 140202699579551) (lf 999920072951316492) (lf 140202699579551) (lf 140202699579551)) (node (lf 3309863) (lf 990900782021263416) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1630343) (lf 3424613) (lf 1630343) (lf 1630343)) (node (lf 3959775267) (lf 14227767372) (lf 3959775267) (lf 3959775267)) (node (lf 15638143177) (lf 1022401787338113038) (lf 15638143177) (lf 15638143177)) (node (lf 2056431) (lf 7674674278363839266836) (lf 2056431) (lf 2056431))) (node (node (lf 139279) (lf 13825515598) (lf 139279) (lf 139279)) (node (lf 3288702993) (lf 7822257243650597011486) (lf 3288702993) (lf 3288702993)) (node (lf 114912791167120) (lf 1022418281623388198) (lf 114912791167120) (lf 114912791167120)) (node (lf 8389566549) (lf 8191291199919214952470) (lf 8389566549) (lf 8389566549))) (node (node (lf 5972893717) (lf 117656670355510) (lf 5972893717) (lf 5972893717)) (node (lf 11511025036863824265240) (lf 9298194940028278063156) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287332425) (lf 124809335406672) (lf 53332287332425) (lf 53332287332425)) (node (lf 3547567) (lf 140752253665318) (lf 3547567) (lf 3547567))) (node (node (lf 1297089471254298640) (lf 10603642910) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 466993) (lf 954876378217087054) (lf 466993) (lf 466993)) (node (lf 1876195) (lf 7674521152677973508110) (lf 1876195) (lf 1876195)) (node (lf 3440955) (lf 8191210156016643063868) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1253521) (lf 3441009) (lf 1253521) (lf 1253521)) (node (lf 33538393350181) (lf 138552290541646) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124497688531386380) (lf 1022408384810631188) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315693613) (lf 8560226080294565445652) (lf 7315693613) (lf 7315693613))) (node (node (lf 1204243) (lf 15301910628) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 963857187716382750) (lf 12550840499) (lf 12550840499)) (node (lf 48933972369429) (lf 124809335144496) (lf 48933972369429) (lf 48933972369429)) (node (lf 17181769944) (lf 7674701303260138422298) (lf 17181769944) (lf 17181769944))) (node (node (lf 102815008776339) (lf 1144016568994218042) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276699) (lf 139646433230902) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696389844702937114) (lf 140753058463843) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3244303) (lf 8560145030894435418160) (lf 3244303) (lf 3244303))) (node (node (lf 88255274414891845003001860) (lf 11543347244) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926090784102505085681668) (lf 116555749523540) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1062977070778040484) (lf 8560027918612425900046) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3342661) (lf 1044956072446328892) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90119) (lf 3293511) (lf 7674737351848366751806) (lf 90119)) (node (lf 125906229436579) (lf 11543511084) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026930679425286276) (lf 117655261102166) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273252903) (lf 7969786151448175050766) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1646761) (lf 3359091) (lf 1646761) (lf 1646761)) (node (lf 90673421238059478307651620) (lf 125358553464916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523106831) (lf 1022424877485293588) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906676909) (lf 8560289130689348747284) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 1089648) (lf 10134659219) (lf 10134659219)) (node (lf 837768498751226002) (lf 86868935524382) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12544308434414017740820) (lf 140749300523056) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1024123) (lf 1153035864151556122) (lf 1024123) (lf 1024123))) (node (node (lf 102265185853578) (lf 9060483148) (lf 102265185853578) (lf 102265185853578)) (node (lf 9224227823600260169882) (lf 139646433361974) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16913244372) (lf 8191020978444014092300) (lf 16913244372) (lf 16913244372)) (node (lf 3227925) (lf 1153029268558086192) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204359) (lf 3375445) (lf 1153030369411907652) (lf 1204359)) (node (lf 15503515811) (lf 12080513076) (lf 15503515811) (lf 15503515811)) (node (lf 127008023044291) (lf 138546787516512) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454227497) (lf 1153030365788028942) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13624369291) (lf 3539325) (lf 13624369291) (lf 13624369291)) (node (lf 130304812884133) (lf 16912449626) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609439694991) (lf 1022435872735952918) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129856913489) (lf 7305658333195195957270) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10182981059645284720644) (lf 94566925910060) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 103916265447589) (lf 9297996777246626889772) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775721031) (lf 1022435875286089788) (lf 52232775721031) (lf 52232775721031)) (node (lf 139104127525053) (lf 7674674287159932289060) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 52228882915351) (lf 117656804655190) (lf 52228882915351) (lf 52228882915351)) (node (lf 103916332548268) (lf 9298122885732774887482) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825364451415) (lf 8560117989505461846028) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244321) (lf 1153049059767681072) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1220741) (lf 3490139) (lf 1044956073788506192) (lf 1220741)) (node (lf 15637749927) (lf 113262180548666) (lf 15637749927) (lf 15637749927)) (node (lf 7047094345) (lf 1022421578413490188) (lf 7047094345) (lf 7047094345)) (node (lf 909355) (lf 7231862348601457147924) (lf 909355) (lf 909355))) (node (node (lf 9731956875) (lf 12080701492) (lf 9731956875) (lf 9731956875)) (node (lf 16040468623) (lf 139654889193596) (lf 16040468623) (lf 16040468623)) (node (lf 62128917192783) (lf 1022418281489170468) (lf 62128917192783) (lf 62128917192783)) (node (lf 811059) (lf 8191201127926667378710) (lf 811059) (lf 811059))) (node (node (lf 711652314142883974) (lf 98964972765236) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 93696104730989123407855654) (lf 954862083492184116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 1022439174357893188) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153061709118554302) (lf 6789194543922755797030) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 999886538786652302) (lf 1035953267547095140) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325179) (lf 1026933971449659468) (lf 17114325179) (lf 17114325179)) (node (lf 139652943691934) (lf 5682263785514463297550) (lf 139652943691934) (lf 139652943691934)) (node (lf 3424565) (lf 8560226100085774745656) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598041) (lf 3424615) (lf 598041) (lf 598041)) (node (lf 11611234443) (lf 15435874380) (lf 11611234443) (lf 11611234443)) (node (lf 5302214723) (lf 1022420479036063758) (lf 5302214723) (lf 5302214723)) (node (lf 2056395) (lf 990895282047123476) (lf 2056395) (lf 2056395))) (node (node (lf 5435957261) (lf 14362001413) (lf 5435957261) (lf 5435957261)) (node (lf 11879686313) (lf 9297996769550045495326) (lf 11879686313) (lf 11879686313)) (node (lf 5839167571) (lf 1022431475763118118) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 1153043560464629782) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416393367) (lf 138547391594550) (lf 12416393367) (lf 12416393367)) (node (lf 34638710399003) (lf 102260621656118) (lf 34638710399003) (lf 34638710399003)) (node (lf 119311441764553) (lf 140751448006736) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260681) (lf 8191183127821809025072) (lf 3260681) (lf 3260681))) (node (node (lf 11476983971) (lf 117658348077086) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 113256140849230) (lf 13356277955) (lf 13356277955)) (node (lf 59930430971941) (lf 6789095451536813932558) (lf 59930430971941) (lf 59930430971941)) (node (lf 3350935) (lf 7674737350748855124028) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3457357) (lf 8191291221909447508030) (lf 155659)) (node (lf 6641602578041397330052) (lf 138550008840236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 8486529212276024311894) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 990893082621181966) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812045835) (lf 3539315) (lf 1812045835) (lf 1812045835)) (node (lf 103915728511147) (lf 139652204838996) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644900102929465414) (lf 124809334915092) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584211047) (lf 6789095455934860443670) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403111059) (lf 16912449543) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286613) (lf 1134993975838244894) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510330785941) (lf 1022424879901212728) (lf 121510330785941) (lf 121510330785941)) (node (lf 2072827) (lf 8560289133987883630618) (lf 2072827) (lf 2072827))) (node (node (lf 2080595991) (lf 113258623877198) (lf 2080595991) (lf 2080595991)) (node (lf 8389107771) (lf 102262098198586) (lf 8389107771) (lf 8389107771)) (node (lf 1826911) (lf 8560027917512914272268) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 8191246178216592326704) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3424599) (lf 1044956072983199812) (lf 1335435)) (node (lf 3288670247) (lf 622646) (lf 3288670247) (lf 3288670247)) (node (lf 8486466154191170060422) (lf 1144039658134306916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257865) (lf 990910674807488526) (lf 15638257865) (lf 15638257865))) (node (node (lf 9887797105876965343236) (lf 3441023) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707655931444491223180) (lf 917600) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131406606491791) (lf 1022408385213284378) (lf 131406606491791) (lf 131406606491791)) (node (lf 13577312605488510992432) (lf 990888685111476246) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 954846693886673028) (lf 963864887183458348) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 846777897163571364) (lf 1144008871808598060) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 48934106488855) (lf 140752723607612) (lf 48934106488855) (lf 48934106488855)) (node (lf 1139548160517701820) (lf 7674692301558441803812) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 52231030431767) (lf 9060483162) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564735) (lf 1135009369000984634) (lf 1564735) (lf 1564735)) (node (lf 69825364451359) (lf 8191201122429109239820) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195173) (lf 1153024871048380472) (lf 3195173) (lf 3195173)))) (node (node (node (lf 122887) (lf 3375457) (lf 999920078051590232) (lf 122887)) (node (lf 12416589993) (lf 12483035194) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 1022435872064864268) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176133264657432618) (lf 7010555462912068419604) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10671480971) (lf 12483338298) (lf 10671480971) (lf 10671480971)) (node (lf 1071961176731369638) (lf 6862999530218191224862) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62128917192721) (lf 1022425978070679588) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056403) (lf 990896381692985366) (lf 2056403) (lf 2056403))) (node (node (lf 963857191810515078) (lf 98964972896308) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93696104730988573316399126) (lf 1135006070466101300) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 972895731106496662) (lf 1022435875957178438) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17249067261) (lf 6936804525309719674918) (lf 17249067261) (lf 17249067261))) (node (node (lf 253977) (lf 1135032459349426276) (lf 253977) (lf 253977)) (node (lf 4228358201) (lf 125351037190220) (lf 4228358201) (lf 4228358201)) (node (lf 6510338129) (lf 6124994650483552600078) (lf 6510338129) (lf 6510338129)) (node (lf 3408183) (lf 999920075904106552) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1253511) (lf 3309929) (lf 1253511) (lf 1253511)) (node (lf 12550758563) (lf 116562057658446) (lf 12550758563) (lf 12550758563)) (node (lf 13893197963) (lf 1022435872199081998) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 990896381558767636) (lf 1941613) (lf 1941613))) (node (node (lf 9731956877) (lf 737285) (lf 9731956877) (lf 9731956877)) (node (lf 3691421747) (lf 86868935409694) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 140752723427366) (lf 14430150867) (lf 14430150867)) (node (lf 7986798647) (lf 8191147086930162090010) (lf 7986798647) (lf 7986798647))) (node (node (lf 14564139161) (lf 954865384510095418) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550600218) (lf 116555749425206) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384921) (lf 140752723837016) (lf 14564384921) (lf 14564384921)) (node (lf 3195149) (lf 7674692308155511570480) (lf 3195149) (lf 3195149))) (node (node (lf 1351717) (lf 126454441230366) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 113257214640206) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 990876589946519566) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3547567) (lf 990906279847919676) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3440975) (lf 8191327250706466537534) (lf 548883)) (node (lf 8412526040113757855876) (lf 12080218164) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98530627489893313900199942) (lf 139646433230938) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1044962122311188646) (lf 7010609502809062080526) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 2885902347) (lf 3187075) (lf 2885902347) (lf 2885902347)) (node (lf 103915460059277) (lf 126458199326806) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609573945547) (lf 1022401787874983958) (lf 122609573945547) (lf 122609573945547)) (node (lf 7449927759) (lf 990876590483390486) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161240211) (lf 17046683655) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 1035914783230836766) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 124809335210040) (lf 121510330671253) (lf 121510330671253)) (node (lf 1711436586065756268) (lf 6789194542823244169252) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2080563215) (lf 113258758275150) (lf 2080563215) (lf 2080563215)) (node (lf 8389107765) (lf 927843785336537146) (lf 8389107765) (lf 8389107765)) (node (lf 53332690034719) (lf 990888684440387596) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293463) (lf 8191291214212866113584) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597603) (lf 3227993) (lf 1153035867104346182) (lf 1597603)) (node (lf 3825541157) (lf 737334) (lf 3825541157) (lf 3825541157)) (node (lf 4899528773) (lf 1022398488668962828) (lf 4899528773) (lf 4899528773)) (node (lf 1049465172316979368) (lf 1153043559927758862) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 79174300680324) (lf 10603446277) (lf 79174300680324) (lf 79174300680324)) (node (lf 11879669927) (lf 15301738596) (lf 11879669927) (lf 11879669927)) (node (lf 8781650092566125297806) (lf 1022425977399590938) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577312604388730732592) (lf 7010591492808599076886) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1237015) (lf 94566926385196) (lf 1237015) (lf 1237015)) (node (lf 846777897163456660) (lf 9371783757939645825076) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122610110882003) (lf 1022435875420307518) (lf 122610110882003) (lf 122610110882003)) (node (lf 14093884496544902398014) (lf 8191210142822503530532) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 105014032031887) (lf 138547391594586) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228309023) (lf 1135009369001033786) (lf 4228309023) (lf 4228309023)) (node (lf 105785658228184424395685918) (lf 990906276626694156) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162407) (lf 8560145035292481929272) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1171591) (lf 3514795) (lf 140752388325470) (lf 1171591)) (node (lf 1400875) (lf 138550948364346) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 140752723214348) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 1153018271562596372) (lf 1941707) (lf 1941707))) (node (node (lf 7600770206283894702214) (lf 622599) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1071961176328683662) (lf 1144001175226859550) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 101553901350691461164236816) (lf 1044959919126413348) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1728691) (lf 990900779739562006) (lf 1728691) (lf 1728691))) (node (node (lf 5972893719) (lf 8926101558) (lf 5972893719) (lf 5972893719)) (node (lf 3825655849) (lf 1135006070466150452) (lf 3825655849) (lf 3825655849)) (node (lf 53332287348821) (lf 140752723689542) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260675) (lf 1153024869840420902) (lf 3260675) (lf 3260675))) (node (node (lf 794655) (lf 138547391594608) (lf 794655) (lf 794655)) (node (lf 516145) (lf 139646433230924) (lf 516145) (lf 516145)) (node (lf 827491) (lf 7010438366023221690382) (lf 827491) (lf 827491)) (node (lf 3309881) (lf 1153043562746331192) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1253509) (lf 3285391) (lf 1253509) (lf 1253509)) (node (lf 33538124898341) (lf 125358150811726) (lf 33538124898341) (lf 33538124898341)) (node (lf 12249124497688531386436) (lf 140754333843470) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194605) (lf 1153029266679037972) (lf 7584194605) (lf 7584194605))) (node (node (lf 14026940557) (lf 1089632) (lf 14026940557) (lf 14026940557)) (node (lf 3691405347) (lf 9298086841542593069086) (lf 3691405347) (lf 3691405347)) (node (lf 14430134419) (lf 1022424879364341808) (lf 14430134419) (lf 14430134419)) (node (lf 17248886969) (lf 7010609509406131847194) (lf 17248886969) (lf 17248886969))) (node (node (lf 50031738707979) (lf 1026922978548154426) (lf 50031738707979) (lf 50031738707979)) (node (lf 105016045559963) (lf 7516930102) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909905947) (lf 17181925596) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326221) (lf 7674701315354766327856) (lf 3326221) (lf 3326221))) (node (node (lf 55528894341157) (lf 98967589650476) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412161093) (lf 1135020364117442638) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474179749) (lf 6789140487533087719438) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195205) (lf 990910677894496316) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1153043563148984382) (lf 1204357)) (node (lf 10847144904496058220550) (lf 12080332852) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 118211393167559) (lf 139646433362010) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273498665) (lf 1153024868229808142) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511117) (lf 786522) (lf 103915728511117) (lf 103915728511117)) (node (lf 131406606508239) (lf 1022420479572934678) (lf 131406606508239) (lf 131406606508239)) (node (lf 1958119) (lf 6789140491931134230550) (lf 1958119) (lf 1958119))) (node (node (lf 46732801155093) (lf 927828393717252126) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740181) (lf 810742497369554988) (lf 101716973740181) (lf 101716973740181)) (node (lf 990909030104334484) (lf 1022421581634715708) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 14020088513050675347516) (lf 8560081973902582349860) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6375596047) (lf 1135023663256404052) (lf 6375596047) (lf 6375596047)) (node (lf 103916399665325) (lf 9371900854828492554298) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701903) (lf 7231952416195958210572) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244315) (lf 1044956071641022512) (lf 3244315) (lf 3244315)))) (node (node (node (lf 172037) (lf 3359067) (lf 1153049061244076102) (lf 172037)) (node (lf 7046897705) (lf 917558) (lf 7046897705) (lf 7046897705)) (node (lf 5436416069) (lf 1022408384273760268) (lf 5436416069) (lf 5436416069)) (node (lf 892971) (lf 7010438369321756573716) (lf 892971) (lf 892971))) (node (node (lf 9961376916589078724614) (lf 11543085061) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11879637135) (lf 138553901154406) (lf 11879637135) (lf 11879637135)) (node (lf 53331750412365) (lf 1044959918455324698) (lf 53331750412365) (lf 53331750412365)) (node (lf 974947) (lf 8560117995003019984918) (lf 974947) (lf 974947))) (node (node (lf 84023517438318590189256710) (lf 927840488210939956) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772698647) (lf 1144013269854945332) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 1022425980218163268) (lf 122610110881943) (lf 122610110881943)) (node (lf 141304358887615) (lf 1153035864822644772) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 122606218043535) (lf 9060614240) (lf 122606218043535) (lf 122606218043535)) (node (lf 69823216705591) (lf 1135009369001164858) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699514015) (lf 1044956069225103372) (lf 140202699514015) (lf 140202699514015)) (node (lf 3375405) (lf 8191246182614638837816) (lf 3375405) (lf 3375405)))) (node (node (node (lf 335879) (lf 3457381) (lf 335879) (lf 335879)) (node (lf 3959775243) (lf 14362001484) (lf 3959775243) (lf 3959775243)) (node (lf 8560262142083443769540) (lf 1022407284896333838) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958091) (lf 990893083023835156) (lf 1958091) (lf 1958091))) (node (node (lf 3288473615) (lf 13825064967) (lf 3288473615) (lf 3288473615)) (node (lf 7583703085) (lf 7896044219945569435678) (lf 7583703085) (lf 7583703085)) (node (lf 14027440272) (lf 1022420480646676518) (lf 14027440272) (lf 14027440272)) (node (lf 8389566517) (lf 1153035863883120662) (lf 8389566517) (lf 8389566517))) (node (node (lf 466969) (lf 8926216246) (lf 466969) (lf 466969)) (node (lf 12416622761) (lf 9371981916323250487348) (lf 12416622761) (lf 12416622761)) (node (lf 103971162662587912732344344) (lf 1022439175163199568) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3383707) (lf 1153043561538371622) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 102265185058846) (lf 1335331) (lf 1335331)) (node (lf 1441185969646010416) (lf 963883575995449422) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1892579) (lf 990874390923231246) (lf 1892579) (lf 1892579)) (node (lf 3473723) (lf 1153025970828460092) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1384593) (lf 3457393) (lf 1384593) (lf 1384593)) (node (lf 26941055082509) (lf 139651802185806) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124496039062568972) (lf 1022413882368851988) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389501005) (lf 1153035863748902932) (lf 8389501005) (lf 8389501005))) (node (node (lf 1543675923) (lf 15301640199) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 963857188119035934) (lf 12148170915) (lf 12148170915)) (node (lf 46734814781461) (lf 1022439173015715888) (lf 46734814781461) (lf 46734814781461)) (node (lf 17181769912) (lf 8191210137324945391642) (lf 17181769912) (lf 17181769912))) (node (node (lf 102815008776331) (lf 113258623778892) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227824150620029098) (lf 1035953265466703926) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12765696388194831515674) (lf 140753059471464) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260687) (lf 1153025970023153712) (lf 3260687) (lf 3260687))) (node (node (lf 88255274414894044026257412) (lf 113261241024556) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 1135023662652325972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1044961022799544484) (lf 7305658328797149446158) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3162439) (lf 140752253845564) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155655) (lf 3342663) (lf 8191246185913173721150) (lf 155655)) (node (lf 99517413531813) (lf 125355869110316) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670170696942895236) (lf 1144031961552732246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118798918) (lf 990888684574605326) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7379454317793767374980) (lf 3391859) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 90673421238059478307651596) (lf 126458065109076) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61029271347279) (lf 1022425976996937748) (lf 61029271347279) (lf 61029271347279)) (node (lf 16980484269) (lf 1153043560330412052) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403094675) (lf 1106032) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 1134993975838195742) (lf 1482805) (lf 1482805)) (node (lf 121510599237843) (lf 140754334122032) (lf 121510599237843) (lf 121510599237843)) (node (lf 1040507) (lf 999920073890840602) (lf 1040507) (lf 1040507))) (node (node (lf 102264984453258) (lf 125353251864652) (lf 102264984453258) (lf 102264984453258)) (node (lf 1548349) (lf 927843783054819386) (lf 1548349) (lf 1548349)) (node (lf 2064605) (lf 1153002877862707212) (lf 2064605) (lf 2064605)) (node (lf 3277077) (lf 7674737344151785357360) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335431) (lf 3424597) (lf 990906280384790596) (lf 1335431)) (node (lf 1035920284480454790) (lf 138550545711156) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023109831) (lf 139646433362016) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282128667113555558440) (lf 990906276760911886) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 17046683738) (lf 130304812884109) (lf 130304812884109)) (node (lf 131406606491847) (lf 124809334931478) (lf 131406606491847) (lf 131406606491847)) (node (lf 62129856913457) (lf 7674593214670058078230) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136283283) (lf 837764097616855084) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447573) (lf 9371783753541599313964) (lf 103916265447573) (lf 103916265447573)) (node (lf 65427317923927) (lf 124809335242812) (lf 65427317923927) (lf 65427317923927)) (node (lf 1153060609606910172) (lf 990893084097576996) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 34636696870927) (lf 1026938371710943318) (lf 34636696870927) (lf 34636696870927)) (node (lf 138551150198964) (lf 9371909862027747311674) (lf 138551150198964) (lf 138551150198964)) (node (lf 52232909938719) (lf 7010609501709550452748) (lf 52232909938719) (lf 52232909938719)) (node (lf 3277089) (lf 7010609525898806263864) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1351813) (lf 3539291) (lf 140752254009424) (lf 1351813)) (node (lf 11879653541) (lf 116560715481146) (lf 11879653541) (lf 11879653541)) (node (lf 7047159881) (lf 1022424876948422668) (lf 7047159881) (lf 7047159881)) (node (lf 811083) (lf 7674584206371291693076) (lf 811083) (lf 811083))) (node (node (lf 10671497359) (lf 1089590) (lf 10671497359) (lf 10671497359)) (node (lf 12819193999) (lf 6862963501421172195358) (lf 12819193999) (lf 12819193999)) (node (lf 62127843418185) (lf 1022420480512458788) (lf 62127843418185) (lf 62127843418185)) (node (lf 679987) (lf 1153024868766679062) (lf 679987) (lf 679987))) (node (node (lf 7895918115861830975622) (lf 1026919680013271092) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123407855638) (lf 9371900851529957670964) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976533143) (lf 1044959921273897028) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153061709118423230) (lf 990888686185218086) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 999903581552459926) (lf 1035953267681312868) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140200551866527) (lf 113257214492748) (lf 140200551866527) (lf 140200551866527)) (node (lf 1144036915261587614) (lf 7010429358823966933006) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3473717) (lf 1153035866164822072) (lf 3473717) (lf 3473717)))) (node (node (node (lf 598057) (lf 3457383) (lf 598057) (lf 598057)) (node (lf 1400995) (lf 917580) (lf 1400995) (lf 1400995)) (node (lf 6107553867) (lf 1022424877082640398) (lf 6107553867) (lf 6107553867)) (node (lf 2056363) (lf 8191201126827155750932) (lf 2056363) (lf 2056363))) (node (node (lf 401425) (lf 14362386518) (lf 401425) (lf 401425)) (node (lf 11879686289) (lf 9371783745845017919518) (lf 11879686289) (lf 11879686289)) (node (lf 6107603027) (lf 1022435873809694758) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 1153049058022850582) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563877015) (lf 139646432886791) (lf 14563877015) (lf 14563877015)) (node (lf 33539064422427) (lf 102261024309302) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564384981) (lf 124809335472216) (lf 14564384981) (lf 14564384981)) (node (lf 3293449) (lf 8560118009296671146032) (lf 3293449) (lf 3293449))) (node (node (lf 12013854883) (lf 10603937822) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 113257214591054) (lf 13624713411) (lf 13624713411)) (node (lf 64328477483077) (lf 7010456380421731205134) (lf 64328477483077) (lf 64328477483077)) (node (lf 3375425) (lf 990900782289698876) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286731) (lf 3490125) (lf 8560226103384309628990) (lf 286731)) (node (lf 8412490009117514285188) (lf 139649520484396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 47834058006599) (lf 9371972927815693402198) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143297191) (lf 8191183109130111352846) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2885787659) (lf 3252619) (lf 2885787659) (lf 2885787659)) (node (lf 97318390292621) (lf 14362034262) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929465358) (lf 1022439171136667668) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523751535) (lf 7010456384819777716246) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013723795) (lf 16912539772) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 1144001175227203614) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510599237829) (lf 1022425979412856888) (lf 121510599237829) (lf 121510599237829)) (node (lf 2089211) (lf 1153043560733065242) (lf 2089211) (lf 2089211))) (node (node (lf 2080595983) (lf 113258758094926) (lf 2080595983) (lf 2080595983)) (node (lf 33539064504365) (lf 7896134307331279798330) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690034775) (lf 1153011673955860492) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211543) (lf 8560181059691454447664) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3490135) (lf 140752253911108) (lf 1597579)) (node (lf 3825541159) (lf 13825065014) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489772093574) (lf 1144052852273938544) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638257833) (lf 1153040261392826382) (lf 15638257833) (lf 15638257833))) (node (node (lf 9887797121270329483268) (lf 3473791) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8707709976289488486540) (lf 16912449632) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125297862) (lf 1022413882771505178) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225344864161882050265136) (lf 8191147084731138834454) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 7822230218758660702340) (lf 94566926204972) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 846777897163571348) (lf 9371972904725949218860) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 52232641372183) (lf 140754334220348) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089087) (lf 990895283120865316) (lf 2089087) (lf 2089087))) (node (node (lf 87421577519247) (lf 125353251864666) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341815) (lf 1144016568389943354) (lf 4228341815) (lf 4228341815)) (node (lf 69825364418639) (lf 1153024868095590412) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227941) (lf 7674701319752812838968) (lf 3227941) (lf 3227941)))) (node (node (node (lf 188423) (lf 3408225) (lf 140752254074968) (lf 188423)) (node (lf 15637815465) (lf 125356808634426) (lf 15637815465) (lf 15637815465)) (node (lf 15638012103) (lf 124809334849548) (lf 15638012103) (lf 15638012103)) (node (lf 1958125) (lf 7674638249566820237332) (lf 1958125) (lf 1958125))) (node (node (lf 113810124955787) (lf 12483354682) (lf 113810124955787) (lf 113810124955787)) (node (lf 1071953479747289230) (lf 8412526032412612132894) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 101553310987325458780586000) (lf 1022431475628900388) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056371) (lf 8191210135125922136086) (lf 2056371) (lf 2056371))) (node (node (lf 1677910037) (lf 1135006071070359604) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 1026919677798645812) (lf 1515577) (lf 1515577)) (node (lf 999917878962077846) (lf 124809335324742) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 17249059068) (lf 7674674288259443916838) (lf 17249059068) (lf 17249059068))) (node (node (lf 6509813785) (lf 1144039658604183652) (lf 6509813785) (lf 6509813785)) (node (lf 4228358193) (lf 139646433181772) (lf 4228358193) (lf 4228358193)) (node (lf 6510288977) (lf 6493929531958414721038) (lf 6510288977) (lf 6510288977)) (node (lf 3424567) (lf 1044956072177893432) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1384583) (lf 3359083) (lf 1384583) (lf 1384583)) (node (lf 12550758539) (lf 117661569302606) (lf 12550758539) (lf 12550758539)) (node (lf 113263322349706) (lf 124809334865934) (lf 113263322349706) (lf 113263322349706)) (node (lf 7584194661) (lf 8191210134026410508308) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456911) (lf 1089626) (lf 11879456911) (lf 11879456911)) (node (lf 3959857203) (lf 1144001175227039774) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 1022418282294476848) (lf 14295916739) (lf 14295916739)) (node (lf 7986667575) (lf 1153018271965249562) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 963872583764852794) (lf 1269787) (lf 1269787)) (node (lf 94905178115550791936065562) (lf 1144030862041055286) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564368585) (lf 124809469722718) (lf 14564368585) (lf 14564368585)) (node (lf 3244301) (lf 990895283926171696) (lf 3244301) (lf 3244301))) (node (node (lf 55528894275619) (lf 10604118046) (lf 55528894275619) (lf 55528894275619)) (node (lf 8338874188302428700867) (lf 1144027563506270286) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280612) (lf 8191048001141289992206) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359043) (lf 8191291220809935880252) (lf 3359043) (lf 3359043))))) (node (node (node (node (lf 548899) (lf 3457359) (lf 1153040264614051902) (lf 548899)) (node (lf 1368103) (lf 113261777895476) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 1144039658134208602) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071983720075411622) (lf 7674692289463813898254) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511141) (lf 14362214486) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609573945543) (lf 1022407285433204758) (lf 122609573945543) (lf 122609573945543)) (node (lf 8523735119) (lf 8191048005539336503318) (lf 8523735119) (lf 8523735119))) (node (node (lf 7748434236364146507923) (lf 17046757502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 1134993975838375966) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990910679573217476) (lf 1022439173552586808) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 14020088513050675347516) (lf 6936768495413189017636) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4228112407) (lf 1144027564110495822) (lf 4228112407) (lf 4228112407)) (node (lf 8389107757) (lf 9298086856935755857978) (lf 8389107757) (lf 8389107757)) (node (lf 53332690001999) (lf 1153018271025725452) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326231) (lf 1153035865627951152) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 999920076843630662) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 786486) (lf 7046766629) (lf 7046766629)) (node (lf 5436416071) (lf 1022399588180606988) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 1153049057485979662) (lf 909421) (lf 909421))) (node (node (lf 94567463469188) (lf 10604290078) (lf 94567463469188) (lf 94567463469188)) (node (lf 12819243179) (lf 138553766936676) (lf 12819243179) (lf 12819243179)) (node (lf 8781650092566125265038) (lf 1022431474957811738) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974965) (lf 7674674279463350894614) (lf 974965) (lf 974965))) (node (node (lf 47832447000599) (lf 1135001673023848492) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772796951) (lf 927840484519936052) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441748167) (lf 124809335259198) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093884496544365527102) (lf 1153025969217847332) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 122606218076303) (lf 139647037456474) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341879) (lf 1144016568389992506) (lf 8523341879) (lf 8523341879)) (node (lf 140202699579599) (lf 1153035863212032012) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211559) (lf 1153025970560024632) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1237127) (lf 3375461) (lf 140753059414120) (lf 1237127)) (node (lf 3020251171) (lf 139650460008506) (lf 3020251171) (lf 3020251171)) (node (lf 14564335817) (lf 1022398488803180558) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 7010591491709087449108) (lf 1941675) (lf 1941675))) (node (node (lf 1187857) (lf 1105996) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 837756397210255390) (lf 1450033) (lf 1450033)) (node (lf 14027440328) (lf 140752723410980) (lf 14027440328) (lf 14027440328)) (node (lf 137454121795762) (lf 8191246163922941165590) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 204821) (lf 113258623778870) (lf 204821) (lf 204821)) (node (lf 3825655833) (lf 1144013269855109172) (lf 3825655833) (lf 3825655833)) (node (lf 53332287348809) (lf 1022435876628267088) (lf 53332287348809) (lf 53332287348809)) (node (lf 3416479) (lf 7674701309857208188966) (lf 3416479) (lf 3416479))) (node (node (lf 794649) (lf 94568603549726) (lf 794649) (lf 794649)) (node (lf 499769) (lf 1144040757645852748) (lf 499769) (lf 499769)) (node (lf 843875) (lf 7231799294908138962958) (lf 843875) (lf 843875)) (node (lf 3359035) (lf 7674701321951836094524) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384581) (lf 3375473) (lf 1384581) (lf 1384581)) (node (lf 24741897609229) (lf 126457662455886) (lf 24741897609229) (lf 24741897609229)) (node (lf 12248998395249496195084) (lf 1022401787740766228) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8389501029) (lf 990906277163565076) (lf 8389501029) (lf 8389501029))) (node (node (lf 14027202705) (lf 786439) (lf 14027202705) (lf 14027202705)) (node (lf 3959840803) (lf 954849989938020382) (lf 3959840803) (lf 3959840803)) (node (lf 963886882651390098) (lf 1022431476434206768) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 17248755897) (lf 990895282449776666) (lf 17248755897) (lf 17248755897))) (node (node (lf 10404224882845061103626) (lf 102263507779642) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 103916399648939) (lf 139646433181750) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696389844703002698) (lf 1044959923018727518) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162383) (lf 990896383437815856) (lf 3162383) (lf 3162383))) (node (node (lf 88253503491431971867082756) (lf 11543167020) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042054213) (lf 1144027563506401358) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497435301) (lf 7010501416418004992014) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227973) (lf 8191327249606954909756) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 7674737355146901635140) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 12080382004) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127007486189767) (lf 125351842578528) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454243913) (lf 7674701296663068655630) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10403045515) (lf 3441021) (lf 10403045515) (lf 10403045515)) (node (lf 130304812916909) (lf 15301640282) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609573945487) (lf 1022424877619511318) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114718415) (lf 6936714444521079078934) (lf 17114718415) (lf 17114718415))) (node (node (lf 10182836929063844724740) (lf 86870479028254) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996995749) (lf 9371756731943835041836) (lf 103915996995749) (lf 103915996995749)) (node (lf 990910679573102740) (lf 1022424880169648188) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 141304224653533) (lf 1153018272636338212) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6375858207) (lf 1144030862041055239) (lf 6375858207) (lf 6375858207)) (node (lf 139100906021045) (lf 963872580879171642) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332689936415) (lf 7674674273965792755724) (lf 53332689936415) (lf 53332689936415)) (node (lf 3277083) (lf 140752253747248) (lf 3277083) (lf 3277083)))) (node (node (node (lf 303109) (lf 3391835) (lf 990910679236673616) (lf 303109)) (node (lf 11342766245) (lf 16912449590) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 1022413881831981068) (lf 5973286981) (lf 5973286981)) (node (lf 909411) (lf 1153006176934510612) (lf 909411) (lf 909411))) (node (node (lf 81605370651179753903570950) (lf 11543814188) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 16040468647) (lf 139653412798566) (lf 16040468647) (lf 16040468647)) (node (lf 62127843434573) (lf 140752723329050) (lf 62127843434573) (lf 62127843434573)) (node (lf 974931) (lf 1153022669743390742) (lf 974931) (lf 974931))) (node (node (lf 118207768879251) (lf 954862085975212084) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638307581975) (lf 927840485727911988) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 1022431477776384068) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304358756543) (lf 1044956070835716132) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 122608365592727) (lf 139646433230853) (lf 122608365592727) (lf 122608365592727)) (node (lf 69823216705567) (lf 1144016568390123578) (lf 69823216705567) (lf 69823216705567)) (node (lf 139652943757518) (lf 140752253452300) (lf 139652943757518) (lf 139652943757518)) (node (lf 3391789) (lf 7969930289725995352120) (lf 3391789) (lf 3391789)))) (node (node (node (lf 335889) (lf 3506533) (lf 335889) (lf 335889)) (node (lf 1417387) (lf 737356) (lf 1417387) (lf 1417387)) (node (lf 1663051) (lf 1022408384407977998) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 1153022669609173012) (lf 1958059) (lf 1958059))) (node (node (lf 5435957263) (lf 13825531982) (lf 5435957263) (lf 5435957263)) (node (lf 7583703081) (lf 837756398149779486) (lf 7583703081) (lf 7583703081)) (node (lf 114912791167120) (lf 1022421580158320678) (lf 114912791167120) (lf 114912791167120)) (node (lf 7852564565) (lf 999920073622405142) (lf 7852564565) (lf 7852564565))) (node (node (lf 729113) (lf 125353251864630) (lf 729113) (lf 729113)) (node (lf 12416622745) (lf 1135006070466281524) (lf 12416622745) (lf 12416622745)) (node (lf 12691760790363645214744) (lf 1044959922079203408) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3178761) (lf 6936804530807277813808) (lf 3178761) (lf 3178761))) (node (node (lf 2617548835) (lf 10603823134) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 963883576398102606) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 8191029986742780477454) (lf 1859779) (lf 1859779)) (node (lf 3506491) (lf 7674728343549600366652) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1646737) (lf 3482023) (lf 1646737) (lf 1646737)) (node (lf 33538393350157) (lf 117661971955796) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124497688531337228) (lf 1022418280415428628) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8389500973) (lf 999920073488187412) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812111379) (lf 15301927012) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 963857189192777758) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 1044959919931719728) (lf 48933972254741) (lf 48933972254741)) (node (lf 17181638840) (lf 990906277566218266) (lf 17181638840) (lf 17181638840))) (node (node (lf 837756402512576650) (lf 117656670355532) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224227824150620029082) (lf 1144039658134208566) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825607806998102042) (lf 6493893502061884063756) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326223) (lf 7305793455477668479024) (lf 3326223) (lf 3326223))) (node (node (lf 88255274414894044227608580) (lf 116559775957036) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 97926681115941660810297348) (lf 1144030862041284692) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1062975421309026468) (lf 1153012773601722382) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211591) (lf 1153043563014766652) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p36792 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47360fa91cca3a30c1436b51cf916644c28e6c67b0baa1b841c982ed06a217bc42ec31510ba21fc3e351cb84b20e2c84e51c985da0d441a25095a12a1b228e3c22b19d5469e8d38068a38b0ae41608384a38701a48d380aea383422c3f351bf808a012428d85530ba120f641e88a9109a17428ded0eb08e921964328893102946ee2b38548a37321fc42e4777809a22543bb80be90471a4c3034763911e1d8c03447a99046076c3f287a8903f134c40f8068a31301a48c481f6a36f216c449889ea36b059404351b38a7614fc0e551b1a32a15828d7c8310f1b22543c651ad90ce210a443c89d110e1b228c9c1db23261e428d5d1ab024220cc3c1c8970f0546ae21f8562a35301a405591a7a3221d825f1c0fd02792f7e5ef858f0b22164c5f14bdf97be2fbc2d18c0a97bf16942d48bdea34b2f942d78c0297d3301c2cb8be897bb16642ce8bdca1b7059c0a2476da1b61db28d1c42d097146861a388ad0f9f224c3e7519f8dc2222644988890d9146762b1919b8ef620d64478834a3331e848cbc8950eed465641a9193911e1e928c8c8970ed9463e22b86faa31b0fc428049b1936226bc043518b80d207e48c4c7ad0ec1461e2b1876580d21d9441b481f8ec6223c40f518580aa0b528c1c77b0f5f223c3d75181939e2744043517f81e2021a831d06307b906160b68086830706140158182a2fb419c36d863b0e2945ee1b691750afd45e611981f6a2ef19fc1cb871aa25b1c3c350912ca2eb1f843f68846a2e71c3c34c8744a2e31c2c1de9146a2df096412d81f6905b224c416516d90aa20628b5c0f7010d45a63f687e090cf21fc43350ef8e160ef487748a7914e1f5c399c7070e661b041b45167a116226284ec70b075e43ba832c70b076205c4832836b0c9642728b2c4e90b1e15da8b1c70b02e216542bd516181ee138404282e8a0cb0ec4832515f8da619aa8aec6752205456e44e884e902322a440850f58bae43d28acc6e50d261cc28abc4130c0d44664299118a2ab11540434799912a1e628a9c76500d11f5642587d48ebb1d743de48738d1e1cc2326c8730c991d5e3ab889aa2a312fc35850f18e12229c455875d0eae226441f90f10c761c6a884c70908c619f4884514f81a612d289cd1391059453638883c50d421d2a8a5c8a910794466384857b0af2190c88c47378e0e1cda8a4c6970e6d41fe388907ea113422440851478dd21cd2429c705114e22ac3ae8757113220fc8a347598eb2214a8a3c57b0af218ec35c8714a28b1a3c3748730a2871554299514189de13c401b513f8e220f1c3a5513d8cfa44d289dc83d0eba21dc3585139912622b289bc46d08d600da89ac7070e2a44ce87c91318e0e1b9434987328c17175c305512f8bba1a6c2138616a25b0f143a2486f8eba21bc32650698bb641a484f82450bf521163ac8844a25719f4894c5a90e0e449c38a88990eba20f445387eaa24f16a423386970e0e1adc35c873109ba15da892c89d107d448e39884dd89ba20fa890c0330301447e1d086870555447616e86aca23743dc45651198d7e1cc288bc5df0bc200da88ac6e70b5e1cc2889c8a1101b21fc40651118d5a443e44d889d10f144368308876a217118c383910991561d5c41f88a70eba226438a86b90aed441e34791058e0e1cca881c2dd0d6144062ed86830bf543fe069826907860b4287ec26905a143ee2ed8685218d43e687388a6a1ef224c432487190e2193287ac4130c1543ce326884310fe21ca878c7090aee1ae438c50ef85e60da2398c7070e6143b62bb847b21d720f44548808a1d320f4873c8a91131439634e8226a1c701a43e9876590ea1d92870c3e50855437e023823f03c20842059c043053a02ca86ec78321b7225c3d150d98216042436b50d785f60df286ac6d50a91434e29a86d6a1a3183422790ba8c1f1774307866aa19f078410750cd8bb6177c20250cb848208fc15550c989420fac21450c78e22098c33550c582da116c86150b784be42da85dc0592175430e02c8243010d4306083812aa17f1a841e550bd820e05a409550bb844e00d421650b98896125c26f50b78d3a0b3a85ac05b089e021a859c62b042142c614e82e8a15f1774856c70f0dad42ae15190a0a1530ccc1b050a7864a0d82852c107065204aa851c37502fd428602180b28f5b225c3d6509f847e01640f0822680030044002800100d210543af87fd912a1ff238ec7050fae1f7c3ae8759113221142bc857b0d7218ec38e509d8d8e15f284dc70d0d061ca284cc7070dd20f0439c509788b2021a84ac88911261f6a849c1050261424603d8572a11f1a8c25c508d8ad61522845c8a90fad41e683c85d0a11322a442644dd8eae22aa26bc4d700fe1372843c4bd08c211ea842c423006d41ce2ea86e10cf641ca841c2fb066542062aa85d08bf3176c2fc507f8702195c396507d8f22223c3bd47eb8e0e1a5c23387310d7e15da3adc75b0fd541ee22986faa0f3418442650778e3618f41b443998dba19fc1cc8716a0df0dac35d906ea0eb22ac3ecc89d0fb141ce0fa85f2a0e312f42e8506f86da18f438b506d8e0e20f441f875d0eae226445587150c6e1cc2835c777112a206a438c89d10e141a61808226a0cf1c242738576a0cb1c240b8836ca0c71f9c830c8a9114d417e3ac88b0a0bb165c23084130919416e03d808105d1) (ReplayFast.packedGroup 6 0x1eec10d523985a20b4c1338226a46f08c43b1523582d204aa919c26906f948c6177836aa45f43640955203a4063e8a8a3c679228d45968b29066a45b22ac8929066a45743a438b505da24a1d5c82e5229813e0352381c5530e05489e231888aa44b1a843a152238bda4886280920f9056217a903c5830e4d476e33e8714912f12f444b51c58cfa45ec8e1d0e90e29468e40b8842a2fb1d642e8517b89d245e62318576842b091c10a5177849e18d28b7c4670aed459628088271081455e0868144a28f0fe42f6510b8d3e1d0a40ac815105a14c2258c65d096143b61f2842ca0cf118c833481f80a6207a859c03b238542c6385917aa14f1c2487650a5849242ca83bc70520ed41be173920ea0d3176c903505f8046468a82ec70522f92f8e382906e91531bac8ab489d8ce2442a3f5c5a90fd5225e34a905c912b175c82f48938e224712448c04f17c5208e2eb8822911f1c1c8ed488d807e45ba445c70922c9221601f917890ff1c148bb487d80b241a243ac16506c121b6383914690d705a4852485b8492429a42cc0f321610db6385836c8bdb17542f6411f807a047a303c5d70c0d07f601f81fc83f300fc0fc41fb807e07ea0fbc03f03ed0ff602083fc87f701041fd43ff80820ffa055c03b015502b601d80ac815f00ec057413d809e04f209dc04f0275048e01e8122817b013405e40c1809a030205fc04d017d030e02680c2843b014410e421f80a2087a10dc0510435049601e812483ff00fc0ff422180a20882090c03d0241105e02984168833014c20c441580a6105220dc05308351cd638387348c13175c30447bf913a1efa405c89d1015215644e88588ed322a43b4476791521d9a3e5c8a90f95006643a80188ff321d43fc47b190ea1ec23b8c8750ee1208643a886a8efb21d43be480390ea2082400c87510051d4e44787528fef223c3fb47b9911e1ee23c8c88f0f211e1644787848fdb223c40047c98fda1f221f1c85507c520be42a882e90572154415480f90aa203a326c87f0c99212e43f887c8f8b224c3e248279126209a3fdc89310b51f963f287fa90771f9441d48078fca201a378c84b0de12126425886c8fc7212c3f147c390961f0a3ddc84b0f751ece42587b28feb225c3fa479b912e1e6a3a8c8950ea11fc644a88488f6b22543da46f191221bc2364c88d0d911fbe44586c88ed3221436443e38fe20f8a3b3c7ef07c501a63b480688ec31d9c034475f8ec201a23aac75f00d100663aa80188ea71d4c00c47e18fc21fb44598738a41b16b41df817106d61b1c383836d0c961b043228739107f22ac44e883f0afd4526383914886d31c2c1b443718e160dc21b5c70b06d50dbe385836e8e2b1c1438a471b8e0a1c6a39cc7070e7115ee384857a8aff1c242bf45778e1215da2bcc7090af115f6384857c8bdf17542f745f18baa17c22f9c5d50be5482e02d920ca23f015490550db80ae436a872c05921c902ce07980b2a1c3016c870511584c6447a87fc6a321fd435e34b9114a1a31c4486b50c980b64322867c23f219d42f602290bca19b091486850c1808a4302855c0992155089e02c8226885b016c216443180b610c2215c05b085510a602d8428885f016c21747478e1e1d1a3a2c70f0e891d2638787488e871c3c3a1474b8e1e1d2a107c047041d0e1638883848e571c3439540b7808602da05ac043016907ae2f081ea87df177c1f74131808a04c2096c045025904ae022812a8c2f177430b5093808a424a0a3c057028d052602b8148829b015c0a6414b80ae052a06ac05501a902e602180b8825f0114097414580ae0512099c045026517ee2ed85fa8bfb176c2fe46158bba1852309c5dd0c2518462ee8610841b011c1064215808e0852108c0470421084e0238212880b012420244038092100a204c0490811101e024840688170124205437d8e220df21bfc71106fd0e06388838087071c441c143998e0a0e622ffc5db0bfd1cb6386872c8e531c3439447278e1a1c9a6c7c049219909ee13f827b1b1d1d463a88018903f03ac21b881ea43f02843354ee99dd2063c6ff4e379c6e063c788521d885a177c1f686d6a4371b5c08b9212a433198c137826d0dae485e27984f5006d48567f985cf1ff1484e3319212a357056c02091aaa42719840539116a4233eb41ed8f729fcf00cc015846e9ea73f9c3028f52a0bf1a4c30448198e0e1a5c247873920be2062907c25f01e203d4167909f055948361f5842aa417028406a520980aa016416751fda3fa016c2a752078bc2198c10882aca40b118425e848ea4070f6c7ea52018ace1bfa8d1c02f08da468a8ffc5670a9d47f62a7854b07da10aa8fdc4ed0a3547e623680cf014d47de0b381650dfd47d62b6854ca3e71bec37e816d06c147c62b6854ea3df388c8068485200d47b601180250301473e4f881d5155d456e2b786faa1cf1f843f691ce9137456c44d47d78e0a439a3aec75d0fad47ae36c86770e2f1c1438b4953876e0ecc4a94927872e0e3449351e9862a0a143e387c190fe1f028f3c3b7124947967988e69061e3eb28f1c7cf113d478623390669aa3104c6a851df808a011c84147198e0a1c628eec28d0cd5476e27485a50af1439e38b88a7a1ce229a40bc87f102d47662d28730a3af22943ad83dca2671c148998716a35713fc8d551d58a6e1b5a8e9c2170599)) (q (ReplayFast.packedGroup 6 0x1aaaa01c25906d150062c99158a7ff186416b86aca5331b549ec929907054ff630c910505ba4fc69f888aea7f70bec841832d02d204b29fcc20b0d0a0aaa9fbc85510f14fd68309104913b1a3c2c9889d0e614fce28a8334a7e3212c35653efa21a1cc29f6c38d0e354b5634292d4a5d31c4497453eb8db61c5286dd3e321b54d4e26b84e101e212e209fc031005604fc9a953e9861e07da9f3c16527cb05249f1c111021e1b5a9f0c09701da02d29efc4150eff201c3bf53dd8d3a0b329edc6170c691ea607487a9099d4f66180826d07054ef621a83e102424ef41fd53d78c0a08729eac6850bf54f4e3da821aa7a3038401d804f01fa4f3e3af878302414f36018802d030d4f2e22c84e0896f201c3cb44b1896212da3e1c6990e950b8e3b087c305c54f262e79050a78f014401f81df277608743da87ab0eaa188c0fc477587f61f943ba53c581ee13829e1c0f509bd4f0609d801304354efe12786fca77b1f943c553bb807e187c30d918aa773021403e84dea31f11648c753b78c360ff23bbc0930eed4ed608690daa76714449d8d0d9025944463389110a75f10ec3b153ad8ce21b741ca8716a7571a1c39653a9846a00fc027815322a54e9e28486d6a747053c07e81ab02424e8c05f53a5822602641bc8186a7471e143bd53a182261b5a9cfc0fd02414e760f18210a7370c8c0955399823e003405553978a7e05229cac5210ae54e4e083812c89b703c426d539181fe04829c7c4970a8e10a29c6c09901694e2e05181808f671ecc3c4421f867a077c10f538987ca43b43158406a70f022c05f80ad270b46443bc42938d0a19ac14985faa707047c99b813ca70301ec26c40c1811603029bfc51102594df60818179027a1e443ce537b811a02ac0bc87990ed54de604b80ed01a91cce830908b0e654dde3f487e70fb2418439953758e161af432687dd115e1cca35ec6bd0d8a4dce8829371a0ea0da2842d21726a615240a19084a6df091c1085111a2221c5299ad13726694db6124820ea6d70bb49b4c35106294b462c992d0a6cf06540a8935702061dec3c8813ca2ab01248aa53658bea102a9b1c0d307954d86591839717693fae7fb85cd1fd54d7e31b9104a6bb46dc2f6535b8d820da29acc10302754d5e04980be9c8b00f4020803f1c894d562218d5e9093353467386051ad518a63b088490c514d4e90b854aa6a31b94898911b10454d3e36a854aa69b045c01b50ed889243b29a5c1df03ed4d2614c820ea68f0e241c989f896370e5c1c683951635457e38882690d46457c1c1534585f64d0e1348382a6831c4417d83830cc61b5a99fc16b02654cf61318380a6770b5c1675339823e4cde3c1878ea66b1a6c335533381320602998c09f03014cbe07680b8a65b1f1418b5319876a4c62995c2ed25a54ca611b9152a5d719e4975532781564c963b88786a6470bbc1c4836aa64309a41c2531f88c611f298bd153262d4c768d7855ea637045427b802f03014c6609c86ef261d4c5e41b855ea62b1a1c1d08728a62719f438d5311821a051a987c35105da0d1a986c8b111461cdc39a86370d6e1c525f1c17107622f8a985cb95097a2e325f1c38d17c54c260ea8c24a60f1a1c39453058aa64a1297dc847108a45a445892faa60701ec09653018d36109c30852ff83ea1b842f752fd878221b297dc3bf0e6e1cd432286c106e14be636d8718a5ef097c15752f584be0b42979c25f0cd54bc60b8836ea5df07d418a52ed89ce15e2975c3f90be54ba617d921921a14b9e1bc86d6a5cb075455652e388c6458a970d21907054b7e323857697a719f45e952dd812e00da96dc67d24554b660b18144a5af0bec1c152d5841617ea969c5d70dda2222968c8530e69456e03c915aa59f09bc1c052cd81760b42965c6dd0e314b263b48898a58f1d8c3bd514389ca450a962c669055d4b0e179836aa583059c0a552bf8f921b2295ec64f0e894aee3508744a57301fc2024ad395a607545bc52b789da146295ac07b09c14ace17d832ea5630dd40c152958b664a52957c2a50cd54ab62d086972292066c90252ab84164aa634285fea54f1b6c8ed90e920cd4a961c5825906d94a8e351866aa5430bec36b529f8cee1b6438a529d84c6434294dc26d253309bc8a0529784020aaa943c4e7250d4a561dc9148a5270fa420152918d321d0a947c67f072e1c5a836d06d0aee18ec321871521f21cc2946c6e311114a1e36d905d20da15dc4559286a27344e4299528b909e21343ab90610e2a18dc3985289a0c215dc943c6430e614a1630c86faa50700b418252598bba109c27692010ace4962940c619081a184293fc62b24f149f64228578a4f743e438b52798d3a184293bc1e3041949d61f28428a4e7476c25e917da2fa228a938c1951c6549be1fc850108ea49b64068828a4d71a64226845b0c2149a62768516818b09ac06282d0a4cf0dcc1e55265880a145a931c8a30e2949860b48360a4bf101428d816924bb436492dc31d0255496636b854d021e490a92bd1250aed495636d91daa4a70fec3f28068a4a31a0c3935247889a113c37d515b8ad60214041807f09da456c85a8455248d493e13482d48fdf21143f7524d8d0617e2925c3f922c9492637e845b0dfd491e28d854d020a0512922c10d248705940a2524184a218d291fd05b247b09341b0523b8ec2) (q (ReplayFast.packedGroup 6 0x535464754e9807a454c3c3811ea9cf0ca4a6554e59abe173c6b554e380a2013462f54cd9a72314c65e819129995386a708cff045a33aaa70c23b04623362a6fccff07b234aaa56c44d2959537664094db87b231f26b4cd691aae172c6ae4d698b9e17346b454d99916173c64454d78f2604f240fc483007a17745f88cd902ae207aa6ac5dd1922322463e8c7b0d52321c5f8c4830c0a2fc2a66c0e1011a5332a69c0ff235533ee6ad86a919f553460a88157194a51ac64551af827a46bc2ae4563906e158aa67d0c100da51f2a35c16328d55336055876d8eda076a9f8c5db0bba28945118a2114520f6c1e9868d226219bc9f854cb8bb61784a4954c99a2234342398c40a98f00ac05a54c5893610aaa61c15102795306029804f194152fe1ed8cf4a97b02d4015812aa9770594a5cc6d10bba177c2a6854b092e10aaa5bc0870162445aa5ac1d513dd52c62ee85e1044d52be6ad85cf1acd488e2ed85e104960842722c67907f2488a543cd4909fe35b247ec49f26f11f962c7857589d215e21feca870e4615d41d185db0bc21a1c13894af00fe01f406b948f04221beca3a94b1296639140eb8cd71afa35242ed85dd088217ac11b8ab5156623f403493bb0fca358c00b83fca967176c2ef850f080d52c6039807d01ea03dc83454af874615d45438723295e523c8c7845b294d523e2ed85dd2482523aa57c5db0bc21beca3a81d903ae52bc0428433248e463c22982111c8a176c6be8d551a92358c66b805307c208dc2f5875f156a1fd41fec4c907f952be37d94af1aaa52b46bc85cd09c2358aa57c6fd23e61774121824d09c235f46768d631a0618143548abaa95b17742ef853b085952ae28d85829187230c4628086a94f35b42e78d62a94b06e40c1547d808a51f2543c6870e4e15d41d194a5294e35c43798a871ace11642e78d5aa94f176c2ef8619290a529c37b8d670b9e356c54294a9191a13fc6a18451080d52a60b48132950b176c2ee8a851511529e38094991a2a4cfc14b8c8d061e334aa52c1d703b207542ee85df294a1bdc379856f0ace15c4a4c8d151ae210b414e8297047a52146a78c4f19a60d441878053087600ec646915302561e4c07d81050276329aa52c6d10a2e359c2e78d5b294711446c74a878bb6177437a917729312a16543861b150952862ed85dd13da186c4f554858bb617745128a230c362882a40c45121cd34ee2ed85dd00e201bc31a4575874252042ba8723290a176c2ee8d3b29320b5c5558aa9149a2ab43728693076619bc9f89104a93f34641ed8cfea93b33142f58d0ca93334541ed8cfaa92f2aac30d8aaca90b1bd46b88d3ba90a34ec55654858bb62aa269dc5dd0c362aaa2bad4850aea34eaa45c16d2932021a69dc3b31a7515d61d186630bb617742f08687292e15d4a458211055a45dc8f94575a93a525c2ba872f07421964330949f2942034c87384b2a9431cbc1d083caa93f17742ef842d0b720f2aa4ed4970aea1a1c393872f0da217742ef842b0b8a16fc0df854d2937159c2c1548b8cc61a1ca45949985ca092415654978746020c0428361249152563da87549aa3196433086d10bba015c02a805b1372154425c89a51aa22642a49c249042115d61d685751af1439e07a84e08aeb0e8c50f94850bb6439c5548575115a44c2873c5dd155515d637082ef0e0e0e1c2e986e5111215d4873836a8aeb15d454e54918dc217ac18a51a58e5e2f7c8d2548f8c6a522ea4586fca91b1bf492494872917093ca44cd1b07b6340aa43c5db0bba18d2a42c3a1149952061d08a4d0746196450f8ab10e9a1d143a183ad0b1a2a74a4093230fbe2114a41c57b08c62982a40c171079227a2a3fc25106c151f6083947b8132445aa3cc5db0bba51de04180810c6951d6288933ea8e7211c8b4836a9aa316bc6a8547188b251be07b84de8e07013c3818de08ecb1d942ae4dff8c9e195c1684c758abe200441b470398ea31cc02980511c4a37fc381860d0df61bf429f93e6a8db079c1825397a1be517485dc6850bf11c0e0288dff00a6389463a8c730e06089c01881e728ce42ec0a44e2f82ce4e5a381c0531c4a021404087031c5e14fc216803302911c0e0288dff04860914381546b820a04aaa34c3e5080d1fe63fc8836a8cf151436b54658f461e0c08f50bb8106020485d54638486089aa30c10502c60522a2fc60d0df551760f0820ca8b703cc8505459860209b41be54578bfe092c2fc545589d215faa29c3f9283d51463749104a89f0e548f5544d83721712a25c5dd288d51261cf8728a88f13b436b54458dce13a483652dba5b645eaa21c4e9288522a62eb88a8a8871c54a20d0e922dd50fe41e916ea87b4a3c887911ca8770bb43778768a8730b746815437908a19c493153c7846e4f1aa1ac165029550ce450884b0d5550c62138548a3b31b9c8ec542f88c21232a16d16911664412a15c3b7220950a630d868d2239509e882864506d1509616e828489ef045427b511d8cea447295fd36b05da4afaa11d29308060f942a45421a372210aa0fc5ed08ea5076407885ea0f7102c22a907aa83748d437f541989de1beca0bc4550809505634783b326e9504e3158700a823104c86b85af115e205c246540f826a0d1aa06c3f108e9502e8b79409908a228c38d51c1a3820f72a03c80f1101501634786730992) (ReplayFast.packedGroup 6 0xfc0aa804f088e4ca288fc151020606348c9813aa1bb129488f509782d64dfa848c4a90851369e03f909083f708ac0ef81fa9b37094412485fa9b3312a49144d5189da159c28d4d35a66e048268bc1db21ba0482657c449095249d2625c0f7212d0ff6020843f22a50e6e04980bc825304a41eb83d31b4d04a66cc83d11b3502c634383fd0e5a02c4015839b0252049c2c147e396f60f4c68e478985560ac42e3c0f3016904a634383fd016200ac1cd87290da604a437b832e8737198c2ed85e1176e02d403e80f304220aaa094c0b101f61a1c1fe87290e5a1b4433186d30bb61774138839b021a171c15882af176e0c1c19786f50252460c62593c508a252aa2e3c0b107360434015868707fa1ca433185db0bba177c05a807f00fa03cc20286350556171c380439b81621a1c1fe872d0da21b4c2ed85df022e0e6c9c6807f080a52aa1cdc6d101621b4c08b80fb0d0e0ff4394874d0e5a198c2ed85dd0bc2177c138871305620abc5db8247060e0cbc11386f50f121014228839a8f131b44a55439b889215341cd87891556460c54888490f5714b465447898bb617741cd8ab1146e0edc40f439baa2635a4a6c9501023e1e243f1839b07a20d8ca5287aa98d703840574c4baa26323ca6c811f0f0e1dc4a868bf19896173c6264b7b87ae0f4468547ab9a6a173c6994129997a04a464845c7849217842ee82270f56532a058c68707fa1ca43a686632a221cb436985db0bbe02c4202845308aa1144224840900e2020c04284330e0213e428a91172152198c32c86610da2176c2ee85e1044e171c04f84b305aa0eb4a2685491ad22a445558a730826207a2e3c5e10bba089c2ed8211060e544c33086d10cc61b4c138838316f634a42e383cb1ad2460ca664b7baa260a6404b94e129c6537401e8125296e53ac07f8cb695ab52d40ea94a08f570a6465745c7814e34a40a2854d01a2171a22ec09f222d04a60ab827101fe047c3c387712a1a537c14c8c5281631a1c1fe87290e9a198ca88872d0cb2198436886d30bba1784138858315aa2dec1c180b10dee354428d9117246a0224183835d0652089c15891c70252025c16a83cb0316117426b844b090212e40df8bf11a2e1eac06d8c710bb617746359183a92e2aa268bccad1932317c673852d199b036c9b34c6b83b21eae3d58cab192e3174a768cd08f574d2c0ef87ab232e1ed405e93d718e12fc66348ce3199a036c05e9183269511761d694e3238e176c2ee845d081a2fc4a728d69037e462c6678d3f19ca31ac6ab85eb03be036c0af8d16a317176c2ee80e90b9e33446a08ce7194a17ac0ef81511a2f2ad49dd8ab2991f32e42e78cb697e3176c2ee881f95622aa4555949726a102c6369866316f60e0c2c195110cb219842ee85df04e21c042b785670ae214440a4842d065e2edca6a90e7222e025c05884b3010e16fc86581c50796207c14c8c7f2316285c50f89d907a2167c8f7481f8da60cbc647949f17e2207a5bdc5830cc654443698b7b0dee14441978bb729aa51ea5dbc6632a492dee36886631aa2146c38090bd28fa0ca41584ad58cc6544432c86610da2176c2ee86f50de634eca3c851b222e536c84f824b0c6a113c22c950905322b5404f84b305aa51342a48d6916f6345ca6491a514d52dee6b486d10a9217745bd8c0b18462fbc1eb84131a412b5688b86610cc61b4c1c19213176e34a41608ad51a160f5c68e4bf197e252129f8d48527e234625bdcd69234a2deaa6dc6d3065a1c04a3c812a9aa3015c6a8543f89ce50fa694c0cd014d2ede36885db0bba1c048bb8d3b089e11649099117019a03440a285c50a9a35a48d28d1716f70f5c6944ad595aa2dec1d78bb695ab2b540ea8ae695ab0ebc0ea8ad49aa3196433086d100e2015402d806b09c212cc2a685bf1ad23542a69cd110b9e344a63fd505198a34241888c7e97e3540c1868bf11a45207e32c8661095e53846778d191a22343c68b86a90b9a207aa5bc157023e1e1ca75915319b3036c6354caf8da60c1c197834f0dea1bdca5b94e12a263364a6d8caf19ea32cc67080e701fe0144a744cd98866439ca7f4cafaa2653bca6d8cd9197232b465784ff00a2039ca794cd981fe0f6466c8cf900a2534c0ec94e8aa4b0ac49b782aeaa471b441f884ff0a362a12a90c5112a0d547e23980e5015d54761868159023d546e0a7951981fa04eaa8bc457278953fea7d8d47087a357a8e3d4ff238e3352a8ac3112695462ea778d2b198e320468f8cdd1a4653fca7d81570bd601440ef80e92315544e0af8157191552dea7785dd0bc234ac6788d091962320468f823b01ce0924a65815701fe1104183811f0f0e454c028822719b904a6343866307fa5444094812729aa52da6a8cd511385544602380430561543e1eb8c40aa1b0384a85c08d01555426a848d0907b233baa84c3d707b633c29b7c5db0bc24dbaa83c163020a04b2a82d50519020c2c63c5505861a0c3c663550399ba0c3463d55019a46173c69254ff846e08c466054fd808200fc66554fb888a110469f54f983be4622a79d4f30ebd53de07080e9189553d63b1875f0ede4e663c19398a9e71e0c09254f18a2a1022a77c03d00823212a76c52d26cd2fc62ee8d2b19e234a469086a917e153ae0748157007a1e1c8a9844529bd5356011806b0169323e32c8661095e)))) (q (q (ReplayFast.packedGroup 6 0x169492b88aaac2757cc9fd5611813202dab07d11d10de21dab06c38b13fd4fee17d93fb020e420c9b6832ea7f70bec9fd820f01020924096832ea52f098494b560b82ca051ab04c69d059a4ffc309560784d24342064c0c9096158160828146ac0750d40a58163065d5806179817109d2425496155ff8dd2418484591050c8a4272afec6770db217ba9ecd5f327b157de1c4866f2bee1d74a0155fb8d1e0e4c16e94a4abf30d441d78fa6abef07d412c9424abeb0e3438b889921160ecc374909d0c8a49eaaf0c8990c8a5782858c5ad02e21cdc39a86450c861afc85855f3805a00c40c055f1805a09843c4527ba4f64412a01c2ef071e500aa91c5532a454cd62ee9334a10b16e484252e18e224b82af1c6712bc50fd60ab83f49a2f055c68b4f6b82b63daaa9bc4352a6d54c60b49530abdf177436b54198a125062a05c591281557b62ee93e68527176c14952198e22486290ec05b2439429e23190a6a14b011c852542d8dd250b23fcc4390ff15676338959c85a70684169473387161ccaaa3c7112a8d4d9e0819366aab3040caac557b820655eaab7c1512add04fe03a813ea7a305449e852d9820a4b62a08c697282157ae22884d88d7b18fc35e516589ce4592925c6df249541a63289068abcf0bccaf354518d1e5142aeac1672ba90a260ac8288aaff037cabf54eb81be53aaa76c0df29d9537e22094dea6ff05549bf551584565452a68c15f29a11f8e1a787e2a7d3055c090538781b24e1a9ebc23127ad4e2611a93e8a5fb11549c447678b424bf22ecc5d90ecd0f8e2ec83e2abb303ccaec55c7889e571aacac39f2b2954ce1249532aa071154a815569848a55a29a5c22b26952ede3288bb69b3306dc6cc48a98d2a22a29c7c44b271d030606c80c0a693091c9a448958dca2252448c14f1121208e372882290d701144354859849a2162381c04d0e0551a62249468a967114ca595275889249d2870c44921c1433e02390ceabd31a8c06982d4a85b0ef4a1690eeabcf09641de8368abcb06540cc8e0eab5b0bfcad655e3a4f65142af0d08b06d1577e1d18728abbb16a42bd55dba2ea0dba9b9c6370c7a4dca0c2c24d03095766123829905d11fe60aa83e10a5a0ffc3fc855eabaf221c3e68344abab14e40a455d382d24ec2ae8c0f50171573e2258497085d57362fc820eab97021403f82e883f308c42f581df03f157262dc854eab8f183421555c581e2127c914c1b72451570e32a84b4ab831a8c259536588aa4d921fdc1610ec5002e02087f70ec6002c1fd55bf81e6562a835c0d9011612242e694ed20d6133aadec65f0cd212e2addc0f5271956e6163866aab6f063c1cd40298052100aadac64f0cbe0aaaad9c02908091dde3bb87809897093c62540a5814a028c33555b18a1e5592ad7c0a508dd56b617e8036ab571e8c0ed55a98a761702ad3c49f09b5569633e846308e94a8638892a0ab471a841e48744ab430bf417f9136ab3f118423a559d85ba4a3cacdd10f0d6155c6225842a85a753a4081957085970b4c32f82caab33175c346886eab2f1a0c3965595a1a2564e32b872cab23445c1f286d7060200daac7c5df0bb6101aac6c52d1fd1562e04c90a09a6b03f469a554d887a0f84241954ca73f053c9cf53d3880655941f384ae8fa30c3c1ad93d30fa15626214952d0859561e04580d9015956161f0955aab07010421e9152a6cf024c06d8151031a4d9c9be85912ab11db63b680acab031134043557f812653aaabdc08d007603a40a8818d009e1d543af957b0f1a1e648c8813b027a05e40bb950d015a13a48e5917522f123f60de88fcaafb112c24d8428aadb454c41b85609ed755b40904f5f9ed60cec7af557b81d2173402781992af3454c3d381daaaef03d405a556f831a076a3c5c4f927290ace3c5883b2add0aa6154865705654e8608a93a087eb022c03091910f0602b41fa8120aaeb126c26f5573896e1062ab8d07d027555be296855eaadb1e2c41d855eaad7439430855698c1a089aa32d46503b5559e10690bb042155961f284490805558e2298572aac3039423980acaabf0234056555d8b6e5322aadc437082955660a8818d232604f2a8cc251010d34d60a78d352a31555e1218360aaab195425c55538116036405f5551a7c6051aaa7c10d02911ea621e847314be1ea42d18a5caa9b14bc20a554b820a38baaa4c10502911d2634f8748a12f041c84b53af80a64ebaaa3c2fb21a5551600e8025010d550e0f18304aa83006c0118086aa7f0c6c36b5525836654929ccd191273154f603d807d06320d82a9dd3e323dd54e61f38404aa6f014c1f09252aa6b097c82d553386360842a98c12f063a1b5aa97c199298554b634d8612aa570c9c91a552982ae4e42a93c115030d42f619390bc8137026c04e866aaa4b14f4988550588ae059c29e8572aa0717d420254ed8912067405f545d847e5172a75c485017d53a60d09356a79f00f49e754df87c2181420b531182ce4c42a6ec9e113ce16a44f954db88ae1382a66c43507c210541fd87f50ffd532634f874aa96f16dc8a647338766096439954ab8b6e442aa52c6e9076e0d448319104a9430e8c9d5549f87d21022255c4a3095619aaa3dc2b9058a19aa9ddc1b326214dfe296813c851303fc187811e85070a0c31e8288a32b076c8ca855ca3df059c29e8146a317) (ReplayFast.packedGroup 6 0x5d5e6128593183546de8db8714aeab0e2418a57538712289aba8c3e508095d3e0d0937c8d871b0c8bc574d898a1ac2ba5c4c90ce61ac2a17c68f0d554ffe25e942ea35f05548d7434d80a2013c1a647d58d561f5423c53f9a5aa4ffc9fc574987e217caa18c5b9286157c610095f0a7e7082c9f992aaae270bcc385859309ce5c4a5e2c4c509922f1259bc4c9166d5c9e3869726ae8f114c28e522da45a1ce2a13d7310b52509aba2c46d0969589e12f9626ae870fc428e55df8d0e577ab9cc6a32e714cee35180d3042e4ceaba0c6a325e948362238762a163483483a90b0ae7f04e474b573d8cd20b3ab9dc59322f15ce606982ceae6f164c8b850718b3a41c2b9ac4270aa15cce2ce84c50ba15cb612c972cae631a5c2d48738adbf0bcc1de96deae5f097c167572d8d1e50b2b95c69d0c251086210854885370a2c14d866aab2b160caca5729a6e649ea31cc4e70c715c9e35192f2a7eb0fc4acf437185e60dc29afc10f029918e69af86390c7e4fd438a55e38d1e578a998c1b726615c963388714a5931754964929eae47108c1f757218d1e1a5c5f6571f80ae01540e1532da65a227ab8ec5f92aca49e2b8dc25928594a0623086ab2502123296fc89f113222248a592deae334f8c0a6571782ca0522b8ac45909b1503e1a7940eae2745c4b7188ad0c7e2222a24c39f21a2195ca24535f8e0a221c44488ab113e4d7a447c88f2e2313748ec52e9873e4ba2b87c68f23b15c363519666ae1702940c356e38e121cc445696e311555bb6b768b0aae1322244208576ae0f1d143a3869f0b815c1638b863b2c515c0e06981caae03197c15756ff85de1af29afd35f0e29182e349860a95fb169457e56fda386478259fc5db219e0cb259ccb3916a612fc59f56fb8e661ef2b7cca6107f22aa2b78c6812de15bde18f86d6adeb1f643628870ade7011c0228332ade31a5c2309374ac0b422ca014eab82c65812700ceab032a3802b73d6e71409448e8919066addf13e42c156ed82e216b497d8578add716c460156e9908a419a595cb2b16660e545da56cb9d06413c27f902ea6c35b2c9b056c9ad922abab73c397155d5b962d491e0adc72224b70d12525bd1af638386bcadbf4dccafa56dd8b4a4a1ab6dc68f0ce249ea9fad3f511315b6655796d7a53e2aa2b6ac2eb0e5a0e1c1b4542789ba45ba364c7db284d1af635e86c9111245a4a13c8ad284d1af632486bc96570e341c48b54963b2c745aa839316552c761ca839716395b4e7fc8fe309fe39a2b68c5ad250d5b3e227854ead9b3f441ed8f9ead970e341c58b2a9c37029470d56c9872a287ab63cfff1c3a06ac7635695ad2a0e12b62c5bb227d5b0e8ba92ecad83114420556bf82e2592ab5ec1c30e7e071299cc0fd029e4ce2b5dc3c92d7316f4a6456a7873e5a9ab33c0a52ccd584e262903eab2b0e7cacb94a1073e565417d872d078e195cb0956b7878a48cab5ac6990c214bce34380b125e55ace229840aad3f1a84b4f56b190962142b57c6830bfd5ab62dd874aad3f16ecb4f56ab897a164441e9066ad53012402385fead4f0f14b0356a58b224782b51c61926015a86350969f87921d2a925c4e724955a760f082acad370e545145699813602dab4bc4472ad95a5613183aa8d8b192436283688ee70d6c3b980acad271d443b5569182e22a9ab47c2d705590e061c2838105f60eaab46c34b1ec55a2e22287628fab18641f885f88ee71f543b9568984d20f0c1c0568785f65862b42c35107b9459e8b3928ea1c7438c1ad5065a116452c1c69064ad07016402d8616a92b19a41564f7788c611ea1a5c3d31eed0bd61a3834b05ea0144a4a821cad0302fcb3fd19903b51db604680e10ed959f607f811ea6734ce409d546581fe055ca32567b807a0104282481b8b6a1fc440d567985ba3dbab31c5d72cc559de03d94c6a3a300cc01a91d0aceb12fcacf5407a80e11d2907d20f0be559ce36f86732c86451ab38c3f90dbe175423186732372203432691470d4a11d2063c0c701f159be1d792c2a83b507498f4609842e18221b6c57d0c960db2b32c6912cc959b604c8186acd700ac096566981d25562b33d3a1030d599625f86aaabb7576cb2551c187164704a0155f9871257e2b31c6eb1111598634c8612acbf114c201565d896a596e32a86690561596602380430551595e3d281daacab1fa41ee447188e21ac2af2c38b14193b161f484550805386e9d0818895972b941c58aca9ba70f5c70d8ec5033a374a70dc199032a386a75dd5e51d7606746e8565384c60bec1ce8382a53b0e7494e565189ce16ac233857ea2a31a448a8564f9f360664756564d878a09a41c05321878a4c82b1fc6df07f258fcb25c4e708c615f2b24c09b0169591e9b58a40ac8b1e2404c82b0ac874fdc35656418ed2215ab1fd4210be558f61a78700ac7713e42c4563981e602e2b09d6130705564eac98382ac6f18ac3094e199c3206547615121805e4482b1ac3e7080558ce1e19606ac6328a41c98a0e825f05ac097562f80b6109401b562d8cde186ca1493f725fd58ae12782e8ac53139c2be5627855e4f8497a562580ae01540e5562381ee0ba2b10c3012be60e12143c675050d587e38484e7110d587607782e8a8af17fca2b820ca29f1a8c8a7561b876e5142b0cc26907860e12b0bc3b90b5a1cdab0ad1d909d2)) (q (ReplayFast.packedGroup 6 0x35b46768d63309603ac0af83d929f234b442d8cd6b0cf0594aa29242b0cb1bd437c94a730c7176c2ee8459248160fe2ed85e1307d61866678c3b08e6332a635d19118d5617e6218d1f08e6348a543ca871925617664a819518b5342e6778cc504fa3102664c3f10a35320e6648d0b061e320ac01c4673005616e63183d718c9616666d86051a1d615e15683a8a97717742ef853f0859330666085eb19c14606289984893a3176c4e889cf01ee093436986cb0bba112c8c08185297648728ebd1d723d5615650781f51571614e2ed85dd157e186c55c51b7a36e17b25f9c68d0d222fcac28c2ef0ed131f663e84ff19e9613e66b8d0304fa3152c19c5db0bba2f5e03f983296531774594866f17ae308c59884c905ba1ad25ebc66f0d1a50a435584c916592ca65eb942916516136346984b8db24442c24c4532b1d611e3548d02b08b1d3c37e5843820a484ac20c5db0bc20a5cc1fc247041d33ee67d8d70b07b334c2f58d42b077311c65980e102ae5dd2c1cc00d27d160de37f845b22ed1176086845cb06b116c31a4cf39a160f6c679583380fa18d2c18c1d513e545fe22b917eb05f19c4894582da2b2446c305582ba08e173482a5829a09e173c82358279f3e0f5480d5695ad2a0dfaae1c64f2b856096342862b0bf54cb69968716b047159c37d55558ace13b40b481651aa21534202842321c14b36193836090cb225c43288a8a2a321e4409869122a2481416b92cca06f193caaa4e31a08638c42429036a07738ac24590349c6b412481d84851c695d8ec0f9762b0434564528581fa24a1d5c8bc86b923b5607641e9226b0371184a085819889a38bc29f80330851605ec0b85990b4a304ac0bcc090b263012c0ac6e9076e472289ec05700b615424cac99b0db644f24c9c995132600da89ec989227a274ac09c3b7226160461d382b0ad03022cb40580f87b20f547ee544b863a512aac0c05b2b01575e0b293baa8070ecca0151a385da1b8c1a895d68923119cbbc91a30921388e0c78e228d931f14364580d889610b2c05c6e70b621ce287ac6eb21e9139627286e70d7960263728738a51b139c94658078bba109c34d97350dae185c9f1946cb00b11b406784b8b00716ac2bd58018cea583abb4c6752ed2509223fc8990e3511de23f863b08ed4dc636c95f48faf0ecc3eb98010d764dc2c00d1050d6e1f5abffc3bd28a15ff63388716aff719e436c8716aff32114458884722d20ecc9ad57f78496083a136c30104da0e12bfacec7032a3872bf9c4010a3943d634a90f4abbb119caee5729813200daaf0c6c70d7e1ae41c683b326e65ca4af08716afe3071c04f81caafdf5d6c52b57ed808e01141984be997be2fa2804c32d2ba60cca75fc5cd201107de70981951d7d002600481f6afd70144a7c52f182e24bc43638578afd345a41b45289a2964a2226ed6a509ba5f1abf3d1b9228d5f961dc83b713b55f8e80c819b1c615f861db886cafbf43e439b57dd8b565f629adc7370e6a19149ad44a38cd2128c16a57dba53e227c41388a1101a139c1fc92a72b4a172428057d9a45647823b9c0e103ae1dcabebc4e707f21412a0ec5a9229143be1fc941d25d5425638382f3212a43ba889c66f07f2444c92a51bd8cde0fe42319067099246f2b89c6e92e255b7637396dca7d71a3c39b5081898a4fac44d9080afab169c8bd5113a22659d2be9c61b2ebd5f4637496deaf9f592c8749254af9b014c028860aaf97219c30357c9881a085c30557c78d2e16a439857c582de5942be1d06728424baabe0c74d29555efe34f84aeaf7b1a3c2d886e70e615eee226842ca61b0fc428b51c38cfa1afc35b91c322f14b46884930d0e6a211435f973a909f213c426912520c25cec35f8734a4c7159c2e05119a64a4e7a429c85322324b4439b88450d6e18dc93157b984fe36fabdbc09f03115ed636c928eaa331164a8c57b39c6a0654772510b8e9a442abd8c5bd22155ebe16e9150af5b16643738872af57131433885d111361c52bd4c5a323895e9e2c99286af4b0bb43718886a8571ba4a1553f984be4fe2bd1c7570e355e8620e84b0af3f13b42b3854aaf3b1d34912579b8b2615ec26e886caf330ee452b54f9845653e29e0c7910f724f02bcbc08b01795e5614e95beaf274f8c0a257918a721b5abc7cf991caa13fc7c2578d87424eaabc5c3d51f6d5e2607982e89a5309a4694578784820b52bc2d14707f25072bc1c2fb0e2209a4b1983832f0302940c0577f80565df603d812a8fdf1c2491384e90fdd5dee00c879f02ed4a8e13492a2aef313a42d1916eaeef21442e85775a34e5432bb9c84b0fb95dc68d780030ec958861c58a0eabcb03f49e75167a2ce472aaead10128ba184a858c3bf21612cfe3698b3eab2309b4b105533871a5792a22c593288904fe036813ea5d71b7c975460b8dca182a979c70d25e5451e36f914682230444aea52ff83c654ca3d4c5cd0f51217602d95908cf719ec97f81f510b95dbe0ab93ceaed719e4bb5464988ae13621b7c841108e22248b4864906dd1d1e3a190bf0e8d49b6936847caedb1a0cb54576b87f25d92bb4c75d06d15d9e069908eaecb12f4acf5763909e1742bb0c691098a1aaabafc68d0d555d3e049974eaebb0fc430c924ca70703f49c151518ce64542badc38d15895d6650795df14512fee5fc859317f5) (q (ReplayFast.packedGroup 6 0x137c85c84810936351463381ab01864f043bd4cef886e34f2662c0db18c30b0463347d1869e2dfc3e8833d193e3214665830f03be0564a77822f00a22d8c616875529f21ed4138821d193a351c3028d3d18c211343804c618bba177c21694bb0a42151c6a08d450b9655b2616c5db0bba10cc5e091771a8d2f0621992cd087652ec69e4b7f8da66104197936e8fa332140ac822f1996077c3e84b6381ce2d8c67a4b7b812e516a5b1c3d701b6038468f8c67188e2cfe04b80b2966b539ca658c85060e2c9e0ab811e963f60fc13880aa9627487469e4ae7845e0cf410d49cfa97e34324bdc66305aa4614168495181b6039c63047e396f61f8c6844893831a063c62c427596fe2c7c13a83b530622c3a1bec05500b20b5213acb1f16fe0df44498b1304ea0ebc59a8bc1072a0d441d38d0886fb2c7c1d6818b11262c4c5bf82750cc61b4c2ed86510bba0df467c89cf00f20124023804312a20eac1a882ad293a45dc68c489396262c7c1d686590cc61774449909f059a1d3c9fd489384ea1b4cbf68b1316fe2c7c1d686590cc617842ef832d06620e1c449929d075e2b9c4bd8b2705a2033401b812721952c9e2ed8bbb16262f0436c86770bba294416b8bbf0c361a34356910f2ff9224e13a86d306620cb45898b1f075a1964331889300b246141688cd5070a0ea2449c2750da60cc41968b13163e0eb432c8663059a0b5402a889295cf0ed41d78ae6962702c45bf8b1f075a09d436985db0bba30b459f8b632fda0e7c5288bbb164e0ed45738b13198a61046c74cc58cc617746629185193a57a468c985921c25272662c6590cc6342c1684b1387a62c7a4e7c5db139e33e45894b3f96fe2c7c1d682750cc61b4c2ed85e106fa2eec5938b3f0426331459a4b3f8cb2198c3698b3f065a60fc1664c2d963e0ebc5bfcc2d16fe1d3a449ccd511260ea2616d3fb19dd2dfe67780b1193a2dfc58f82751a320f346168d7c96ff17745c085db269a2dfa677c275163e583c1e98ceeac1f0f5458fcb1f148157f63469110a69b186c5c24b1f963e4d349fdc2750bb61774c1b86fca30b17742f08241044d33e667c80590cb2198c1e1918519f12c7e58f874ea2cf1b648b34d0ba65e342a9a6c275163e1d3ca4450cb84ea1614a4c4cf98da633e26c7c6630cb2482436886d30bba17842ef909f06560b3c16683cb019a06ec0da934c9a3b0e141d34cd5808a17842ef809f020e00da63ec375074d2ca6b4889f2963f2c7c5b1839f0162176c5078c7d1586295c55c8b292ee6472a64ed8332c552d8e058960e965b09141134b1f99aa4fec68e8b63165a58c405882750da6176c58f95fd06592c7e59a8b1f16b2472c3ee8b61109650a2596d3fb1a3a2d8c0588275165a583a5b1c2751a122d8c1a8827514522cb636986630706342459685dd2fda0cb41978c29213e363a5b1d6312196327413a8d09165a176c1e5818b036206ec658950930b6024c15d80db19ba02f43bd87af2c862d645b18b3526de1b6466391672695590e36985db0bc25fb4196832f2692610a865d63104ea342433186d30bb619442ee85e1067a3374113909f048a432c1968cc71a562c7c5ac8b63166a17a48b3563184ea0d446844b2d80ae016459653fba7f6590c0589630ac875a6c5624ca1993232a43028ca0a7f7245c3698cd50cc64fec1c196430e265fbab21c6d30cc633549fd838304ea0cb4b218bc1016257f6c1f9508a7f74fecafe5643ac4202c4bad55fd84ea1b4cbf6832f020e445c04f85dd065a427c32c8663059e60fc0588ac4a7f709d436997ed065e041c88b809f0bba0cb484f81ed0cb2198c2ed8ab9059e19dc16b8ac318fa1a34b2195fc9b1f4b645964cd58bba2afa662c35103ea3312610d47d00d6562a596cc9d067a33724dfc083010a0d82424c6d92f5109d613a88490892363a424ccd5016209d46b689bf0bb617746c7807f010a114422982e9157e4fec42485cf18422cb4613861b05ba33fab07ca410bb631f45078a29239a2ae26c7cd8f04e94fee9fd8d4aa98b1d3c6b954398e9e1bea9aad355088e11146ab5355a6aa35aa9fdcd5f0c0a3392676cced1af94b3622084471a81491e0b492cc9adb17742f094629aab10ac69e4c798bd6334427f8c7899db33b43028d5499f330a4b0c42758bc2176c13a8249041e02c466ac9bf0e9e35f463ed853158530c6126962284eb2b0cc298274985b34ac3918d7093a31c8c3a745d38dee145a13ac9d1137e351c6168cd50da2176c54682750e9e02c439198550a3a0c9c514427593a226fc66a8c31158634ac3a785db157219bc2ee8abf0d1a174c0588a0f14d62a9c13a84632c1d30b64df8cd50cc61b4c2ed85e109f230b4695874f01626154b108a2914ae4fec1c14c2d89f230ac64884ff0dee35aa615c32729512cbe6be8d490bd6335a4e8cb2f0bba17841268227137e19842ed85df1afa352466b8ced0bd61bec6158c210c0a07546aa8b13248e274421594ad229d2cbe4df86590cc6176c32885dd0bbe35f46a48cd71a0617ac4e78c2d18561aa416e86fb1ac62cbc0b6918f20de430c67682cf0c0a53146aa4c2982f605f488b4c2398fa33e24dfd8653066094461386f5137e2cb41749438937f0944a3c8361060e61942ee8c23184e1a342ed924108b210cc61089c1137e1bd437c85e1044e186413880b11852) (ReplayFast.packedGroup 6 0x4340d64c858bb617748bb4c679ada1c02630c5210b81311e3918584985b1c8c2c34bc1a70a02aa3cbc13d0f2e20ec2b04b7b888615825b1c05700b6153259ac1030279273e02a92dc8fa30ab41d54563a316158a009cd490026161c6a145d3acd64282009c0b10bb617744e78d472306004c67a85d301621bdc6188d410b9e34fa2e9c7d11a19004e0098c850da20f641ed8d1f1a1a1c8c2e98c2a939f327437a89ce964f14446154b1f81ea02e40588586910b015466a44118bba177cc0642e3a322542a0d6c5e10bbe010cb9440c38f02465c032c0db2b6d005e04680e30155004e0098d0d07a60f6c6988cf505760192009c0172322030c1718cf501ce10440ab81ad0f5a1e0c1ea83d91a62347c1ba8b1f2b1642ac13880b119960e9c18388850026047a58fc1ad05c633d41ec8d1f07aa34c41ba80e702ae005c3c191910cc619446238b1f01564e640068307166a0ab41d24b138cf2507a208c0f501e2311c6338b1f011602aa171c411018603dc12681190da2146c1748d43044302c42c541ad996606b462380c3002e4644a868271163e30c467a41ad996603fc17180c3002e1e0c0ab811f060e532c66581ad044208dcc318d46835b030c2ee85df086601840d686f91a8e2f0421d8c9f162634f43c9842b0efa120424d94e918cd06b607a80431a824b340d684391a8e059469e825121690b8e02882e2844332cc07f80170f06055c08f83072996332c1888d1f0442216467a422182ae32cc01e80e70ec61dec11095b718cd0b8e6b68ce0844300f40ab80e70ec61e9465980430186046436886d30bc2177c02a8097006e045c47e8d450326076c2e58b268187005c3d6803d1ada338402880c3044233d4116815705c52c9e6a084118dee3522171cd3f164e10443b1877b05c609c458f8c47265e319cadb961119652c9e6168d48963f176c2f0827104fa4db466542218442319c5938c470116005c3d68d6d19c2030c02884111a7e464401e8157163e332cac3822b0ec61e943bd8b7b03362d8c6984b7b817e12f40ed4b638316342c0c78c9f248a32ca593c22118ce005c3d68d6d19c2030c0288411007a176c2f09349199608ac59397951966024c0ab818f0ec61dec05e4b278bc2176c9a48ccb049a35b467080170f5a1e0c08c86d31a3e0ccc188951504e2516c04c8cb301fe047c0a78875193d1ede07f8b268443005c3d68d6d19c2030c3c180550442332c0ab87b70086025c88b80fb167e347c188811e8f6f35b467080170f5a030c0ab87832322311c3db8271016202ac0068d432c7604823dbc0ef049a0ba2110c055049a005c8c885db0bc2011ca65820f26920c1c1388c472732542c0a78cb308ba327a061cd3f0bb6178407580df01ca33d46338c47167e4d245bd8d1f199609c4a8a40179ada33841108c9f029e432c01e80510f1e2c4c3af80e91a7e030c623878f04422c4c64f8ce10f6e1ffc8738457089611646a08d3d1a8e14b49eb8605002e1062589cc9f0bba177c2198411035a1be46a3843b1a7a10ac2168497093614846a28c67035622420d6c4330da61b2c2ee8b131a81030e6708221193e053c8658051007a1b4c36585dd035a030c041816d1a8203843af8411162710e4a5c8b12835b1de406b875f082203c40d68c6688234d3469f40c399c2088464f814f219603f4028803d0cb2198c0618cf5059a2d8c63380e30ebe10cc3c786d30d961774630813d0a42363c90e8d451a7a070421b8411081e34fc24f8af098c333bc0cc8d4496c7038c3bc9797035633bc6a240c38442327c3bc80c318ce03640d6c1952f2d030e06182c11a61030e6708221193e053c86580510f6e1e3c01e833f0436546c0ef81a3035a332c6598d45008e2d8cae280c30ebd08861108d3119f233d46aa8c47198a31826aaccf919ea09340b281190da6176c2f0934910b242a2662c779044234c467c8cf5198a10cc0b28ce100a200f406c97970316052c2b58d4102b648ea662cd55049a059402b9867010e062c0dd804318ce311c66297969aab17742ef807f01de03dc0798c671a7e311c0608481090a355267cc0e719c200f467c8d471782055c684534d888653fc37c8d40985b1aa437a8d4684433524670822119ea08b4028803d0dea351c5e0815701ce1d7a110c3ad19c2014401e86590cc6093411082750e8a1d2c37a8c2d1a8e1bdc1188d4102b61d7c06b80e905d234fc13882d52b8a23f4c1d42218442352291dd0cb0ebd088612683ad02ca338402887b7007a177437a8c2d1a8e0d8437b82311a82056c3af80d701d234fc618923b253a34f43028221077a294291dc6630bba177c2259545085657a40a250cb846233e46a34cef99de06546334cef81ce06343af8cb32b8a34fc6cc8cee9b1f14842ee85df0a5214bc6a097bb1a79342e0ca8c609a130144118875e99f31bd46a44b638bb609242ee843316c649046a34b63a59a53ec21d80f72b0234f23e8d18500cb019467040c381ca34fa032c15d16c6030c032822f00a2176c2f087d126924dbc62383070076438a3e8c051199653f40ef923a818701943e88045045e014433086630bb6178419e8339193e34c402b810525b2445c0c581bb0362029c6338cb326920574662839b29fa4b1a032c22f0bb617742198c2d193e0cf48bb8c2d193e019403084331a8e53fc21d80f71a7a))))) (q (q (q (ReplayFast.packedGroup 6 0x176c2ee80cf308230ec2f582c1188a0e140c88a51162206f43a58cf916f9033e61c82bd187a31ec62986630da6310c1c181fb019e0b0462240cf8bba0d940c88a5113ba18140678c85189107ee15e8c3d18f6314c02a85dd058231141b28191119a29444ee91170c0a050c2088c48835b254407481ad197a2cfc69182c107a234ca0d6c951230a036c63381ad191231a4009895118f631c42f085db269231742f5806100be317c30287010c4e21a43d68c3104e207e20d6c4572786004c06d8c67191231a41f0895118f631c42f085db269231742f5804300c2035c32c8661090212e410f8057035a115ca82816709f2021c1ff82410fe6317c3fe94de835b010c63385e112a2176c9a480db18ba322410f81ad090231a40098c7b18e217ac33186d30bba20146b6885918be31941c194df0c0a1ffc52887ad03f60e3c0fc480592a231ec380421f8902036c634801312a231ec63885eb0da2176c62c821f08ae31b42a6852d1525087e06d8c590026254463d8c710bd6176c2ee821f18da52e42968c0d0c0a461462f421f81b6316400985eb12a2017c06b85db0bba461462f94df0c0a20144e387bb030a087c6314c898896439a643c49b190b17742ef957098f711646424c7787c210524a8c0e701d2254469f8cf718cf025cabb4c418de652223d5d1910f0660e4056476581c254a4992955e8abb10dc8a940638876454a009c01300c64604a598ce080c7004c2ed85df282e018a03fcaa919662aba031c70100fe018c6b582311ada339a031c07f0e021eac03f855d04621d9438080132946319c67285cf1882018c02f82290bb6178463d94e1187a471c64c94cb041e0c1c13893990f46076c0ca819718be0b0466f4c4180c6017c11485db0bc235b463d8c3d238e532c107830704e253849cc87a303b635b48e3984119ba0f4466f818b05764914656818f0582317a2aec76500fe018c02f82290e02004ca5193550cc6176c32885e129ca32442ae94cb041e0c1c19282711a56310462982af27321e8c41981db03160f4469c8c77286a14842b04c77995206541608c7098831c0403f87ab8aba176c2f093491ada53823b2c07f0e02539c2aecd6d238d01fe009855d0bb6177ca7880130bb6177c6a287651916544c38087ab1a86004ca518d5701d24d542b18cb900fe327c626407f8eca004ca5193552a26322c6ab80e90e021eac6a1803d0ebe1e0c6b58d4d275e1e9403f93d127d2076c65280fb0813062c921407f8eca004c2ae94a326aa176c2ee8d6900fe313420490ed28d2151c27c8515194a4f44a6c44098e020d3c03f8c410eca313400994a326aa350c6a680130aba528c6b48d5701d2176c2ef8409080a13e428a80832a2653643af806927a2158c8c88807279e3294647800d002a4eec0568521097a556a03fc0130aba528c3b28d5701d21c049aa85db0bbe53c4a8994d90812101427c807f0892350c2b1938d191d1d9600994a319561d942e7870100261574a5193550f56350c0af85db0bbe31dc01e80691076102427c8ca30abd31de3b280130aba528c2ed85df29e2536262bc75f2322557a3b2c7010026528c9aa87ab0bb6177c2048d310eca315a62dc18b2869315e6a1815f09f20d3c62091868ecb157400994a326aa1c043d585df0bb6102427c85151a623224202808300fe350c0af8c9f27c202d4015808918ae00f42b187630eca32d462d877b0a4214b4a758c950316051a62bc15f190e31dc62b919d1a8132266a1815f0026528c6518c89007a1d926a2c4f90811310601e803f0076310461a4d439ada338a651c52102be004ca5185db0bbe352c02985250a5a35746518165277632dc2b194f1191134c600994a31957035c65e94f7012e02d23d5c0130bb6177c22484048ac703fc9e7455d8026528c6b38d5b0026176c2ef8563080a1124219840909f23384a57815f0f56157441b8cab01d2313c01d8d4f00a6454c11e82371a2a539c6694cab8026176c2ef840508aa35c23d5cd5b0026176c2ef8563080a112422a8433010a020c20484f919c21eac38085dd0bc2539c11391c6988330eca738c408f57148465585db0bc21eac01d8d3129ce08441958c4107ae310a655d54929811eae0af80e9295e461a2b1c0132946158c0748d5a8ac7004c670856329aa51f22b1cd450026528c6a18d4729ce1eac099946b09f253449aa94af0ac51eae36986631a8e0c9c1c186510e5a0c1ca7380132946350c9aa85dd0bc21eac65c8cab1962057c01f835d044e32b402894f9072e0e2c52a47ab8026528c6a194af0bb617748c18013294601242f085df1ad61eac0af8057020a336401b809718e1351e6a187008f57004c2ee8ca90f56556429090ec9a8b004c2ed85df010610122b1cd711ace334c2b18ca69a87004c22a948704a2093ca4c4d41831e55fa686c18d1a1934fe07380e1187d34f60af815119493486296876499c7014c0288ce29a27057c0ae8d129a1f34841eb8d0e9a6300fc01d8c3a99b3063cb3f95b6997b03a466c47ab997a357c65496691ad61eac6a94d1f867634d2686c103235d342e0c286fc99f30ef413a4cf5829e4e0a677c14f2bc90fee21c83fa99c31b442ed85df08121014229851899ab1cfc2e24ccb9afa611c6b14cc5a0fa22425eecbdd234932ce36c8677236d327e2ed85df01324ae405a41ad80ae) (ReplayFast.packedGroup 6 0x10e469801b11c2175436f89130086248c49286e905da24bcb0f88ab2c3624d2022d0630e6d010e48988e100ea01dc1b08905126e22bc45688ab2372212c3e287cf118e01d4039807700f2230c00d86e90cde1a3c46986df0baa1c1c021804700920bb41a898152f4a011427e811d1e4617b46ce93c70622038ca5240458cde011402380491c82396418b85eb070e24c416b9658926f006c499d61b118d24c634786ac925322acb0f89b49227244c1c988e103ea24a446986df0baa006c3838075008a011c024807706c2258c3748351257e390427e8f22925309c400d872f00e6011c03b82dd05d23c7c78b89d11e35244e03a807300ee01e446148e191a6006c02380491226251cbb685fd11c2253c4a6861912461b6c347943c9227006c0218047125224cc49889c904be1a3c48989cd138e1a1c1c382ad05ae52944af49138036244c9d6493391a61b8c00d804700925db42fe862b11c224f4499893723ce273a494c01b125223ecbb689d52bf62592496c5932ff25cea495c01b008e0124bb685fd13aa18644734929808e01241cc88a110ce212c4948895912a17fa494c01b139257ec4af48958cae193c389827111a613e400d8073008e012403b82e90d1217f4315861911ce26544e983ad23a62252473c68f2239238602380492551234e00d807500e60114024807700f2234c4708d51125624a4bb689a7136230344c384e90036239c8bc492991c2234c494892d1391250616b90fe925b006c02480451aa2011c2fe862b135226244e98693116e26ca494c047009224b449489cd255224da494c01b0ce224a4498961b11561d5c9d68947186a4fb44ba492d803624b4b0d893f91561d5c43f492d8cea1a3c3748047009227342fe83b727f924a600d868f009201146a880470bfe1a144968929116e24ba49ec047009227242ff86851269236e0278cee91a7234c46d493ba24a45e2469c8d31257006c02480451aa2256c4aa895d08c65854347896291a701240228d510036234c4d18983128226ac23184e90aee239e42288b12fc1234e49588ab224a01240228d5111de234c91388e69257006c02480451aa2250449e49278db2476a46dc01b12b2249c4ac893b115a22ac3e287d911b624ac49f894312d9236e46d97b51339236e8e588db03ea0bb4370839326d124fe61c8c35133a513c49f49438036010c02391cb1256097c4cd868f0cde4dc44ce89c70d0e0e8c1c382ad127e0b5ca52493dafc2006a49dc93b003624f43748049008a354444c906112861a3c4a087309287006c374889920c226a44dd8599128525064a089a30b2626824a1c3b70e6925062cc85a5135524f602480451aa22264830801b12b6258c34791d912b924ee44c906100362564493c6e913360edc88348db927e25b446d91de92272264830961b12bd236e49f839f12d922de231961480431afc439401b91b6006c489401d8baa467a00dc6a1116e0f24ad196bb2d421d34485807300f2137c0108049008a354421484f9003e006c4d5898d13661a442628927003a0e3449d8970924f195c12f96a9125e26bc36c959c803b26cc262858d00ea011400e8049124e250c4a2814912ba25c41d78e6b1d96400c80281d701fa4ef4bd19150924f4eb43ab91511301006e00f858d009201146a8897f124e24ec4a2801a803f19b433b86712d52272200dc01d0036007c010893d0dba25044c9944313512516134807300ee0bec61a961905d206dc16849418dba4eb445187591282268c4c584c52816138c8df4941a5b625f249ec945127a25044b5c4e9281524ee03a8073008a011c03b8079070e0e5484188c2924f01244b9896b12ee25bc33884e92886502c36e86d9124e24ec955897492ff0e34642897d930625f44bf8989191313a4338940a990b19f423193ed1132228c8a5875922f615dc4d189a909c63212643c6710e35321626491be98e3458c32592f098db1b5428e4c65a5e60e92631c38d2ea5317e36a851a98bb08dc22093d091b7236c4894c59a8e615e2624c6db0ce25bf246dc8db11c123d63388c4891b701d4039807911ea22dcb4f95a32d7615cc473874d11b6137c2aa89050b0a584a45bc8f503aa22da628c39f23bd31262cb9080987b25d4bb689789877257cbb6896498730e844e34c35873a477a619c08b01b22f04bcb4c0d934e16944d74b7d8dbe391259fc3f920e52c46be588a0939f19c489a49c784be1a1ca8849c580b20154334898f8cba0b5248fc91f0b5a16cc4c7491f923a16a448f495187c201a4a9b880709f24e5420a486988925d42402c0f1100921660bd83032c31201622595748f674e243d98288834f069c1cd47f381be560a22ec70d0e220e9a208c50b0dad0e3e2c98a4a86cb1ba4515421f8cf2514a0fdc0430bc2177c4e741ad89fe34d2067c01307e217ac660949d067a325a030c06101ae004c07080db12a206b4a7b8c3318f60af46298c3d190e31241f08605019e30dc0fd8c390206063410f8419096e530a10fcc87189214bc2968c51189a127c32441fb8026321c62483e1110a571461a8c51033214bcab98890819f03840d6895129ee31ec62980db18660af461e8c87189218140fd805508ba033a0fdc0130bb6177402389c50bd630ea067c0e1035a30e44a880db18660af461e94f718f6314c6438c490c0a004c32c86630da6)) (q (ReplayFast.packedGroup 6 0x16c484c4d2189ce59ea685c71b21d25de206fc68504c60e74b29820b2c89000e006800301be4b1c05f41a38206068c0bb4cf981c608b48d38016902b1bac20986950b46119c27488150919006e00d917e9853006c6144cef80365602673c01b25d1339600d962e99c3006cad04cdf803656b20c2c01b0309217600d885c9897006c6254cd98036522a660c01b253532f600d92989973006c99a4cb580364212659c01b25c132b600d92169957006c90c4ca9803641a2652c01b2435328e00d9212993f006c89b4c978036450264ac01b222d322e00d90c2990b006c8624c79803642d201bc01b006d021e00d808698ef1c440c14c5782aa3482628cd951f2611cc7c04c459b5e09f47984c3d8da25d0c00948878baa1b841768886987718f432297df0e2930e600d845722d530d62c79442981b1b7cbed4acb876e5e6a2aec0530ab92756384928c8f5703843d549d382d64ec21fdc05307f5273e63c80128923168c24849cd807e5faa4e4c6db2fb9213e2c9884e938f164c96849c58db65bf24e1c6db2fb1268e36c89a2933b2674009496380a6258a4a6d181129924f62dc893c925f12fc49749bd8e224a8a3f9c04d0fe526ee22c9486937319dc9b849b782fa34a24dac6df2fad128e35184a2936719e4bc249b18cf243ba4d7c6792c7d26b6a0c949e8017053c005494f81e2253a4d5c43518ed034623680d0917f113445f49a989e65c8a4d3c0d92f2d1ea60ab87a8934b1c2cb0049a38e0a4b224d0c70925bd267608c952293370bbcbaa467b8dc219ea4ccc6752849265e384967086970f6c1a54995876e57fa313c59320d900463399674801703f408f400588e6002c3b780ad000a0044313460d8c1a487214cc2992b7d1576074855c932711cc49b41ab8356053c07e852f082a535a4c8cacb071a0e5c563498587a63eb248ec05500b6247425885c3117607544c2498d831e37724c5c18d1dc126260b892fb22c5261648e8917130a26f44d6805500b612c42c6868f0d4657044e283ad2d0626e4372922d1332247e276891e930f13b42b385189243193c32a84b2923f016c02b85670a99247602a80570b8a262448f891d124226b44c88467130e45244559125131a377c4c5818d2ca226624c6c05b00ae065476b84851db5262e4d6892100b6015402b8ddf031a15fc27491ff1349261e02a80570336065c6ef491d923e261c0ea891c931317144e189b7132e16444c3c05b00aa38c24c1cf8d07b63ef24c0d0672842451a4bfc16b276525f614882a512f11ece0ef87b292f312b4252866a828f06fc0a3497787520eac1bc833092eb024c06d81930f021e0c8cb87990f464d5c0bc859112a925ce29e92c092e3004c62284731a6525be8b6888092db114426d4969803654624b2c52f2ab1258e21d890a882305ac20893b092c300ec62b495f831a04f24aec0db19b120061ca839713e910563be8801017e004420a495b848621d21ffc3e1086a0ffa4acc16924b5255e21e804101d205743af4955833a076a4a9c03b01b21d524a7c49b01a92536289816b08a615cc86c953109e6100a4a3c4a926f1251627691ba9287034c35183c3249d24f600d86a3084e185cbb39805044a44dc90b81430aa124de070955e926b10f4222902292671a444258817097e4a02497c4610d221232495c4f1030124a60178033030d24961ed978a92470594bc9491383624912485c03f265124160aa813c81a309ac06880a691f7132425f8b9291df0e7c84148e18c761c6a469c01b010e06149df48cd803603dc6258d0a918f006c02b91b4917f14fc71780330859225619d951a8c731b6c91596288c4f0104239843d24a517b6274857c8a0b3dcc6cb82811e3d140e3938687074913f637092ee87ef5dac87596a485eb1864bf342db88ce43ccb52411da362076a03bc4c9208d012636d85a92fb1011e176801c808721cc87c972480735f34313401f915e212ca17401b91a6006c024804300724aac61a8047003e25944ea89cd12f21ba4b0d85d50dbe0bcc494401f808600e461a88d300361b6c00f807712ee57d44b140778072010c00d8c3511a601dc44c9061126501de36d97fd24aa0e344b440478072010c1d189c6807322fc02188d3003600e436f86db1876011c03b8c3d18a20bec4ea97ed00f30d3c03a40778086011c00d8c3b076e5c6caff868f10ee24ac4e44047870e0e2c8ef8c3c807322fc021801b00ee0bec4a980390716233201cc077008e22fc03b82eb00860bec03c88c700725db4469801b0dd25c6cb0d897511561754b0f897080f3010c00d80792e36258a023c04300361a3c03c804712c501e617d8976808f006c374868f05d6234c02386bc807300e400d896512f20e2cb8d868f13a901de00d88bf0072010cb7988c70dd20e1c469890b2eda314447d88cd0baa096484a84e711dd01d61db82dd20c6586a023c4e7136500e601c8397003625741db95e3136500e694788a110ce212c0238397003600e44af83b72bc62722023c0470092225201cc8d3251e22648a5801b2dca5b74450884b0072256c4ab89632852239cb5189608073234c00d96dd09ce4a3c452875b1132452c44f87cf104e0e5c33f8043060e00e437483b724f618e4bd396d12266190c175857d2fda0d3c1ee82db05b25194282850307ee057c17a804f2ad901ce374838d2dbd) (q (ReplayFast.packedGroup 6 0x1b4c17586cf06320c74a9f909b149e294c2ea82dd09924a142b38c890df2292426b904b1e2217a479e528589921b5428d928507e2501c876528da2760bec52589a314aa291c94686ff063246ba946ca4d244a16342a98c89148a5a948a5884d0ba213145294c899912293289dc2fb149629341e78a5722763904422880f251a4b449668a46a5a30bec4d18a552bbe27e436a8a430d02489c52485b92402159c522831d0a360fc4bb2528d85f60f3c5158a57258e22b43e78e41108a1ba49668a47251a290c9138a48a59b0f3c17d8f8d14854a361759201281e5e7a4d1c2fb149a0bec1e78a2b1346295c96388ab0eae22bc4258a530d1e4a32963c86d0ece16641c7c9dd071e2922946c67110fe4a7c38d89f9149e0e1c9fc4c89af6232224d1c2fb149a268c1e48c8893470bec5258a2b05d64a34b5c969f148a292452684670dde13a444589a310862114527880d11464b1c43f89f8a58f0bec95583f1148619f4bb2528d85f6293417d8c88a2772934644c1d513b90f3e17d8c8914a628ac94183ad076e295cb5c96a12d3e568c5228a4b0b1a292452684e9079e1d3452a43cf898a1a44338940b22de0f3c89d438fad3e0e3c52b4c89a5060eb494696b92d3e4b3496383af071a28bc5198a3d146e322451a52cda5064a34964c74d2b454b1e1d78a3ea57328bc51b8a3d146628d451d84c510294a361d7928ca56b114427052a38dfa18c43198086a537036c70b52998292070a946c3b314814a0e94183b1075e276a941c2fb13ba0ed451548878b265f84374888711554a06339884b101a11d4bae86aaa4fb13a42d38578a4f7097c2ed86850cd51b0e34e92f2882f1c2426484630d6221e489286c310e1006e02a801a87d303640d541ff88a64bfc36b93a707d107f61f087ed0fee4edc20b405f848e0a5c174400f80161e1c3b887b103fe07f402f800f01551e5e08184430f2d49b611e803d02b24eba92dc65b0cca12ca929c6610cb212ca051c09f01460b428cac03d29e917d60af9194880f17d497f86d709da101a15fc2bf08aa17d486795390535493e086960aa49703f4a97523ba8221aa46a252398d3a58da8a0c5ab2281378e6f181951d1548b63778a409e671554bd6859920f139b67998fb1061e39b28f3c6a323cd484e0169212a457079c1135221945a29ac1de8a429bdb06340ca8deca43719443935219810604ac84a51b19522169454e4da38386071c06985be9b1703bc0434c0ba74246c2587c9e915fb29340b88a9c95f72bec57e8b0f1816169c60a4d859b0a368c1878d8aa42f0fc4a0b801323a1484e0158304a3ff01641228086a3cf034c91c51df9fc65b047f951bfa8ea506a8ddc6df2e2546de83c93eaa36b078c10951b1a506061a8d7c5830e550dc612c837096b33544434894496071b7c3718b5895fb2bf4b758b0295fb16b457e45b3a9ba16b42d98a70a34f4f2482451a5899212f453c51a3955a298425f8a72a33f1b7c2f7519d85fa5fdc37e4f118dde1fba5c5c281170f17ac50348fb91f64c2c5d948fb91f62e2c2628b8696133bbc78286a91e212c0634788b695f72bec2d0859b0b2a301a57dcafb1612163c5804afb8b32164c57d518b9c56269c6db50418b9a172c8205181ad9e1bea8bfc6e9068945ae31595d497bf08f4abd4bdd97be2f72641c50f2d6525c64b88c8314294546019803506094526aa09545030d45060b891399d2e06546f74be9810a02042b94bdd97ba2fa460a51378bd61104314513585f60e7cac94f2b8c761ae42bb4e619e563e9c1878e6090a73a0c99f904e877f0efc2d0817110a544ce17e820ea237139c8d151178db65c12888c2ef07120da2881c6d70a2e0fc4009407b80f60d821bfc30302f60dfa877cab11586132453550ed8ce6132435a50eb89ce118c1fc92eb2f8643a442f85c9101e11d2874c3f924424baa238c68f04b20b741d9838b0e6638c49ba887708e126561db86e9071a0bcc4ca9373219722649f64acb88c62b2a272c6e305de13923ebc39704b21f5a862c0832569430e33984c92ebd42d63409102a15719f4a049226a153032c173972ea12b5d1c28c5085864a0832841c32728d5101e22a83e987d2101a840c1bf25b141f60468176a0ef03f4a8e506d81ea5922834c155087214b42b0479782aa1e5a831c0e52abd35ae34884c51ad518fe321863f2e111dd6ab084730ee9408e08181a102f1400e2ed86d69f7b39042c9927c9f1b39042c996e88d8f164c3634f8193024c149254f53807a055c07387549e4705ac28995629e2f0364b3f89a69daf071c9b181c48e731ba472088450b261c1c27385770c86191c39c97a51155396631586fc9c8b14ec2df4e418b2622c4363d3eb1c822aec39b868b2d06164c72093eb1576452439a886d0dce39121b5c6c706d539165b48b71127a2b4a720c693301138c612c868f05ba5bec14345f38baa0c4418496410be53676434949f2d6615226c7c5cb1f3135f683e95529ad71744b5886aa9abf02dc05c802b260535567a98ffa850700ec01f82dd0505353612483609a970e341d9910511561f643ab87190d7641da690c03b0082118c339926d1a41352639987bd1331351e1db942688f300ec02084610ce612fc23c4d459152446c86b4d298b6204e489c8d289a87427c2fd4d3fae7a570269cd0d9025d34c616b91109a53) (ReplayFast.packedGroup 6 0x4c9e3c08787232e1dc4aa984bf2b0d4c9607080e91b21423e64f908e9b03038407480db1b014c2e7b083d31ee94c16788877aa607382c1e98e1e9ef73d9c1e98f7aa5f738ac0ca8edc9c7705740a88e3a9c9b3e6c2e68f929c7b015407680869c0722f46f14dc781b603a470149639c7a371c6e14125824a258c3c34d7f81c2036c6bf4e4b9c960f4c72652f19312378a4d2c6ef13491ad642586b38d6a18dc35952ef88aa0f94434862b08554ba60469326a5c347ac36c935c9033138424b849500d6206296fc0cb01f146ae72d8d9f1c1646ac75b52dd85ae0f64908521f9e0a063476e4e3987b63f1a6e2cdc5032a38e2135c26b243e0b3a96dc3db1d6d4b460ca8e92a59f48ac84f8332a59b1aa473b52c781f2021a946c1b72f6d4a160c795529bb301346ec4b8784fa2e1a5e0cbc12aa50fb693a842907da147262bc04f18ad46ae0458864a33f06740ca8ee29c7b06540cd8e3ca33b178432886d32b9a0cc28b6c70f27c9018e0298062a2c703c495a513b80de083a88ccc3d0e9e1c042b889870e1e55426e3c1971b8d255e3c18956a1df1c042b88567029141c62cc858f154d3f4e027803d11b61d5427c878d0ae614844484fbd91224cdc9cf4f518e1e1c343a74f49864210423bfc77f13553d1607287550ec6465c3b79553097a02b279ec3230dad3c8628a812c9da33b44790823b045a3d42790ced11e8a08c47b34ed1845e08f411c8f489d930c341888f209b1301346c48ec91da23b2c045823d2ac246444ab4f3382ce33ba788c23d2d153bc60d985489c4b4b3c01b4ddf9eca3f0c3548fd29a531b9c6944dd589ce3ef223bc0a908ed35264fd8a430bd228b2622d34714260e2c4fa4a659d1e06546f349898322063c0c68dd4917b063c0c681931bbd06ae24581aa8eeb27640ea8a1e802b46ac27f800d002a1dd2432d119015521566cf8e0b1de2068461943e989160fa2427d0471b7e11cc817481987de337a3b3ce09090a3e423aece350912120c7124607846a08e478f4505887a001213dc50504f6311226ec2fd05fe181c48384dd191229e226ec60709ba0e3caef8a67155a2a8c51e83cf0eba1d34561475d897a164423186e91c82213c4c4869710322b2c8b690712c2a036c9ff843902be1d742af44dd8c0e577c5568a3d0e9a2b0c374876714f2137455147678c0e241c432475d9062465c1cd4607955a1d74303838f147a282c4f78aa3239645a445997372b462b0a3aec38f147a282c8e587df108a299c9718aa28c0f0e3c1e7874d147a282c5568ac3239641d43b344cd871e0f3c3ae8855099a28f450591cb22d222cc3b38aac899b21543ae81ed071e29946a488ad105a1f3c457884b10ce46e43ae868f10aa1b3c36986d52a7e0c7c0f6838f079e0bf417586e9069a3c44bfb90cf041e1c0404280810452154c2f488bd140e2814337860713fa54b42668a088c0f1a3c24084c527721ac42f8c3d907b63ea2266c61b0c0e50bca0285ef0be2467ca6684cd09961ae44a88599026e14ca788cd490eba22bc42a838f0d1e3c444fd8a0509924a042318a029e2307b42f44d4990aa1d740f6838f2ffe299634789f704b20e2c6a448558eba0f3c7888a3710aa22ac3638a3490ab3c4451e820b147219bc1e781ed0eba28dc36786d30daa54fc42a8a650d6e1b9437385ef147628cc30c93010e0228bc2a9859d098a46da532c85504163c4451c8a3d0eba0f3c88388af1162212c3ac8a649e230f3c1c781ed0eba082c1918f11155a2ad43b388ab1e66299a3b3c90722e21d9c89885990b3a27bc55d8a97127a29e2799c679224a21549758a891546489cb9d8a970d725d246a84f118eba0e3c10586cf0da61b54a9f82fd05fe5ffc45788b12372212c3ac8a65155223fc53194050c321c042a9973314ea322664f972694cb1d7434386cf0da61b54a9f82fd05fe322446b8a611e22186430d870114ca154cb998a5904be32e2788c8d70cde5d844328a58991319bc3ae868f079e07b4a5086cf0da61b54a9f83230b06322454e84632c2a2a442b38d510e020fc430c85f09913501426486190e02154c2b391b70b3220f62c98a8e8ebb1d74520883d13471d34aef486599c25c9a41ec75d147a07b41c783cf05d627dc12c838b2ed11d7636786d30daa54fc18f81ed071e1d7441e874d2136467241ecac30bd2283a3aed5df0e9a43bc5358ac304162ae43378ab1122e528413886cf0da61b54a9f832303da0e3c17e82ff0b062a9c3ae865d193e29f42c88691107a1aac30c861b0e022afc2a989332eed20f62c8846310f221dc892880b1022458c23d8c33091d1d7633786c325e65c9c55f868b14fa186c43286ab153621ec6a887fb07e217c22f4c2590716472c3ae8998871f0bec4d18a5514560f3c36a86d305d61b3c52685e90e9a295c52986e9258e22b43e7838f107a1864380834f2a7e0d148808217149e186cb958a50907b0bec1e78a2b258e22bc425940514850e3e17d83cf145629344d18a550bd21d3452b92c711621d645298553107a291c52184c903aa3ccc1c785d0907b17a417d8a4d134629543a68a570ace292452582fb079e28ac96388ab224a489c52145e985f62934525913b244a16349468a430bd21bfc9008553191229245229227097a20f22f4c2fb1496268c52a928d1486118caef89f90d02293489d8a2b0daa)))) (q (q (ReplayFast.packedGroup 6 0x2fac8b6873d0ade0fb417e86f70de613e470b87c3060e0e741988c6d26a638ec7658f611f5e2ce475b83c905923b447f881251d5e4b344f586231d693ade7d78ecb1c763fc475b81248f8715c461e916d0e7a1d3437b86f309f20e9c78e913f0a12135c7d787750f860f6c5a450339cb64c2c1ea900a85fb1bdc379870f20661cfc94d90c905fa1f8c81442fda0661cfc39d85710ade0bf4079828f06fa3c66172808685fb1bcc94d90c9233e40cc2e086f30e7e1cec94d90c92cb6144c2b785710e1e48bc20890d922da4a7417e8fa92cc23c6432b82b91f8a070a7d4c2e71b193c6639d873f06fa17047d48f19258a4bc406696bca5e34a3416a52c5848248aa864c5130ae21c3c14b90c8a57343048a0529ba0661cec39f856f0e9a1bdc379870f0aa630f494d92b9048e0a6ca9c8c6d0a3a0cbc277846f005a084295cc3ed2d6a51bc40a52af987a0a3c150809b0f114a6e61e856f052e0a7c146866b2a7231b428e833109de56bc8a0d695074d40ce2b790330dee45028e8c32d297946d626288dea33f194433182b0a2833ebca3788499fda0f5c7e04815866a3ebc5a68815142a288450e8a171092286a819c5710de61c3c14b90330a2643267a484d71ae2356cc1e8bc49e933d249175033987a2fac39e829f0ade15c48b6870f07920b0481983c505ce0b9404388cf11e6237c8a088baa0674e841ba970a97d71a843a54bd1851e0a8433543399f5e0ce495c4bc5978a2fac5e284bf17a140a60b590d92736104280fc099020e061a7f8cfaf20893f9632a92c49fbf193cb804ea9992e3aa21f5d26b07d53f1638796669f5f468c8d284c514b13ea6226842e9f4f0a449574f7b82ce45b27bcc16b245d3d8649484049eaf3d5c7bd460f8132549a1f5c70f2cc25ad41f5860e9ebf1aa47a6c3db07aa3eba050c46f014203e4aa04f3baa9e072a796c3db07a63de2759c24f2c392fce3478bf29d535fcc01b4e638d420b3a592cf5f1d512c6e1a895f91cc62c6c1c98b249cc73acc7d3833f1e99385e32a94949b53536c7bf43e99cc63f947f88ec11fde385c6d4843b07d13ca61c68f2d1fe217ac7ef4f19806e325c1f74ed3888210ec80f4e7b9da63ebc1e88fa89cb75a343548f569c9f09cc6194b4d969a396c731830f1e59392e0b3954e9c8f3f1479d830f1cf52eb61878fc082b305649e74b5b9e52392a5a6ce5b061a0c2c7234b499c9e3d841878f18968319c4a198ba4902b2d045ad8b4d102a2d222b1c1570ac52e9636e97fc972f29445d28b97102a2eb2792cf112cad396e7928e5b06223ea26fec05300a201346fe4fb98d06515a74fd567273a3a7a7dac3f100261c3c14b824724ee4e9a7c3d033086a40a2769c3d307ae3f5a6ecc0531bb12ce6029804f1da52cde59c84c5166d04967278f871e3204947b04f5787aa0f6c7da4f4fa772588a786c2e51b153b8e21697be9b3f3af46cf4ecb81ce4c926c1c03d007e00ec6c14ea79d4e3aba67fccff20893ade1ed82dd23553a9e3548e999d3206340c98ee29d333a640cc8f0c9be322f49788df11bf71aa47574cff8b9a414a661c4b1089a3dfa61fc013055230fc6788cff1716330a30bc53b0c2d24d621b89349beb37d46fd433986723ebc765833d1ead0ce67a78eb706723a9a7a7c33b067e3d3a739c03d008239ca7c7cedb08553e0e0a8815d1d6d325608b8c949db7177c8e84df1a33e37c2749d529273e3a4a75dd6a126f13abe757818d03263b6a748d45d2176437a6e6c04f1b9937a66f481951d21380e75d83db1c05372e0ce8dca98bb31747d483d91ec13dfe34f84b5096211ac2164f0181d2076c3d287a70ec6157449a4eaf9e0206647494e11809e3842705c0db1d5e0f5c7054f6dab1212c42374dc781ce371a757c0e925353a2e74581931d5d3cfe0c6819703323bf2794c3db07aa395a71dc1571c753c9e7268e511dd603fc68b42a787e2004c15182a7052a17eca9c866a9e3b1c3c781c3730dad3af611d823304723a747944ea5aace00d40f095889d470b746194ea19d423e0c21a8f8e9d43110421d8f7e9b3f3a746cf4213a36a084c74fc5e10dad3a7611493971da1367e11a823d1e3931761eb83db1ed91f0e75b8e5b1f8a3ee47928c5d1b3d0ad6387868905760ad430790c90f850fae1f5842892a736249814125861e0492060c953232e0302708c05300a23a926e6c051009a37326fdcf27046e3f3a6fac235047a3cfa6d2c4452af5363602c8241010d132e74f8e9d06223aca261cdf5099611142618d8d061e369475e8ea11c2136366c68dfb1d463a860ca96809beb3a8402e8f031bea3af411b8e9c9beb4e7c3c393271c22242c6fa5327832a4c9c6d04f03846a08f41a98ea31e0637ea750c8db1d420c3c75c4ea191b63a8274fc30d061e3a7a6e9cdd31d754d7613483c505a906867048eef03423ac28d3ce09032a3ac2820c18d1d613c0e0ca8d349de341048d34dc59de215326e1cdc31b8938a678180651c513c4e11b82311e253ad601e94f29b1306540cd8d891d694bc6978873f1c054d560a893c69b1701546c5534d81ae360402a8086a68f3bbc6cb89931f09370e0c7818d1b85299686496b493132624532819b032e372a99bc33f1a69425628e90952b66021a99ad6b90e9d40f685f95b8a06b40f4825843b206940f6222843720794ca6123824d0669) (q (ReplayFast.packedGroup 6 0x37ec2f843eb87d65a84284914d03050fae00285090de61cfc39d83eb0e1e4e842de933125ea0a7cbc043eb8e1e097c6d38be924524bd416a829f014a19ac1f5846f18a700d411347b39ca23c6c7758f630f663d1a5e8c58120651426350850891eb27844f189e513d223d44f84509800a369ca6d85088be33a2c0cc818d1dd9142600285f10e963dec379850921761d345e88c531a170aec16096611985314e2c58c5297a30f248e78bd11f5e3aba631cfc107b63e4a629c3c9239e2f44753964e97a3278c4f489df13d630344f345f1800a1d342c585f094cb0a7c8ee49359b3e3af478a82371ecd188e6da8c331c4d17c638780050de61bdc3a6873f1b4e536c2f8855313a63fc4819829f051a19ac7bd86230f8749ac5324623a58a0ce425282d48be30a5c8194509800a1bcc38784532d66100c9ea83e71f4d10b6338838d1a150a2e1458eb4800b0014208c74d0b0d0a9e327865f0cb25bdc1564125824a1042152c5df0cc23b8a092c3211ef10286ba280b4800b049400280a10ade15c4152869f0e1e439c9f08405096a3d2481486550cd211b43c442a5800a028434f874b187a3dec37b856f0de6049427c870f21ce53549f084b51efe1954334846d2a5a02d406b80f3054a1e240f08c9f07924e846f88f27125617c2152c125014215bc873869f000a4f8425a846d0de63dfca9694d50e1e0a9c28e8225192d04960508125000a15bc0b5870f054a10148148f491f520aa2202c5df0bba19842168290854b1a7c0b586f30e1e0a948148f490552596ca8b8f0d09690bf67f68dab1dee369476142a58bbe1984ac482908517188c30f8ab2824b15c437b856f0de630f400280a10d3e1c3c092828b054a545c17e886918da0cbc90e952d0482437c6c5965c85fb5efc258965b048e362a152c70f05523f94148886918da0cbc90e90df2a590a4634f850885171a7c3a585710ade1bcc38790bb27aa0824200828b2a2e0a6c6c5846d05763db2145c68525ed049605080050d3e1d2c2b786f3024a545c1608f7f057654b2092c0050ade30f4379874d01421a7c3a582fd0dee1c3c145805b10d231b428e921d09e254b409282a50522078465c428b800a15bc379874d01421a7c3a5828b080a385c284d3532f7d101602a8c3d05fa1a7c3878fa708da54e428e8c9704021f0a17ed2d521760e9c2848f1c85171bccb5a80a1000a1a7c3a6856f0e1e12c425c95bd20be536c70b806b051654e428e8c9703c2398a145cc3d25aa42ec1018ea9074e0c0c9d3407f92560bf2002c0050e9a15c437b856f0de6028439f869f0e1e439ca6a93e100fe04a47a4922f082233845e88fb4825352b4929407f8b7a1cfc34f870f00fe04a4aec92ae82534f8439f869f25e9044e4958e7a80ff0a9c151829518da14741988eb71a39001662980a10b7a101475585130516044c3a685710dee15bc379873f09f21c3ca8b8c63233e48bc20882fb1f52060ca968e7b125626242548d8b126a08a40748129039a0754002918300fd318e8148247295a362c9294c53814216f420285130516044c2b886f309f21c3c14b8f49230a17740098061238e545ca7f8d5b125607340ea80052306314a495c9df099227a2202c0a10e1e1a7c39f85bd0ade1bdc3a681130516101437991190ae213e4a8b892b1e1a0cd471d8d81239e39ec3ba84c3072a3992495c70f0d3e16f42028c3d048e0a6c6c5846d094254e4b5a8c6d0a3a473c84f832f12561dd44c483951aaa27b2202cc3d052e0a7c146866b08da54e4636851d066224ac8a0428b8dee1bcc050873f0d3e0a2c2028fb485171d342b8873f0e1e0a2c7a486510da6198c7b092b88517028439f869f0516101624f92f485fb279c4f489df2ec627c2145c6f70e9a1cfc37980a10b7a446461e81130ade1a7c1458c6d0a3a13c42028e1706620bf41d393311bfe431a202c69f0e1e25f497a428b9d9630f42de869f09f209c43878869274e54e420284b3224225f46c18b5b1cb63a4c3c3877105161dd49418db11eea005c77d428b9c762d2472382df2009044e37986850bf6082410185db0e1e42ec9d38571014216f4aa892d50e9a1bdc2b7873f0b1a1a7c631828b1b160a6c1be8c9f0226473c3ba89890dba279c4f291c513bd318e34285fb0412080c96a85db0d3e4b346318fb59cb639ea631c5bd0d3e1c3c14883a712fa19ac1bc8303131222ec64f4b9798c62e5c1ca8a1281433ed437980a1217649d4b5a85db0e1e4e9c28492d50d0a135c37b8b3909ae176c3a685710dee154c1d3916d1e3a21f419c4fb58de6028426b90bb25aa4f5437b8fb51f5e44fc39f8e7aa27f1bcc05092d52176144c9ea95d91f6a3ebc26b82090ade15c49a68d8b24ea176c37b84f904e245b48d583d707d10bf67f882a88143028439d873f05fa44fc2b893b9259b006c97a529b9f5e39ea89fc0a10e7e0bf437b90c98de640ca802c3d500c640127f8c3312281028626b80a09ec30cac15640a185fa028437b8b399f5e3172050c57101420bf437b870f29323d22050c4d70de61bdc17e856f07da5ad40508b389d6f02644954b399f5e41148c185f11c9902865f5873d0de615bc3a686f70e1e028415182a718da049619887c281432fac39e8c3d05fa1d342b8856f0e1e049414882a50cd61f0cb7b820709de135c05047c3a29a0e9a092c571187a) (ReplayFast.packedGroup 6 0xad403f8e7b12ee17dc4a944c38e1e001408b811316362b3c34f873f109204a49d0938b05aa4484af991ed193e5704bdd8181014a15bc98886f70de613e42c68b25048256fc6c08e3b03060ad44b18b3724664acc93b84c30ee92cde4bb85f71b1237740cb8e20964b154c03f4b1ba6624e842c38c3c959f045c089884903061cfc504c69f21f9044e39f811710920014089874d1b4e16145f486f705d2282424f95051312275c16e968c9413044c208c0051b4e2fa4174874d0dee1bcc2c2873f2065044e2088c3d159e115c08b849f10921cfc002870f0de615c437b874d2aa2044c9e2898914112b3e3a685870e1e001439f86f70e9a1bcc08988492c9a15c42b7858d0aa64464567807f1312362c15e93290eea2c6c0ea8a36959f1d3437986f70e1e001439f81131f6928264eb89db13e20e5c16e8b2492f7115c2b948f599f6274a42ac61b14110bf635482fc90935aec08b48159f5e20523e1d2db05ba0f6c42a42fd87b63f0208bc005022e369c5f482e90e9a1bdc32487c305f920567a6930a8f87045c3a686f70de61cfc00285851b4e2fa4174864920651ea68ff82c901f1071ebf88187038d1cee28985db205217f21f6c04f1da90fae3d595aa87d3275c4f5916713b50a4e149832e86fb1b4c6054339a8b20dfc7124293a2660cd208bc005022e58e426b874d0dee0a4c17ecfaf051e3172149c005022e02dc015932f2c221cfc2b8929924c507ee1ba83a8822f15c40fd81172a92135c3a686f7000a2fac1498faf18ba0b048a683c91ba6277c4f489e513e2279c4c890aa852700143a6828f022f001437b874d03f61cfc39d8293022d0a6e8058fed079a3f02149c70f075204943318381110a25ea0fdc74d0b0e0a6c14981fb09ae1d3437b856f0de6001461e83ed1ef63ebc62e914d07920b041f48dd313210a6e0fd8bea852707ec3a68005051f45341d441fb89ae1d3437b86f3000a1cfc0fd8587253625dca9284d70ade154c1f696b5213e0ce20fdc74d0b0e07ea089c3a90226198c1c041fb8e1e001437986f70e9a1cfc61e8113022f135c94d411387520eac17d826d07024a849d38ff10cae33042fc913a81431b4c3688c94800b044c08b800504e21c3c37986f70e9a369c5f494db03f602842c5828f17d61cf41498ebb2d422ce475595d905763ebc7c18e0b208a3d649e38f38852705ac67784af09621954330809d08d60b0469c90d9252e00da147c00502261d340508da717d205ac67781fb29b61bdc37981170e1e1cfc39d829317a2576414782a105361f8c4bc429b8dee04a42598d3919c20cb2149c117000a1cfc6d394db0dee4a6a050c0050226369ca6d829b17d60a4c6d3873d27c20282149c005022e044c37b874d1b4e536c14d86f317d61c3c39e829321763aecb508b392bb20cd48a692c11ba63ebc5a68acf15a23ca4566429b800a369ca6d874d0dee1bcc08981170e7e1cec6d3938d1b4e1c3c14d858120660a849f080b50252026a14dd33d0e1e0a4c85d8581206639ecaec8335178a23ec59b83891fc23fec2f58f2e85275acc6aa829283f701c40368572822707ec0b580051b4e044c5f496a12582045c350874b19de15cc22b837d0e9a1bdc14d41fb800a369ca6d80051b4e044c08b8be90e9a1bdc37981fb1ef63ccc5ad429b9f5e317416096a11ba623d20fdc58b17d21a843a581fb05360bf4a9682bb1fca0b2425a42fd8d421d2c1be844d21765eec7bf82c105523a9495992cf12523b4428487a905fa460c1ec8e4c86fb12c4bdf82c11fc90a6e2c58faf109107ee2c5855308a65accab293d31aaa4b5487d96b51f5e2e5c7f64113822e1cfc37b87e3000a369ca6d80050e1e274c002874d0b0a00146d381170e9a1bdc3798be90e761cfc3878553022654949d081fb2d6a1f0cab28d9907d60a6c19a858d1cf63ebc2de807f1c32473c1ca877483f71c3c9d08da717d2154c0fd90bb06fa0fac14d8553102a4cc42de84b322425eea1f5c2a9253616f4af9818327164344ab341fbad66355487d81fa822700146d381170e9a1bdc3798be90e761cfc1f596b52cc23ccc81982bd13125af408943eba67a369c387855303f60df4819829b066a42ec99e858d0aa620542de807f239e1dd40ea8395161e3bda1bec70f0caa19a4b2d909f05aa43740de909f067225e416a41fb88a65acc949840325aa3b6a08bc0050de60df46d38ca907d602c432c8c370e961bdc00285dd0de60df415185df2f76198436886d3066233a422b93c30ae612e40b381fb18fa045a674c29d0162161467d4c37800a0fac379837d0e7e369c37b8c37195305aca63812c986f0a8c05886d3271a3fc21bec3eb01620df40028da70bba177cbdd8b5b8cc2536c2c597bf12e33ebc6ad437d87d600145f4837d016209c499f858b2a0e0cac03094b1194e33a466993551ae10df6002873f07d602c41be95251b550df61f585dd0bbe5eeca60800517d21bdca588da70e7e163405898490cb2198c36986510aa6536c2c594ff1b562d6c14b837d066260444b88c2900fe065c6534b5b9c760184009804104e232a4a70830722a62d6c8ca8787001630da6d5c6f70da63fc4c208da70dee536c5e84da582d64e4a6cfc04f1bb1360e7808ed32af1355622996349a3b57cc0c1839d04211ea66de904520a640b43d48e808be337b474a45099d32))) (q (ReplayFast.packedGroup 6 0x15c4002870f0dfa0a2c8b996612d6a57b4121836108220f2415d82c90b0e577c2e0849712ee275c16e873a88230a2cb30800522e60aec208428b800a1bf42b8856f09f2032c387897d278a09346c587a9131a1444283850f2b4636042fe92c10b0e1ca4b83865105761b5c6e682eb23e64bfc18385e71b8621243f781571d261e048cb8e291e260a2a3f7cdc3087a373477481571c6e08c475a45e793ce24ac4ef89e913da27944f585d70dd61fbc82585e7205517f62fe9002931b25f400286fd022e50d42b8856f0dfa09346c593c507d2262e4ef807713d125f600286fd0ade032c38784110a22141c28795a312fa439cad394db09ae01f403584950b0e1ca4a1a8657194a029c40c91f292fb001406584110a0e568c28786fd0e1e332c96086d70bfa4bfc2c387290b821a1c4bb896327c202dc490802f2f7525de584818d243e0ad43548ee692c709ec4eb45fda17617f418d824924ed104600286fd0ade032c2c685530e56258ca1a89532b4e10424b1d7b109ae254a0d0c4a528f501fe0d0807e8197032c002896302d6144459392490ae5258e06580050e1e21924a9d0471f3e1aa482b486582d635cc7a448499bd2063c0c68dd68f5303cca6a88d28a3b0a74b1c428d8a3a37cc0ca8e9a8197032c2c180cb0f52369ca6d828c8f671b5c37e831923e51ea606580052f62160c3a0c4d70d133ebc823466d9e722eb473b451d831e06346f0431f9bc6063c0c68dce819715c42b780050196015418f84c381de234a18fc0cb063e127c2b780050986523c66544c3863e032c24f8117000a5c1c387828d0b0e1c94163c2c712f10a369608005208e068449541f79d5a063477540cb822e001418f97070d3e032c2b7870f09860a349e296390cda44b415d80d1056e0e9428e85070a1e1c9436b96f70bfe19ac18c84a103ee338228ec72724a2248402d88690a3a31b464b81eb03da213c6a4428d822e1c3c002856f063e0a34261c6d30da204a427090e7306601ac37e943519490a3608b8005063e5c1c34f80cb070e163438785532582130c34485070a1e1c9436b8373074a5a6417580050ade5c1c1d6869f0ae2034440c828d059e09541c783690fbe211439d82dd13ae280c500817124f91cee7cb91a712551a2600281172582032c34482dd1f3d1a261f489d68cdb44b41d445f19dba39f44328db68a170f6c72f42b5a0823bba146c0f90f52322c37e41a193163c2a065c11725820c7c08b82b5000a1c3c065931501621a1c0d084a52079068638780050ade15c408b82b50e820c7c06583a301621a1c39385070a1e0a3436b81a104be4bcc90482cf08da125428582a3016a54f43ba8e3916910a3614682970cd64aa4250923d05ca0aec2f841f78dfa01bc9ed41a1925612ec34383a3262a484c12f9209059e142c05a953d03420f6c0fb45f1a7b61bf2285c25f25be0ab464592a321bd032e18f81170b1a1c3c2a98587187a130c4be82b5000a161c160805504e215c42b7912d01960b241d3808706ba1ecc1ed8fd08987161c208c3e900fd101649583e98be237b44c6431f822e170215ac0052e0d0a962b18e54851f0e041d44117800a568a089cf07031a3b7a051c31f24ed0016051816b000a25ec08b81130d3e0014051816b0e1e04b4019810b021242bcbdd84af0cc2274a089c411000b2124051816b0a22142c08984570dee0014860818325424f14a4c40058e1e028c089816b0de61cec3a686f708ae045c424850b1d560014152828f1d561c3c270840501e248bc9a084c2854b1d342a9858d0e7e127c15a41138146044c08b850b02d6212434f81072182060c8f695f32242060417d8c9f013e42bcbdd84b28227028c002811702261bcc424850b1d561a7c387856f22161d2c39d82a5080a3de417d8d0b07d1044e002874d0e1e028c285873f02260ea437b86f30e76045c42486890cda12944a987e328f5254e002870f0146144439f86f30e9a142c08983a90dee3ed2336c58d1d56154c15ac98900fd044e1c0866325423de2051c8490146044c0c142a58e1e1b5c85782a481470ad405184570997369c27040a390924b0415a874d0b02028c15a874d000a369c5f482e910921bcc089850913220ea4b3c89d6856b1d3405181170d3e001415a84cb08ae588c07b86f3048259843a582c11b51132ea6482bb0582330c3799660856b161c15a43e98a120fa48e742b5822e028c2b8856f0dee1bcc424800522320ad408984cb0bef03c427044cb80aa1a7c3a580cb0592021c12981ed0a1227744eb85e913b50ad637986f71092446405180050aa6044c1d482b48987473c6e983e987d2277215acdd313d2279c4f2858f00fd044e8a680a3822e0ad40028da717d20ba4424874d0de6044c39f869f0e1e060c2c280a3093e43f2051ccfb2742028c0c042b58e9a21240898117056a127c39f80050b0e1a7c3878c3d27424e2c26197872c45130e5048182856b1d344248113022e57cc0c1931102de1cfc2c6869f000a1c3c37986f7163604a456793a103024e2c16a80a5048219b415a85070a1e1b5c950956706f2130c8e789630eea20042658197032a3852261d1cf10021c6c44c914b13ce15d44f242b58e1e001408b811316362b3c34f873f109204a49d0938b05aa4484af991ed193e5704bdd8181014a56fc2b786f70de64c442c685530986) (q (ReplayFast.packedGroup 6 0x1fc01484858dee1be44a9407f88ae439c03f40f99b7e3e7c7518e3280ff00a437b807f01f2015c0d885391852406c6ba8d731b5503e60c5852109ae120440f407f8dee249407c8d751ae612140e29791063201fa242c6f90dee16e429a865e81f31bdc22b870d2436138426b953d0b725e440e24029ad9a03e401487c2854f14fc25c40f9805216ec3a740298ace00a407c8485054e174ca8380ed03890a9e3a6802927c2194c07c8485031630d46e382a6890b00a42428c491abd1216379853d0a76194c01480f9031638ec9f08dc7187a12141ed8fcf0d523f02329c02908ae439a2e9c16b267e0e8c2e940298ace00a43298d7510c9194e01486f319ee325467d865287db014c1f64cf78e1a00a467b921b13a533de3868c95005223d637988f4992b00a407c94db09ae01ac07885b9038a041429f8ca3024a196e32d86650971194e0b5933f025a042c3294c518b761d0a014c567005130d62dc84b10a7e0712014c0292d992d6e33684cc926b053c7e941e79b32410c7cd86a920a500a60f380290f875a843a744cd9cee33d476c40298052079c069818b09323b2c3a682a79b321bcc2668ddf007a0f6c6bf41e7805216e40e08499219100a607c818b124a2d6c01481c5192a14e429f81430e9a1c3465186d70e421bcc0f38d99054e3ebc60542a786e61c34a5082a7019500a65ad87210e1a03e4492858d0b7616e429a853b0a7a15ac379856d1f5e135c01487c319ee302c86940299c76367c59b8271294200a420589350f86314475090b31b2100a692680291869220e43b888320c21d6c9f583dd14820d445144c0b86e61c341d68387074a5bdc1c785fb181649e45d68bf30d621aac16e8854981721e443b87d920c24d6cb6a8259141d2d6eb4f874e924b070c29e81c89127366482a46679d0e199c7ea4489903e38cc82a8489208d20566ca8ead1ca22054703481f9b7e3a0c71988151dc103e607c96cc902b35f444847a99efa3ac419d8f688c9306c42fbc9250f523df224cc0f10c9103e607c86f30ad617dc24c41178e1a0e8408b4499836a40ca129c4b105fa475207cc0f90ace369207cc567102a12647a881b901f212c429b82fd0dae4e940dc84b1084e14dc211825285fb198432c84b484a73d440dc84b10de610341d6965f04a61d34926881f19fe0bf4726425383721d3c63e81fb0d3e33ecb7b8e17096903e640a8f5106ea03e49d280992c222d6c08bc117030d03e62b686f30ad6126440a8f51036238ec1ba81b91b8e062c07c89291f5e597c739825309ea14dc0c38d9f2a8208a44498cff1cee3b4c7e98ed884a70dd449481b1037244f42a8808708560dd42ee86d718165bdc1118252926b3a7449a4815893246cc40a8db18b7212c26d5c6d7079e302a40ac8150933159c24c4da98e224b9a24cc4570932368603e84e08933135c3798da91b561264ab283c91b6135761ed8d5d1b4136c61ba874f0e1a1c84b3380b1233a0e926d5c4d70b7236a41ba81b10aa21b3436884f51b561a7cc0281869b571d3c39083752e1936a626b84570de64c04270807d23cd30a6388837918521b5a6cccd991b5229f42c98a709b5316442ce8aa69b332ac453985a9153935de75c8e0d1cba3f3c7dd8d831f9912167038f931f1612146bb4d8b9ebe3d5a6c4c0932045360e21d81aa9aff05747268f951f4223dc7924d779ec6381c7288f931f3a01349ab803d2609357616e83db18663832333c30f1e85194e19581252542194c33398569a9319a40f58c9e9a3f39f48088fc71a3e3b72685d2512d6533f67968f6507aa3eca674cd5d19fa1aa46bb4ccba20e44344984c3d987a3bfa661cfef07ae3f0a654c2e71e31325602b81c51175079e35195bd211e079c1674c498e1a02c4092483d907a2ac48388a9a907b46c4838883c899b394c74286a91cf10cd619a84cd065d0c1603594db123907a6aa1830503d20aaa61eceeb0d523c2214ac295265d30de220843b1ce1082610493d4986b4f5410482a3258d2f469f786b0975b19bc33a8a0690ab215450341138226064c0cc8e9496372c6c0c681931dc9130e02a84c2972f06740cc8de08ebb1d7481d8e3496b70ea41d382a306612d3610185fe9693038c0728f968a07140c1d34b398ce219cc5344b3781ce35fa592c4630c712c6e74d81991e1d01fe1b983a6800b01fc00292249613065476044b388a621a4a9c84b2959f3ac40cb8f7c94133df47588f4b266e395232fd3b90f650a9e32f864f055a0a9caa145f19b0217c24c8c09906f205fa08bc0b1274101fe08b807f000a44b40c1498d9f5e358a4bec6dd186925de03e83608be338ac6db808b0be1224e78095791b063e1a424d53313f20e5c52a481993e2279c4f18c4913c10a4e1498fa48fdf16144a947a987a63da239dc6d30da232922fec89330b9179e45d81d511f10a4e7a586051f210a2e145818f25a10a2e6f5818d1bb5032ea36830503d20b3a03fc0cb0b0601fa109d2dd24220f5c7b440cb8196001414586f9022e179c127807f0a22141c387858721361ca43438293225a084c62291e50ee9179e08b828b0ade01fc283850f0df2032c002870f0b82161c39486870ca2195432b92c10dae179c87395a7014e2064b268c452421179e2f392dd0569179e4958c5c80ff045c00280cb0e5616342a992c100fd10460df8e7a8517) (ReplayFast.packedGroup 6 0x30d402d844d18fa07ec34484890ad232a2244c0f9132236c429f8c350b7214842c28da509111a263a7873d0e1e1cea244c18b0911174e14e83c3075111761ba90bf0e860f2a07cc56701f10c1622e8f03074d0a3e1d592a1075103e601489590b0a1a243a7856b0ada174c29a853d0e7e044c18280f900aa0ae4654828e8ba71a243a786f3005225641c3855315d62fac16092b10ba52bae16b8aeb0d162bbc3a582bb2cc12bae7d78aea8ba71cfc2e988bc95df1a343488af095d7257c57c895f15ea2c1c4928b0c92b35a7c3a786898b16264434441f792b207dc2628bc895d33f1c1e990109317162c719901b0336262a469c56b0ada234a4d4c5b91199224e2c288929323545c01442b7856e0b0c33549619aea29924afc6712b36321a4acc4c903ed255673e918b198a3b7220cc5bb25210f861f084350831254e8cb89a692a317340ed48bd917a44e40cc8dca924b1644a1f48f5aaa6382220ac891082a1e4a014c5670b0600a23d9c1030f6523368d984b090cb2b7c2c88ad881432054050485d972e5eca40cc81914e616ac54e48198b2a167c5384815902a2ac42d68a9c902b16542d08aa68fdf036c4aa450581ca141214ac157052919de33b92e08fab0384aac44718ce611c23e1c10912b11ece0a8895e85fb19c4bb0412982520bf2319c2492109082631982088d9f11ac4d4469f8ce61f52330c6cf24bd194e0aa97708bfb115c46644cd81065552242c5b9300d1016070896087d31654638434b8dba4cb214ac0e12d010a46388885c83ef2fbc25f8bd483d7415478581a9203503e61f4818302260dd429a80f883cf10ec4a840f9afc6067c0cc8ecc8143279c4f9859313d101fe700819b032e373a014c07f0df21bdc01480a10ace1fba014c56b21ce01fc37b8d7300fe1bdc01494ab09ad00a603f86f70ace00a41938d751a7100a603f86f71aea079c014856d00fe1be437b856b03d61aa46df8e831f3e415c82a80e102ae08ec77080f903323f4c24d843b207107ae03f86f70052079c491849f01f33b8493880f883cf01fc37b80290b8a224a050c07f0dee1be44a9807f0dee1c9c32a864f24361c3437c856b09c201f43d985350a6e4d4a03fc0a11ae601fc0508d75024902862b3807f01423d4447a40a189ae159c014856b00fe15b437990e709c201ac078930101421d3c38785211b4a1204a8393b1194e32ec6668c6e8143369438689d30e9a328c08285fd10c901feb6680a100fe00a43798f5103ce0264a6a93a52be633ec65686d683cf01fc7a886f303ee02842b581e70e9e0d2caae84050daa13d429b8253052201549978295193e0b2415181ea880b557467d8f1d0d3e4f8439d83a6860b27844f389e90b2220620f3c1f7014201fc1828537090a1d34379807f03ee079a182c1f7014201fc182853f080a12169f084b0880b0c143a686f3005201fc0fb840519d216cc13a44059ea21aa2182c02900fe1d342b386f303ee14240f3973510c907deb6685350052028403f86f31ea207dc2028cfb060910163a785b726f2159c32943058dae4e844c841f78e9a01fc7a885670de614f405080290b8a4c040fb93a527c204a486941f78b1a4f8420293e10e9a0a2c3e140a181425b32089cda9030502862428113099a044c2b386f3090a4c0403f8f5100521d3443280a103ee14241ba903283ef15b429f86612f250286014856702261d343798485260201fc432891d0e423d4429a853d01420dd46d4830504e902860fb84a5137a034405041f7994a0dcc4c44113822607dc1d4473b8962094c25a805b19c107de3a685670de61214980807f0052060c43281f70a1214fc39d86618cc2196425741f78052060c29e81f70796362a089c48502260e84266d4b70e9d044e242807f102a1d3c2db86f319f61d3c0148521074e060c18385d3022624ac26648158ada159c3798485260201fc7a880290e9a02c40c18865102a5e4c28448158a7a2052432c9f313ce27a42c987c2902b00a40c1874d0ace1bcc980858d0f860fa425297268f87277c4f989e313ce27b434786e52245121603f834b9f5e318a03fc07f2d99029e2818183014e337a182c3b919e50a9e5748aef0b262baa03fc56b21ce159c379856b00520c1403f82a70bb61b4cc24833109c201f468e919c854f01fc1828029054e01fc0148c7727420c14379874f0ba612140c1818125420dd404f8537166e0d2a242d54703050a9e1cf818280ff15ac03f86cb0da61b4427084d700d603c4153853d194901fe0148305097615ac29084e109ae03c4240807f0e9e174c2db81131aba205203fc0290aa61c341cf874d0e76121403f90d28ba71c3c3544485890a380c2e9473b8e1a1aa62b6979280ff4a0c1e5898900fd0c16014856b08ba0c1427084d700d603c40c183750d52196487e46a98052060c1ba955d0e9e1c84af993a1193e26f21a5c34b1aed197e1d89798860b0c143a783a7296e135a329c58d0a7a1cfc4c48818860b12e43a687210052117425d856d060a135c32f8653054f198432c82a70e75197e26b845d0a6a14f424a849d194a1cec335837704be0e92329c4850ba65e4c4c445d393ce27a44f9859319f912162b68553075a121403fc9e713d227cc2c9807e890b5e4c701407f93d246dc4f94029805201fc1938567295101fe014807f090a12e607894da80ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29322e9ce6f1f660c3c79a44a3a34a299a1f7cbd9097a2fda147ce8d032a3792145c437087a4082053c013088210d46a9405f814e0a3c02f921b0dee1bcc2b585672b1e00a4a4c984107dd029e01480a70d522ab2053c05f0ad6159cac7828f0e4602c42ed85e10052029c60f948f0dfa18cc59740a780be19646288275051e159c014828b073e029a145c05f0cb2314413a828f016200a414543ef802601042ed8d711bea3454220983d02ba01844e58628851f1b1c2b3805f0052161434494c484a71bdca4c40f98b4203e20fdc1870389017e363802900be52d2039c74d2259017e039805f073e159c014969f1586029e1478a8880bf1aa4b4f807300be15b42b380290aa61d3c0538297073a161491e88531fa23d041878a24814f01cc02f80a70786250c06982412c4626a2053c74f00e6159c1d59547112501ce01494b52d3e128c05381fb074601ca0fdc253094600a40fd42538052294a053c56700521d3c0538627070e00a43a780a70ba61b6c25183ef2fa22b4a053c5670052029c5ff8bfd17362fe41c384a4814f00a41c380a7183a306c5d586db2fa22dd2053c56700520e1c05385b90ace128c2c9858120a9029e0538253185e2ef45fa97f92dc9017e02f86c780522ab2354c029296915a689287570ad1017e02f80290d135a7ca5a46578cae16542cf8be68caf2c142c88af28c4f075457b45d383aa2c5a2b4c71b1e561c6225ac6e91a8d12b60e58375038912ae3719164894b57841d985930d8e5fe445585770eae238215cc35d010d068689387191132452c83087ea80bf159c014805f0e9e06841cf82b9158506860148aad00be1d3c39186f70052128c039870d154613742c990d31f360f6c7e6405f8946017c2b3802903420e7c15cca89155a0a3e5518a25054e28f20d0c0290342577c556828b94a607ee1d98aa3141628f43639075239506860148aad00e7159c0148a890052294c1d98aa3144a1ce451e405f8052017ca5a8aac80bf0e1c01485670946017c5fe8bfb17f22db487897e080bf0e1c0148567094601cc2c2805f16f20edc1e1901a80bf0e1c0148567094601cc2c2805f2eae0ae4aa3905480e701cc1478a8880e716140fd80a70b7201cc5fd905480e716e436d905503420ecc039828a894700a4561445d8766500c83a86c685170a2c5ba405fa5f222648a5906121fe117402f8489afc22dd222ec6db09ce189cb5286e916d10ae66178c2517fa306c5af8b83054f0edc39c428f854e2a8c27382b907de5bb41d9828e87df2ecc182c1d515c50ae661381d516310a9e9848b1685170a2c147899516f10a3e2c982a685172ecc0d082a6814f029c5ff8bdb17f62e6c5fc84672bc25fe42bb40a7851e0ae405382530766139c1458b9485730a3c36d82b917562f9c02f92f90d2e30ec45342b984a60ae41538bb2851f0a3c60e42b989ce094c14782a717da5fe48b742a7a0ba0a7e45586c6851f094c2738bf70517510497c425384a6164c2d48bec84a7309c2c88bf680bf307402f8c1283432ecc0d08bbe83f730bc5fe8bbd18365d5c27397f90aee192c321942d170506862c98baa81f3164c58240a797560ef45ba405f8b3a2f9a014c05f0ca2159c0fd802901471d34903402980be2644014856b0ada07ec2ed85dd22ee610405386f70e4614744b88129058203e415e91c701a612040d0853b19c6028a0fdc05f0bb600a42ee856b22ee159c4c8801307e2610428e858b1ae2356c627983d03cf11cc53140a38026313c23980a28343004c6278d6f1a6e11cc15340f99a220f4c69940a79ac6004c1f885db0bba15ac2b684c322ee04a45978bc48147004c0208d151a9e35c40ae806103cd017e2b380a701f25f040538583005203e438689910a4215ac2b68f4900be14d429e853b0b72434c089891d24ce32a405181fb09861c840d041fb92422624393892b0dee2d6a02fc0f90ada15ac053870d132200a40fd805501de0ae415e84c301a6017c390947b0d5212ac2a886d509ea35220fdc6a304a612c439d84b500b6109c65492c5074a0dcc25140a78ace00a428e80f903f60a3c386949b0b7614ec29e8535132215ac2b6874d0986434c08987271a16193c32a86571f5e1d141f7828b06e622ec053428f8ace526c0fd80f90e1a2644014828f053e0a5c39386f713a614f429085c503163ebc5ad428f81f200a4290899103f614f4a4d870d13a6416c2b5845d0de6434c05191010e422eb429d927917e61bdc2c6828f05ae0e1c7d783050d623f041e988828147091c051445d898614747d792fb12a907ee2b380f92f3a07ea182c3cf1f5e402a147c6d50e1a0adc15d972b24163ebc6cc8c0a83f726442c181eb9f5e366482140f98ace03e401483052aba1d3c22e81eb0a6a12b4252828f0b0a25820f5c0f9060a55743a7802903f626440f5979518ee1a8c24484af14ca14dc14744899aaa162c427982b14c107ae2c2982b03d627a222ec0f9060a55743a781fb1322262a182c0f9132200a422e82c10e9e1cfc34484b10a6e0c1222ec029058203e401481fb09022644290845d0a6a14f429d828f24b64ac42c2829d13a60a3440f445d8902148422e84b10b0a14fc7198ee1199a3c2a153c19f054d07ee07c8991005216e40fd88cd266a12220fdc029058207ea244c0ef00aa234a0fdc0290ba603e42dc89911b62) (ReplayFast.packedGroup 6 0x35c45428c23139e0f546ea8a9e8da32de45c3432580260fc436886cb0bb609241928e9e970f1bd456acdbd1ae21d3c26b96bb15a92a1e6b9899d86663734add85db133a1bd46af80b10e46359c6188a87187d2d3600985db1886331c5c38d2a950f0f64640499d8ca2357c543872886670ccc6b986f513390cce6e686630da619446af80b1150e0e0c39486f5169a32046b38332950f02c45bc8dcd1ade178439186330df631ec54347d18cc61944a6587d09b9b372ca578dc49b972de42c14dc596f236f2110c221307d370e3af9191196f004ca85951f196d37065bc8c469b7b004c2ed96f91505359e00983f10ca2178412495cc8667198c369865106660aac6224c8d837e50d24cecd671ae226746464dbb87ae34526d9d19f0cc61b4c8608db31b6b0e0c4244d579b52004c020875f230e46446ab9561189936ce8cf801307e2176cc2f8cc714c628540fa89fa9b57057c69249cd998e273466e4c819a4a34ac4ce8c8098d3014c0268c689b53004c21e843f1aad005621e80149b4b0edc5184a8780260fc4543984f13fd1fd63af87f507fd367e12598349b23092c6c84d958da6176c2f080b12fee51e46c8c32d218130860af93168d53041ca678c2126661aa480f4971a65e25c41ae94632f120b3a4e8c1690da60c9c95c873f13a1362e9b08d2c9aff19440588971064e1ca26bbc6fb04a2491a091c4ff024535be2c580b12ba1357e5bc8584993301440278c989a7f1a8c69f4c9b82a2057464d4d5d9b663cdc13e8f7c9aab40442e790169aa706e49584d4f893e135a147c28f031e06346e84d4988964f0a6a3d25124c934de01680312efa02d2699c07d010252f268ec029000934462c385189957109c2a6438599560e12685d79f3046251422788c686730ce40be803699ff3544977894499f708c40314cf7b04a4382679c17b05223542674c4ed1aa24bbc8fa4cc9807a010473a4cc58e52329e02f86fe987b10e421f90248a83150461e413f994e04fa660c54d10d2145a0f2c1e52d3904c6a35979f0261329e2768130994b13b42a64b819fd6172c5c04653809e194a1f7c8fb07660fba64ac14106c131f607982c32c9131de11d969698e318ac2fc4c6f876e1ba48d0942a98c721a42a649a9a1b226a2185cec91c860c2c72b4c5189ce12d2624c6f5249a4bfa453c5cf0f2d0fbe1f788a68523159c2768dc502fa0a4209fd46b28ea152a098c13302624cfc09f4c3d889e3e3a61dd459279930be6a890e1128901ee03e807a983f51dc3804bf382da15ca375c3a10dd52fbe8ac8aba9703173c7f74ad785ae1aca4d0c4e90b1e2682318c6312176114c380420384062b5c76293d48aff13a42bf4971816e5dfc05c46ebae4e516464f46958dd61bbc5c045a38dde011a248c5a30e121a5424842d18d3a0b4227bc92909ed18b6315971c89cb0ecc272426784ce25c220fc69b083e18b43084223844618bc30942b985721bfa248c4130bae13a48b78491183e210c05d825510ce2fcc16a4b018c3217e23a4c62b0e9249fa454c619217510b6105982486db2c04b5d8a9116022fbc2168a73115230bc1b68aaa985f0f1c61d48a994e62a745578aad078e1a4461788a90dba287c94e8a0523460b744af48a9af522982216ca7315222c045f78c3d155610b41b6c74d0df62a7430c836d115130f658083c9160245cc3a6842d953a2ab45268a73152210b45574c3b8e9a45ca61ac93310850db68d6977886d70dac1b64c2fad924a74b734c2986a20d2a612c84511464c4a60fc46721e65de260dcdc11b761c8c6d64c0b873e58ca5fec8ad11565b844ea4bfb9ff23b1c2948ffe97f31b7c10f4bf58d3a24ce339893286df1c2c1b745038a061caa5f9c21721e91d2693a90ba8b7b16f499a874897df2c040028aac97d70e8499e4bd58d1e223e0b7888e97a721144518c86979345a44528c86978b168c5f64bc190ea071214ac2951b5d2ef64c28fdc975b026408b958a96032ac45488aad153a2c04530486b90d6084a5cdc5111ff92e5e79d81c896db1b545b640c1809a0302062d0e50189066e0cd8fab07b63dc2255c14f272212acb3e4b83990e4be457b4b798da233240094b6d99820e124a9d39f12a61e025afc6d30da2440a5adc3e52a052c5e0428081162d25de4df90c512ee13825a6d6231862093c380489391260e341ca8acc966f0e2ca854b1799165622586cffd2f723e7a4a7c94f005e55f20cdc3d907ae3d920c8c19b0322388a0cdcefd033637ba579caf31e7e3a5c0cf8e8e960f19c45e94295833a0a5257cc0f727952bd6c078f7307a23df2579c191031a3b3a578c08b17812bbe29284390ac12bae8cc935695af1a145a64ad19c5a173c71349cb9b76172c6dc44a39f5e128a4c5c98b203126a60f486d6932b1b9c4c8c6e91465007e00f93ea87df07dc1f7498b8b96404a4b8c225059d258680985cf201515fe34797110afd2566afd8a3692ab27fc5188a192bf62a22470c4e91259234e5eb93ca919b2b6c57083f915ad18a63148a4c914f07dc613489395ca0e2456847d78cfe1f5a15cc35f0571220e7fa85cf1fd920fe41f85cb0b9a40fa041c0832701214e11b913684c3098401b483fa086173c826473da09e172c82a42018402402239dc5cf1f911b1e233883f2e611aa6b2981b925391a2637096fe8c530e345574627871a)) (q (ReplayFast.packedGroup 6 0x4720c2c13f2dc5001e01f88528007001c001413f8c8218fa099c6df21d504a6227860c819f10e462b40b387762692058c44103f9029e36f90e8811328141c58a4c80c303dc22b8184802727c41c689dc801300240589517016202cc369808904a60cb4c1f82710bb617849a4800902661bcc09480590442016c05380130082012c02b806119361d7c3c180cf027e425c6dd8d26827f004c020806119361d7c8c88cb72a1e07c2067c05b00b2015c36985db0bba2dfc1988c7f127225244a580cf194234646959077192104a605880b30da60224129832d001204fc0b582471872176c2f093490ca2079c39681330de617742ef8275110a4e4c09485670ade10ac3a78005152e2aec53c84131a1d09d600983f129fe35c468a8d5b189e32ec0ae823d08e623542024253801202c4a8b80b1011219440f3872d001204fc0b5936f025636cc01585c683cf002409f80b3016202240f34221844208f41188cda844334641178cea83e3004c6918c43132632c20f3c5110da651d4110832c827f04cc058800901662dfc0448c7f0da60cc4379813f0e9a4fc209fc0b301622dfc0448c7f0da60cc416b85db0bba28845118a27290a61345124133a91a02ce00486f71ae602c42f085dd28c6093400486f902da1bdc05980f70bfa33bc09940b380121be42ee85e128c60224058816d0dee194439480b30986177c094842b0bba33b44c68aba826717746768902816700242b7858a8163022400480b10dee5422058c1f10113002405998410112147405886f32a2e004c2ed8d5b19a635c462785eb03cd02ce044800904a602c66b980898012017c0448009164e05ac288857308b6311c37e4089870e002404480b10976017c0598c7b0dfa1c8c3a78275026502ce0598723001202c402f84bb070e04cc09f8275800a2ab454b858f154504fe1c384bb00be1c8c41e81338aa6176c0998275000a2ab455a8ac10ba2226c8f541338bb604cc2ee915915662aac54a8abd0ba21b9c36c928a826722ac45887570eb21744b6c40b381125222058c089016230b437e40b180121964379813f026602c43a18d530e8902c6004845b0de604fc09980b12f2a017c2c18571098604a42df80b2827f176c2ee8d9e8267022400486f3016217742ef805f2f760ccc0098d6319ae324c65f8d1b046a255c14440b38026358c6bc8c7318aa10f4239906a816302246208008811317742ef800900be5eec37c86f7064a004c1f885db1ada33b45978ab280131b2c0448701001202c4059813f137604cc314413f8da602046c84133816200240448701016636542c340b38162002404487010d9602cc5af9393010226ec09940b181121c046e28dcb295e26ec22c8da08013022438080b118f60024a4c40b180121b2c3144009816600240448701027e34ec1408c9d176e02c42c5812704fa328a199cc69057a338a140c0890e0204fcc1994790166002436985db0bc24d248e8427d85821f8a09fc0b301125422059c089185a1bfa004c0890e02176c2ee80b311a60224a8480890e023274044870105ae1b4c197922318fe2de430c8d1304e202c413e8da90026010403094d9191e04fc07f811f0f0e1e0c3d88009046a534a004c0090ebd09f62ed85dd169e2d445a28b5316aa1b7cafe40b38112370437f4089866602cc85e808929ce176cadd919f04fa1bd463d81f19a060f6469640b381660ccc3658b5f185607c4328872d0dea198c3698c2b0706539c00985db19a6349c2848d7083e335cc059c0890666539c2ed8b1f03e2467c05986f504fb30c44e78c3e81670ccc0448d6d29ce1bec63d8b1f03e202cc3288729233e198c3698db483e32c7c0b483271aee1c8c91e87d08167004c0208d25196236ac6218cc719e2337421f827d00a233e2044c333016622142ee85e102d2518ca718107217a539c00985db272613e4354919f1b020224a538bf12a021bd44e64089a33e004c1f885db0bc2177c5308aa911f22814c30985f006e07c41408089189a057c6ab46a9a8fa1aa46b488f881671b2c31480b30666539c00985db0da21bd44b88bf1133a54048cf89cda9ca2e2c09f499d9b52539c0b4801300821b4c19390830e464ae41d587d100c234f415d8271238e32646e149718da202cc19994e70cc61b4c4ce8383233e25c43a6827514c229345028471155925c605983330da2267433186d3070625c24cec169069e1b4c2ed8387064e1c8c95c8aa9155e1f441d682d723ad1b4605994a70da2198c36983830ca21ca41998971a9ce467c00983f114c24d84c2f46d19aee0cca059c6cb016618a65af8133a95e36f2059c6d10dea0ccc32c86630da617742f080b3070604cc0588970826701846d4833329ce004c2ed81332a02539409f85098bd62adc1c68a4e827f33442e78cce8267176c2ee8aaf155223dc555929f1132422c09984f90c52004c0208d251b5634ac30e91868267293419994e702d217742f081332a0e0c1c69e9463146e18a48e589cc81670ccc36886f52a560c9c8418723005627440598d69027e0db4556850913d11b4619994a70df61864a7386630da6176c2ee8d7f155e2aa455586d9155a1a346bb83831a62198c32882ab1b150cce54386f5133a0ccc6e68b790ca21b443968ad4939f0f645a646d18dea0c9436880b10e9a30c413a816f16f2004c1f885db1b7a) (q (ReplayFast.packedGroup 6 0x77c01f8f7d017a38240de8fa301c23e943dc87a503b6172c2e68f9929b63e5a3dcc0510f721d8c9d7821d088e3e4430088bf1f3102f60708f4b00a23e9404580bd0ef61ee410d821d067e18041498eb1117e3e643c5c15f2419195629c888689ab036c57587ee858f0b1ca8344cf801e076a224c23d00c5102e469966c856b125c93a400d82be003c6cb80e103b61e9441a90691f221e848cb844907ca003429092752122120447a400d82be003c6cb80e103b61e9441a90691f221e8c8c887a10f1a04744828447001a3e945ad827b015508ae3d087a30f1a1e0c448878b273d047e11b80d7988e3c7a057cd070a4233d475889130a723df41e786d6815b017c57a400f8ffe035c8d38eb103323e8c15a95c51f2e10240c5809f01aa2b3c2b68d051a0207544d58d971aa64cc48908f7301f6041c72a811f16fe003c7d293e90f0e02b42398f852a0602ba08fc0d7056a469c75881991f463e7c99881071caa03ec5678d531ee6062caf981830ffe1954ae28f970812027c06a804f0ada454cbb7878709f2002c18383111e3e092410693150b1102be78f822b1619003e5bf8fa51ee6395407e8d971a0a340427c89c3023e1e1c0568473189a3e1478f827b08aa102c2f1800e815b1dc440180af099e135405682790d220244c004c4d88e64d947c249c393863e945bfc231161b0b247a549c39ee639541888f1f09f21be49b2978e9357035c9f091a68fff035c75881991f460ad43ff8ace8cab00ec9f08d968813110c21b843d1f323e447c284a90a7649d206bc0d70dfe1954204496d893e25b23ffcd5304251956683881a81af062c4b9865481ab035c07480d5093e3e5a32ac16703163e8c0c991571ddd15b60a881571d624b6472a4537a7c2382229ac25118f113ce2e78fca898717342e58fbe87db339c65983ad16fd0d7633f89c285170e4c4008a2682a7017c380412f965a518c38040eb8a7214dc27984f50a6a15ac2b684c300be159c2908481095e195439484030b02411c7cf9039205e3b841f6828b01d626ac02087ff100e4644586822900d2053c0a98e831fa20d740974b0d8ada017c2b58e3d161a547c6df4c47a13e0784ab54b37966e41f230bc103067e04ea110c08b009a038401d82212af102960528180849f017c84d86fd049e60d415d86168d5f21e43574617a5221a6430b4c4383060a324a5c7b1237d1b464a586fe84cb159c132881b0da23106921870084cb159c386858725b209924d2c4ed134930fe3a695a313d130e62dd836c880b11c42024c2d8a6a0012611c64f19892f0e1998ec68d975a7c1b6413f827e1b2a5c5c62b24fe14ec37d4b878b722e2c2c68bc3153a2ab455483b327d622bc4258817170e29ccb9091a30cde1234a17840d0c3249e4a4b4bfd89c61b5a5e1cbc315392fc633893ec97872fc4556972114e6119c1d993eb178622ba5f8caad155e091c5304bc394c2468c9404bb78dd228da5c5c5bb15612e1e23184671785101634786750716096413a82dd254a26641ee86b1046a11140ae840496ff05bc6ea498d8d46234c4c64b79881a2d962768567130e1b5c2a6832128d52d7e3a6970696530ecc5e742658d9a1462130c26504c12c6e5948a5695e74b0458d419f94ae0ebc520419d95e6067c0ce4b55826a31ba4e1c39713852d4eb0d8b6496a3419c42288b127d52d3e8fb8990969b32b44a44b458ce61a045054b2fa7c20b041574b1f8632426a58bc9fb142a57ec51644a588c22034a0643c187825ef451942c7b046480412884a48013002416349a9801226a2578c00927cd2b560048f3c95670024b8c42018012080215bc009056d04960048124822700240894a8780125922532c00914c92a1600493e494430024b3349d380123f124e8c0091ef109ae004826a83ff00240ff42bf80120afa4e7c0092e15101e0048406939b002483649bd801234e24bcc00912f126ee00489bc934b0024856497f801225fa4cec00913a526460049792931b0024bc1497180125e424abc0091c35029600480a492970024ae9494980124a8204dc009013524e6004922e92470024a9d48d380124e8244dc0092a7d221e0049530910b0024a3348538012511a40dc00927c51f8e00490da8fa300249d34661801219823d8c00921b119ae004866a8daf002436b46d38ce250ba368d2d919fd0e1617d83848d972ff484c46a988c2004425f88091022123a34ac6710cfa299a331c81b09a5197e1db8a3e8cb31adcb92414ba7c2052a1e0c3c128a10cc628683308673516419c414b82962622328d1e3263119065df9129172918fea1b98028c53041c998460d801205a492e86d68bfb002438892a1245d02de05c963900fa02da2f9c3b314551786883980b1321177e4ec839513e10a8600482a0833b2bcc0c98f3f1d1d03168879664816f4f8405b80b9059600b40624191833a067c0c8419d8322064c0ce8de6854358e41508c7c8bbb197c2edc3b313b9171e36d96da8b4b441489886e9147515fe347869714f105369f088bd0297052cb3b814c8a13002449144a59a164802148c17b0521105e2d2857e8707094458b4333a6be580a192c0d915e10a061c684a484fb15ac8c04275871638c2133c6e70d29094e34e826684471a741114247a212470c4394221809a3d120fec709110d07c6339841683cf1b842f9411d82be) (ReplayFast.packedGroup 6 0x26fc2b9404d82de02ec0c58d051a0201943bd87790f0a1e443cd8221042e044475881c302a21ecc0fc83ad0dde013472a95292cfa446c6c4404d85123da40328779232208841eb8f730656181c78f81111d62062c3bd879103f20cdc3d986ef02de02ec0e183ad038a163408181510f36024c06d804d12ba36240bb835109d20c9a195c32b28ba0d0613882a32a1a365a193c5210f5e00fc446876306d2155c3ed8f99105a3c8c29884351f090a260c580650ef61e440888eb10f661484081815102de02ec0e28221232e1de43cd919101b601341fa895d06520c9c78f8f73007e2cdc14486f91b2e3e9410d82370ea90a260c58f9926fe3e442e78f9728be573a088c065232e1e846838289068206fc7d184c71ed21f0c0888f9902be0fea088c1110dad131e26387b91f31131e8cb87a102ba0fee2e587ee86830a240b780bb039217dc0828d070f865c5c2a186d68513019472a81570ef61e14b3e83070442000c43a8f6905123c7c86f8e59213d088603287790f361dec3c280930176000c0c58f4b05960f241fd8e5502ae03fcb3e895d02ee05e418383891ee6088475881bf10ea3e8c7b4858f0b96164c1a88f9900be2dca110c18b1caa055c3bd87852cfa1de43cd80ff02ee0e24a9486e302f2139c3c88d051a02546c1a08221257d0fee05d82cb1e9601943bc879b0ef61ebc04980db03160fec7b483f5063a0c9c18383291ee63c7c9a584c71d62040c1c58176898f062c6839461037e148444289711f463e447cc85cb085310e408e43fb9e9602ec16580650ef61e440c5815d07ae25747b9833d1d6206fc68383fb024a1cf219ec33d03f10fee0df95211b1e3e8a1fac16900060d82110c7790f361dec3c2818b1a0a340472a815701fe54a4b3e828902ee05e427383892f4a0ebcb2a41f982a24d620b0c94d1ed102f684b8f9e817314a42e4879680071ffc0fc8e55017a000c7cc816101723bbc0c581b1037206d47588fa31c1214a42e580db2326492a0fcc0031f3202e477782290102062c3ff81b1037206d47588fa31f3e382429485cb2726145406d84f91f0a10fc3294003817a0d3c3da81f901723bbc0da8e0901b606e47d180031d6202f47cf90971caa062c1b68be909f217347cb95bb1b2e022c69a93a306a2165c67a400381723bbc001810d1c5d02e600180bd045201f4042818b1a0e0fec3818e0902ba036c05c84d921ce120424b8d972aa63e8c01d84d50ef61de42e587631f3e3e644bf83f48173036c0ae8229010201f40428f97098e088405a80b9005612049ab877b0ec600f40208f9f1caa3c847c242218442365a05ccf9702ba024c05c80b5005e10a429086491d62151c29f8fa31f323bc4a76919b0ac1192606d810329861e4c1eb93a91ee60a8c78f44c7887a110c7c288bf1f310fee00188051f2e4f846cb80bd0452062c26385cd1f4606f41fd44c7a7c205744028d97169200ec7cb876d11ee55e42638aac87eb56c472a8f8501fe0fd21fdceb1081255ea15ac053045201f40429153086e1922001c3fb1dde3e4405e834f045201f4042818b0006365c47a8e0913563e5c21b957b056a3ac24d5c0851b4123d60ae81590c9313847cb4159886e0882001cf9f017a05747c88229010a062c87393e10b0e3e5c7048159086e1d9c00141599f22014c05e822900fa021405c90e727c2160caef8f971b8e13e4699843702b239521fdcf9f0c923e4403e938d1b2e0fec7d181b90ffd0fee070803b1d6202f4114818b0a5e1ffc0da8e090916554c3bd879107f6492c7cc90971ca91ffe05e87b5869e17da324c0bd069e19223d6c053008210d4abc42b5837617da0fcc05f042502f67b480bd056a07e47c88f9704a2086c1248f1f00fa02140408c8b1e963e7c114807d271a3bbc3d6815102be055c7588f992a4239523d6c0e9007e01443aa9197054b350429b41f99ed20ad47cb80e904a202f410d82491e3e00fc03e80850102322c7a5805104521ed43af87ad1f3e4e3477781f92aca145427c82a483f33e9478f8f8503f209c405c47b582a2057c0ab8eb11f32552c72a42b5817a0214873421b9f4a11142208f9729023e1205ecf6904923c7c01f807d010a02046458f4b00a209447d28d97017a1ed410d8fa3037e06e40e08eb11dde38243ff8445088e110421d8f971f323e147c8853b05691ffe070822900fa02143aa957b232e3e5c942848109b1086e7b48d9701c2092478f803f00fa02140408c8b1e9601441288fa50452062c10d8f990ffe110421d8f851f2222fead88f9e8fff062c1148f6904a23e9403e80850102322c7a5805104923c7c01f8d9701c2086c7cc80bd0f6a0eb48a9875f0f0e1e7c8c88f9f0ffe3bbc0d890971d6224d472a47ff9b2e3da4046950d04f62c9c72a80ff0f6e47040bb47b582a2057c0ab87ff1d61086e0af84470b9655e20efc151026a3df46cb80e104a23e9403e80850102322c7a582490452077c50484f915ea017c5f941df9e3e00fc0288d07129a3e1422091530ebe1e4c3d6861703f23bbc85e827a817b3df46cb80e104923c7c01f807d010a02046458f4b03be01441288fa50452062c68380bd1d62054419f821b0f6a1eec3aa8795088e1104a8d8f991f0a253472a40bd9b2e02f40af81570fff3e6472a87b9aa423e7a05ec18b045201f40428081191609441248f1f1e96)))) (q (q (ReplayFast.packedGroup 6 0x55dc05e802b09f204b208fc2a912c503568c8879b01a9025e07080971b2d03560708b36812f000c04b40af815a000c0b080af012f036c704809701a902be08f80af0179047e0b084f9023e154c00780032f1e52040d1cf970b9e27a208fc553023d05860568553001e000c6cb80e1015e3bbc4f485cf1f2e02f427c80b9023f30ac37f40bd8006003c4f485cf1f2e02b42a98d0713c602f44f29823240213b4284860d0a36153424b92ee817b000c00789e90b9e3e5c77780ad0a4202f472a92d901db3ac42968f91092e170205ec0ad001e000ca948781232e1704240849f26ae382205cc55309f25e3c2aa855b2aca25b42288f911c12100c1ef80b90902135a05cd3df26ad02be0b780ad0b1a154c007800313d2044c2e784e30df6279c2bc861910861ad44f740ad9f46172c026c00f13d2000e0268e0901723e5c40280af1f3202b4758804d1c12000c77781b71f4614a42e580bd1b2e03840c584291f21000e0268e0901723e5c07880bd1b2e038401d80030f3646440578f99015a3ac40a8804f0316040c0468177100a3e4421c852d26fe1f543c985cb22a63e8c0e0849f2b4e2bd47be971508a20ebc7d28f85035a242c1188e551e3e0cac7a540b9817a000c8c880af1f3202b4758804d1c12062c0768eef268e229c05c85210a5a3e8c6578f9081db02bc7cc84430b9e02f46cb80e1015a3ac40268e09031606dc7d18529023902f60268536800702b4758804d1c121e3c00180ed017a1ecc9c68eee817b02b475887a3015e3e640a8804d1c12062c2968f91100a3e5c07485cf03b5000e3d18d9701c2000c0578f99015a3ac40a8804d1c12062c0ed85f70b9607047d140039b2e03843c787a3015e3e640568eb102a2013470480030316076c2e58fa3036e07047778f7d15ea07e404683af248e068a057c0ad1d6205440268e09031602bc05e8f970b9a3e7c7d181b703823bbc7be810302c21e3c09d87a9023e365c0468af5075e2c9c0d1c1a303861e7208fc04d1c1202bc05e8f970b9a3e8c0e080ad1d6206dc7778103031605440b0878f02761ea40b68f7d0c2e3d2c20480e9009e000c0768e3d19de32142298fa51f0a010408f875e82c3013470493e1035646440268e09015e02f47cb85cd1f4607047be81b71a0e4d1c1e9816083571e6c3c19191015a3ac40268e09015e02f47cb85cd1f4606dc77781030aa6062c72a95290f6e1b8c18381ab1b2e0234831899322ca05e20d5c04d1c1202bc05e8f970b9a3e8c0e08f7d07a63da40b68003137e38f205ec04d1c12000c00d816b02da3da42fb8e55009a38240da81c11dde3e8c40280ad1d62000c0c58f910a5e224467a87950f1e0c1c186830f0f7646447b98f1f068251741068f4b03ba2b9a057c0ad1d6201347048003031602f47cb801b02d605b472a8f69015e22547be8805112207047c8852f1f4502be7b4804d1c121e343d081ab01c202ba0d5c0ad1d62013470483d32ade3df40da8eee817b02b47588151031603a405e8e550356464c44841ab815a3ac405e8e5501d2013470481b1036a3df41e98f6902da06ac7d18151031614bc7c884cf089a08aa0d8c1ab1f4602b475880bd1caa03f4074818b1dde519468b911f12ca556427c8f910a4211345f983511ed106ae0568eb1017a395407e80e902a2013c0268e090006062c0db81c108123bbc7be956f1a2e0f4c88f95590f4e13e47b4833f0a421be46d3816d1e963e94677890b01ad02f607480ad1d62013470480bd1f4606dc77782892ab102f60d580bd1ddd06ae0b580ad1d6205440c581ab1b2e1f543b6852108e63c8c7c241ab815a3ac40268e09000603b471e8cef08a63e447c2852f2a9a12dc3d940ad815a39543dc80ad1caa013470481bd1f4606bc777818b1f32057c2e581ab03623e5c22182c71b2e1db408e8f9f08e614947c28f910a2a5592163cf99009a38240de8fa30b9602b472a80ed037a0b1c1b641b18356013470481bd1f46172c0568e5502c60154001818b01e2021c219844b1f22149408e41ab809a06ac70440ad809a382405681ab81d203847cb80af98ce365a056c0ad009a38240ab81bd1f4606ec001818b03b617dc2e585cd02ca3e6400d8f96815b055c08c804d1c1206f47d181af1dde1e8c3d28783106a54a427c80ad1f325e3c2e58aef2aca3e42056c04d1c1206f47d181bb0006059c00d8f970b9a02b41b6404d809a3bbc19b80af1d6206c457a40af87ea3e8c19b804d1dde0c9c7cf90971caa036c001818b1a0e084c0b681ab0df23e946c18f912b623e142208935046e08c478f8f4b03c2559c183889b2c6602bc28384f6835710cc22681ab1f210fd619b804d07ea3bba19bc32700be0c9c0268eef066e392c7584337809a3bbc1938f9f212e39540c583fb1b2e4e9419b85851b4e2eb219bc3271f3e341c28386d6864b554c192877b04e21e141d2830700150c9e0268eef064e3e8c0dc8af5009a3bbc7cf83371f2e56ec6cb83271f4606e40d98eb1031617dc85e8e5507f75bbc4a943f583722bd219bcf9901b6062c2e7844305120472193cf9902be172c3f787a5106a0cdc2218326866f3e640af85cb009a3bbc0c58f972b763c5c6cb43278ac20a26290836c844315743f98f912aca3e120e1ce5502ae062c3c287912a5259f43d981f909f2155418383510a423e647b4816d0223) (ReplayFast.packedGroup 6 0x4c3c18195fb263204d45028a912f3e32242e240ed81da27a2089ca9d13d205bc3a68aad15622054076c3b927d622ac892948281af0e8450f89591409035677c873f1de902f62b3800481734aac96a84550de6508a057c68f0766101488e40ad8c8e515204bc67d1649024e1b689e88117041432a814880c701ac03884e11239013652f8a4302e2277a00ac5b329ba2a9c2d58a7c801f014491b400d817a3e7c08f8eb1001a3e6400a8eef212e39540b6808b1f2e024c6cb80e1000615b4007804d0b9a076c115856b1616001457d404d817a3e7c08f8eb1001a3e6400a8eef212e39540b680931b2e0384001856d001e3e8c0268097015a00140ed856b045501360458f97017a00347cc86f91f4a111408f8eb1002a3bbc84b8e55009a024c6cb80e10076000c2b6800f0b861714290853b090222447c884150f2638240318b7f15e902b67cf811f1d6200347cc80151dde425c72a804d1ee6022c7cb80931b2e000c2b6800f012e13240028521015d025e05e8f9f012e00347cc8fa30df23e9408f8eb1002a3bbc84b8e55009a3dcc00780031a0a340457b8b0509ce4bb442080ad0a4214ec67a8f912d6a0c4c1848b150c062222056cfa5017a047c758804f001a3e640b680931b2e0384001856d001e15cc5f485c108a6113420f8f85162a001c06b8292812f00347cc80151dde425c72a808b1f2e024c6cb80e1000615b400784f90a1e3e1421e847307d61eac2e6881d1f4602b42e085c309020014268404d817a022c7cb8093002a3bbc0068f99001e000c02685cd1f3e3e8c05c952503063ac40ef80d5012e161206ac16d28920d8205ecf9f023e02f43d482130173022c7cb80151dde003c0018d53017102f67b4811f1d6200347cc80151dde425c72a808b1f2e024c6cb80e1000615b4007951b26721e3418687a11ee6076c2e685f71aa63e8a05ccfa3016317344f440af81fa04f467a878f072631aa04bc5070225022e0068f99011612e4704408b8116047c758408b8126365c045800d1f3200547778f9f212e395407080030ada003c07e8097015e148409e8cf50f1e4644055839300be3dca057c4570ae62fcc0418481042617dc1ba8324812f024c6cb800d1f3200547778f9f212e395400784f912a5024e00a8eef0006341c4699332802b005427c80b9023e3ac4081804f001a3e640b680af017a000c2b6800f0df23e9410d80b117e61484aac813d0f261df44858f1f049238f470480932e9e33349b38925012e3e8a058c0af017200347cc86f91f4a003c22b8453089a3e5c7c28f91000627a49f089ef1c121d9c264957f01621dea05cc00d1f32000c05c8eb10426017c96040b99ed202bc05e800d1f32000c2b6804f0172115c229845b089a3e5c7c28fa51f220104788877b054902e605e8f69009e02bc7cf800d1f32000c2b6800f1a0e25fc72a803d13d24f848738e091f2e02e40fc933905a61e4c1ac84c122a502e601e801509f2000c2b6835106aa59f41108786815f005427c800d1f32000c6cb80af02d64b6475880d51ed203b405c857281db00347cc843308ae116c7cb8bdf1f490356001800d1f3202bc96c8eb11b2e0584042843308ae116c2268f971f4a55ec11b82311e3e311c7a540af81aa365c046816f001a3e64001856d001e395407f811f1d6203b40b0843308ae11347cb8f91268e55ec3b7876b0f22465c3cc813b29d605dc0578e0882c300347cc801509f202e45f940ed9ed2003c72a8d97023e3ac400a80d502c205bc9a38f9701da13e40068f990172132a0b0c76f02c21e440fc411f801a3e640018d070fc503b605e816f001a3e6422b845b089a3e5c7d28f91268e49b43b740d59b2e3e7c00a84f9001a3e6400780031a0e114c06a8eb102ce15cc02f8213023e161484d81fe81ab00347cc845307e23e7c05e801509f2000c2b6800f01722fa45f98f231ed239541e980d501da0cf47a58c830806396462941618ede1e141a887b681db040c046878f0f1a46443c1879b0f42557c0bc81db0b1e12aa06ac103011a04f49be8cf50f1e139c37191910f361404a8681772c0a209205cc103001a3e64001856d001e148402f813d01723dca00ac015017b038406d80bc802b3e7c0068f99002a003c001851113c502e606a878e802b00347cc80030ada003c72a803d01fe54a468b87810f0e1e6400a8fa312ea17347048f9700aa03c422b84db09363e448738d97011a05e42c782b51f7a021c0b38eb0802b395407f95290f02465c3c687990f0e00f400a8f97015a02e40468093017b14dc6cb40b9801a3e64001856d001e05dc04b8e090b8212a47c8855d015e07e44b98eb0815f0d541d78f691efa2dfc37c8fa4815b00347cc800f0a4214f47de8eb0812f00347cc800f0006350405f8f91090256a200ac00d1f32115cad380651c110036007800313d200347778161015a025c00785cf1f2e02e405e400d801e000c00695bb0345003600a800d1f3d00560578212801b00340768f96801b365c0b08e55015e02b42e7801515ea3e14489800d1d6103b605681611caa003c07681ab1d625bbc7de41ab80064912076c0030a42493c0764161815e003c00181611dde06ac435811e8357041c001933282c3000c00789e902de02b404b80af0b9e3e5c0b080bd042613e4a5441618006003c0568097015e084c0b48329023e)) (q (ReplayFast.packedGroup 6 0x2d4b478930864f062c8f64325864e016402a86a126ba0094011805500ae0c940bf88bb13121cfc45e4327ab46179a192c06d00d6015402b806f00e24524b5e4321837e1422169d17d0e350b1e17e896f125d0ad6338981f12d621e41ec82af8d225d32152c59122dd093e3a682930e8a001468e824f04250a4e3a686fe841b1d3437d40eb8d365a0c980845b225e0914075973502ce021c379820d0ace0a4c00d907b26a6196c367846d10361f8c36b822b006e0c042424293895e0324332899081d74c0422d912f048a1a6cb418293010e1bcc10686f900be14e427686d50d9a120429080eb01ee006c07a90372b7a0abc66290cf0b02217419689bd103d0a4e29c91f081d703ac258428989d65dba137c9770e0108ae66f86d68443186c5fc421b8b0e145a106c42724fd07fe12c839117920da20fcc3c90b79077e1c7885283bb1a4423084bf091d070e273846324dd06c661297d483571f74457935a8043164c42188af004215da0d1c1710b2a1c741f4884511462f8a0b0c4ed0a9504fe0b892e322ea0dc2044c1d50111047e08f80630e1a04fc0d689db117627bc4ee89df075e05842e289f310a611c4670972713ad05864f489ef1256277c4f3858d0b6e135c4f0869102c2577c4eb82dd04b207c20b0c58d0e4633547eb8efb06ce0f640f8413f823e058438f84ed0e1a214c2b3874d0b8a068c0d587010bf614246cd9277027e15320d5c1610e9a018c2c68619035a27a44f789f313be132433981aa835b075406b41a382c21d342e285670e1a018c27681a325b2206c62092171aa106ae2ee801e8347159c38684ed0a9a32ac4348d511272133460f4161823e13b438681612136159c900894b0a12318c6a8416180c6047c1d2872509da1c342b38cc53046252c28d85090a9a4bbc434813f894e128493d409b8136034208fc13f023e1a1c2b392b700c61c341d2832110a5047e2b392b7027e047c2e280630e1a214c3d88321123e0e945b284a708461284130866a827f159cacb84ed24d24adc43492d90a99047e08f873f24a2159c95b908101d9047e3a6817880c7018c4d2811f027e0dcc0b08179a57a1c9a0b0c74d00c504fe83f873f0e55047e031964d09da018c4a485b70e1a1c8cc11920112961424674947e80c71c342e2806302260c0c180811f0e460ddc39284ed0ace247c9008c9f0a1219ac253854c823f044c180830305f6018c2e2891f193e1c3435192f31376047c38f98232402456c92c9240823f13b4341945722be143c5b18c9e82271c3442940638e1a214c89a870d00c6565c4c392d913a203b62768cc080c7018c13785c508da00bc181913509da1c340899219094e14ec33587211a8d018e18083032f1a44d42e284ed00c603b401b86cf0846261c96c85130a99044e3868b6481db01bc035806d0bfa4252031c30106061a0ca2b840100c600da06bc02901262a441b680ed149a0ec40448a1f146e4c643e687d9161e4c8a044c0ed01ae577c0448a050052024c52683b106da2a4451b813905e61bbc8e587db22d21f3c41688b3068e0d3c5e181131562586c55641138e1a1d1c37f858d0aa6347429984dd17f903b60768073156103b65308029153a0db439785c301ae00a41b68a910126169c51b813901da287c1cf83331dc903b60148a9109d2024c2d3931912761f32014c029023e03b40508a9d09da27a406b870d2402608c1a7860d1aa2101c556813f070e4c1c089413f95620ee4347804521620b5c16e8a4d222a2812076c0291506047c06b8a9d014246bc09f8b0f2d8603b209fc02913d2035c8d78a83153a047c0508ab1073e287c51b86e309ce1ba4176813e81db27a45878a4d076203b208fc0d7295600a406b91a309ae44b40c18b0f1e0900a60c58c3f01ae00a454184ed15621c342b388532402608c175834f0c1a354408f85b914e64bbc34b854d16aa28da08fd2013046094438688530ace13b42a58945192a2c7c4344029956213e406b8aad153a139c8d780290df6186408f85b902c229ca08fcaad153a139c27c80d70dfe1bec08f8251235e0d3c1c38c95146e0e8c03a8a04823f153c2068a3711f20edc25a935114e624f45554113940a02241c98949143d035e06b874d1562044c08f8aab0dca05e453981a32d1205bc54e97c711564494aee41a382f229cc556874d1562047c55586e5149a0ecc88388ab224a068c54196e51539068e556874d1562047c55586e5149a0ecc88388af102e035c1b68b8702f229cc349894514c2468c54e8d99081a118c2464179955a035c1b6874d1562044c47c88f70e1a28dc0b58a4d2ffe22bc45588b30f82212c3ec875b015e281434393ab04be5c9c2c1846d10a6159c3c481e3196905ae06985b907862164a2c83390846423a08fcaad0e9a035c47c836d127a366454e8ab114e61a7408f893314c1058625a8a36823f210c45787ea8227044c3a68ab08227044c1cf8a1f146e0e8450295fb1559044e5268113140a096406b818b070e2ab461f8ab10d1e50b451b4113949a035c391838729421d341b68b87143e0bbc54e8ab1076604c44c38a8309ce1b8c5db86bc81db4c8c9528a1f0746281206bc113153a27a43a68aad156203b41c387232162293489a80d681db27a440a8ab107724fac45687cf153a23e45308b51150603b458793d9268a28dc9a18a1f0dd2) (q (ReplayFast.packedGroup 6 0x275a022c9df0cfa01149f689dc83ff1c4c4ec85df2595002600b800913e20e5c2ef80130552275a022c0df253e27aa00bc9ef001201fc022873f075a005c4eb89f1229a27744ed82f303fd01164f4800913e20114a6485b713ce279485589de808b27844f4801713ae00244f889ef05ba1a44262895e802f005c02282a985f60e74b5b4045801227c44ec89ef275a227c3e787c51142212c33889e90dba005c13888b51172276c176835126d60c5c8a6858d055201144f083412f5501162c6800913e252dc4f3804513c90d060ad9761055e08dc22382e1278e236c98b86ef06910aa600b800913b227c44f7914d0b1a0f141a886dd275a227c3e282ed062e228c3ac867113d20aa427d855513ca55744f3940b13c10aa64f4892b0ba1005e4ee800913e2005c4ec83a70dba27bc33897fd1142227c44c88a5101a1f14845875b13b60ebc1a8936b213a0f740f6864b05ae0aa405489df125611ea00bc9df0e1e0d0436b84e313ce1a8400489f1262622648a591790b1a1d2c1d689db05e6005a1a0c9e705d60f3c00bc9df04e200244f888b5117227a44f78671190e228444c880d1096452c845836b06d205d40b986450c96096c4958f772e9611d400b83f10ede4aac3a983f313d5028e26484750b0e4c3203fd22500fe27a400489f10b6e27944f3858d13be011485591c513b2004c1cb86d913ae037c4f5407f80fe002438789df014627942c3825389da48043068986814748944f080a30c3216344f3800913e219f48bd8843109659944f740a380fe028cc1189e481473184912409b93c227a42c889e680ff27a44f7807f000a27944f180090aaa1614827407fa44a1634a5589e1001227c44f7867113c61b6cb7e89e6801327bc4f486a100121d3412789e301461a1c34189d71256277c83d89eb05ba0fe40068c312055002638780090dae1d3491286a1049e14244ed807313ba13e405e820d1256186430683610e520c64a9e83a518ca25dc90990dd016a09c42f840098d42093c1a7874d13b601cc4ee92bb244a163438784e30daa30b4106861906c21ca405189d3070e214c4f385c113be45e41a080090136210c16b807f1096094c86189ec86c31a1c4eb892b05ba472cbb986b286830eb400683dd056e1fa422f925684571d34611824e8047008c115433f80460fb20b5c02302d509860118260867b008c5a6433980460ce2030c02300c10cde01183848573008c15c432d80461baa195c02316d90c9e0118ca8864b008c49e431f804625a2147c02319cd0a360118cde84f7008c625420f804633620e1c023197905fe011915482b3008c65c412d804632ca044c0231959021e0118c9e80ff008c64b4037804600da038c023010d01be26184f31f8501b603690150b9e4032036c5cb1d7d011636e91c515da276c377804480d7008c8979301084e0b2411286f30a9213d4847405b8d1e2f4202cc66f2fa5015e83c873080ab19e40e14045a75a1b7417689a0804f21dcba540258e6621dc473402380fe243c0228023260e241c465817f00fe243c036806b00de01c43a6891711f21a3c01288c3004e0b5ca5281d5071222ec1e188ce804f23e4013807f121e008c343804500b2015403892f72e5e439c35191b518b9012e12f82ab05420ac2012c045004e01fc487806d004a0cd4096891f11ae23cc45b88ea804f008c465807f121e01b402d805900de0d844d195df122e1bd448388f925aa1854b0d88ff120622bc30d884b280a235a011c04500fe243c0358023004e01bc46090a10096426c10782e904f5012e4658325122e1ba4035802321422304022817f075a01fc487805b00b2012c02a806f120e0ba4b0d82dd0cea1a3cafd88af115622cc66588c50f82212c3ec875b0c3202bc358838f00ae1bdc30a808911f2240c0eb85cf0c423e2470281591b25015e03f890f00da0094013806f066a0cb4096820f2b2e1a0c28a85f8808b0a3414788cf03160e1c0bf83ad00fe243c036806b00b2009402a805700de01c446582f3064e23041d188c302560d841a88e3b0656245c18f86e904be22b445587cf0fb24c3c362836926461914325825d02de07142c68907008a0b5cb9c88df066e42dc91d8902866f23ac9be891f13aa238a195c3c902fd0c9e465828d051e233c0bf91cb22d222cc1e4831f9196245cb0d8906851f05fc03f890f00da01ac0378071078e0e841cf89171196230446195fb120d0a360bf80250046428c45d828d00d601c4036806f1186015402b88cb06c20d44147428d917605fc03f890f073e0f2c03f890f00ae01543a6828c830f1cfc146417f82fe0094011818700aa015c4c4971f117505fe0bf88bb00fe243cb12971f02de23cc18f8073122d0c7e2c6831f11be1a5caee884511621cc437488ca863f01644a1417f80aa015c193898880ff01ac012802300aa015c0378325122e241c19588bb066e0ee49f588ab0eae4eb4462831f131205fc94e88c105d20b7403f431f864a0cac1e5832b23da241c19b8325122e0cac45d83b927d622ac3ab93ad118a01ac02a805700de594c46082e905ba0c7a19bc32b11760c9448b85ad11e50cae19588cf11e6241c3388325122e01644a1912911bd0cae4658907064a245cb0d88ab0eae4eb446287d9115e212c347867100d6008c3eb838d1372230484e88ff04aa1a1496a820b0c32) (ReplayFast.packedGroup 6 0x49428b43738e5e0edc3748ccb0c3243bc0a98da286c309a45088a392c5a41cc51d87fb02b221ec7d7915c860b035c1e1826d10b209a4347872f1f72100405b8b17006e5d2c4db91f910ee19746cc906122d64564a158a3a85a71a3c4fa94a513ed0a260e183a11416289451e83b706a20f0c42c832b04da0a243918fb1056f1bdc91a851885133edc05b8633247e3572135c46306e5070e1cf81c3129101ae544806b04cb1a1c1d081b18b061cb207cc68f08c60adc010406b80e62a345408a8300d622bc42580f914b61a3c26481d522ba2b2207cc0b9073e255205cd63312a901ae2c98da527d500a601480f9182500a62c985ad13d1004e0098a550e9a00a2009c0b9002606c45d0969f176609ac0358b9311f61a44ace8b2305122a0c132979e851319f492a911311422ec4406884b002259941f888a880d700a400981b1174202e41358bb30d421d2c5b3969f0e1e01ac528868d0dda0a245418ba9161e5f3a144d79f0ace2514284840d0e02186458891da84d75a7c38986db150613b4bcf856705a502e600981b117425a7c4f4867d0e1e16342db8b93175227145418853176602e436e838f166502e6587863e802706c433e87050e2600a435080130b1a1d2cb50826b03aa2b74571891b13b601ac2648a510bae1a343768adf0172224c566931312be1b741a882ed1682227c17082df06964b4c30f89d5051102e656f8713017202f4bcf84ed05a74b6468840b989922b6c36d8c0d2b3a2b8405c8ac684d721942ca859f1721004e0d8801304d65a840ea8add11f6135c8218ae315b21c4c2c08adf128a607c2068813125d09ae00988fb036209ac5d1969f060909ae014873f04d65a7c0ea86a115b22b7c348981f102621e4902974b22ba02ec16b92f5158d09ae0d886a1171e1a445cf981f102621e4902974b22ba02ec16b92f51641004e0d896bb002616dc0ea8adc80271c4cb5d802903621a843a581d515ba2b8c0358a5100261a34264891912362b7433e931305a6257c45081d703b2154c16f82dd10962b1c86197d30c32111c57090bb262e13e41b041b1836209ac52283f3ad760fb60ea804484d706c42cb8a53056a292a0d8c26b13d2189c0d88ba884d72ecc33e86a107925aecb508ba9172616342489779186a29420bfc6a10e1e00b4596826a8053568c4ee8029295605fc01494ab2b461c3c55981d516ce04e40c18b0f1d3505fe0ea8ba0805300a452886a10e8a568c3a1870f0b822e2c0bf907b11f6135c81588cd169e4bec90f88d32f6d05fe5c584ed2402159c429915b06421534212866080531a843a187452b461c3c30080290b1a17041f684ed2402608c2b38853064215342a090e1063a3542014c0292b462b940ea8bb480531a84ad183f30c021a843a195a30e1e23ec26b80290d06255c08f92068053568c35087430e8a1c3c014817f0ace017c4918c831fe640ac1ec88cd001a0b0497d417f8e1e1bfc37d850904a22f5c920947702fe14d48ad902b0a9a233427a92fb251a487a014c72b00be60a401443f38b821d0a1f6c3ed254e2b7c0ea8ba887db2a0c0ea8ada87d712f444b90890ba10fa62dd8183023d0e9e5258a4523c2291a1cec6a321510e4636f920f0a010e16043972686ef1afc2bb43738ce61a3cb0a859309923e341b9437590962034339847b0d6202a416b92f686e739048db801f108a203c0af84470abe07642bd8f7705c70b8c419437184a2231a1b5cc3324090d866ce9423017226fc3184349b02e30742c78c1086831d349834317898a016a012c68f00490b3e20695651602208a15bc46309924a02154c645222107fe3a6872a83570bbc1d983890d92266a075c42701d502860f68998808b0adc05089f1001227cc022889920c25f844ed40a1801202840d589d7055227740ff89d9001227cc1d9940322d222cc9f589ee83570adc0d589ee856f002405041ab801227cc34782b704be0aa40ff89d90356176c39b88ad0f9e276c1e591d3302906ae4f4800913e61a3c15489dd03fe276416b85db071206ac4258348856f0aa4345869d13da1a8c4f089ef001227cc4f486e50b3a1cc445587d9115a1f3c457884b102e13140ff89d913ba0bbc4ed83bd07124444c0a93730c965d84302848c855327a400489f30552275c1d089db2fca0d0484d89ef2c3622bc40682cf0cba1a8c4f0859d098a0adc26b8c5d0dea42ec1f8801113bd0ade343870d056e135c2e2900c859f0aa44eb83a113b607fc4ec82ed06a200244f997e513de586c45687cf22fe085c457884b0d1e27a41348317059d0d26ba589de859f1a1c97b93e1059d0d064f589ef03fe276437082a913ae0e844ed8351001227ccbf282ed0d0e1c34337961b115e22b48dc87cf22fe085c1a0804b03da17bc30c861b2e5627b21a0c2a913ae0e844ed81ff13b20bb41a8800913e65f94b0d88ad0f9e45fc10b88af109619bc4f4868f0d0e09a41a089e12c121314be989ec855300244f981ff13b2276cafd89ee83ff00244f982a90bb607fc4eb89ef13d20e8c34389db0796586c457884b01420d044f085c5098a135c8064341801227cc34786a32c4e0c5e4ef82d72e950aa600481ff13ae27bc1d186870e1a27ccb29816f13b6586c4c688ab13c24494aee89e683ff27a400489f313be27bc34782dd2e9621dc830961b13b501160ff804510fe))))) (q (q (q (ReplayFast.packedGroup 6 0x119c51a40b98cea0b74347942b115e22ac42587d9055e472c5264049878609c40b08619038601e4372867505ba1cbc0a998450786012413882dd0cea058430c81c300f21b940a983ab04d20e041458859069e48d403a8cf3146a28fc05c85a906b9054e240872f01ae366418b40498e22058430c867505f6581c429828f070e054c1a78075146a28c40248a3e80f3058430c8a3b2bf6288cb03838700f2054a0e1c3c310b209a493c972b084a089419c803702fa033419b82d120b648f40a941618cea0b74498887910ee4494830961b02c206963f58a3482c319d416e893110ee4184b0d887b21ee00943478161077201140d281a994665c3c51a41a5945e0c945158a3b12861b9430441618cea0b74498887720c2586c43c875719964fac89886b70dce4a3c05680b38b42056c0228a2f064a28ea056c0d7155d006600c8ab8812b0bcc54e8afd0b4e13a4059836f0159005e54b81a502c2292454c838d012a005c51941a582c22a6c3a68a91244a4b241f985c082c3058454b4175876609641c596f0812b19c48654017875e0bcc54c8a9b0f96422cb37909d2396025412a864504b61a840d28bf1114a05d43ad8a9507ba1bb416b8345068e085c0c682cd0792005a0d2ca990ce24fb41a7800515221c0430c83af05e622840ba884b152a430c52e41759142212c8dc8a990ce2001447288e902ea0d3c1a8835506ae504c54986d90e02186435686ab0cee17bc170843d231105d630088a50eb622844258a990ce2239447483dd05be0b840ba8217043a598491c96090f76186454983c90d5619dc022843d039a1d820baca99068a0d0c35f9559031a054400b937d03f2502c537417386fe0ce20b0ca9102b30564457815bac3628ca0acca5d10961a3c264915d14660edc1358a8e824b1324339868f109a21dc44c85d10d621aac92a844702be039c08dc23b262d040643b906110224ab2072d6a107d9029e0b0946b256d006600c8aa6811f1c2416d4055869e611200cc08f14b601545ce8019024a2dbc176806b180219e4231899f0dc20e541a8834b2ff6228444f8899101a1f148a58315292204040f9847d08ea1114072976e811f015452b811b14d609c400c8125122a24440ad8265158901565358055104a202400c80a70bd604940f985e5007e0bbc08d82710dc2118c54684e7263e26d40ac850108ea03941888447122a1d7c8c8950b0156023caed4055951a04940538a6b2296592c0ba817305de1b842ea870909ce1da4916811b122a452cb2590670b1a139c23180190bd604940f785e5007e09c437085e3153636740d480550a021114414880d263e0394a85876f15861fb43a9861b002206920d4c6190aa61c04558858312ee172481340a794d606a4053864b0c7a0494177811b04e21b840e18a8c8203040407f857c8387175438484e707f204cc4d792eb13625f0c3b4839110be149c407882b08ea056407282e316f5029e05384e71519029e09282ef0dc2175438481a9014e1da20d4c85714d64bac54640a794d6452c00c85d50e12118c33c886f151a0fe409992eb13625f0cb5f80a710be111c293880f08ea039435284870cc5056e1fc867908c61b841ca8717012e228444f91b9101a209c975847d2b4a05640f9808d088a03948d4411b824a1b845468a6b141e07d459f88610f920e4cb23401994d6006409286e10baa1c242318a8d09ce34841fc89b31302451c5be885710be452c415964b136a023408d815b0b4e149429383e30ed20bbc17889152ef5056e546812502b600620d2c41b0bb1056e38484e7136626045be86e108c6087c07284c90886451c42b914b2c96217c41589b502b20fe408d808d097e34842ea8561107220c4419883b0ffa1fc48c885b5015606a40d2815b03861da417682f103ce106c1f189670ea1079e8a388570cde079a0e1d1470ac220e442b866f0d8219ec0e186f103cf1a34acc82732ce5070e1a989152ad9056e3fe87cb0cde09e40f38309061a5664378841b06860f8c0288751043201a200cca8d17b2139c09286e10baa1c2423183f90cf226cc4c0914716fa087c42b885f088617248a5882b2c9626d40ac808d0236270400c88370f3e15842d3852730a205da00cc0e50076200c3b884d30156121c241886f07c6095c00c415989ce0fe44da815b0a0104965a38159167a178c5818055024a2d820accb3d168e2d5c1fb8b430bc62c0c1fc84630aaa2d2c0ac85c9162618649808b5d0c362d820accb57168e2cf48de8b60816f13c418186d6800701ac00180b6824b2d5c2648b3c816f5a2405b8073158502de1e1826d024a586403982dd10b209a41cf83a1145205643708ab90d063ee420080b7006e03344db865d22d621f416a4159873e28a4175885904d20e840ac8abf2c5a2ae43418fb9080221f405b8037019a263c4db4159873e2904514835110b209a433a83a1070e1c34111869d22d62ae48e681f509fa18648f487c723e61914425872122ba05640fb4125874201cc507400380d6070cb44838707420a241e18003140627d44fb82d3076e1ba4b0d82d7115e22b487f88170f9e27f48e485a9042e0b2c05d81dd162d000e0e1828907860e8416e812500062c5c82d923d01ae45842648ae8824b0a2416e8675038621641e1832b2c3209b434783a10e1a1c8c39082b7060a0dcc1b083f118da) (ReplayFast.packedGroup 6 0x2ac853416190f221dc89288112d4a4ffc5bc8a8c80cb1c4c05984610d223ebc33980ad00ca154c0b085d110a2203440b884b08f6481485a81d5186505860a98d9880cb054c6cc8713015a054c05984610d223ebc3398065007201d40ea88af101a205c1b5847a80cb1c4c05684610d2219cc48881611012203c8a58811110248149ff86ab055e036c0eb823b275e1dec032857b154d058638980ad0e1a1184339959f08f60fc40b08ab907f22a34553816b0c32186c55f869d0e0224cc4219227153647ec3e1885282d71c242ea84610d2219ccbb0887b10f221dc3fd912510e22044152920503aa1ae461982770bdd0586339959f07e2118423d8713015a1a442f1924d0c320754bb08877102248149ff89a70ef61fdcb7783fe82a71c4c0a940ed8e2603b40a9c0ad03aa4b2402240ed81da1c9438f86830d0e193c38980b308c21a447d7867309ae02b46b28d611fe6054c16e97af001a21e4b1c887104f236da0a9ca0f0b3a1a445078075115e205c425848d285e103430c861110a903b634186870e2602cc3488faf0ce6135c05680bb0e821c846cc80c903aa3fb4821804507a20f641eb85bf20160abc0f88fc1289a06fc43c86f72d123bfc076912506ce0e9a064ca0300722a9a05dc74d03fe3474c1440b3816629ec05d8a7d0e9a1c347d7912d25921a8491292bb008a093c190818309ae487a05dc0b314f63ebc339868f007201d44fe88af115a1a1c42587cf0d56186405d8a770d3a1b0c3098a2f08be085cc0a8a1707460dd205dcfaf0ce61a3c0598a7b00ea22bc42586ab0c321ac416b880d007227f434397d314ea17e41f880bb074229141d980b314f600e44fe8faf00ea22bc406867310961a3c35882d70d56186434397d314ea17e41f880bb0742291496a8a170c3e0b8416f88ab0fb2237446c91110c96097434f80ab0ede1d8c0eb8a7281771a1c23b92f681671c4c2c380b309ae07ac05d8a732d3e0fb2053c70f017a214c4a29269130e029c977831d0e0102ee05987131f5e135c539858714de410c05cc58f14e102ce2c68faf14e2091c53e80b314de16ec1f68a72816745ec8e28843108a1b7436c880d1146285c53a95a507e24aac43f89fc815f4eb444c875720c201e203ac68f2c3602bc51583b3220a26542d280b3145e0c9403a40b3ac3602bc51583b3016502beb0d8079224a02bc0d28a2e815f586c01c89f700f21d5c34780af0b4a0eb4bf2929d10b2284419693ad0cbd02beb0d81a90d1e0c940644079ac3602bc0d4803913ee098c03c887910261a3c05c86e5147602ec064c0452c2e28d205dc68f07860c9451a8a2f08ce16a4246848f081a02ec93c82d10c322b5a05cc68f220a1cc41d697e510b228d42d48a2f21fe0cb416b8b390d6102cea0e8a3480f301e4057d61b0d1e17cc39b8a350b2628da03cc0790d1e01d6022961700e901e6b0d868f00ea476451984bb2c3601d443180792f8e28bc19280d3128628ecbe48db080f3586c3728a3b064a28bc2628a3680eb586c51a4039802a00e4022836d002a056403a8079002a00e4049867505ba1b9c2cc805b09925eb445787c1109622ac3ec8a4311aa02ba03cc079002a00e4049867505ba1b9c2cc805b09920114138868f078609a4059888f070102ce6058b1680f3005401c80930cea0b74373859900b6132452f4075802a1f9c830961b035100e600a868f077200e43f390610bc100e600a81ad00722a6449f83c080730ee437380392bf601d405981d500f100e60d68161147e0ee4347980b11561d5c45788670f8219d416e86e70b62016c2228397275a47ac1ee8283039a074411e835b0fa6208401c915281670e5c2e3407987721a3cc0588af0f82058433a82dd0dce16c402d8445072e5b6c1ee82830d721aec0e681d1047a01e446490e280f3602c45687cf0dce34a41a6918680eb062c02ac3ed0159005603c8045002a06b48e7401580f201141dc8015226222cc3ad81610c320b743978713072e01541ee401580f201140b08619002a4c040ea8aaa80930bec19f401580ea012400a8a4480eb058430c804900f2011434787d700e9005602481610c3201e4022872f0e2228bc37495fb142e0bec4298a6d002a29c49438075835a01d203cc04902c2186413880b3115e22ac45987c110961f643ad80792602237405781c3148901e605c80b311661d6c457884b11561f643e08901015e29441e18078817302e405988af10961a3c8ae85b91f5d02e605988b30eb622bc42588ab0fb21f0443397cd015e058430d868f22ba12ec3ab9125009202e4afd80c9148a285c38882fb2c665a1c429839f14e20e1c0b78a6d222e29ea064c0d3229e12c4ae18665081a182c10b8943149e284c0ef82ce817302cc459875b115e212c45587d90f82219cbe680af02c2186c300868f22ba12ec0248619145e034c5158a392b86350c4a140b380920584138961b01660ecc51780d30b720c945158a3b0e22250c87f816b0c36090496282e92c4612b451c90030a8a0322059d1310d1e1cdcb0d80490a4202cc51b407594f64c0455e40498092011494a88af0f82212c45587d911661d6c05c871105ba19d4157912502c218641388a3701ae054c1a78075070e0e5c14582fb10a604b454597c51549054e3979844817302e446480af1455012633a8049017228ac1c58259282a)) (q (ReplayFast.packedGroup 6 0x2ce21c843f1fd20f947f1402ba00207841228d2f016600ac36b90a5245500ae0f09001048a02cc10885e31a5e206c76387b100560fc436a80890df204a47fc96d30ff23fa2059cd2f0f6239a440d8ec7029e03ec01581e107e20c1c18d889b01121be40948ff92da63fa461e82b3024502b60bd81b90671029e11d80e711b5026e126845101ee231a04ac0e912a10196019909080132ab40568671012a11fc04d80650012293405690651539025600486270159024e0048a4d015a2a4404980b3070e28dc37780a715521b6404a40a7813602b40048a4d146e024c1d880b301ae0ea41b68aad070e0084338842d15561a3405e88790fb2029c96140bda5561a84387927b07ce4b5430c820b0d0a097c55986ad05ae05fc156802327c2183c0a68187029502ce049836d0136002452680ad014e060c059862707620352059c09315222a742d3800906da060c0538021146e0cccb9f40a780122c3a04dca37155a2ac43478009149a02b43748d4a8043002406b8b2b143e293455680ad004201945d2889921160ec457e9322804302b450f86dd0012035c5958a4d00422ac2032c9e92d3e024a010d7d1146d00260568a37001228140328a910126008450f86510731008651b806501262a4409c836d0012281438880ad155a19c406b82fb00422ac40028ab312925b9c43f82dd076a228445287c110961d6c1ee834f0e02186488e8645050a0f1499081ed1d9a0cc498d4065801228145568065296e02cc54e80d7014e2a0c0048a05015a2ab43388a73305e119c55896e706ba272431c809b02de0f1c19b40b3953a02b40048a05143e0e64452875b113e28dc17680d7163a029c54186db155a1c1427392d31556008455886992d8a011416e83b52d09029e06b8587015a00242768949143e035c58e871110a60bac51b8aad0ce2261c08c8c28814713b44c3894928d5019601c8ab08043002450280391559002655680ad00122ac4032929d004101960048ab1155a02b4010800915622ab43478a370dd20eb488288ab0eae02b406f96d680130f14056929d143e28dc55693ad113e45343e78c3900124c6454894b70022298202dc13116b100860578a1e8023023c008802100ea016c03280b3115644943ab92552dca2a9202dc01100ca02cc545912b150100860328faf01661a443398ac5151a1b6c8899255018a567455c88a10c32283c40681948023023c05986911f5e008402d85530ace00440518a910b5e435cc0d88af17ea2aaa051c59d00ae1adc93940118ce62ac454d859707d600446b58abf081a186493c405b8042023c03280b31f5e016c6cc8ab108c219cc008840d014e2a6c2768ca5017a252405188a12fde1c6a051c4ed0ce6203405140bd8ce628a4a3593ad034a1294450401188c21a44339848d058e204c408861910161d5c43b801108f6249c38d86b107e22ae413f90bb141d029e2068413157e029c450892724fe2ae2053c6910ce6212c35586192871016e01084f9016611843488faf014e16bc86b981b115e205c425848d0da6103430c805b24f22aaa02dc6730b5e1b9c02d90d7115e212c369823b08c21a4440b848f01ba12342078053101a11e4455875700ae249c00885590fe9029e01080b3014e23a44728a910b3a056c8308124814f008427680b300ca023c89584610ce6366447888ed153a028c092880d20c2228432c88728043019404784d7016611847d78ac5015a1c1c2ce85871ab2029c0b080211549029e2ce8909121a13e423086910ce60404a0286b10c3208ec51f86e9228a015c4578447102e074c0e7848d262e1034c0d92791579023e072808f017a1c3c03280b30d223ebc33980a70e0202b40ac88131022449440588770d5642d450686a1032a2adc30d8abd0c22088c43481a524c2512c0b58a98834b161c28f4195a7ea42ea0acc0e5011e029c05680bd0e021c3c03280b30d223ebc0ca8abd112e2a644298159185e0c740984195815a118434c8611081a12342c88aa4814f19cc05986192cca03940478065032a029c0acc08f00ca02cc7d784d702b1065654c8879224a02b40b5d227154903960328faf02d6065426b8587208620640728092832b023c0b58065014f161c053416b80ca3ebc26b816b0b0e411a0b5c73f1f5e02cc032808f09ae05642c687050ce6161c2e08d592016062c61c816111420f4438d41598b1a02f434884ed0b7601142c385190a2e4b641f88ed9032a1aa2047c0650b12023a062c673018a4952047c06501663ebc0478a8b09ae02b40ac85532d562a920acc0ad07da40fc2aa8a990b7620fa047c0b31f5e135c0478a8307da2a042c882b5208616ec53f408f8e0a11843488673222649546ac88a111322034425864d2296004423d86ab0d6209cc1f8861902b25a940474159955242ec502408f953e42ec501406581660194076872d0e4e1d3426b8713015a36643488faf0ce6023c01c8075115e22ac40688171096449490293ff280a103430c816b02b2489cc0d9279154105ae38980ad00be05ac0c58c33210d05ae2e2883e82c311843488673101a205c425864d08f6481472782ae811f03b403287270e9a245448880b30e5a135c38980ad1b321c343488faf0ce62a9c8218d590b7e07640eb852100be40fc0b090b50d560abc507844705be5e3498b876314ae139c047876f04ba) (q (ReplayFast.packedGroup 6 0x39a407e814f2b76135c25c8daf090200ac70e8d7d027900ae0008ec72fea0664ae28ffe8017002cae2845700025fd402281b91fba00ac27c8bf3130900ae7ee80011d8e003c7348d3506763eb40308af480173ff40718fe3012656ec6d78fff00023b1c0078e6901fa053c015803b03323fa42c78597001613e40908781232e554c70e849b14e1002ead88fe32b7636bc070845712f62fcc7d6800b20020f6c57c800c80173eb40078e6900023b1c0278441047a002a01dc0e100023b1c0cc8457001e39a407e814f007a013ca978fbd19ea1e3427c8bf31f5a084c1ac8af90eaa1104800402b81c20004763819908ae003c73480fd029e00f4297952f1f7a1e4c27c8bf31f5a084c2248af92001006e16082c900ba0032007c00f00362e6c7fc401b801e006c7f185151ff9006e2a9809b0076003c27c80011d8e0fc421f802b1ee603cc00d80411f5a05a40298535063e3fa490a852d1a1a4e3477c4053a00208dc1188f311eaa0ca47484041807608d4aec8f308057039c00d823900563eb200dc5530076003c27c801b00023b1c0a8804f07fa1e4c02092152b763be48738103031a112c9bf8fe8808300047638151009e0ff43d38041019e076c7f4818b128e5fd2015c23b046608b47988f55065200ac91a403b801e006c0008ec702a2013c6d780e11ffa144428a8ff91fc6002490a803b1df2040c0c6808d00a6003406b8fe926fe1e3c3c9919107fa0b640554053801e3ff42888009242a3fe400d80011d8e03dc029852d00d1022e22584d880a7014c6d7803b1df202340008ec7031a040c3d9878f0f3605dc1b1801680a700ec77c80011d8e003c7fe85111ff214547f1843f09f20544290931d0f6500ee0078ffd0a22002490a85151fc63fe46d784f90036000476386291c3a5fd4029804503723f741ea8f7301ee51c401d8069a1723fa2029c0011d8e125cac68481092e554c3bf8fe8801f003c69786d08043160c7fe401b9a5e3ffc00485cb1ffa25fc7fc400f9a5e2672000c00f0002024a007c00f1ffe172c7fc800102ce34bc5424001801e3ffc0008ff90b960022000c5670a7e3fa429c8521001e3ffc06280b3003617347f98ffd012a026c000843501c63f8a000c1670002400437c827b042500060c5845700a6059c0108d2f00d23eb404580611cd2003411d8f530002465c57a80bf03763872034c23d00a6008403483db100e3dcc20d80f71b1a18147aa40959a5e1f8a00dc09b012a3fcc0b38021001e3ffc06c853f1fd203540c58ef909aa387400d82290f5a458c7f140d981aa02547f98021001e3ffc0d78e1d1ffa425cadd82951cd103560078fff13d2064c9da8ef8812b34bc3f185210a7e3fa40c58094818b34bc01e803f1cd23cc456a9092812b00840078fff012a1e843fe95852ab63f8c1ef965e8167059c697815d02ae3eb40458e6880430024240800f1ffe17342e58ff31ff2008424c8e1c8137038406d80d51b5d01960748443023901761168f5480670b7c16e97748043003c7ff8481091660647f4400f8246041401080331ff2485406c805d2bae323477c8fdd18b601940b2815f0e0638741ea8f73049a026c07b827b118e3f8c800844b0082069c3bd800f0f163d5411b8c471e610176080804503aa0082019c1051a5e2bc40b381051a5e206c0a38bbc8043041409180211fd20174aeb8ef918b602cc0198e1d018a055c07240c583b61e848cb80ee8167041402e95d71df2316c7fc815f00ca257470e4065837a011202ec0211fd204140918fad02ba01947fc80b3023612a40de8caf129e4de47558fe32da63fcc6d780c500ba141208dc0211fd201947fc80b3020a048c3819461018901967d6815d00423fa408281232a4a3be403281db0f42465c0198e1d01df4d5c2409818806711340de9091006647ba032d5251df21134082818b031e47bc0328e1c80430084077818b12e503be0948fad0042549477c811b1cd203fc0ab8167024651940ed8d1723ca1e843d284f9232e49b4a8290011fe6116c125957f00e20f6c70e80ef1ee504a601095251df2046c73480ff02ae00f4082812318b6076c68b87a10f4e13e48cb95050df23fcc800957f0aba33ec11d8e1d024b3d5415e8f7282370414a304021820a51847fc843900a604140918e69018a575c77c8c5b28ca0c1c01040c59cd23fe408d96d3024a3eb411a80c4824b3fe4734803d02be55e40c5935f065e008208dc03d1f5a0f6c7b9815f230e3eb41178f5505762ef2062c0c51e610416082853d0dfd04160828e690a7a3fe42a38fe908721484091811b031606cc0df8ef91fba047407f83d5242a3dcc04d96d31ed5046e6978508820b34bc08d8509020a150c69781230a4214f47fc85471fd210e408d888709f2058c0c581bf0bea3f7490a83d51ee609ec37d412381d2038406d8ff31b5e23f470e411b82c604140a28101837e2ef2072d4611cd102ce22180b3271e3fca071cc830a1e037e84d858a81b310e42e58fe91ffe035e24b84d680773f8c3fc804f20023f8c2968155087631d406b8f73087600ec1f086050c3a3d5498b82bd01b2387206bc43b0076038c08d40d5a7c23872005cfad02ba00f43af87830eaa1e340b38ec701fa002c7638fad02ba084c4c283511fba04ec16097f4818b3eb4697822f047208f47aa8f73057e400205ed5531c39) (ReplayFast.packedGroup 6 0x1c34017809d0562160c276856710a6226c56a87012a06317a06dd65302fa0cf201ac035005a002a066d7270e1a52842c188530ace13b427c83a30d0e57c4aef84d701b21d3412f92f30d8604bc0a886f506be0c7444d8c5f2c8a1e24155804b21c203341938dfd086602cc8078e6b1c3e3bec78980db0ac50546a5085830ace135c1d193f30e0205442278ca5082225120a8d1770c6a081cada414f94e229f45368a2f237629d20a6ca7d157e104c54d414b8e161a4423096f50d5d051e12c838b0e161a4426282dd22ba19d443c87d90f7e5bd49528369050e1184232846905f20bdcb498936828b2a5c082c105153504fe80b85cb203904f601c8a4082775aec56141399586294c2728a8881230b7433a868f04b209d4012847126ee5054a1695f7012218943b983dc826758cc074412984e20e840048a4f0766298c1358a9e804f1a34acc8026821f043c039812900262e32094c74d04e20c1c16e8125801a1a8482d923d049d043e1b1874d04e20c1c08740bb8e9a09c405d82dd22c20032091c6830246559463841238c561854a2e910082430ef4af3907510d9016630d914727ee016208fc387260e311208ec6870742098cb22411b8e763f02087c3a5188a0002082c0391401040e1c9801a8203024c55340fd802203b207bc3b30fc24c8a079d06116a503be5518a3d18a229e2076ca6b007227ea075d72b24f2089467240e980760112072c3a3066902aeb5280aa816f212405b40e3917a071402240e186321b5a06fc3cd170103760fa805c81b3128c00440d794be004455140d59c1e37241878df8819f2ebc2c88b988173165c05c40c589f2000a061cef106d902fe1d989f8817b0edc51e40b787520002059c19f076e17ca058c5b9128902ae33884670d22164417e84c5055e5de4247848d0ba208ec06e843b1841029e04389ba813f027c5f3858f17c1027e2cb85911809026e0c881c9008902563748a3481272a8c01c8a0281175aec02240638dce13a494488990e3618dc31d96148037006c50e8063143613a4004807f1452164c50a9179224a22ac04540638012287403f8a29012a16e4022809b00c6284c0c183bf023e289a031c0930b0e026c04a85b90012287403f8a2900c628540b78acb1421026e2c18092812b00241f6809501360c94511409b80fe28a450886e9026a002450e859322b222bc45688670f9e026c206853f1046027c30c8a1305e60ef4b1e83468137024c4a28582812b002403f8a29143a164c04d8a2322b202544588a130eb2027c20695c90aa6174425d80d30961027ec1682171285026e21380eb2b9102561b1800900fe28a450e859322b222ac892979f14324bb40b78ed681270024512807f14520254509809b144e024c50e409b944a01fc51480392f1a27d204aca2500fe28a450e800900720ecc1358a148127164c1238a14811b01d487c93ec81175f84508407f80fe1d34045801b80362892045c1f90ee901fead1877480e3170c0ce406994d20044560404180e21c9c327872b073e1c3400480410e864b2403f80691a3a02ec37f8321011501a6395839f294228f45338a53141601a45514041a9420024038872b070e0e7c1e5808d147a299c5618a531416472c0ba971b22d229e434988b3157645c41928040811b1cac393864f00e20e7c00483ad070e52841839251011a03b49b180932eb20b7400691610a3a60a4259884e812700e41358a02811b28b44fd8a6b2e5a290a045cd4f188501c6c1394a10e560e7c0bc92510e1a458428e901b24420f3c42789ad0dad01a61dd813e80cf08fc623406180fa0e0a02ec6790265014e38880b6809f15bc2b880708083166400b402b8aca13b4bd0845104350086087946c8037004450a400f86163982005c28d0046214c10080888003026c0058009242a01047f48021003638740008ec7001e39a407e802b2fea4fa43c08d49232e269c6d740418036002c7fc80011d8e14b4015800f1cd2000476397f51f7900ae25d800b1ff2003c73484f909fe3ff406f91de8043006c000800b1ff23b1c0158fe90a5a120470e800f1cd20084bfa84148057120400d8e1d00163fe40008ec7001e39a407e844b092e2fecb6389050f261df4aa990e71b5d008600d800900163fe40078e6900023b1c2ab84390ab63fa47de84972d8d006e0058ff90012006c2e58ffe80370024005801b1fd248540058ff900023b1c29695c501e2127c77c800b001e39a40008ec7031a3ef4af596d280370024254800b242a03c4045400b80363ffc010800b1fe6003c73480011d8e00ac0c580fd01d2173468b402b80363ffc0058ff300023b1c0cc80b0803700840078e6900023b1c01580670082006c77c818d1a6a0d547d686f92002029c1188124803700ac02080011d8e013c0cb801b1fb9013e0158041013e06dc010800f1cd200047638d2f1f7a14842e1912d11a60622020c0210002003c7348e1d2fea010477c804f03720112027c021001e39a40008ec71fba2bd44c286f9200208dc798829912a636ba020c0c32a5100ee0ea800880573ff40058ff301d200840008ec7001e39a407e804f2ede10dc222843d1fd240047f1853b0a1e4bf2010c4f90041002e0058ef900023b1c0078e6901fa053c0c6802109f204843c0919708ae439c26b84b91b5e120405e400b801614840008ec7001e)))) (q (q (ReplayFast.packedGroup 6 0x134183870d0b06003c286804b0f62550c36b403782a6002c03085bf006e127424a92f2806f0e8402683070e1a00dc4a58502806f054c00580610b860134183946b000e1c8c6d181530016170c0c585bf00120c1c138870d03825c9c075846b08da12841508d331a6e00dc69f8109021657bc11340618012001c0748061107e1c8c7784061809a0c1ca3580e301a6135a02bc6870e1a135c35189cc809b006ca5085832ca60e8c004800702a6002c343870d2be201340598af100ae13c4277838504c216fc26b80e3165e01b202bc70d009a002c57883a30d0e57c40a986d711360bfc02b80e3070a16fa02bc3a30d0e4f8412f82b0809b0e8c34395f10016054c41e80e5024e0e142df803389ae0364661402182a6002c0388044800f001c37b80210066006ca50851101c900ce0058153107a00242a98033070e0e8400b804d009e132403086e70d1e015a030c00b02a620f4004981d154d013e00580170012054c03c404d94ce01840f6800b00660e8400b8153019a013435c84e9154e292c0d583511469013600580330742005c066806105460a5c0108153107a00242a98095019608240278a6b14be290c34783b301ee3904026882f018e14cc26b81352e4e125476b40958016005c06681530012031400481531496295c0fe8a2a80c3002c01983a1002e001c1c386f302a6002434385fb00c2025405a80cb019a031452140cd82a61b9c91640cb82a604a455c40c585de1c2c00e88ad2f5a29aa05ac03307420184005801709d2297a04ac00b002e054c5618aa314a62ad437380b309d21a22030c00b00660e8400b83870012054c030807995862a8c4708a5280c300842b780070ae20c9c343825f055a439c18386f700661c8c38689d1001200f6264866c8067054c005883d000e1bdc37980210ae215bc343872d0a1e0c1c0a9800b0d0e097c193819b0556170c2df8e912e7100860038687004206c400582d70dee1c344ce80e500361bcc0a9883d00121a1c1c383a1052e005c2fd813900321b9c439868f294a22bc425974b1459008600386f70e1a2674072801b0016369c3798153107a0024010819b070e0e8439180170272536c6ef83db1c9900860a9800b0b7e170c003870d17d2369c379868704be5c9c351973909422a1c30881e5044d001eaef93150a06160c0a9800b007a16fc24080212bbe4c542819475001213e42b8856f000e0764193818b001a17dc1ed850b03823bcc70987772a51001eaef93150a06143c283856f0ae213e4a3a86f92bbe01ec38686d7262a484c05a800b15e23b6c8f980612aae384491e800d21764bfc664800903ae076403c8e751c9238fc6c38e89186e00cc0034079abbe00240ec81d70e1a1b5c98a800b0d0e2bc48f9807b247a555c76d92130452018470880b509c20ab481a826101f64f3a01ed5df00364c542819475260e002c0a9883d00123c3c743815703b200f401786f902da416403c84f90a1e54a4818878308823424aab8f5c80f3577c0b6800b022100be90182970ccd00860058153008a170c579400faf1a03142c1400b819a032c03c8095001603a4004818b005e1a1c138870d22a20084722800f01b607040778cc50e021c8c22795c70a8242dc14e946f01d703ac6198ad081df02540658021005e002c8a89213137e10ac23786c281d736e42e7862281b7003c06580cd00f200847228095001602cc00480db00f642e44b087231aa9036e00780cb019a01e40108e45012a002c059802f22a2006c00486870e1a33143808723089e571c2a094130c5e4e7406d93dd04c2042473640dba8de2582007c0cb019a01e40108e45012a002c059802f2426006c36a86870e1a036c07587010a82504c317939d001e26a449c95350f1103ae01793070042025400591512426032c4df86f5085603ac7f386c281b71a1c01780cb019a01e40108e45012a002c8a892130e1a012c0f180db0e0201ec4df9493016a10ac91c82bb25ed036e12595690a8248e41084021804200bc36a86870a9a017c2b381b0804301e404a800b01d202cc06680cb00360024017868702860504a3581bf0a7a06f401080db059648f466287010e4651c44b040dbaa8607a491e800e819b025400580e9005e1b5434380cd0a921544846805f02ce050c19381e8819b0334bcf8687005e4d3c02f81b0819b103400580e900f2032c04a801b005e1a1c0a19543019a036c67b85fe81b702cc6cc8009003215fc39b88af1156205c89287d9074e44440a7864b091a13140778a88819b002c09880cb16b2609461740cb81d216e404a800b001200bcb9380cb0b064eac02f90d5092620fa065c0d30d4616e4058979f083a050c0a08327019502560179315074203a404a809d06f60994148811d09ae03646248e7a813b0e84b4480e8812b00bc1808303070900be017807980161a1c3a683412f82331402f820d04a203a42dd8419192a09f48fe402f805e13d401ac70d0dad00be38688530b06002c00d86870e1a1cb41c383a10dae138c01a802f15860064535801104060e12017c009005e290c52d83b30e7228b201ac5830d0e1cb41d08387154e292c54082ef07661b8c04a86bc805f164c8bc892d108a449452988b100f1002e07483a329421a1c386803501b60334334802f001602241f386d70b061e241918d50805f19a41d194a10d0e) (q (ReplayFast.packedGroup 6 0x3c0598037073e24e491e801b0e461c84027804b075a0024029804d005a5644180945b0316015c37987d1249a00bc10a803c80af001c004870102363acc1a8813d01d5014e290857307a6046a026c00700a6029c07e4037809e02cc003905b075a0024b038037247a39ec26480ec806f001c8b040338e9a007e00783ad003e1d140039161000e1484019800f006e170c069818b20b60eb4004804d124200bc059944910b21c9c91e81490b0613e4027812b0992347a027c0bd1585013601980370b86001c82d83ad016651244a1923d219a1bf2025c0072b9500de003905b075a03a40698b96806720f400385bf1e9e0364824401f800e003c1d685210d421a7435195cb058a16fc7a7842f0eba026c5388a7d17aa29e2007c007001e04043a6801e801f00cc3a684e90012163c0078007005e2d14913846310862114406884b1c822b0c50781d709920b74bd780fd21da429c8ae847501d2034c30c84410d1a0fc455f924d2a5a2ae486786250bd603046fb4033801e007c0038009006600dc50782dd001a03b48b084c9202100de019801f000e00247208845244e03b2019c01f00122b0c7208845244e299a00fd2bb001f003c004801f1c822114913872f005f001c0768a66803f003c0038092801f003c00f8aa680430f241f6400f800e007c50780090a42003c2e183c314ae29048e587df108a489c535400f803e2b0c00780070042007c50782dd122a24440b780090b1e148452b8b1b2c4205c40a3825914fa29049b186ef23961f743ed87df1dae1f044168845026a51841439143244e4e1c3b28dc8804313a4004858f000e15e44239169001e007c50792a514ad007e1e480e8801f00241e183ec80175aec0744007800e1c3401980370786102c01b801f005e0e8c03d89bf0042097c0058687041e003c156923d00964f14061400f806e00bc00780070042007c005870d10b6012c061804d022a1b5a026c033006e007c01783a300f626fc00383c3279a0e1426f404b805e001c019803707864f34005836d00421c3439188d3107e0e14041402f806600bc01bc033000e1a1c38692b111a60604052809905864bda019c0e90042007c003815300161c3401983a3074242f441e801b006e011c46986f7038e01844ad82ca808f40741ea800c806f00cc0038021006e5fc408b403785ca0e8c43a801e8067008400f800700161c34469803315e2071a019c00b000e30ec00f870d0d0e1ca446983850dee0db4010929d00f626fc26f806d07a22e02010c00702a6002c2e185bf2e4e11ac01083a10159007e00381530016007c01985c30b7e06e4b93846b02e60082019c007003e00dc61d8033021a0e14074800b06da553c725808300da037c037403381d2007c01b815300165c0c5ee8032806f03a400f802f8e1a001c1e1802f0586102c7ef402f800e0f0c343870d1441007e003815300161a1c138870d07460e8441e81830316006c00f829d052e008401781b50586273c0838036805f0e8400f8021052e0a741d180070306006c0c58153001620f4138802f058a072ca3580379b0a30cc06a402f800e054c343870d139e041c05985d28043001c0a9800b0d0e1c342df86a31441007e00383a10306097c0a9800b0d0e1c3400f85bf12f206e4ba0401f800e0e841d1801b02a6002c41e8cfd001e0eb400b892902de1a1c3868a210dae1a2c34e86a309c610c41338983029a03dc52586c71489003e1d083a3000e1c341be400782a6002c026883d006e0eb400385c30b7e007c00780170dce1cd445688ab0f9e449412f972708be00845258aa3146a0e24347981526765292010c00b002e222c004401f82a6002c00385c30b7e013401b801f02761a1c5538a9b075a00240078a6b14ae489c23184c91086211c1ba91690551007e0a983a114ae29ac0a9800b0b8616fc54d8aa709d21c241d68009244e118c4218841108e45a48888645148204ec377804709924a0455c4007809a0c1c00f93150016005c00380091de2047c983802102a620f41389051005e3a1c78780e903b21554a9487870ee2542c60d93e121ce02145e0401f813a00dc1d6800902a6002c026883d000e005c0258389003e15547fb87232099007e0268007004200dc1d6804b05de0e2400481d901d2002c00b8153107a09c400f8aa7151a13a4027883f1e0e147ca408e7f13964ba4a94404f82a62b0c553800904e21c8c62c8e67170229aca9484bb0ce64ba4853401f875a012c1c4800903b2062c005801702a620f413886e70e6a22ac3ec923122221914325801f0e4658547338b8101fe015c9bd8dac803f0eb4025800b002e1b9c004838905de4dcc41f8389060e007c0278a66803f12ec0a9800b107a007c30c826e809700240a982711496295c529826b148500de010800902a601340038beb006e026c02580618012054c03080b300d9018600580170012054c41e880500c2262c80a8e6f200e1c8c29585231fb60e2418983091496061452b406182a602ca025c0b3027d00de5f5804d000e054c00585c3006e06f40258153001616fc0049727092a02cc6aa404b82a6002c2e1818b0b7e0024183868704e21c3412f97270d465d04af4849509420b9c54380eb0e46596c84f80670c56437a01bc1530016368c2e1402182a6002c026830728d600dc6d18020806f03a434380370e5a) (ReplayFast.packedGroup 6 0x220a01ac021001600241c681d5008a5aec5058a790cfe25ac55140218092002c1c68009004202cc01a4021800e00840264035803e3f62005c009008600d40058a56808700d452b8a53011e290a01ac03514a619c40218a452252292a021c035008629443728a4b113a290a021c043149e1a3c3158a432602019400b4043949600d42c986d906ca010a032c8b714950186a5a89e880bb118c5e985ec807f017c01f904e80b7165461340598cae27a460985ab17d9014604f8c13178a302201fc03f02aa60a439e86fb007e14840c58af9001a039c02880f11c660f5480d81b91e162cd43c9877d0735014622c85b909b100fe37f904f02be016477081410a423534aab923d28fe3d047ad800d20ae00fc02880e718ee1cf40df982680b33b840a0818b0df6413c0af805b00b209ec07a80f1001a36fc71983d5203606fc39e8f1680b7413c290982900ca411a02cd18f0571010601c80408007000c034405780062ce2029c0032d29013e0018380809b000c3a7404980060ea2023c003154901060018a0c807b000c51f403780062a6201ac00314a900ce0018a8a8063000c55e402f800629ea016c00314d100ae0018ac0804f000c2c2402580062b12011c003156d007e00185868033000c1d5401594b2004453c40138006034c2dc81f90e9e000ca6d84e10896153c95a85870056541cb65873d1505003e351832501a616e403e82e720de0e7487f90372456089c442802d006207ea003c0b70007054c001800f000e280400180071406002407480130006001c386801513f627fc4298019079e09ac26e4019800e000c4ff89fb1416004407c85b900b500560098003000e005405f8f8d13f50056001800713ee0a9c00d839f0091004e0018007141d000e0018013001e001c3868009002a29fc540806b148e2a343a697c1235e29b41d28ca70b22038451884e3239645d48b7401580320054087801a8033000c0078a9b0032295c2768015003600d418083030ace001c3868ac301fa021c00f8abf286232ac4dd80a30e3e496200fc0032c5a2ae434189ba8033000c0078a9b09da2a9c38480150012001c386836304b229ac56181d508c61a0416e80fd008a009c2428abe802b0054001870d001e2a6c00c84dd10a5006600a800314d61a045538463001e2a6c27687090012001c16e80fd003209640ea8027008a2afc2b3943080330054001870d001e077c54d4015801e0054b538016802b13b44a483e92f39000e00f80030046006c004872f002a0062001c72f0032002401c872f002600bc0018a3c80471cbc00780070289007e0048013001e007c00b8a8f14ba28cc001cacb02de000c1f6401f8072137408980090026001c540806b0b26291cb0681211461005600a845d14a5004e0098aa305ba004c0118033001e00f4012801f173e5f045d7868f2e9603cc43b401f8026008c019800f007a009400f97c1002d007e23884c9180e007c60b803716ed009652e8b892f8209641c58bcf16521a3c0128733012218643de8bcd0142440201ec01301ad00ce007870d18062f2c5d48c130d021c2c12c838b08e20b7460a874d187e5f0411583b117ca135c2308691097e052cb7a86191026489495d820d0b1a0c8402f8b0903b9008e03980130031007e02c8c1926021864b39864317f1006600381008027011c00480190d02007c0098033007a2b0c16e8abf09921a0423187090d1a088401386b104aa096443c91251016592cb52847b08ea05bc05483f100460e7c96b40238e1a2eec5cc96af0d9e03441028089004500ce00c84f90e9a160c0204013803213e400995950032004c17d839f008e1a04004801f09f200f4019812d02de592c4208827157201744da81ed023223ba01ec00f1535004e02386810012006400f800f002600f45d38b73182209648e587dd006e265c607403d808e002400c80130d02007c27c803315720fdc01e8bbf170a2fdc8e5930105ea1f7201ec3f907ee1a0423184c9237a2fe423a861910124c0484580cf23962daa019c6830c59004e27c846309ce1d3490392910d0616342bb8f81108e28e48b491cb0025007e007801f007a139cb9d88451162210c40685931f1a00cc5f7403d89ce5cec42288b10b2646f48a28a3880670eb4231804b051e00f430c83b3130200ca025c3b716e100f61d6872f26020a3c1f7847507660fe4019401f89ce5cec42288b10b2613e434180f922b218b455d40198012011c27384f90032164cb9d88451162006c06e82a71472456400f8a3a8033006c00c810f1585006627c803d00320b74003874d024900f601e8683000e0b743a68729001a347482d923d052500f63418009008e1a0423184e700362904081803d0f8e20a442191790dc64dac0f685cb231a17fa023c009005e13e45338583017500f63e0880d060e001c264928108ea1914345868d07e245ac59896af0726028201bc38b04b20b7484e85e90fba07b442591010c3243b2019c007140e00e45dc401f800e048a007c033001e0eb4290801f006e0134027800d007a43fc2df8046807b00f416e804a809f14840078033003e00dc964804d875a011c5af85c2806f03a43a6800f006e02ca025cac30766294a01ec007017e283a01bc74d003e003c00390ff01fa013a019c0090a4220f405c859b0115007e00391610e1a00cc00f800720b6))) (q (ReplayFast.packedGroup 5 0x36414d400fad76135c007807b229a5a240db801f271a040c06c8622801f022cb26801324650016400800e80034b9400b80e92d3e005c0748aa3000200ac0028a8317fe164c01681a10ad22f6c455915900b5001600b84ed01d200144a48ac3003213b456180350c32159c55180b12862103455d882321ee0024456940080332a8c0158029225200645f68b69178e0ef44e34035809a608a002c01701d22b0c00d8567000a13b401a802a800b2a8c01586370c7619f40028b3b17b2002c2c992cb0ad22264455914b06ee1cc201ac6dd00122a8c015859322521c5444c906122b22aeca188a7880332a8c320802a802f0184015836d000e005c1e38aa32d760144005801900521c6c44c914b006a05bc1958949154600ac03f8a9712fa29e2014c695005500660008a88802f2b0c1b68aa3069200ac00b800b00c5005e1b68aa3069200ac0258016800b2c1c015400180560024000836300090006015800b000203a401580090db61c6444c914b2d762a8c27382a514f10006024816f00561b6c02687190002227c44c914b0032418400480430b1a00a41a496872c321b5402a859300b1016e1928aba80ab013401586db0e0a30745c28b6109ce4cac02f8ca71576152c37d842100f60dc2021d0612296010c5619619060221641e1871122b22aec34e805521fe0c940438a6520b605246d1405580120154bf084e7054a2da200cc009007600ac36d8ae317562efc27382a5288a00645ca83251745010e01d8043163101260248aa280b316745f38b75064a604c55d405589123072024c03b0056002427c804915c62e0c44c914b0fca4bb457f8059296e00a2024c02b012e002436d80490e3222648a592ed0b1a164c8a68bd8809300ac00486db0e3222648a587e525da2e8c2c9969f177d010e83097e115a500d62bd857508ce2f82016c00b005500a60148c1d00b62c62010c00b0001006600585930ad20a044559820802f002c2b4829e80270de426b80d9003e3fb2007c0190001002e0038395070e04cc00d4007800e013400780552d76000a003c00f000e568c02a4007801e0024012800b0766001c138802b005a09ac023400f801200160108035001601343388005071a007c6ba808d154e29ac0d1801100ee42ac0228017001e004a01ac00b071a321c45088991146205c425914b0eb203a4b5d80150022035c46888d50155008651e800b0042002c1d782f3006a01141c696bb14f22a8cb4f80172ef225ac423863d2fd100d6005838d03462a8a010cac305022a8a002c021000a5a7c074400580160e3402480210012005c0ea80452d7600d40028011003e27ec16e8f6f1e9e) (q (ReplayFast.packedGroup 4 0x1c0018005001600943478075115e212c004805712821ab2004c009001600dc02384e9000e000c0128041253a006c03a88ad0dce1c1c002802f08ce351420b803102de014c17587490025002e00480070006002c134800f020a013c0b7800c801f0024003800300164a7400d8ba5113202bc54d889f0dba1c14002800f154e13a4008816f00a60bac52096630b4650ec55f8ab90c5635ea008c009000e000c00c4005800a00441c3801501d2002400380032c3205bc00b929d003602bc00cca9b154e017453540178012001c07480052c3205bc0088387002a000c082800d819201740764005800e000c00782fb0c3247cc04086fd247a00343538243002a00141048263003619c405793ad1572228430d884b2c122afa00ac6190012001c001800f006e009402086e7007201d494e88ad00361f3c8f986fd007a0204124923d076e60549878f37001a04dc17093c6802348cc0034009800e03a40078015001e0044013803f00110046008800f004100460088007008e00940048593001e01d44559125002a00cc01396a501d241542dc802e802b1c4400f8252801f003c0034013803a008a008c003000d003e0268003878a003c1c3803b0d42011400096bb2d5a1b2c06b8003002a015c008896b14b9003e01d9607008a5aec26b800f003e) (ReplayFast.packedGroup 0 0x2001c07483c301d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36792 : (runProg 6 (evenMask 217) (s36792,get4 s36792 0) p36792).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h46 h64 h78 h87 h91 h96 h102 h109 h112 h120 h122 h123 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36792 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R Z7768 u64 64),(R u1 Z4 1)⟩,⟨Z895,(R (R Z4759 u14 14) u78 78),Z895,Z895⟩,⟨Z1746,Z5788,Z1746,Z1746⟩,⟨Z2613,Z6973,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z171 68),Z3831,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1093,(R (R (R Z4860 u14 14) u78 78) u109 109),Z1093,Z1093⟩,⟨Z1977,Z6130,Z1977,Z1977⟩,⟨(R u53 Z2763 53),(R Z7168 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4031 u14 14) u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1279 121),Z5028,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2157 u46 46),(R Z6489 u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z7385,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4482 u102 102) u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1497,(R Z5502 u91 91),Z1497,Z1497⟩,⟨(R (R (R Z2395 u102 102) u109 109) u112 112),Z6725,(R (R (R Z2395 u102 102) u109 109) u112 112),(R (R (R Z2395 u102 102) u109 109) u112 112)⟩,⟨Z3412,(R Z7663 u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3692,(R Z7799 u46 46),(R u65 Z23 65)⟩,⟨(R Z942 u23 23),(R (R Z4793 u14 14) u78 78),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1799,(R Z5842 u112 112),Z1799,Z1799⟩,⟨Z2673,(R Z7005 u46 46),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z214 65),Z3877,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1118,(R (R (R Z4878 u14 14) u78 78) u109 109),Z1118,Z1118⟩,⟨Z2014,Z6206,Z2014,Z2014⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7211 u46 46),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4096 u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1320,Z5106,Z1320,Z1320⟩,⟨Z2189,Z6542,Z2189,Z2189⟩,⟨Z3199,Z7513,Z3199,Z3199⟩⟩,⟨⟨Z716,(R Z4590 u109 109),Z716,Z716⟩,⟨Z1535,(R Z5552 u112 112),Z1535,Z1535⟩,⟨Z2411,(R Z6835 u46 46),Z2411,Z2411⟩,⟨Z3469,Z7685,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3737,(R Z7836 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1834 4),Z5986,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2727 53),Z7084,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z304 u23 23),(R (R Z3980 u14 14) u78 78),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u87 Z1163 87),(R (R (R Z4899 u14 14) u78 78) u120 120),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2035,Z6350,Z2035,Z2035⟩,⟨(R u57 Z2922 57),Z7251,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z526,Z4278,Z526,Z526⟩,⟨Z1361,Z5371,Z1361,Z1361⟩,⟨Z2226,Z6610,Z2226,Z2226⟩,⟨Z3257,(R (R Z7563 u46 46) u64 64),Z3257,Z3257⟩⟩,⟨⟨Z751,(R Z4671 u112 112),Z751,Z751⟩,⟨Z1572,Z5586,Z1572,Z1572⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z6882 u64 64),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3531,(R Z7719 u46 46),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3783,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1056 117),(R (R (R (R Z4842 u14 14) u78 78) u102 102) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1874 53),Z6054,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2747 117),Z7128,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R Z4010 u14 14) u78 78),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u32 Z1202 32),Z4973,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),Z6418,(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨(R u57 Z2955 57),(R (R Z7289 u46 46) u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4350 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5414 u120 120),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2267 u60 60),(R Z6669 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3352,Z7637,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4740 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R Z5721 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6916 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3596,(R Z7744 u46 46),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3671,Z7782,(R u1 Z10 1)⟩,⟨Z903,(R (R Z4763 u14 14) u78 78),Z903,Z903⟩,⟨(R Z1763 u102 102),(R (R Z5798 u112 112) u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2635,(R Z6981 u64 64),Z2635,Z2635⟩⟩,⟨⟨Z175,Z3837,Z175,Z175⟩,⟨Z1102,(R (R (R Z4864 u14 14) u78 78) u120 120),Z1102,Z1102⟩,⟨Z1986,Z6146,Z1986,Z1986⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z7172 u64 64),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4041 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1294,(R Z5035 u109 109),Z1294,Z1294⟩,⟨Z2164,Z6494,Z2164,Z2164⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7393 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4498 u102 102) u120 120),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 Z1501 32),(R (R Z5524 u102 102) u109 109),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u109 109),Z6755,(R (R (R Z2399 u78 78) u102 102) u109 109),(R (R (R Z2399 u78 78) u102 102) u109 109)⟩,⟨Z3418,Z7668,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3712,Z7806,(R u65 Z27 65)⟩,⟨Z970,(R (R Z4798 u14 14) u78 78),Z970,Z970⟩,⟨Z1813,(R Z5852 u112 112),Z1813,Z1813⟩,⟨(R Z2692 u60 60),Z7025,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z228,Z3881,Z228,Z228⟩,⟨Z1123,(R (R (R Z4883 u14 14) u78 78) u112 112),Z1123,Z1123⟩,⟨Z2021,Z6226,Z2021,Z2021⟩,⟨Z2878,Z7228,Z2878,Z2878⟩⟩,⟨⟨Z482,(R Z4142 u102 102),Z482,Z482⟩,⟨Z1328,(R Z5137 u102 102),Z1328,Z1328⟩,⟨Z2196,Z6558,Z2196,Z2196⟩,⟨(R Z3206 u122 122),Z7520,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z721,(R Z4606 u120 120),Z721,Z721⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5559 u109 109) u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2415,Z6842,Z2415,Z2415⟩,⟨Z3475,Z7691,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3750,(R Z7841 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4817 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1848 68),Z6002,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2732 53),(R Z7094 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z316,(R (R (R Z3991 u14 14) u78 78) u91 91),Z316,Z316⟩,⟨(R u87 Z1172 87),Z4911,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2044,Z6366,Z2044,Z2044⟩,⟨(R u57 Z2929 57),Z7257,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4292,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1365,Z5388,Z1365,Z1365⟩,⟨(R Z2236 u123 123),(R Z6626 u64 64),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3261,Z7576,Z3261,Z3261⟩⟩,⟨⟨(R Z755 u80 80),(R Z4678 u120 120),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u87 Z1599 87),(R Z5662 u102 102),(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨Z2459,Z6898,Z2459,Z2459⟩,⟨Z3570,(R Z7723 u46 46),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3794,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R (R Z4847 u14 14) u78 78) u102 102),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u53 Z1887 53),Z6074,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2751 117),(R Z7136 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R Z4015 u14 14) u78 78),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z4994 u102 102) u109 109),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u57 Z2095 57),(R Z6434 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3012 57),(R Z7331 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4374 u102 102),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1469,(R (R Z5460 u91 91) u120 120),Z1469,Z1469⟩,⟨Z2272,Z6678,Z2272,Z2272⟩,⟨Z3359,(R Z7642 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4744 u14 14) u78 78) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),(R Z5731 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2575,Z6924,Z2575,Z2575⟩,⟨Z3615,(R Z7753 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3680,(R Z7786 u64 64),(R u1 Z14 1)⟩,⟨Z914,(R (R (R Z4784 u14 14) u78 78) u91 91),Z914,Z914⟩,⟨Z1773,(R Z5813 u120 120),Z1773,Z1773⟩,⟨(R Z2660 u123 123),Z6990,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u1 Z182 1),Z3856,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1107,(R (R (R Z4869 u14 14) u78 78) u112 112),Z1107,Z1107⟩,⟨Z2003,Z6162,Z2003,Z2003⟩,⟨(R u53 Z2809 53),Z7180,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4045 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1305,Z5042,Z1305,Z1305⟩,⟨Z2175,Z6510,Z2175,Z2175⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7397 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u16 Z708 16),(R Z4528 u112 112),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1509,(R Z5534 u109 109),Z1509,Z1509⟩,⟨Z2403,Z6823,Z2403,Z2403⟩,⟨Z3425,(R Z7672 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3725,(R Z7816 u64 64),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),(R (R (R Z4803 u14 14) u78 78) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1817,Z5947,Z1817,Z1817⟩,⟨(R u124 Z2706 124),(R Z7031 u46 46),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z257,Z3885,Z257,Z257⟩,⟨Z1127,(R (R (R Z4888 u14 14) u78 78) u112 112),Z1127,Z1127⟩,⟨Z2025,Z6254,Z2025,Z2025⟩,⟨(R Z2883 u64 64),(R Z7237 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z491 u78 78),Z4166,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1338 u122 122),Z5186,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2210,Z6570,Z2210,Z2210⟩,⟨(R Z3232 u64 64),(R Z7530 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z743,(R Z4628 u109 109),Z743,Z743⟩,⟨(R u32 Z1556 32),(R Z5566 u112 112),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2420,Z6850,Z2420,Z2420⟩,⟨Z3493,(R Z7701 u46 46),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3761,(R Z7847 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z4821 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1857 68),Z6018,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2738 117),(R Z7114 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u87 Z323 87),(R (R (R Z4001 u14 14) u78 78) u102 102),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u87 Z1179 87),Z4950,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2053,Z6382,Z2053,Z2053⟩,⟨(R u121 Z2942 121),Z7263,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),Z4310,(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u32 Z1395 32),(R Z5398 u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2241 u123 123),Z6642,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3317,Z7586,Z3317,Z3317⟩⟩,⟨⟨(R u32 (R u16 Z766 16) 32),Z4692,(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨(R u32 (R u16 Z1609 16) 32),(R (R Z5687 u102 102) u112 112),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6906,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3581,(R (R Z7729 u46 46) u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3803,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1076,(R (R (R Z4851 u14 14) u78 78) u109 109),Z1076,Z1076⟩,⟨Z1928,Z6094,Z1928,Z1928⟩,⟨(R u53 Z2755 53),Z7145,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4019 u14 14) u78 78) u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1244 57),Z5007,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2119 121),Z6454,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3024 u60 60),Z7347,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z615,(R Z4390 u109 109),Z615,Z615⟩,⟨Z1473,(R (R Z5477 u91 91) u120 120),Z1473,Z1473⟩,⟨(R u124 Z2284 124),(R Z6694 u46 46),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3376,Z7649,Z3376,Z3376⟩⟩,⟨⟨Z877,(R (R Z4749 u14 14) u78 78),Z877,Z877⟩,⟨Z1712,(R Z5743 u120 120),Z1712,Z1712⟩,⟨Z2583,Z6930,Z2583,Z2583⟩,⟨Z3629,Z7757,Z3629,Z3629⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R Z7791 u46 46),(R u1 Z18 1)⟩,⟨Z919,(R (R Z4789 u14 14) u78 78),Z919,Z919⟩,⟨Z1789,(R Z5831 u109 109),Z1789,Z1789⟩,⟨Z2666,(R Z6997 u46 46),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z206 65),Z3873,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1114,(R (R Z4874 u14 14) u78 78),Z1114,Z1114⟩,⟨Z2009,Z6182,Z2009,Z2009⟩,⟨(R u117 Z2843 117),Z7186,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z440,Z4065,Z440,Z440⟩,⟨Z1315,(R Z5053 u120 120),Z1315,Z1315⟩,⟨(R Z2185 u122 122),Z6526,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7506,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u16 Z712 16),(R Z4564 u112 112),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨Z1518,Z5541,Z1518,Z1518⟩,⟨Z2407,Z6829,Z2407,Z2407⟩,⟨Z3441,(R Z7681 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z35,Z3730,(R (R Z7829 u46 46) u64 64),Z35⟩,⟨(R u4 Z987 4),(R (R (R Z4807 u14 14) u78 78) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1827 4),Z5966,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2722 53),Z7037,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R (R Z3975 u14 14) u78 78),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨(R u87 Z1158 87),(R (R Z4893 u14 14) u78 78),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2029,Z6274,Z2029,Z2029⟩,⟨(R u57 Z2917 57),(R Z7244 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z512,(R Z4256 u91 91),Z512,Z512⟩,⟨Z1346,(R (R Z5356 u102 102) u112 112),Z1346,Z1346⟩,⟨Z2219,Z6594,Z2219,Z2219⟩,⟨Z3237,(R Z7553 u46 46),Z3237,Z3237⟩⟩,⟨⟨Z747,(R Z4656 u112 112),Z747,Z747⟩,⟨(R u32 Z1563 32),(R Z5573 u120 120),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2445,(R Z6874 u46 46),Z2445,Z2445⟩,⟨Z3501,Z7706,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3776,(R Z7852 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z4838 u14 14) u78 78) u102 102),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1863 68),Z6034,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2742 117),Z7120,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4005 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1193 32),Z4968,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R Z2078 u102 102) u112 112),Z6402,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u57 Z2951 57),(R Z7279 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4330 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1405 32),Z5407,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2249,(R Z6657 u46 46),Z2249,Z2249⟩,⟨Z3337,(R Z7619 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R (R Z4735 u14 14) u78 78),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R u32 (R u16 Z1620 16) 32),(R (R Z5704 u102 102) u120 120),(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6910,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3591,(R Z7737 u46 46),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3827,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1084,(R (R (R Z4855 u14 14) u78 78) u120 120),Z1084,Z1084⟩,⟨Z1947,Z6114,Z1947,Z1947⟩,⟨(R u53 Z2759 53),Z7160,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z384 u80 80),(R (R (R Z4024 u14 14) u78 78) u112 112),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u57 Z1254 57),Z5019,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2136,Z6474,Z2136,Z2136⟩,⟨(R u124 Z3098 124),(R Z7361 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z621 u14 14),Z4414,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1479,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1479,Z1479⟩,⟨(R Z2318 u46 46),(R Z6706 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3384,Z7657,Z3384,Z3384⟩⟩,⟨⟨Z887,(R (R Z4754 u14 14) u78 78),Z887,Z887⟩,⟨Z1729,(R (R Z5764 u109 109) u120 120),Z1729,Z1729⟩,⟨(R Z2607 u122 122),Z6956,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3637,(R Z7762 u64 64),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,Z7770,(R u1 Z5 1)⟩,⟨Z897,(R (R (R Z4760 u14 14) u78 78) u109 109),Z897,Z897⟩,⟨(R Z1760 u102 102),(R (R Z5789 u109 109) u112 112),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2621,Z6976,Z2621,Z2621⟩⟩,⟨⟨(R u68 Z172 68),Z3832,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1097,(R (R (R Z4861 u14 14) u78 78) u112 112),Z1097,Z1097⟩,⟨Z1982,Z6134,Z1982,Z1982⟩,⟨(R u117 Z2784 117),(R (R Z7169 u46 46) u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4032 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R (R Z5029 u109 109) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2159 u46 46),(R Z6490 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 (R Z3103 u123 123) 124),Z7386,(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4486 u102 102) u112 112),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1498,(R (R Z5504 u91 91) u120 120),Z1498,Z1498⟩,⟨(R (R (R (R Z2396 u78 78) u102 102) u109 109) u112 112),Z6734,(R (R (R (R Z2396 u78 78) u102 102) u109 109) u112 112),(R (R (R (R Z2396 u78 78) u102 102) u109 109) u112 112)⟩,⟨Z3413,Z7665,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3696,Z7801,(R u65 Z24 65)⟩,⟨(R u87 Z950 87),(R (R Z4794 u14 14) u78 78),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1802,(R Z5846 u112 112),Z1802,Z1802⟩,⟨Z2678,Z7006,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z218 65),Z3878,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1119,(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),Z1119,Z1119⟩,⟨Z2016,Z6210,Z2016,Z2016⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7213,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨Z464,Z4126,Z464,Z464⟩,⟨Z1322,(R Z5108 u112 112),Z1322,Z1322⟩,⟨Z2191,Z6546,Z2191,Z2191⟩,⟨Z3200,Z7514,Z3200,Z3200⟩⟩,⟨⟨Z717,(R Z4594 u112 112),Z717,Z717⟩,⟨Z1544,(R Z5555 u120 120),Z1544,Z1544⟩,⟨Z2412,Z6836,Z2412,Z2412⟩,⟨Z3470,(R Z7686 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3738,(R Z7837 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z4814 u14 14) u78 78) u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1836 4),Z5990,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2728 53),Z7086,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z306 u23 23),(R (R Z3986 u14 14) u78 78),(R Z306 u23 23),(R Z306 u23 23)⟩,⟨(R u87 Z1164 87),(R (R (R Z4900 u14 14) u78 78) u120 120),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2036,Z6354,Z2036,Z2036⟩,⟨(R u57 Z2926 57),(R Z7253 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z532,(R Z4282 u109 109),Z532,Z532⟩,⟨Z1362,Z5372,Z1362,Z1362⟩,⟨Z2228,(R Z6614 u46 46),Z2228,Z2228⟩,⟨(R Z3258 u123 123),(R Z7565 u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R Z752 u80 80),(R Z4672 u112 112),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u87 Z1593 87),(R (R Z5656 u102 102) u112 112),(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R (R Z2450 u109 109) u112 112),Z6884,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3550,Z7720,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3786,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z4843 u14 14) u78 78) u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1879 53),Z6058,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2748 117),Z7131,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4012 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1205 u23 23),(R Z4975 u120 120),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2083,Z6422,Z2083,Z2083⟩,⟨(R u57 Z2956 57),Z7290,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4354 u91 91) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1447,Z5417,Z1447,Z1447⟩,⟨(R Z2268 u60 60),(R Z6670 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3353,(R Z7639 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4741 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1680,Z5724,Z1680,Z1680⟩,⟨Z2560,Z6920,Z2560,Z2560⟩,⟨Z3603,(R Z7747 u64 64),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3672,(R Z7783 u46 46),(R u1 Z11 1)⟩,⟨Z908,(R (R (R Z4764 u14 14) u78 78) u120 120),Z908,Z908⟩,⟨(R Z1764 u102 102),(R Z5801 u112 112),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2639,Z6986,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z176 1),Z3840,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1103,(R (R Z4866 u14 14) u78 78),Z1103,Z1103⟩,⟨Z1995,Z6150,Z1995,Z1995⟩,⟨Z2806,Z7176,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4042 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1299,(R (R Z5038 u112 112) u120 120),Z1299,Z1299⟩,⟨Z2166,Z6498,Z2166,Z2166⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7394 u46 46) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z705,Z4518,Z705,Z705⟩,⟨(R u32 Z1502 32),(R (R Z5525 u102 102) u112 112),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),Z6803,(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,⟨Z3420,(R Z7669 u46 46),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,(R Z7807 u64 64),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1814,Z5856,Z1814,Z1814⟩,⟨(R u124 Z2694 124),(R Z7026 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R Z249 u14 14),Z3882,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1124,(R (R (R Z4884 u14 14) u78 78) u112 112),Z1124,Z1124⟩,⟨Z2022,Z6238,Z2022,Z2022⟩,⟨(R Z2880 u64 64),Z7229,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),Z4150,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1331,(R Z5176 u112 112),Z1331,Z1331⟩,⟨Z2197,Z6562,Z2197,Z2197⟩,⟨(R Z3207 u122 122),Z7522,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z723,(R (R Z4622 u109 109) u112 112),Z723,Z723⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5562 u109 109) u120 120),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2416,(R Z6844 u46 46),Z2416,Z2416⟩,⟨Z3488,Z7694,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R Z7842 u64 64),Z88⟩,⟨(R u68 Z1012 68),(R (R (R Z4818 u14 14) u78 78) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1851 68),Z6006,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2735 53),Z7107,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u87 Z317 87),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u87 Z1176 87),Z4919,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2047,Z6370,Z2047,Z2047⟩,⟨(R u121 Z2939 121),Z7259,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4296,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1366,Z5389,Z1366,Z1366⟩,⟨(R Z2238 u123 123),Z6630,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R Z3263 u123 123),(R Z7577 u64 64),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R Z756 u80 80),(R Z4679 u120 120),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R (R Z5680 u102 102) u109 109) u112 112),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u16 Z2461 16),Z6901,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3572,Z7724,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3797,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R (R Z4848 u14 14) u78 78) u102 102),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u117 Z1909 117),Z6078,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2752 117),Z7139,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4016 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1235,(R (R Z4995 u102 102) u112 112),Z1235,Z1235⟩,⟨(R u57 Z2102 57),Z6442,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3013 57),(R Z7339 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4378,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1470,(R Z5463 u91 91),Z1470,Z1470⟩,⟨(R u124 Z2276 124),Z6682,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3372,Z7643,Z3372,Z3372⟩⟩,⟨⟨Z859,(R (R Z4745 u14 14) u78 78),Z859,Z859⟩,⟨(R u65 Z1698 65),(R Z5732 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z6926,Z2576,Z2576⟩,⟨Z3619,Z7754,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3682,(R Z7787 u46 46),(R u1 Z15 1)⟩,⟨Z915,(R (R Z4785 u14 14) u78 78),Z915,Z915⟩,⟨Z1782,(R (R (R Z5819 u109 109) u112 112) u120 120),Z1782,Z1782⟩,⟨(R Z2661 u123 123),(R Z6991 u64 64),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u1 Z186 1),Z3861,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1108,(R (R Z4870 u14 14) u78 78),Z1108,Z1108⟩,⟨Z2004,(R Z6166 u64 64),Z2004,Z2004⟩,⟨(R u53 Z2817 53),Z7182,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4046 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1307,Z5046,Z1307,Z1307⟩,⟨Z2177,Z6514,Z2177,Z2177⟩,⟨Z3158,Z7495,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z709 16),(R Z4538 u120 120),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨(R u32 Z1511 32),(R Z5535 u112 112),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2404,Z6824,Z2404,Z2404⟩,⟨Z3427,(R Z7674 u46 46),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3726,Z7821,(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1818,Z5954,Z1818,Z1818⟩,⟨(R u124 Z2707 124),(R (R Z7033 u46 46) u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R Z275 u78 78),Z3886,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1128,(R (R Z4889 u14 14) u78 78),Z1128,Z1128⟩,⟨Z2026,Z6262,Z2026,Z2026⟩,⟨(R Z2884 u64 64),Z7238,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z492 u78 78),Z4170,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1339 u122 122),(R Z5333 u112 112),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2212,Z6578,Z2212,Z2212⟩,⟨(R Z3233 u64 64),(R Z7535 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z744,(R (R Z4634 u109 109) u120 120),Z744,Z744⟩,⟨(R u32 Z1557 32),(R (R Z5568 u112 112) u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2421,(R Z6855 u64 64),Z2421,Z2421⟩,⟨Z3495,Z7702,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3762,(R Z7849 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1018,(R (R (R Z4822 u14 14) u78 78) u120 120),Z1018,Z1018⟩,⟨(R u68 Z1859 68),Z6022,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2739 117),Z7115,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u87 Z327 87),(R (R (R Z4002 u14 14) u78 78) u102 102),(R u87 Z327 87),(R u87 Z327 87)⟩,⟨(R u87 Z1180 87),(R (R Z4962 u91 91) u120 120),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2055,(R Z6386 u46 46),Z2055,Z2055⟩,⟨(R u121 Z2943 121),Z7272,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4314 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1396,(R (R Z5399 u112 112) u120 120),Z1396,Z1396⟩,⟨Z2242,Z6646,Z2242,Z2242⟩,⟨Z3321,(R Z7593 u46 46),Z3321,Z3321⟩⟩,⟨⟨(R u16 Z767 16),(R Z4694 u120 120),(R u16 Z767 16),(R u16 Z767 16)⟩,⟨(R u32 (R u16 Z1612 16) 32),(R (R (R Z5689 u102 102) u112 112) u120 120),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2507,Z6907,Z2507,Z2507⟩,⟨Z3585,Z7730,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3806,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1079,(R (R (R Z4852 u14 14) u78 78) u112 112),Z1079,Z1079⟩,⟨Z1937,(R Z6098 u64 64),Z1937,Z1937⟩,⟨(R u53 Z2756 53),Z7146,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4020 u14 14) u78 78) u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1248 57),(R Z5008 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),Z6458,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 Z3095 124),(R Z7352 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z618,(R Z4394 u112 112),Z618,Z618⟩,⟨Z1474,(R Z5480 u91 91),Z1474,Z1474⟩,⟨(R Z2290 u112 112),(R (R Z6698 u46 46) u64 64),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3378,(R Z7651 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z879,(R (R Z4750 u14 14) u78 78),Z879,Z879⟩,⟨Z1718,Z5746,Z1718,Z1718⟩,⟨Z2585,(R Z6931 u64 64),Z2585,Z2585⟩,⟨Z3632,(R Z7758 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R (R Z7793 u46 46) u64 64),(R u65 Z20 65)⟩,⟨(R Z938 u23 23),(R (R Z4790 u14 14) u78 78),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1790,(R (R Z5833 u109 109) u120 120),Z1790,Z1790⟩,⟨Z2667,Z6998,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z207 65),Z3874,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1115,(R (R Z4875 u14 14) u78 78),Z1115,Z1115⟩,⟨Z2010,Z6190,Z2010,Z2010⟩,⟨(R u117 Z2844 117),(R Z7187 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z450,Z4067,Z450,Z450⟩,⟨Z1316,Z5074,Z1316,Z1316⟩,⟨(R Z2186 u122 122),(R Z6530 u64 64),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7508 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u16 Z713 16),(R Z4574 u120 120),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R Z1525 u14 14),(R Z5547 u120 120),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2408,Z6830,Z2408,Z2408⟩,⟨Z3443,(R Z7682 u46 46),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3732,(R Z7831 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1828 4),Z5974,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2724 53),Z7042,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z281,(R (R Z3976 u14 14) u78 78),Z281,Z281⟩,⟨(R u87 Z1160 87),(R (R (R Z4894 u14 14) u78 78) u120 120),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2030,(R Z6278 u46 46),Z2030,Z2030⟩,⟨(R u57 Z2918 57),Z7245,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z514,Z4258,Z514,Z514⟩,⟨Z1347,(R (R Z5359 u102 102) u120 120),Z1347,Z1347⟩,⟨Z2220,(R Z6598 u64 64),Z2220,Z2220⟩,⟨Z3245,Z7555,Z3245,Z3245⟩⟩,⟨⟨Z748,(R (R Z4658 u112 112) u120 120),Z748,Z748⟩,⟨Z1565,Z5576,Z1565,Z1565⟩,⟨Z2446,(R Z6878 u46 46),Z2446,Z2446⟩,⟨Z3505,(R Z7714 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3778,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1041 53),(R (R (R Z4839 u14 14) u78 78) u102 102),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1864 68),Z6038,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2743 117),Z7122,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R Z4006 u14 14) u78 78),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R u32 Z1196 32),Z4969,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R (R Z2079 u102 102) u120 120),Z6406,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u57 Z2952 57),Z7280,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4334 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1418 u60 60),Z5410,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2253,(R Z6658 u46 46),Z2253,Z2253⟩,⟨Z3339,(R (R Z7629 u46 46) u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u16 (R Z780 u14 14) 16),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u16 (R Z780 u14 14) 16),(R u16 (R Z780 u14 14) 16)⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z5713 u120 120),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6911,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3593,Z7738,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3828,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1087,(R (R Z4857 u14 14) u78 78),Z1087,Z1087⟩,⟨(R Z1948 u46 46),Z6118,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2760 53),Z7161,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z387,(R (R Z4026 u14 14) u78 78),Z387,Z387⟩,⟨(R u121 Z1268 121),(R Z5021 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2140,(R Z6478 u46 46),Z2140,Z2140⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),Z7364,(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨Z637,Z4420,Z637,Z637⟩,⟨Z1485,(R (R Z5493 u91 91) u112 112),Z1485,Z1485⟩,⟨(R Z2319 u46 46),(R Z6709 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3385,Z7658,Z3385,Z3385⟩⟩,⟨⟨Z888,(R (R (R Z4756 u14 14) u78 78) u102 102),Z888,Z888⟩,⟨Z1734,(R (R Z5770 u112 112) u120 120),Z1734,Z1734⟩,⟨(R Z2608 u122 122),Z6957,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3641,(R Z7764 u46 46),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3649,Z7776,(R u1 Z8 1)⟩,⟨Z899,(R (R (R Z4761 u14 14) u78 78) u112 112),Z899,Z899⟩,⟨(R Z1761 u102 102),(R (R Z5792 u109 109) u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2623,Z6977,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z173 68),Z3833,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1098,(R (R Z4862 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1984,Z6138,Z1984,Z1984⟩,⟨(R u117 Z2786 117),Z7170,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4034 u14 14) u78 78) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1282 u91 91),(R (R Z5032 u109 109) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2161 u46 46),(R Z6491 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7387 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4488 u102 102) u112 112),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1499,(R (R Z5505 u91 91) u120 120),Z1499,Z1499⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),Z6745,(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3415,(R Z7666 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3707,(R Z7802 u64 64),(R u65 Z25 65)⟩,⟨(R u87 Z956 87),(R (R (R Z4795 u14 14) u78 78) u120 120),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1805,(R (R Z5848 u112 112) u120 120),Z1805,Z1805⟩,⟨Z2679,(R Z7021 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z219 65),Z3879,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1120,(R (R (R Z4881 u14 14) u78 78) u109 109),Z1120,Z1120⟩,⟨Z2018,Z6214,Z2018,Z2018⟩,⟨Z2865,Z7220,Z2865,Z2865⟩⟩,⟨⟨(R Z466 u14 14),(R Z4130 u91 91),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1325,Z5113,Z1325,Z1325⟩,⟨Z2194,Z6550,Z2194,Z2194⟩,⟨Z3204,Z7516,Z3204,Z3204⟩⟩,⟨⟨Z718,(R Z4596 u112 112),Z718,Z718⟩,⟨(R (R Z1547 u78 78) u96 96),Z5557,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2413,Z6837,Z2413,Z2413⟩,⟨Z3471,(R Z7687 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3739,(R Z7838 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4815 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1837 4),Z5994,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2729 53),Z7087,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u87 Z310 87),(R (R Z3988 u14 14) u78 78),(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u87 Z1165 87),(R (R Z4903 u14 14) u78 78),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2038,Z6358,Z2038,Z2038⟩,⟨(R u57 Z2927 57),Z7254,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4286 u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1363,(R Z5375 u112 112),Z1363,Z1363⟩,⟨Z2230,Z6618,Z2230,Z2230⟩,⟨(R Z3259 u123 123),Z7567,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R Z753 u80 80),Z4674,(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u87 Z1594 87),(R Z5657 u102 102),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R (R Z2451 u109 109) u112 112),Z6885,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3566,Z7721,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3787,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z4844 u14 14) u78 78) u102 102),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1883 53),Z6062,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2749 117),(R Z7133 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4013 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u87 Z1209 87),Z4977,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u57 Z2086 57),Z6426,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3010 57),(R Z7291 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4362 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1450,(R (R Z5423 u91 91) u109 109),Z1450,Z1450⟩,⟨Z2270,(R Z6671 u64 64),Z2270,Z2270⟩,⟨Z3355,Z7640,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4742 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),(R (R Z5725 u109 109) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2573,Z6921,Z2573,Z2573⟩,⟨Z3613,Z7748,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3675,Z7784,(R u1 Z12 1)⟩,⟨Z911,(R (R Z4766 u14 14) u78 78),Z911,Z911⟩,⟨Z1765,Z5802,Z1765,Z1765⟩,⟨Z2649,(R Z6988 u46 46),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z180 1),Z3841,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1104,(R (R Z4867 u14 14) u78 78),Z1104,Z1104⟩,⟨Z1998,(R Z6154 u46 46),Z1998,Z1998⟩,⟨(R u53 Z2807 53),Z7177,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4043 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1300,(R Z5040 u112 112),Z1300,Z1300⟩,⟨Z2169,Z6502,Z2169,Z2169⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7395,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u16 Z706 16),(R Z4522 u109 109),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R u32 Z1504 32),(R (R Z5528 u102 102) u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2401,Z6804,Z2401,Z2401⟩,⟨Z3422,Z7670,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R Z7813 u46 46),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R (R (R (R Z4801 u14 14) u78 78) u91 91) u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1815,(R Z5859 u120 120),Z1815,Z1815⟩,⟨(R u124 Z2700 124),(R Z7027 u46 46),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R Z250 u14 14),Z3883,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1125,(R (R (R (R Z4885 u14 14) u78 78) u112 112) u120 120),Z1125,Z1125⟩,⟨Z2023,Z6242,Z2023,Z2023⟩,⟨(R Z2881 u64 64),(R Z7234 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z488 u78 78),Z4154,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1336 u122 122),(R Z5177 u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2198,(R Z6566 u64 64),Z2198,Z2198⟩,⟨(R Z3209 u122 122),Z7525,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z724,(R (R Z4624 u109 109) u112 112),Z724,Z724⟩,⟨Z1553,(R Z5564 u109 109),Z1553,Z1553⟩,⟨Z2417,Z6845,Z2417,Z2417⟩,⟨Z3489,(R Z7696 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3758,(R Z7843 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z4819 u14 14) u78 78) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),Z6010,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2736 53),Z7109,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u87 Z321 87),(R (R Z3994 u14 14) u78 78),(R u87 Z321 87),(R u87 Z321 87)⟩,⟨(R u87 Z1177 87),Z4938,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2050,Z6374,Z2050,Z2050⟩,⟨(R u121 Z2940 121),(R Z7261 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4298 u120 120),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1367,(R Z5395 u109 109),Z1367,Z1367⟩,⟨(R Z2239 u123 123),Z6634,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u124 Z3291 124),Z7578,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u32 (R u16 Z764 16) 32),Z4686,(R u32 (R u16 Z764 16) 32),(R u32 (R u16 Z764 16) 32)⟩,⟨(R u32 Z1607 32),(R (R Z5681 u102 102) u109 109),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u16 Z2463 16),Z6904,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3574,(R Z7727 u46 46),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3799,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R (R Z4849 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1913 117),Z6082,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2753,(R Z7141 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4017 u14 14) u78 78) u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1239 57),(R (R Z4998 u102 102) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2112 121),(R Z6446 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3014 57),Z7340,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4382,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1471,(R (R Z5469 u91 91) u120 120),Z1471,Z1471⟩,⟨(R u124 Z2278 124),(R Z6686 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3373,Z7646,Z3373,Z3373⟩⟩,⟨⟨Z864,(R (R Z4746 u14 14) u78 78),Z864,Z864⟩,⟨(R u65 Z1700 65),(R (R Z5734 u112 112) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,(R Z6928 u46 46),Z2581,Z2581⟩,⟨Z3620,(R Z7755 u46 46),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3683,Z7788,(R u1 Z16 1)⟩,⟨Z916,(R (R (R Z4787 u14 14) u78 78) u102 102),Z916,Z916⟩,⟨Z1787,(R (R Z5822 u109 109) u112 112),Z1787,Z1787⟩,⟨(R Z2663 u123 123),Z6992,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u1 Z192 1),Z3866,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1110,(R (R Z4871 u14 14) u78 78),Z1110,Z1110⟩,⟨Z2005,Z6170,Z2005,Z2005⟩,⟨(R u53 Z2818 53),(R Z7184 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4047 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1310,(R Z5047 u120 120),Z1310,Z1310⟩,⟨Z2180,(R Z6518 u46 46),Z2180,Z2180⟩,⟨(R (R Z3179 u46 46) u64 64),Z7501,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u16 Z710 16),(R Z4540 u120 120),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u32 Z1513 32),(R Z5538 u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2405,(R Z6825 u46 46),Z2405,Z2405⟩,⟨Z3428,Z7675,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3727,(R Z7822 u64 64),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1822 4),Z5958,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2715 u120 120),(R Z7035 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R (R Z3973 u14 14) u78 78),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨(R u87 Z1156 87),(R (R (R Z4890 u14 14) u78 78) u120 120),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2027,Z6266,Z2027,Z2027⟩,⟨(R Z2885 u64 64),Z7239,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z493,(R Z4174 u120 120),Z493,Z493⟩,⟨(R Z1340 u122 122),Z5339,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2216,Z6582,Z2216,Z2216⟩,⟨(R Z3234 u64 64),Z7536,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z745,(R Z4642 u109 109),Z745,Z745⟩,⟨(R u32 Z1559 32),(R Z5570 u112 112),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2426,(R Z6870 u46 46),Z2426,Z2426⟩,⟨Z3498,Z7703,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,(R (R Z7850 u46 46) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R (R Z4824 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u68 Z1860 68),(R Z6026 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),(R Z7117 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z329,(R (R (R Z4003 u14 14) u78 78) u102 102),Z329,Z329⟩,⟨(R u87 Z1181 87),(R Z4965 u91 91),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2056,Z6394,Z2056,Z2056⟩,⟨(R u121 Z2944 121),(R Z7274 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4322 u91 91) u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1399 32),(R Z5401 u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2243,(R Z6650 u64 64),Z2243,Z2243⟩,⟨Z3323,(R Z7596 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R Z4714 u120 120),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨(R u32 (R u16 Z1614 16) 32),(R (R Z5692 u102 102) u112 112),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6908,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3586,(R Z7731 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3823,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1081,(R (R Z4853 u14 14) u78 78),Z1081,Z1081⟩,⟨(R Z1945 u46 46),(R Z6100 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2757 53),(R Z7151 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4022 u14 14) u78 78) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1250 57),Z5010,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2125 121),Z6462,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 Z3096 124),Z7353,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z619,Z4398,Z619,Z619⟩,⟨Z1476,(R (R (R Z5484 u91 91) u109 109) u120 120),Z1476,Z1476⟩,⟨Z2308,(R (R Z6700 u46 46) u64 64),Z2308,Z2308⟩,⟨Z3380,Z7654,Z3380,Z3380⟩⟩,⟨⟨Z882,(R (R Z4752 u14 14) u78 78),Z882,Z882⟩,⟨Z1723,(R Z5748 u120 120),Z1723,Z1723⟩,⟨Z2602,Z6948,Z2602,Z2602⟩,⟨Z3633,(R Z7759 u46 46),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R Z7795 u64 64),(R u65 Z21 65)⟩,⟨(R Z940 u23 23),(R (R (R Z4791 u14 14) u78 78) u109 109),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1796,(R (R Z5834 u109 109) u120 120),Z1796,Z1796⟩,⟨Z2670,(R Z7000 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z208 65),Z3875,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1116,(R (R (R (R Z4876 u14 14) u78 78) u109 109) u112 112),Z1116,Z1116⟩,⟨Z2011,Z6194,Z2011,Z2011⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7204,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨Z456,Z4080,Z456,Z456⟩,⟨Z1317,(R Z5081 u112 112),Z1317,Z1317⟩,⟨(R Z2187 u122 122),Z6534,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z3183 u46 46),Z7510,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u16 Z714 16),Z4582,(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1531,Z5550,Z1531,Z1531⟩,⟨Z2409,Z6831,Z2409,Z2409⟩,⟨Z3445,(R Z7683 u46 46),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3733,(R Z7832 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z990 4),(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1831 4),Z5978,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2725 53),Z7044,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z302 u23 23),(R (R Z3977 u14 14) u78 78),(R Z302 u23 23),(R Z302 u23 23)⟩,⟨(R u87 Z1161 87),(R (R Z4896 u14 14) u78 78),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2032,Z6286,Z2032,Z2032⟩,⟨(R u57 Z2920 57),Z7246,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z515,Z4270,Z515,Z515⟩,⟨Z1349,(R Z5362 u102 102),Z1349,Z1349⟩,⟨Z2222,Z6602,Z2222,Z2222⟩,⟨Z3246,(R Z7556 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z749,(R (R Z4660 u112 112) u120 120),Z749,Z749⟩,⟨Z1566,(R Z5582 u120 120),Z1566,Z1566⟩,⟨Z2447,(R Z6879 u46 46),Z2447,Z2447⟩,⟨Z3527,Z7715,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3780,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z4840 u14 14) u78 78) u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1865,Z6046,Z1865,Z1865⟩,⟨(R u117 Z2744 117),(R Z7124 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4007 u14 14) u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1197 32),Z4970,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),Z6410,(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R u57 Z2953 57),(R Z7282 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z4338 u91 91) u109 109),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u124 Z1435 124),Z5411,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2264,Z6662,Z2264,Z2264⟩,⟨Z3341,(R Z7631 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z811,(R (R Z4737 u14 14) u78 78),Z811,Z811⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5717 u109 109),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6913 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3594,(R Z7740 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3829,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1088,(R (R Z4858 u14 14) u78 78),Z1088,Z1088⟩,⟨(R Z1949 u46 46),Z6122,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2761 53),(R Z7162 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4027 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R Z5022 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2145,Z6482,Z2145,Z2145⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),Z7367,(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨Z639,(R Z4470 u102 102),Z639,Z639⟩,⟨Z1495,(R Z5494 u91 91),Z1495,Z1495⟩,⟨(R Z2320 u46 46),(R Z6710 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3386,(R Z7659 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z889,(R (R Z4757 u14 14) u78 78),Z889,Z889⟩,⟨Z1735,(R Z5784 u120 120),Z1735,Z1735⟩,⟨(R Z2610 u122 122),Z6964,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3642,(R (R Z7765 u46 46) u64 64),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,Z7779,(R u1 Z9 1)⟩,⟨Z901,(R (R Z4762 u14 14) u78 78),Z901,Z901⟩,⟨Z1762,(R Z5795 u109 109),Z1762,Z1762⟩,⟨Z2634,(R Z6978 u46 46),Z2634,Z2634⟩⟩,⟨⟨(R u68 Z174 68),Z3835,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1100,(R (R Z4863 u14 14) u78 78),Z1100,Z1100⟩,⟨Z1985,Z6142,Z1985,Z1985⟩,⟨(R u117 Z2788 117),(R Z7171 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4036 u14 14) u78 78) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,(R Z5034 u109 109),Z1288,Z1288⟩,⟨Z2163,(R Z6492 u64 64),Z2163,Z2163⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7392 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4490 u102 102),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1500,(R Z5521 u102 102),Z1500,Z1500⟩,⟨(R (R (R (R Z2398 u78 78) u102 102) u109 109) u112 112),(R Z6747 u64 64),(R (R (R (R Z2398 u78 78) u102 102) u109 109) u112 112),(R (R (R (R Z2398 u78 78) u102 102) u109 109) u112 112)⟩,⟨Z3417,Z7667,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3710,(R Z7804 u46 46),(R u65 Z26 65)⟩,⟨(R Z967 u91 91),(R (R Z4797 u14 14) u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1808,(R (R Z5849 u112 112) u120 120),Z1808,Z1808⟩,⟨(R Z2690 u60 60),(R Z7023 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z225,Z3880,Z225,Z225⟩,⟨Z1122,(R (R (R Z4882 u14 14) u78 78) u109 109),Z1122,Z1122⟩,⟨Z2020,(R Z6218 u46 46),Z2020,Z2020⟩,⟨Z2866,Z7221,Z2866,Z2866⟩⟩,⟨⟨Z476,Z4134,Z476,Z476⟩,⟨Z1326,Z5114,Z1326,Z1326⟩,⟨Z2195,(R Z6554 u46 46),Z2195,Z2195⟩,⟨(R Z3205 u122 122),(R Z7518 u46 46),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z719,Z4598,Z719,Z719⟩,⟨(R (R Z1549 u78 78) u96 96),Z5558,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2414,Z6839,Z2414,Z2414⟩,⟨Z3472,Z7688,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3741,(R (R Z7839 u46 46) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4816 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1838 4),Z5998,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2731 53),Z7089,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u87 Z315 87),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u87 Z315 87),(R u87 Z315 87)⟩,⟨(R u87 Z1169 87),Z4907,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2042,Z6362,Z2042,Z2042⟩,⟨(R u57 Z2928 57),(R Z7256 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z541,Z4290,Z541,Z541⟩,⟨Z1364,Z5381,Z1364,Z1364⟩,⟨Z2233,Z6622,Z2233,Z2233⟩,⟨(R Z3260 u123 123),(R Z7574 u46 46),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R Z754 u80 80),Z4676,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1595,(R (R Z5659 u102 102) u120 120),Z1595,Z1595⟩,⟨(R Z2452 u112 112),Z6892,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3568,(R Z7722 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3789,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R (R (R Z4845 u14 14) u78 78) u102 102) u120 120),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u53 Z1885 53),Z6070,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2750 117),Z7134,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R Z4014 u14 14) u78 78),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u87 Z1211 87),Z4978,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u57 Z2089 57),Z6430,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3011 57),(R Z7292 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4367 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1455,(R (R Z5424 u91 91) u112 112),Z1455,Z1455⟩,⟨(R u124 Z2271 124),(R Z6674 u46 46),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3357,Z7641,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4743 u14 14) u78 78) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),(R (R Z5728 u109 109) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2574,Z6923,Z2574,Z2574⟩,⟨Z3614,(R Z7750 u46 46),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3677,Z7785,(R u1 Z13 1)⟩,⟨Z913,(R (R Z4767 u14 14) u78 78),Z913,Z913⟩,⟨Z1770,Z5806,Z1770,Z1770⟩,⟨Z2658,Z6989,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z181 1),Z3854,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1105,(R (R (R Z4868 u14 14) u78 78) u109 109),Z1105,Z1105⟩,⟨Z2001,Z6158,Z2001,Z2001⟩,⟨(R u53 Z2808 53),Z7179,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4044 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1302,(R Z5041 u112 112),Z1302,Z1302⟩,⟨Z2173,Z6506,Z2173,Z2173⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7396 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u16 Z707 16),(R Z4524 u109 109),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1505,Z5533,Z1505,Z1505⟩,⟨Z2402,(R Z6805 u64 64),Z2402,Z2402⟩,⟨Z3424,Z7671,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,(R (R Z7814 u46 46) u64 64),(R u65 Z30 65)⟩,⟨(R u4 Z978 4),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1816,(R Z5871 u120 120),Z1816,Z1816⟩,⟨(R u124 Z2701 124),(R Z7030 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R Z254 u14 14),Z3884,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1126,(R (R (R Z4887 u14 14) u78 78) u112 112),Z1126,Z1126⟩,⟨Z2024,Z6246,Z2024,Z2024⟩,⟨Z2882,Z7235,Z2882,Z2882⟩⟩,⟨⟨Z490,(R Z4158 u109 109),Z490,Z490⟩,⟨(R Z1337 u122 122),Z5182,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2207,(R Z6568 u64 64),Z2207,Z2207⟩,⟨Z3211,(R Z7527 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z742,(R Z4626 u109 109),Z742,Z742⟩,⟨(R u32 Z1554 32),(R Z5565 u109 109),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2418,(R Z6847 u64 64),Z2418,Z2418⟩,⟨Z3491,Z7699,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3759,(R (R Z7845 u46 46) u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4820 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1854 68),(R Z6014 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2737 117),Z7112,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z322,(R (R Z3996 u14 14) u78 78),Z322,Z322⟩,⟨(R u87 Z1178 87),Z4946,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2052,Z6378,Z2052,Z2052⟩,⟨(R u121 Z2941 121),Z7262,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4306,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1394,(R Z5397 u112 112),Z1394,Z1394⟩,⟨(R Z2240 u123 123),(R Z6638 u46 46),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7582,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u16 Z765 16),Z4690,(R u16 Z765 16),(R u16 Z765 16)⟩,⟨(R u32 Z1608 32),(R (R Z5686 u102 102) u109 109),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u16 Z2472 16),Z6905,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3575,(R Z7728 u46 46),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3801,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),(R (R Z4850 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z6086 u46 46),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u53 Z2754 53),Z7142,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4018 u14 14) u78 78) u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),(R Z5001 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),Z6450,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3015 57),(R Z7342 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z599,Z4386,Z599,Z599⟩,⟨Z1472,(R Z5472 u91 91),Z1472,Z1472⟩,⟨(R u124 Z2282 124),(R Z6690 u46 46),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3375,(R Z7648 u46 46),Z3375,Z3375⟩⟩,⟨⟨Z873,(R (R (R Z4747 u14 14) u78 78) u120 120),Z873,Z873⟩,⟨Z1706,(R Z5737 u112 112),Z1706,Z1706⟩,⟨Z2582,Z6929,Z2582,Z2582⟩,⟨Z3621,Z7756,Z3621,Z3621⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3684,(R Z7790 u64 64),(R u1 Z17 1)⟩,⟨Z917,(R (R Z4788 u14 14) u78 78),Z917,Z917⟩,⟨Z1788,(R Z5827 u109 109),Z1788,Z1788⟩,⟨(R Z2665 u123 123),Z6995,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u65 Z202 65),Z3868,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1113,(R (R (R Z4872 u14 14) u78 78) u120 120),Z1113,Z1113⟩,⟨Z2008,Z6178,Z2008,Z2008⟩,⟨(R u53 Z2820 53),Z7185,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z436,(R (R Z4048 u14 14) u78 78),Z436,Z436⟩,⟨Z1311,(R Z5052 u120 120),Z1311,Z1311⟩,⟨(R Z2183 u122 122),Z6522,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z3180 u64 64),Z7502,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 Z711 16),Z4552,(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R u32 Z1515 32),Z5540,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2406,(R Z6828 u64 64),Z2406,Z2406⟩,⟨Z3430,(R Z7677 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,(R Z7827 u46 46),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1825 4),Z5962,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),(R Z7036 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R (R Z3974 u14 14) u78 78),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨(R u87 Z1157 87),(R (R Z4892 u14 14) u78 78),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2028,Z6270,Z2028,Z2028⟩,⟨(R u57 Z2914 57),Z7242,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z503,Z4182,Z503,Z503⟩,⟨Z1344,(R Z5352 u102 102),Z1344,Z1344⟩,⟨Z2217,(R Z6586 u46 46),Z2217,Z2217⟩,⟨(R Z3235 u64 64),(R Z7538 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z746,(R Z4648 u109 109),Z746,Z746⟩,⟨(R u32 Z1560 32),(R Z5571 u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2444,(R Z6873 u64 64),Z2444,Z2444⟩,⟨Z3500,(R Z7704 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3775,(R (R Z7851 u46 46) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1030 53),(R (R Z4825 u14 14) u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1862 68),Z6030,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),Z7119,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z334,(R (R (R Z4004 u14 14) u78 78) u102 102),Z334,Z334⟩,⟨Z1182,(R Z4967 u102 102),Z1182,Z1182⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),(R Z6398 u64 64),(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7275,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4326 u91 91),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u32 Z1400 32),(R Z5402 u112 112),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2247,Z6654,Z2247,Z2247⟩,⟨Z3331,Z7599,Z3331,Z3331⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R (R Z4733 u14 14) u78 78),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R u32 (R u16 Z1618 16) 32),(R Z5701 u102 102),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6909,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3589,Z7735,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3826,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1082,(R (R Z4854 u14 14) u78 78),Z1082,Z1082⟩,⟨(R Z1946 u46 46),Z6106,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2758 53),(R Z7159 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4023 u14 14) u78 78) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1253 57),(R Z5017 u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2131 u109 109),Z6470,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u124 Z3097 124),(R Z7358 u46 46),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4406 u120 120),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1478,(R (R Z5487 u91 91) u109 109),Z1478,Z1478⟩,⟨(R Z2316 u46 46),Z6702,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3382,(R Z7656 u46 46),Z3382,Z3382⟩⟩,⟨⟨Z885,(R (R (R Z4753 u14 14) u78 78) u91 91),Z885,Z885⟩,⟨Z1726,(R Z5749 u120 120),Z1726,Z1726⟩,⟨Z2605,Z6950,Z2605,Z2605⟩,⟨Z3635,Z7760,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,Z7797,(R u65 Z22 65)⟩,⟨Z941,(R (R (R Z4792 u14 14) u78 78) u112 112),Z941,Z941⟩,⟨Z1797,(R (R Z5839 u112 112) u120 120),Z1797,Z1797⟩,⟨Z2672,Z7003,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z212 65),Z3876,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1117,(R (R (R Z4877 u14 14) u78 78) u109 109),Z1117,Z1117⟩,⟨Z2012,Z6202,Z2012,Z2012⟩,⟨(R u117 Z2846 117),Z7205,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4092 u109 109),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1319,Z5087,Z1319,Z1319⟩,⟨(R Z2188 u122 122),Z6538,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3198,(R Z7511 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u16 Z715 16),Z4587,(R u16 Z715 16),(R u16 Z715 16)⟩,⟨Z1533,(R Z5551 u109 109),Z1533,Z1533⟩,⟨Z2410,Z6833,Z2410,Z2410⟩,⟨Z3446,(R (R Z7684 u46 46) u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3735,(R Z7833 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),Z5982,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2726 53),(R Z7067 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z303,(R (R Z3978 u14 14) u78 78),Z303,Z303⟩,⟨(R u87 Z1162 87),(R (R Z4897 u14 14) u78 78),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2033,(R Z6290 u64 64),Z2033,Z2033⟩,⟨(R u57 Z2921 57),(R Z7247 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z523,Z4274,Z523,Z523⟩,⟨Z1358,(R Z5366 u112 112),Z1358,Z1358⟩,⟨Z2224,Z6606,Z2224,Z2224⟩,⟨Z3247,(R Z7562 u46 46),Z3247,Z3247⟩⟩,⟨⟨Z750,(R Z4669 u112 112),Z750,Z750⟩,⟨Z1569,(R Z5583 u120 120),Z1569,Z1569⟩,⟨(R (R Z2448 u109 109) u112 112),(R (R Z6880 u46 46) u64 64),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3528,Z7718,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3782,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R (R (R Z4841 u14 14) u78 78) u102 102) u109 109),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1871,Z6050,Z1871,Z1871⟩,⟨(R u117 Z2745 117),(R Z7127 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4008 u14 14) u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1200 32),(R Z4971 u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2081 u112 112) u120 120),Z6414,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z2954 57),(R Z7287 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4346 u91 91),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R u124 Z1436 124),(R Z5413 u120 120),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2266 u60 60),Z6666,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3351,Z7633,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4739 u14 14) u78 78) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,(R Z5718 u112 112),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6914,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3595,Z7742,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3830,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1090,(R (R Z4859 u14 14) u78 78),Z1090,Z1090⟩,⟨(R Z1950 u46 46),Z6126,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2762 53),(R Z7167 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4028 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R Z5025 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,Z6486,Z2151,Z2151⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),(R Z7384 u46 46),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4478 u102 102),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1496,(R Z5498 u91 91),Z1496,Z1496⟩,⟨Z2321,Z6719,Z2321,Z2321⟩,⟨Z3390,Z7660,Z3390,Z3390⟩⟩,⟨⟨Z890,(R (R Z4758 u14 14) u78 78),Z890,Z890⟩,⟨Z1736,(R Z5785 u120 120),Z1736,Z1736⟩,⟨(R Z2611 u122 122),(R Z6970 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3644,(R Z7767 u64 64),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36792 ok36792)
