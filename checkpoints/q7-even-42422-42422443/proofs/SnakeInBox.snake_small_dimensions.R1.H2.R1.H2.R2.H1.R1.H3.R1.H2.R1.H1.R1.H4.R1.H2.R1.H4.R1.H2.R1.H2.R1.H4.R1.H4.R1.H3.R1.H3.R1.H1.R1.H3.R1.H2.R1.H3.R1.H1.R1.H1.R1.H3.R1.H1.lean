import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s33273 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359083) (lf 1153040265150922822) (lf 90117)) (node (lf 15637881001) (lf 125351842578460) (lf 15637881001) (lf 15637881001)) (node (lf 114912724033677) (lf 1135020364117442638) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 7674638246268285353998) (lf 17114718439) (lf 17114718439))) (node (node (lf 2885787659) (lf 837768495663366196) (lf 2885787659) (lf 2885787659)) (node (lf 3959840787) (lf 8486529189186280128556) (lf 3959840787) (lf 3959840787)) (node (lf 12544308436063486623764) (lf 1144034160576036954) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 66528440164409) (lf 990888685111476246) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 46732801187861) (lf 119855693693018) (lf 46732801187861) (lf 46732801187861)) (node (lf 32439015923739) (lf 9372080995515052818484) (lf 32439015923739) (lf 32439015923739)) (node (lf 16913244364) (lf 1044959918052671508) (lf 16913244364) (lf 16913244364)) (node (lf 3293449) (lf 120959031050302) (lf 3293449) (lf 3293449))) (node (node (lf 12819112087) (lf 1026919677798285340) (lf 12819112087) (lf 12819112087)) (node (lf 98530627489893313900199942) (lf 927853679867445324) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642341) (lf 127558584074344) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522881) (lf 1153040263674527792) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335435) (lf 3252619) (lf 1153049062452035672) (lf 1335435)) (node (lf 97318390292645) (lf 9371756731943835041836) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232104534087) (lf 1144034160575987796) (lf 52232104534087) (lf 52232104534087)) (node (lf 974947) (lf 120955809284110) (lf 974947) (lf 974947))) (node (node (lf 81000833945388945089052676) (lf 1026922978548154426) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11363716797751741415444) (lf 8043618184630142189620) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 135804250415303) (lf 125352379449440) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436586065756268) (lf 120957017735194) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1253527) (lf 138546787385351) (lf 1253527) (lf 1253527)) (node (lf 139100905971885) (lf 927843785873408058) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585320401457315920) (lf 124807858618438) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211543) (lf 17181179998) (lf 3211543) (lf 3211543))) (node (node (lf 12013838499) (lf 1144016568389681180) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 9371909871923351961676) (lf 4899528773) (lf 4899528773)) (node (lf 909387) (lf 140752723771472) (lf 909387) (lf 909387)) (node (lf 3440973) (lf 990910677626060856) (lf 3440973) (lf 3440973)))) (node (node (node (lf 319495) (lf 3359103) (lf 319495) (lf 319495)) (node (lf 8707709974640019669132) (lf 7896134299634698403884) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071970524325265550) (lf 139646433362004) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1859795) (lf 990888684977258516) (lf 1859795) (lf 1859795))) (node (node (lf 5435957263) (lf 1135019265344110668) (lf 5435957263) (lf 5435957263)) (node (lf 9002857884217955877012) (lf 927840486801653812) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348761) (lf 1144039658134306916) (lf 53332287348761) (lf 53332287348761)) (node (lf 9335178535360133824700) (lf 7969930273233320935450) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12416393367) (lf 1135033558256893959) (lf 12416393367) (lf 12416393367)) (node (lf 175926021652528) (lf 963872582892437562) (lf 175926021652528) (lf 175926021652528)) (node (lf 130307766132901) (lf 1044959919126413348) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162407) (lf 1153025969352065062) (lf 3162407) (lf 3162407))) (node (node (lf 125906229469349) (lf 113257751363612) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638012101) (lf 1144026463994839116) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 103364831576076) (lf 1859755) (lf 1859755)) (node (lf 3490135) (lf 1044949475376562256) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1384583) (lf 139646432673799) (lf 1384583) (lf 1384583)) (node (lf 401449) (lf 963864884700430380) (lf 401449) (lf 401449)) (node (lf 114912791167120) (lf 1026938370838528086) (lf 114912791167120) (lf 114912791167120)) (node (lf 16980549813) (lf 1153035863748902932) (lf 16980549813) (lf 16980549813))) (node (node (lf 1812111379) (lf 9060614228) (lf 1812111379) (lf 1812111379)) (node (lf 855785096216887446) (lf 981883682330198068) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12765696389844702937114) (lf 792710506875322380) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17249059068) (lf 936845490254381104) (lf 17249059068) (lf 17249059068))) (node (node (lf 12550627475) (lf 837764092583575580) (lf 12550627475) (lf 12550627475)) (node (lf 55531042021443) (lf 8486529196882861523002) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407277777095) (lf 103366441852984) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522869) (lf 7674701315354766327856) (lf 3522869) (lf 3522869))) (node (node (lf 7046766631) (lf 117655797940252) (lf 7046766631) (lf 7046766631)) (node (lf 13758980235) (lf 8412697195586731589710) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 990899679556829196) (lf 15906676941) (lf 15906676941)) (node (lf 3473761) (lf 120959030509630) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 286731) (lf 3285391) (lf 990910679236673616) (lf 286731)) (node (lf 3959791659) (lf 126451354222620) (lf 3959791659) (lf 3959791659)) (node (lf 8707854109071898132676) (lf 9372081009808703979598) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856913489) (lf 140750105985038) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10403029131) (lf 981883683739484212) (lf 10403029131) (lf 10403029131)) (node (lf 12148170899) (lf 9371972904725949218860) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 9371972930014716657754) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466033208) (lf 140750106050582) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 99516071190675) (lf 119855828041818) (lf 99516071190675) (lf 99516071190675)) (node (lf 11585104749883086422042) (lf 8043699252721969889338) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690001999) (lf 1022424877619511318) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244301) (lf 140750643003460) (lf 3244301) (lf 3244301))) (node (node (lf 12819062927) (lf 1135006070465789980) (lf 12819062927) (lf 12819062927)) (node (lf 118211393167559) (lf 963882476215369804) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807751456828358694338600) (lf 936853182742134846) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195205) (lf 140749300285488) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 103915460059277) (lf 8043618180232095678508) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300615) (lf 8053850196) (lf 114912858300615) (lf 114912858300615)) (node (lf 811059) (lf 1153003977911222292) (lf 811059) (lf 811059))) (node (node (lf 918813498284261508) (lf 102263641997370) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702859493557) (lf 9371783757939645825076) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804116066455) (lf 126451891093600) (lf 135804116066455) (lf 135804116066455)) (node (lf 208915598835820) (lf 846773497304055834) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 14429642899) (lf 125351842578439) (lf 14429642899) (lf 14429642899)) (node (lf 1135011022429913260) (lf 981886979388637242) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 811075) (lf 16846127264) (lf 811075) (lf 811075)) (node (lf 3326231) (lf 846773497975144484) (lf 3326231) (lf 3326231))) (node (node (lf 29140078338083) (lf 112156629106716) (lf 29140078338083) (lf 29140078338083)) (node (lf 5436416069) (lf 9371927886321861476428) (lf 5436416069) (lf 5436416069)) (node (lf 1007659) (lf 140752723837016) (lf 1007659) (lf 1007659)) (node (lf 3178833) (lf 936853188714823742) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1368199) (lf 3473791) (lf 1368199) (lf 1368199)) (node (lf 4228259879) (lf 8486430109994477797420) (lf 4228259879) (lf 4228259879)) (node (lf 44535523155985) (lf 981902372954128470) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007157) (lf 990893083023835156) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 113258758144078) (lf 9731956877) (lf 9731956877)) (node (lf 12819308711) (lf 98962489638964) (lf 12819308711) (lf 12819308711)) (node (lf 103972048106303450790821912) (lf 126451891175526) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 14093884496544902398014) (lf 990910675612794906) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14563877013) (lf 9060679792) (lf 14563877013) (lf 14563877013)) (node (lf 1597507) (lf 8412697184591615311930) (lf 1597507) (lf 1597507)) (node (lf 134705543946405) (lf 103365904982064) (lf 134705543946405) (lf 134705543946405)) (node (lf 3375405) (lf 990893084902883376) (lf 3375405) (lf 3375405))) (node (node (lf 8412526037914533249156) (lf 119852807913500) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8560262142083443769540) (lf 1026933971449708622) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 846773496364531724) (lf 1941613) (lf 1941613)) (node (lf 3342681) (lf 140751985410136) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1384581) (lf 94566926155820) (lf 1384581) (lf 1384581)) (node (lf 62125695672337) (lf 9298122878036193493036) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107603027) (lf 9298194958719975735382) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 120956211937300) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 139647037456468) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974287171734) (lf 98963563479092) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 121510733373595) (lf 1022424876948422668) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 140749300826160) (lf 3162371) (lf 3162371))) (node (node (lf 14698373275) (lf 981879282806915100) (lf 14698373275) (lf 14698373275)) (node (lf 97926681115941660810297348) (lf 9371972912422530613306) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608413863) (lf 1044959920468590648) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359035) (lf 8560145030894435418160) (lf 3359035) (lf 3359035))) (node (node (lf 3825606697) (lf 1026940568519524380) (lf 3825606697) (lf 3825606697)) (node (lf 14698504387) (lf 9371927887421373104206) (lf 14698504387) (lf 14698504387)) (node (lf 15906480301) (lf 1153040261258608652) (lf 15906480301) (lf 15906480301)) (node (lf 3375461) (lf 7674737355146901635140) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 120960238469200) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 138546787516444) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 117655797940308) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510992432) (lf 7305793436785970806798) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11476787339) (lf 98964972961844) (lf 11476787339) (lf 11476787339)) (node (lf 12550824099) (lf 94566053969964) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 119854821408858) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007707) (lf 1153035863883120662) (lf 1007707) (lf 1007707))) (node (node (lf 98966046916740) (lf 126452897726560) (lf 98966046916740) (lf 98966046916740)) (node (lf 9224227824150620029098) (lf 9298077849736501100602) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451415) (lf 140752723329050) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244303) (lf 114359947477072) (lf 3244303) (lf 3244303))) (node (node (lf 104464343318670) (lf 102260219002908) (lf 104464343318670) (lf 104464343318670)) (node (lf 127008023044291) (lf 112158239785036) (lf 127008023044291) (lf 127008023044291)) (node (lf 1049465172316979368) (lf 124809335308356) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3342661) (lf 120958897029176) (lf 3342661) (lf 3342661)))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 103915728511117) (lf 837764096207568940) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405666967695) (lf 125351842578516) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007267) (lf 972865490375082004) (lf 2007267) (lf 2007267))) (node (node (lf 1171471) (lf 1144016568994218042) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 8043699249423435006004) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076770979996205891734) (lf 139646433362016) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304224653501) (lf 990893083426488346) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1677910037) (lf 1144039658604183652) (lf 1677910037) (lf 1677910037)) (node (lf 8523341883) (lf 102262098264122) (lf 8523341883) (lf 8523341883)) (node (lf 1859779) (lf 17181925536) (lf 1859779) (lf 1859779)) (node (lf 3375389) (lf 8560118002699601379364) (lf 3375389) (lf 3375389))) (node (node (lf 88255274378863047984037892) (lf 1144026463994478620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047094345) (lf 1135019264605683788) (lf 7047094345) (lf 7047094345)) (node (lf 1941731) (lf 140753059471464) (lf 1941731) (lf 1941731)) (node (lf 3375445) (lf 1044939579771912254) (lf 3375445) (lf 3375445)))) (node (node (node (lf 335877) (lf 102263641554972) (lf 335877) (lf 335877)) (node (lf 4228177935) (lf 981879282807242796) (lf 4228177935) (lf 4228177935)) (node (lf 101553310987325458780586000) (lf 981902374564741206) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121131061) (lf 972880883537870868) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805715085) (lf 1135020364721520718) (lf 10805715085) (lf 10805715085)) (node (lf 16577405095) (lf 8043744285419708792884) (lf 16577405095) (lf 16577405095)) (node (lf 14564376728) (lf 1144040757646000230) (lf 14564376728) (lf 14564376728)) (node (lf 141304358887615) (lf 140747823890458) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1269787) (lf 139647037456496) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 9298140900131284402234) (lf 13356277955) (lf 13356277955)) (node (lf 9003056068993060733092) (lf 1022424879364341808) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522861) (lf 882808892869345328) (lf 3522861) (lf 3522861))) (node (node (lf 11342766243) (lf 7516880924) (lf 11342766243) (lf 11342766243)) (node (lf 6107537483) (lf 1144027563506171982) (lf 6107537483) (lf 6107537483)) (node (lf 7584194605) (lf 1153022669072302092) (lf 7584194605) (lf 7584194605)) (node (lf 3473755) (lf 882809986878046270) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1646737) (lf 1026915281966759980) (lf 1646737) (lf 1646737)) (node (lf 97318323159184) (lf 981879284283686956) (lf 97318323159184) (lf 97318323159184)) (node (lf 14430134419) (lf 1144031961552912470) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 990876590483390486) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 1026938371710943318) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119913) (lf 8486529193584326639668) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224362949183415074970) (lf 103363623280654) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3449251) (lf 140749837697080) (lf 3449251) (lf 3449251))) (node (node (lf 156132597514260) (lf 1144008871808172060) (lf 156132597514260) (lf 156132597514260)) (node (lf 918844288368394372) (lf 9371981919621785370682) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076843046387410583718) (lf 124807724630084) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506491) (lf 891809489551409200) (lf 3506491) (lf 3506491))) (node (node (lf 11879653543) (lf 1144034160575987740) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 1135020364117311566) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211023) (lf 1153003977508569102) (lf 7584211023) (lf 7584211023)) (node (lf 3506533) (lf 8560226106682844512324) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1153049061915164752) (lf 1597573)) (node (lf 26941055082509) (lf 1144052852273938460) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784583) (lf 1035947767908483156) (lf 52232238784583) (lf 52232238784583)) (node (lf 974965) (lf 1153030365788028942) (lf 974965) (lf 974965))) (node (node (lf 1155085) (lf 927843786745823290) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 9372080991117006307372) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511405016791359471638) (lf 1144034160576233562) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056411) (lf 140747555454998) (lf 2056411) (lf 2056411))) (node (node (lf 10256777027746147745798) (lf 9060614240) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9224227823600260169882) (lf 927843784262795322) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690018385) (lf 124806919094328) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195157) (lf 140751985180760) (lf 3195157) (lf 3195157))) (node (node (lf 2617548835) (lf 1035930175722176540) (lf 2617548835) (lf 2617548835)) (node (lf 8486466154191170060422) (lf 8486466156383682871372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909421) (lf 124807858077766) (lf 909421) (lf 909421)) (node (lf 3260743) (lf 990899682509619256) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1351813) (lf 3441021) (lf 1351813) (lf 1351813)) (node (lf 6936768500368374268044) (lf 8043699245025388494892) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 936862535504150670) (lf 126451354222676) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2023635) (lf 990882087907393556) (lf 2023635) (lf 2023635))) (node (node (lf 927820697673220230) (lf 112156629106695) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 6936804533563976614036) (lf 9371864822732938641460) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348821) (lf 1035953266137808996) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445872513900345131228) (lf 140750106083354) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5972893717) (lf 126452897808486) (lf 5972893717) (lf 5972893717)) (node (lf 17114325179) (lf 8043744288718243676218) (lf 17114325179) (lf 17114325179)) (node (lf 57731139018789) (lf 1022424878559035428) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 846773498109362214) (lf 3195173) (lf 3195173))) (node (node (lf 99517413499043) (lf 113256140750876) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564270279) (lf 1035940071998275660) (lf 14564270279) (lf 14564270279)) (node (lf 1958115) (lf 720657313635139596) (lf 1958115) (lf 1958115)) (node (lf 3490133) (lf 140750643232836) (lf 3490133) (lf 3490133)))) (node (node (node (lf 598057) (lf 8926461980) (lf 598057) (lf 598057)) (node (lf 11142328850567259275278) (lf 94566053740588) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 114912791199944) (lf 117655261151318) (lf 114912791199944) (lf 114912791199944)) (node (lf 7852564565) (lf 1153025968144105492) (lf 7852564565) (lf 7852564565))) (node (node (lf 14027071633) (lf 125353251864660) (lf 14027071633) (lf 14027071633)) (node (lf 12013854871) (lf 9298122882434240004148) (lf 12013854871) (lf 12013854871)) (node (lf 1794139) (lf 1144052852273938544) (lf 1794139) (lf 1794139)) (node (lf 1153061709118554302) (lf 120957420437542) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 50031738724379) (lf 139647037456504) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 102262098362426) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 96763667791920) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375413) (lf 120958896963632) (lf 3375413) (lf 3375413))) (node (node (lf 1384489) (lf 981902372551442460) (lf 1384489) (lf 1384489)) (node (lf 6107521035) (lf 963883577471844430) (lf 6107521035) (lf 6107521035)) (node (lf 8389501005) (lf 140750105968652) (lf 8389501005) (lf 8389501005)) (node (lf 3318163) (lf 1153035866567475262) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7379454317793767374980) (lf 94566926450732) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1466419) (lf 94565516967980) (lf 1466419) (lf 1466419)) (node (lf 48933972369429) (lf 1026940568519573594) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781975) (lf 140748227002390) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 117656670634070) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622761) (lf 1035926878395613236) (lf 12416622761) (lf 12416622761)) (node (lf 14832845004) (lf 103364025933844) (lf 14832845004) (lf 14832845004)) (node (lf 3178761) (lf 14765490336) (lf 3178761) (lf 3178761))) (node (node (lf 10805797015) (lf 98961684070428) (lf 10805797015) (lf 10805797015)) (node (lf 1026932878649892996) (lf 1144016568390189114) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66527500755045) (lf 14765490275) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408193) (lf 936845485825196080) (lf 3408193) (lf 3408193))) (node (node (lf 12416524453) (lf 8053850140) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082885) (lf 1035941171509903438) (lf 114912724082885) (lf 114912724082885)) (node (lf 909415) (lf 140748226936846) (lf 909415) (lf 909415)) (node (lf 3457383) (lf 990906280519008326) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 90119) (lf 3391851) (lf 120959567380550) (lf 90119)) (node (lf 1400875) (lf 125352379449372) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 1144027563506401358) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911055) (lf 792711606051405838) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812062219) (lf 927840488210939956) (lf 1812062219) (lf 1812062219)) (node (lf 1482931) (lf 1026915280557473836) (lf 1482931) (lf 1482931)) (node (lf 102762974708232082422267924) (lf 8486529214475047567450) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 66527500640313) (lf 1153018271696814102) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83417800140907063963435012) (lf 119855827910746) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11585104751532957909034) (lf 7600977394952135344186) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690034775) (lf 140752723279892) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326217) (lf 104464342827070) (lf 3326217) (lf 3326217))) (node (node (lf 12819112079) (lf 1035926877187244060) (lf 12819112079) (lf 12819112079)) (node (lf 98531217785703672605851654) (lf 927853680941187148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738633) (lf 17181728956) (lf 66527500738633) (lf 66527500738633)) (node (lf 3547567) (lf 120958090985520) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3375481) (lf 17181671518) (lf 1597579)) (node (lf 103915728511147) (lf 7600896322462261133356) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232104501263) (lf 125351037239380) (lf 52232104501263) (lf 52232104501263)) (node (lf 974931) (lf 140752253468686) (lf 974931) (lf 974931))) (node (node (lf 81000834017446539126980612) (lf 1035930177802911802) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973740197) (lf 837768493180338228) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 1135032458745249888) (lf 119311441649815) (lf 119311441649815)) (node (lf 208915598884980) (lf 140748227035162) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 14429659287) (lf 139646903238752) (lf 14429659287) (lf 14429659287)) (node (lf 103916332548268) (lf 9298086856935755857978) (lf 103916332548268) (lf 103916332548268)) (node (lf 193520556769360) (lf 124808529707088) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227927) (lf 140753058922600) (lf 3227927) (lf 3227927))) (node (node (lf 11476983971) (lf 927853678659469340) (lf 11476983971) (lf 11476983971)) (node (lf 5436416071) (lf 981896875395989580) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 140751448006736) (lf 909355) (lf 909355)) (node (lf 3457357) (lf 120958627856440) (lf 3457357) (lf 3457357)))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (node (lf 8707709976289488437388) (lf 8043708252224643252268) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 138546787582036) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 1153018271562596372) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 1144026464464650316) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424645268) (lf 9371873829932193398836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526963769429) (lf 1135032458745413732) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089087) (lf 990906277566218266) (lf 2089087) (lf 2089087))) (node (node (lf 14563877015) (lf 8053981189) (lf 14563877015) (lf 14563877015)) (node (lf 21475344440) (lf 9298122885732774887482) (lf 21475344440) (lf 21475344440)) (node (lf 134705812644037) (lf 140752723410980) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211559) (lf 891803991993270310) (lf 3211559) (lf 3211559))) (node (node (lf 125906229502117) (lf 1135020364117164060) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564335817) (lf 963883575726997582) (lf 14564335817) (lf 14564335817)) (node (lf 2056395) (lf 120957017620492) (lf 2056395) (lf 2056395)) (node (lf 3178841) (lf 140751448539216) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1646727) (lf 139647037456412) (lf 1646727) (lf 1646727)) (node (lf 401425) (lf 8412679162496524402732) (lf 401425) (lf 401425)) (node (lf 114912656949392) (lf 9298185951520720978006) (lf 114912656949392) (lf 114912656949392)) (node (lf 16443547829) (lf 990910675210141716) (lf 16443547829) (lf 16443547829))) (node (node (lf 1812127763) (lf 8926462036) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974287270054) (lf 9371927873127721943092) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 12765696388194831515674) (lf 792710508485935116) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249059068) (lf 972874287273410608) (lf 17249059068) (lf 17249059068))) (node (node (lf 14698111123) (lf 927836086473162780) (lf 14698111123) (lf 14698111123)) (node (lf 55531042086981) (lf 1026922977138868282) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777063) (lf 124807187726392) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277113) (lf 7969849220534656024624) (lf 3277113) (lf 3277113))) (node (node (lf 3288670245) (lf 1135024762163740700) (lf 3288670245) (lf 3288670245)) (node (lf 13893198019) (lf 981897975981359182) (lf 13893198019) (lf 13893198019)) (node (lf 15906676909) (lf 990906276626694156) (lf 15906676909) (lf 15906676909)) (node (lf 3490145) (lf 140752253861950) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548875) (lf 3375473) (lf 972891875030270032) (lf 548875)) (node (lf 483371) (lf 126451891093532) (lf 483371) (lf 483371)) (node (lf 8117504253868195217548) (lf 981902372551442516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722695729) (lf 7231979438893234110478) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11476770955) (lf 98964972765236) (lf 11476770955) (lf 11476770955)) (node (lf 1532083) (lf 1035922479812231212) (lf 1532083) (lf 1532083)) (node (lf 52232775721031) (lf 1035947768579670106) (lf 52232775721031) (lf 52232775721031)) (node (lf 13872496542763149099064) (lf 1153029266813255702) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 810731505810817156) (lf 119855693889626) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124557991190806554) (lf 918836585008037946) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825498701911) (lf 124805308432410) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260685) (lf 120959567921222) (lf 3260685) (lf 3260685))) (node (node (lf 12819030159) (lf 1144013269854748700) (lf 12819030159) (lf 12819030159)) (node (lf 127007486189767) (lf 112156629172300) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608659657) (lf 1022425980218163268) (lf 128108608659657) (lf 128108608659657)) (node (lf 3227973) (lf 1153049059767681072) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511141) (lf 837764095133827116) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858300559) (lf 138546787385428) (lf 114912858300559) (lf 114912858300559)) (node (lf 679987) (lf 990876590349172756) (lf 679987) (lf 679987))) (node (node (lf 7527046280383705464964) (lf 102263507845178) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973625493) (lf 7600977391653600460852) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270019068102) (lf 1144040757645852768) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 141304224719069) (lf 7010555466210603302938) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429642899) (lf 125353252028516) (lf 14429642899) (lf 14429642899)) (node (lf 138551150149804) (lf 102261024522298) (lf 138551150149804) (lf 138551150149804)) (node (lf 811043) (lf 15235022942) (lf 811043) (lf 811043)) (node (lf 3162395) (lf 990888686051000356) (lf 3162395) (lf 3162395))) (node (node (lf 55528894308389) (lf 1035940071326973980) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973286981) (lf 1026932871938179148) (lf 5973286981) (lf 5973286981)) (node (lf 614443) (lf 127558584336488) (lf 614443) (lf 614443)) (node (lf 3244369) (lf 972881985733853246) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1630343) (lf 3506559) (lf 1630343) (lf 1630343)) (node (lf 3288653839) (lf 927836088755142700) (lf 3288653839) (lf 3288653839)) (node (lf 62128917192783) (lf 8412697199984778100822) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389599349) (lf 1153022669609173012) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805715087) (lf 1035941173053407310) (lf 10805715087) (lf 10805715087)) (node (lf 12819308695) (lf 98963563380788) (lf 12819308695) (lf 12819308695)) (node (lf 103972048137830297584074776) (lf 1135033558256975974) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 14093884496544365527102) (lf 972862188216320026) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12416458905) (lf 138547391594608) (lf 12416458905) (lf 12416458905)) (node (lf 4765294659) (lf 8486484160886587736122) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 124807187660848) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391789) (lf 8560118009296671146032) (lf 3391789) (lf 3391789))) (node (node (lf 8412526040113556504708) (lf 6443139100) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 113257214541902) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 990888684440387596) (lf 7584194661) (lf 7584194661)) (node (lf 3359067) (lf 17181671612) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1646725) (lf 963864887183458348) (lf 1646725) (lf 1646725)) (node (lf 7583703057) (lf 9371909854331165917228) (lf 7583703057) (lf 7583703057)) (node (lf 6107619411) (lf 9371981935014948159574) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 140752253517844) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 117654187327493) (lf 12013707411) (lf 12013707411)) (node (lf 1107989973884518550) (lf 98964100350004) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1126020867820241098) (lf 124809334849548) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3195139) (lf 103366442352696) (lf 3195139) (lf 3195139))) (node (node (lf 120409073868939) (lf 94564442800156) (lf 120409073868939) (lf 120409073868939)) (node (lf 97926681115943860034904068) (lf 1035930176393625658) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143297191) (lf 140752723574840) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391803) (lf 1153025970023153712) (lf 3391803) (lf 3391803))) (node (node (lf 7046832169) (lf 1035947767908483100) (lf 7046832169) (lf 7046832169)) (node (lf 14698504331) (lf 1035941170838765646) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 120955675066380) (lf 1957999) (lf 1957999)) (node (lf 3391845) (lf 891820484667686980) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 140752254009424) (lf 1138821)) (node (lf 12550758563) (lf 139646433361948) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898083468) (lf 1144031961552699476) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488510795824) (lf 7674728318260832927758) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11476885643) (lf 1135006071070359604) (lf 11476885643) (lf 11476885643)) (node (lf 12550824083) (lf 1135001672419770412) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 1135026961187209306) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007675) (lf 972859989193064470) (lf 1007675) (lf 1007675))) (node (node (lf 98966248267908) (lf 7516979205) (lf 98966248267908) (lf 98966248267908)) (node (lf 9224227824150620029082) (lf 9371864826031473524794) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451407) (lf 124805576917028) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260687) (lf 140751448309840) (lf 3260687) (lf 3260687))) (node (node (lf 104464343285902) (lf 963872580610506780) (lf 104464343285902) (lf 104464343285902)) (node (lf 127008023109831) (lf 1135019264605585484) (lf 127008023109831) (lf 127008023109831)) (node (lf 1049465172316979368) (lf 124807723860036) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3162439) (lf 103366441812024) (lf 3162439) (lf 3162439)))) (node (node (node (lf 565253) (lf 3375485) (lf 565253) (lf 565253)) (node (lf 130304812916909) (lf 7600977387255553949740) (lf 130304812916909) (lf 130304812916909)) (node (lf 113813078204559) (lf 125352379449428) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007251) (lf 120957017686036) (lf 2007251) (lf 2007251))) (node (node (lf 9961593089371192508422) (lf 927853682350473292) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 134702859460773) (lf 918833286473154612) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108004270018969750) (lf 138546787582048) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141304224522429) (lf 1153022670011826202) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3825410071) (lf 1144039658134208519) (lf 3825410071) (lf 3825410071)) (node (lf 1040447) (lf 102262635135034) (lf 1040447) (lf 1040447)) (node (lf 1859747) (lf 1022418281489170468) (lf 1859747) (lf 1859747)) (node (lf 3490077) (lf 7674701308757696561188) (lf 3490077) (lf 3490077))) (node (node (lf 88255274414891845003001860) (lf 113255335444508) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047159881) (lf 1144026463994642508) (lf 7047159881) (lf 7047159881)) (node (lf 2056429) (lf 7010402336126691033100) (lf 2056429) (lf 2056429)) (node (lf 3391829) (lf 140750240579646) (lf 3391829) (lf 3391829)))) (node (node (node (lf 335889) (lf 8926265372) (lf 335889) (lf 335889)) (node (lf 11142328850567661961254) (lf 94564443127852) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 101553901283135817486237712) (lf 9298140915524447191126) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389566565) (lf 120958896734228) (lf 8389566565) (lf 8389566565))) (node (node (lf 11879456909) (lf 1144027564110495822) (lf 11879456909) (lf 11879456909)) (node (lf 16577405079) (lf 963869282746941492) (lf 16577405079) (lf 16577405079)) (node (lf 119311374549144) (lf 9372081023002843512934) (lf 119311374549144) (lf 119311374549144)) (node (lf 1153061709118619886) (lf 120957286219812) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 50029725442067) (lf 138547391594616) (lf 50029725442067) (lf 50029725442067)) (node (lf 13624713411) (lf 9371927876426256826426) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 936845486160740400) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359023) (lf 891816092124102704) (lf 3359023) (lf 3359023))) (node (node (lf 15503532199) (lf 8053751836) (lf 15503532199) (lf 15503532199)) (node (lf 5167996939) (lf 8043744299713359953998) (lf 5167996939) (lf 5167996939)) (node (lf 8389501029) (lf 855787292689154060) (lf 8389501029) (lf 8389501029)) (node (lf 3490139) (lf 1153029269497610302) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1384601) (lf 1026915282100977708) (lf 1384601) (lf 1384601)) (node (lf 11879678096) (lf 981879284820557868) (lf 11879678096) (lf 11879678096)) (node (lf 14698569923) (lf 1135024762164019286) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 828750302433181718) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161207443) (lf 117656670568534) (lf 14161207443) (lf 14161207443)) (node (lf 8120639529) (lf 1026919678603984948) (lf 8120639529) (lf 8120639529)) (node (lf 1126020317460381850) (lf 1022424877082640398) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3514795) (lf 104466222415934) (lf 3514795) (lf 3514795))) (node (node (lf 156132597514252) (lf 837768490630152220) (lf 156132597514252) (lf 156132597514252)) (node (lf 8412634141899923931268) (lf 102262635364410) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 108864268427334) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522875) (lf 1153030368069730352) (lf 3522875) (lf 3522875))) (node (node (lf 12416524455) (lf 125351037239324) (lf 12416524455) (lf 12416524455)) (node (lf 12249124497688531386436) (lf 1144027563506270286) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 925807) (lf 747685508603494414) (lf 925807) (lf 925807)) (node (lf 3539301) (lf 8560262135479863541828) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1138823) (lf 3391859) (lf 120960775340120) (lf 1138823)) (node (lf 11068532859376786292772) (lf 8043591158634331406380) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535523106831) (lf 119854284357716) (lf 44535523106831) (lf 44535523106831)) (node (lf 958563) (lf 990906276760911886) (lf 958563) (lf 958563))) (node (node (lf 24740957921293) (lf 102263507550266) (lf 24740957921293) (lf 24740957921293)) (node (lf 11363716797751741530148) (lf 7600896326860307644468) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 103367511432038389123694614) (lf 9372081016405773746266) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056379) (lf 1153049058022850582) (lf 2056379) (lf 2056379))) (node (node (lf 1252047977019793414) (lf 8926462048) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 103916399665325) (lf 8412643141396086767674) (lf 103916399665325) (lf 103916399665325)) (node (lf 1585320401457315920) (lf 12617777251) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277077) (lf 14765260894) (lf 3277077) (lf 3277077))) (node (node (lf 2885984291) (lf 102262098051100) (lf 2885984291) (lf 2885984291)) (node (lf 8486466157489772093574) (lf 963882477960216652) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 893003) (lf 120960238510160) (lf 893003) (lf 893003)) (node (lf 3342663) (lf 990906279579484216) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1613957) (lf 3473789) (lf 1613957) (lf 1613957)) (node (lf 8707709976289488486564) (lf 918828888426643500) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781587041621250719886) (lf 126451891093588) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023603) (lf 846773496901402644) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 112159112429644) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759972) (lf 8043708256622689763380) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426882133) (lf 9298194966416557129828) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445872513900345131196) (lf 990896381961420826) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5973155865) (lf 126451891093509) (lf 5973155865) (lf 5973155865)) (node (lf 17114325179) (lf 963872581281824826) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280644) (lf 936838889090973732) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227941) (lf 8560081975002093977638) (lf 3227941) (lf 3227941))) (node (node (lf 125905692565667) (lf 1026933971449659420) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012103) (lf 112158240014412) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 6051198665889813790732) (lf 1958091) (lf 1958091)) (node (lf 3539285) (lf 140750777450566) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79791760605869320014184452) (lf 9060679708) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1450033) (lf 1135001672419541036) (lf 1450033) (lf 1450033)) (node (lf 941365585509941392) (lf 117655798022230) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852564533) (lf 990899680093700116) (lf 7852564533) (lf 7852564533))) (node (node (lf 14027202705) (lf 125353386082388) (lf 14027202705) (lf 14027202705)) (node (lf 12819161239) (lf 9371909858729212428340) (lf 12819161239) (lf 12819161239)) (node (lf 52232909840411) (lf 1144052852273938552) (lf 52232909840411) (lf 52232909840411)) (node (lf 1148555360443678910) (lf 140748629737510) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 50031738707987) (lf 1144052852743716988) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161633475) (lf 102262635233338) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 140749300326448) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391797) (lf 103365904941104) (lf 3391797) (lf 3391797))) (node (node (lf 2751782949) (lf 117654187327516) (lf 2751782949) (lf 2751782949)) (node (lf 13893214411) (lf 963883578008715342) (lf 13893214411) (lf 13893214411)) (node (lf 8389500973) (lf 990896381021896716) (lf 8389500973) (lf 8389500973)) (node (lf 3375457) (lf 990910678028714046) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1138699) (lf 1135001673023848492) (lf 1138699) (lf 1138699)) (node (lf 3959857203) (lf 94566053838892) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 119854284406874) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023655) (lf 1153011674626949142) (lf 2023655) (lf 2023655))) (node (node (lf 1220629) (lf 1135024762902249558) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 9371981916323250487348) (lf 12416622745) (lf 12416622745)) (node (lf 16913244378) (lf 124807187431444) (lf 16913244378) (lf 16913244378)) (node (lf 3211529) (lf 12617777246) (lf 3211529) (lf 3211529))) (node (node (lf 10805797007) (lf 963869282075574300) (lf 10805797007) (lf 10805797007)) (node (lf 1630279) (lf 9372080998813587701818) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 15235514556) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440961) (lf 1153035865627951152) (lf 3440961) (lf 3440961))) (node (node (lf 15637749925) (lf 138546787385372) (lf 15637749925) (lf 15637749925)) (node (lf 121509793849485) (lf 1035941172046774350) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735119) (lf 7674584203072756809742) (lf 8523735119) (lf 8523735119)) (node (lf 3211625) (lf 936857580453101638) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 155655) (lf 3457387) (lf 140750776680518) (lf 155655)) (node (lf 368683) (lf 1135032458745249820) (lf 368683) (lf 368683)) (node (lf 121509793800333) (lf 1135020364117508174) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718415) (lf 1153018271159943182) (lf 17114718415) (lf 17114718415))) (node (node (lf 5033385995) (lf 98964972666932) (lf 5033385995) (lf 5033385995)) (node (lf 12550840499) (lf 1026915281094344748) (lf 12550840499) (lf 12550840499)) (node (lf 12544308434414017740820) (lf 1026940569324912730) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13872496543863466164312) (lf 1153022669743390742) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 83418980732527781374738436) (lf 1026940570734198874) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11585104751532957909018) (lf 918836584202731578) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690034767) (lf 124805308399638) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178765) (lf 140750240350270) (lf 3178765) (lf 3178765))) (node (node (lf 10403111055) (lf 98963563118620) (lf 10403111055) (lf 10403111055)) (node (lf 98531217821732469624815622) (lf 927853681478058060) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738601) (lf 17181925564) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490115) (lf 1044956071641022512) (lf 3490115) (lf 3490115)))) (node (node (node (lf 1335443) (lf 3408249) (lf 140753059414120) (lf 1335443)) (node (lf 103915460059301) (lf 837764094328520748) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929465358) (lf 126450683084884) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974899) (lf 140747018584078) (lf 974899) (lf 974899))) (node (node (lf 112711552835723) (lf 1035930177937129530) (lf 112711552835723) (lf 112711552835723)) (node (lf 103916265447589) (lf 8486340042399976734772) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 1144039658134208608) (lf 135804250415255) (lf 135804250415255)) (node (lf 208915598884972) (lf 990882088310046746) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 14429659287) (lf 139647037456480) (lf 14429659287) (lf 14429659287)) (node (lf 138551150198964) (lf 9371873833230728282170) (lf 138551150198964) (lf 138551150198964)) (node (lf 827491) (lf 124809066578008) (lf 827491) (lf 827491)) (node (lf 3277079) (lf 1153012775078117412) (lf 3277079) (lf 3277079))) (node (node (lf 8338730055520019054755) (lf 963882476215304220) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286983) (lf 8486484170782192386124) (lf 5973286983) (lf 5973286983)) (node (lf 811083) (lf 124809335472216) (lf 811083) (lf 811083)) (node (lf 3490125) (lf 140752253812792) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1171591) (lf 3408255) (lf 1171591) (lf 1171591)) (node (lf 4228259883) (lf 927836087681400876) (lf 4228259883) (lf 4228259883)) (node (lf 53331750412365) (lf 139646433427540) (lf 53331750412365) (lf 53331750412365)) (node (lf 1728691) (lf 846777894947979284) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 963883579015348302) (lf 5435957261) (lf 5435957261)) (node (lf 12819308723) (lf 963869282075836468) (lf 12819308723) (lf 12819308723)) (node (lf 66526963769417) (lf 1144039658134372452) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902529118) (lf 936833391197290522) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805780629) (lf 8926462064) (lf 10805780629) (lf 10805780629)) (node (lf 21475344432) (lf 9371909862027747311674) (lf 21475344432) (lf 21475344432)) (node (lf 134705812644005) (lf 103365233893414) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309863) (lf 846777896827027504) (lf 3309863) (lf 3309863))) (node (node (lf 6641602578041397330052) (lf 1144027563506122780) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638077641) (lf 981897974504915022) (lf 15638077641) (lf 15638077641)) (node (lf 1663147) (lf 140748226920460) (lf 1663147) (lf 1663147)) (node (lf 3211609) (lf 120960776110168) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1187973) (lf 810742499852582956) (lf 1187973) (lf 1187973)) (node (lf 925745) (lf 963864885774172204) (lf 925745) (lf 925745)) (node (lf 1728595) (lf 9371972927815693402198) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 972858889681436692) (lf 2023543) (lf 2023543))) (node (node (lf 3422773267) (lf 138547525812308) (lf 3422773267) (lf 3422773267)) (node (lf 1107989974287270038) (lf 1026919677798645812) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 104576584825607806998102042) (lf 103363489062924) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105598) (lf 120958091526192) (lf 2105598) (lf 2105598))) (node (node (lf 12550627467) (lf 94563637493788) (lf 12550627467) (lf 12550627467)) (node (lf 97926090784102505085681668) (lf 1026922977675739194) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288199) (lf 1022424879901212728) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309881) (lf 990896383437815856) (lf 3309881) (lf 3309881))) (node (node (lf 3825541157) (lf 1144031961552699420) (lf 3825541157) (lf 3825541157)) (node (lf 14698537163) (lf 981897976518230094) (lf 14698537163) (lf 14698537163)) (node (lf 16980484301) (lf 1153035863212032012) (lf 16980484301) (lf 16980484301)) (node (lf 3514795) (lf 140750239809598) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3408241) (lf 8560262142076933308496) (lf 286739)) (node (lf 11611234467) (lf 1144040757645852700) (lf 11611234467) (lf 11611234467)) (node (lf 8707800064226900869260) (lf 117654187327572) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454063665) (lf 7674701296663068655630) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624254603) (lf 1026919680013271092) (lf 13624254603) (lf 13624254603)) (node (lf 1466531) (lf 1035922480349102124) (lf 1466531) (lf 1466531)) (node (lf 65427317923927) (lf 1035947769116541018) (lf 65427317923927) (lf 65427317923927)) (node (lf 1024123) (lf 891795195900248086) (lf 1024123) (lf 1024123))) (node (node (lf 83572884127876) (lf 1144034161046044762) (lf 83572884127876) (lf 83572884127876)) (node (lf 105016045559963) (lf 8486421110491804434490) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701903) (lf 103364428587034) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162383) (lf 108862389338182) (lf 3162383) (lf 3162383))) (node (node (lf 87971266216078) (lf 918836583665713180) (lf 87971266216078) (lf 87971266216078)) (node (lf 118211393151171) (lf 1026932871938080844) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108541542600) (lf 1022431477776384068) (lf 128108541542600) (lf 128108541542600)) (node (lf 3260741) (lf 936852088934760504) (lf 3260741) (lf 3260741)))) (node (node (node (lf 106501) (lf 3506553) (lf 106501) (lf 106501)) (node (lf 97318390243469) (lf 8412553061706957799468) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967751) (lf 139646433230932) (lf 131405666967751) (lf 131405666967751)) (node (lf 111830139851395718072385586) (lf 828750302298963988) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 918828891447050372) (lf 1135009369605242938) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025317) (lf 918833285667848244) (lf 134702591025317) (lf 134702591025317)) (node (lf 972895731106496662) (lf 8053981280) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141304224719037) (lf 990888685379911706) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1761431) (lf 1135032459349426276) (lf 1761431) (lf 1761431)) (node (lf 1564735) (lf 1026922976333430842) (lf 1564735) (lf 1564735)) (node (lf 1876195) (lf 127558583844968) (lf 1876195) (lf 1876195)) (node (lf 3195163) (lf 8560081973902582349860) (lf 3195163) (lf 3195163))) (node (node (lf 55528894341157) (lf 112157702848540) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028805) (lf 112157703012428) (lf 7047028805) (lf 7047028805)) (node (lf 109412288176133264657432618) (lf 17181728988) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3260753) (lf 120959031279678) (lf 3260753) (lf 3260753)))) (node (node (node (lf 204807) (lf 3539327) (lf 204807) (lf 204807)) (node (lf 4228259855) (lf 9371873825534146887724) (lf 4228259855) (lf 4228259855)) (node (lf 62127843418185) (lf 8486484176279750525014) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121131109) (lf 855787293226024980) (lf 8121131109) (lf 8121131109))) (node (node (lf 11879456911) (lf 113258624057422) (lf 11879456911) (lf 11879456911)) (node (lf 16577454265) (lf 98964100251700) (lf 16577454265) (lf 16577454265)) (node (lf 14564376776) (lf 1144040757645934694) (lf 14564376776) (lf 14564376776)) (node (lf 115457101795695841518534718) (lf 1153040262198132762) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14563942553) (lf 138547525812336) (lf 14563942553) (lf 14563942553)) (node (lf 5033730115) (lf 981886980865081402) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041039229092) (lf 138001327194160) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440941) (lf 1153022671488221232) (lf 3440941) (lf 3440941))) (node (node (lf 1368103) (lf 125351037141020) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 113257751412814) (lf 5302231115) (lf 5302231115)) (node (lf 8389533805) (lf 1153018271025725452) (lf 8389533805) (lf 8389533805)) (node (lf 3391835) (lf 17181409374) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1253521) (lf 963864887317676076) (lf 1253521) (lf 1253521)) (node (lf 97318323159184) (lf 981879283209945132) (lf 97318323159184) (lf 97318323159184)) (node (lf 14698602707) (lf 117655798153302) (lf 14698602707) (lf 14698602707)) (node (lf 8523800679) (lf 140747421237268) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 117654187327495) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 1135006070466150452) (lf 1515577) (lf 1515577)) (node (lf 1126020867820241050) (lf 140752723214348) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3260675) (lf 972878685319921720) (lf 3260675) (lf 3260675))) (node (node (lf 981886983751221386) (lf 94565516541980) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 125907571876035) (lf 1035930176930496570) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870068535266394310) (lf 104466221916222) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440955) (lf 990899681972748336) (lf 3440955) (lf 3440955))) (node (node (lf 7046897705) (lf 119854284357660) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 113257214640206) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 140746884366348) (lf 7584211047) (lf 7584211047)) (node (lf 3424613) (lf 7969930296323065118788) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 1044949469739335760) (lf 1204357)) (node (lf 12550758539) (lf 138546787581980) (lf 12550758539) (lf 12550758539)) (node (lf 1695823) (lf 119853210615892) (lf 1695823) (lf 1695823)) (node (lf 13577312605488242360368) (lf 882783598598979598) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 13624369291) (lf 1144013270325116980) (lf 13624369291) (lf 13624369291)) (node (lf 1482805) (lf 1144008871808729132) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 1144034160576168026) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072827) (lf 120956346155030) (lf 2072827) (lf 2072827))) (node (node (lf 1237015) (lf 8926396512) (lf 1237015) (lf 1237015)) (node (lf 9224227824150619963546) (lf 927843783457488954) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364418639) (lf 124805711134758) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326223) (lf 120960775880792) (lf 3326223) (lf 3326223))) (node (node (lf 104463940632718) (lf 981886979388424220) (lf 104463940632718) (lf 104463940632718)) (node (lf 7896134315035445444742) (lf 1144026463994544204) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108541313192) (lf 1044959921273897028) (lf 128108541313192) (lf 128108541313192)) (node (lf 3211591) (lf 140750106329144) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1155205) (lf 3391869) (lf 1155205) (lf 1155205)) (node (lf 103915460010125) (lf 918828887621337132) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532684431) (lf 1135032458745249876) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007219) (lf 140748226986004) (lf 2007219) (lf 2007219))) (node (node (lf 13892722831) (lf 112156629106693) (lf 13892722831) (lf 13892722831)) (node (lf 134702859460757) (lf 918833287546896436) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108003719927611542) (lf 139646433427552) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664395965) (lf 972880883940524058) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5972893719) (lf 1144039658738401380) (lf 5972893719) (lf 5972893719)) (node (lf 8523341883) (lf 1135009369000935482) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 103365099675684) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 1153025969217847332) (lf 3522845) (lf 3522845))) (node (node (lf 88255274414894044227608580) (lf 963883575726948380) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13490512069) (lf 1026932873280389196) (lf 13490512069) (lf 13490512069)) (node (lf 1941707) (lf 7305550241306580729868) (lf 1941707) (lf 1941707)) (node (lf 3424597) (lf 972885284268736580) (lf 3424597) (lf 3424597)))) (node (node (node (lf 335897) (lf 9060483100) (lf 335897) (lf 335897)) (node (lf 11142328842870677880846) (lf 1026915279752036396) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 101553901350691461298454544) (lf 9371927891819419615318) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8389566549) (lf 140750106034196) (lf 8389566549) (lf 8389566549))) (node (node (lf 14026940557) (lf 117656804573268) (lf 14026940557) (lf 14026940557)) (node (lf 12819259559) (lf 963869283820683316) (lf 12819259559) (lf 12819259559)) (node (lf 119311374549144) (lf 138546787582064) (lf 119311374549144) (lf 119311374549144)) (node (lf 9445881521099734106302) (lf 140748495519780) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 32437539397643) (lf 139646903238776) (lf 32437539397643) (lf 32437539397643)) (node (lf 14161584323) (lf 1026922976333529146) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 120958091026480) (lf 1892455) (lf 1892455)) (node (lf 3408175) (lf 936852088397889584) (lf 3408175) (lf 3408175))) (node (node (lf 15503515811) (lf 138546787287068) (lf 15503515811) (lf 15503515811)) (node (lf 6107553867) (lf 963883576398102606) (lf 6107553867) (lf 6107553867)) (node (lf 7315693645) (lf 972880883000999948) (lf 7315693645) (lf 7315693645)) (node (lf 3539291) (lf 7969930293024530235454) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1646745) (lf 1035922481221517356) (lf 1646745) (lf 1646745)) (node (lf 11879645328) (lf 9371927868729675431980) (lf 11879645328) (lf 11879645328)) (node (lf 14698569875) (lf 1144031961552978006) (lf 14698569875) (lf 14698569875)) (node (lf 17114783959) (lf 120957017702422) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013756563) (lf 117656804786262) (lf 12013756563) (lf 12013756563)) (node (lf 8120639513) (lf 1026919679140855860) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766861) (lf 936826794463068174) (lf 139103053766861) (lf 139103053766861)) (node (lf 3547567) (lf 114361827065936) (lf 3547567) (lf 3547567))) (node (node (lf 1279038238836817932) (lf 918833285130780700) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1026930679425286276) (lf 1135009369001164858) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 114361826566224) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 7969930285327948841008) (lf 3350935) (lf 3350935))) (node (node (lf 15637749927) (lf 126450683084828) (lf 15637749927) (lf 15637749927)) (node (lf 12249124497688531386380) (lf 9298185947122674466894) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735143) (lf 792721504877281294) (lf 8523735143) (lf 8523735143)) (node (lf 3359079) (lf 140752253911108) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 140752254074968) (lf 1204359)) (node (lf 11068532859376786292748) (lf 810742497369554988) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 61029271347279) (lf 119854821228628) (lf 61029271347279) (lf 61029271347279)) (node (lf 958547) (lf 1153035863346249742) (lf 958547) (lf 958547))) (node (node (lf 42334217805837) (lf 963872583764852794) (lf 42334217805837) (lf 42334217805837)) (node (lf 11363716797751741530132) (lf 837768492375031860) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 119311441748167) (lf 1035953265466703968) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 103364831690778) (lf 2072701) (lf 2072701))) (node (node (lf 1252047976952643590) (lf 9060679776) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 139100906021045) (lf 8486430117691059191866) (lf 139100906021045) (lf 139100906021045)) (node (lf 193520556818520) (lf 15235252384) (lf 193520556818520) (lf 193520556818520)) (node (lf 3326229) (lf 127558114082920) (lf 3326229) (lf 3326229))) (node (node (lf 11208532131) (lf 102262634922012) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 963882478497087564) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 892971) (lf 124809335406672) (lf 892971) (lf 892971)) (node (lf 3375437) (lf 936849883871707192) (lf 3375437) (lf 3375437)))) (node (node (node (lf 122887) (lf 3506557) (lf 122887) (lf 122887)) (node (lf 8707655931444491223180) (lf 918828889500385324) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071971074416656526) (lf 8053981268) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2056419) (lf 7010555462912068419604) (lf 2056419) (lf 2056419))) (node (node (lf 1140973581) (lf 112159112495180) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424759956) (lf 927840485727911988) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106603545) (lf 9371981942711529554020) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445872513900345000124) (lf 1153025968546758682) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10268893333) (lf 126452763656294) (lf 10268893333) (lf 10268893333)) (node (lf 2089151) (lf 8486466146488078221370) (lf 2089151) (lf 2089151)) (node (lf 107598678076773038304280612) (lf 936838890701586468) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260709) (lf 1153018272770555942) (lf 3260709) (lf 3260709))) (node (node (lf 125906229436579) (lf 1035941170838618140) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399365) (lf 1135019264605814860) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 990873291277369356) (lf 1958059) (lf 1958059)) (node (lf 3359063) (lf 972891881338503248) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1187975) (lf 138547391594524) (lf 1187975) (lf 1187975)) (node (lf 401453) (lf 1144008871808499756) (lf 401453) (lf 401453)) (node (lf 941365585509941392) (lf 1135024762163822678) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852433461) (lf 1153029266679037972) (lf 7852433461) (lf 7852433461))) (node (node (lf 1204243) (lf 126450682986501) (lf 1204243) (lf 1204243)) (node (lf 16577454231) (lf 981883681256456244) (lf 16577454231) (lf 16577454231)) (node (lf 12765696389844703002698) (lf 16845865059) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17249059068) (lf 103365905481776) (lf 17249059068) (lf 17249059068))) (node (node (lf 10404224881745549475850) (lf 1144052852877934716) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 8338874188302428700867) (lf 1135009369001033786) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 140752723509296) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424565) (lf 1044938479454978096) (lf 3424565) (lf 3424565))) (node (node (lf 3288670247) (lf 1035945568885194780) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 9371909873022863589454) (lf 13758980291) (lf 13758980291)) (node (lf 7315497005) (lf 855760901323079692) (lf 7315497005) (lf 7315497005)) (node (lf 3408225) (lf 972881979425620030) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1006739467) (lf 1135001673158066220) (lf 1006739467) (lf 1006739467)) (node (lf 3557187619) (lf 1135001672419639340) (lf 3557187619) (lf 3557187619)) (node (lf 12544308436063486623812) (lf 119854821277786) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023639) (lf 1153012774138593302) (lf 2023639) (lf 2023639))) (node (node (lf 46732801122323) (lf 1144031962022789206) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716906541208) (lf 98964100481076) (lf 101716906541208) (lf 101716906541208)) (node (lf 138553297944780) (lf 1022424877485293588) (lf 138553297944780) (lf 138553297944780)) (node (lf 3227913) (lf 17181409440) (lf 3227913) (lf 3227913))) (node (node (lf 12819112091) (lf 981883680853491740) (lf 12819112091) (lf 12819112091)) (node (lf 47834057990211) (lf 927853679062138956) (lf 47834057990211) (lf 47834057990211)) (node (lf 62129454243913) (lf 12617277534) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473729) (lf 990910677089189936) (lf 3473729) (lf 3473729))) (node (node (lf 12416589993) (lf 139646433230876) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301381) (lf 9298194954321929224270) (lf 121510062301381) (lf 121510062301381)) (node (lf 1040495) (lf 1153012773601722382) (lf 1040495) (lf 1040495)) (node (lf 3309929) (lf 1153035867104346182) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155659) (lf 3539307) (lf 1153049061244076102) (lf 155659)) (node (lf 3020251171) (lf 1144039658134208540) (lf 3020251171) (lf 3020251171)) (node (lf 130306960629901) (lf 1144027563506466894) (lf 130306960629901) (lf 130306960629901)) (node (lf 139654017630414) (lf 1153022669206519822) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 9597722763) (lf 963869285229969460) (lf 9597722763) (lf 9597722763)) (node (lf 12148170915) (lf 9298185928430976794668) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486509076) (lf 9298185953719744233562) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 13872496543863466164280) (lf 103364160110614) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 83418980840614172431630340) (lf 119855693824090) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104751532957843482) (lf 7896125300132025040954) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825498701915) (lf 103364160151574) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 120959433703492) (lf 3195149) (lf 3195149))) (node (node (lf 12819062935) (lf 98964099989532) (lf 12819062935) (lf 12819062935)) (node (lf 98531217821735768226848774) (lf 9371873843126332932172) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108807456308923179341512744) (lf 1022424880303865918) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178821) (lf 140752253747248) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597587) (lf 3424633) (lf 140753058463838) (lf 1597587)) (node (lf 95119232770189) (lf 7896044227642150830124) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644899552838074382) (lf 7516979284) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 811091) (lf 720658413683654676) (lf 811091) (lf 811091))) (node (node (lf 774698310208405636) (lf 102263507779642) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103916265447573) (lf 837768494254080052) (lf 103916265447573) (lf 103916265447573)) (node (lf 118211661586583) (lf 126451354222688) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436586065756268) (lf 990883187821690906) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1237139) (lf 125353251962980) (lf 1237139) (lf 1237139)) (node (lf 138551150198956) (lf 963872580610719802) (lf 138551150198956) (lf 138551150198956)) (node (lf 843875) (lf 15235514528) (lf 843875) (lf 843875)) (node (lf 3293463) (lf 6789194542823244169252) (lf 3293463) (lf 3293463))) (node (node (lf 1351717) (lf 981896874993221660) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 981896876469731404) (lf 7047028807) (lf 7047028807)) (node (lf 811051) (lf 140751984681048) (lf 811051) (lf 811051)) (node (lf 3457359) (lf 140749837156408) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1237127) (lf 3441023) (lf 1237127) (lf 1237127)) (node (lf 3288686607) (lf 8412643133699505373228) (lf 3288686607) (lf 3288686607)) (node (lf 62127843434573) (lf 1144052852273938516) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224480056518695862450) (lf 7969822183543728963604) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436219409) (lf 113258623926350) (lf 5436219409) (lf 5436219409)) (node (lf 12416606359) (lf 981883680853753908) (lf 12416606359) (lf 12416606359)) (node (lf 103971162662587912732344344) (lf 9372081021903331885156) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14093884496544902529086) (lf 1153035864151556122) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416393365) (lf 8053981191) (lf 12416393365) (lf 12416393365)) (node (lf 21475295280) (lf 981886979791339578) (lf 21475295280) (lf 21475295280)) (node (lf 128108474179749) (lf 1022424878693253158) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326247) (lf 7674674293757002055728) (lf 3326247) (lf 3326247))) (node (node (lf 8412490009117514285188) (lf 117653516222492) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638143177) (lf 113256140800078) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023323630321834) (lf 7231862344203410636812) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3277145) (lf 118759873036376) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1253509) (lf 837764097616855084) (lf 1253509) (lf 1253509)) (node (lf 7583703085) (lf 963864886311043116) (lf 7583703085) (lf 7583703085)) (node (lf 5839167571) (lf 1035945569556414550) (lf 5839167571) (lf 5839167571)) (node (lf 8523817079) (lf 1153040261795479572) (lf 8523817079) (lf 8523817079))) (node (node (lf 10134659219) (lf 139646903238740) (lf 10134659219) (lf 10134659219)) (node (lf 1107986675349635222) (lf 1035926877187604532) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 121510733439131) (lf 124807187365900) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105596) (lf 96767761432624) (lf 2105596) (lf 2105596))) (node (node (lf 14698111115) (lf 963864884028997660) (lf 14698111115) (lf 14698111115)) (node (lf 97926681079912863791333380) (lf 9298185936127558189114) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288167) (lf 124809335210040) (lf 135805324288167) (lf 135805324288167)) (node (lf 3326265) (lf 855780692532379696) (lf 3326265) (lf 3326265))) (node (node (lf 7046766629) (lf 119853210615836) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 9298140911126400680014) (lf 13893197963) (lf 13893197963)) (node (lf 16980484269) (lf 990910674673270796) (lf 16980484269) (lf 16980484269)) (node (lf 3539297) (lf 1153049060707205182) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548899) (lf 3441009) (lf 1153040265822011472) (lf 548899)) (node (lf 12550774955) (lf 8053981212) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132620) (lf 117655261069396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510992464) (lf 1153025967741452302) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403045515) (lf 98964972896308) (lf 10403045515) (lf 10403045515)) (node (lf 1466515) (lf 9371981911925203976236) (lf 1466515) (lf 1466515)) (node (lf 52232775720983) (lf 9298194960918998990938) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040507) (lf 936831192174034966) (lf 1040507) (lf 1040507))) (node (node (lf 810731505810817156) (lf 125353251864672) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916399583387) (lf 918836586081779770) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909938767) (lf 1022424877887946778) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211535) (lf 120960239009872) (lf 3211535) (lf 3211535))) (node (node (lf 104464343318678) (lf 927843783054671900) (lf 104464343318678) (lf 104464343318678)) (node (lf 127007486173379) (lf 112157702914124) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108541542568) (lf 1022435875822960708) (lf 128108541542568) (lf 128108541542568)) (node (lf 3293509) (lf 972880885953790008) (lf 3293509) (lf 3293509)))) (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 130304007577765) (lf 8486340038001930223660) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858267791) (lf 1035953265466703956) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023669) (lf 103364831641620) (lf 2023669) (lf 2023669))) (node (node (lf 918828891648401540) (lf 1144016568860000314) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702591025301) (lf 7896125296833490157620) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108004270019068054) (lf 138546787516512) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141304224653533) (lf 1153018271965249562) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1253401) (lf 1144039658134208517) (lf 1253401) (lf 1253401)) (node (lf 516155) (lf 1035930175722389562) (lf 516155) (lf 516155)) (node (lf 1892579) (lf 17181728928) (lf 1892579) (lf 1892579)) (node (lf 3277083) (lf 1153018272636338212) (lf 3277083) (lf 3277083))) (node (node (lf 88253503491431971867082756) (lf 112158239719452) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973352521) (lf 112158239883340) (lf 5973352521) (lf 5973352521)) (node (lf 1958125) (lf 17181925596) (lf 1958125) (lf 1958125)) (node (lf 3342673) (lf 104466221875262) (lf 3342673) (lf 3342673)))) (node (node (node (lf 204805) (lf 94560953008133) (lf 204805) (lf 204805)) (node (lf 4228210703) (lf 963864884029325356) (lf 4228210703) (lf 4228210703)) (node (lf 62128917192781) (lf 981902374027870294) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121131093) (lf 936852086518841364) (lf 8121131093) (lf 8121131093))) (node (node (lf 14026940559) (lf 113258624122958) (lf 14026940559) (lf 14026940559)) (node (lf 12416508055) (lf 1144013269855010868) (lf 12416508055) (lf 12416508055)) (node (lf 119311374549144) (lf 1135033558257041510) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304358953151) (lf 120956614590490) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14564139161) (lf 139646903238768) (lf 14564139161) (lf 14564139161)) (node (lf 97322144410151951708749891) (lf 981886981401952314) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 8707908163813707907236) (lf 855780692867924016) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457325) (lf 855787295105073200) (lf 3457325) (lf 3457325))) (node (node (lf 10847144904496058220550) (lf 126450682986524) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5167996995) (lf 1135020364117213262) (lf 5167996995) (lf 5167996995)) (node (lf 7584194637) (lf 990893082486964236) (lf 7584194637) (lf 7584194637)) (node (lf 3440987) (lf 140753059151976) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1384593) (lf 94566926254124) (lf 1384593) (lf 1384593)) (node (lf 11879678120) (lf 8412697176895033917484) (lf 11879678120) (lf 11879678120)) (node (lf 14430134467) (lf 1135024762163953750) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 1153049057888632852) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 117656804655190) (lf 10403111059) (lf 10403111059)) (node (lf 8120639541) (lf 1144013269855109172) (lf 8120639541) (lf 8120639541)) (node (lf 1126020867820175514) (lf 124805308334094) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3416479) (lf 120958628397112) (lf 3416479) (lf 3416479))) (node (node (lf 15944730714125) (lf 94566053412892) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311491) (lf 9298194943326812946490) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394278) (lf 107764756799556) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473723) (lf 1153029268558086192) (lf 3473723) (lf 3473723))) (node (node (lf 11342766245) (lf 119854821228572) (lf 11342766245) (lf 11342766245)) (node (lf 44535388921869) (lf 113257751511118) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523751535) (lf 675618015739559950) (lf 8523751535) (lf 8523751535)) (node (lf 3457381) (lf 936856480941473860) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 140751447769168) (lf 1335429)) (node (lf 1417261) (lf 139646433427484) (lf 1417261) (lf 1417261)) (node (lf 44535523139655) (lf 1026940568519524436) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312604388730732592) (lf 990900779202691086) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7453250302387237781643) (lf 918836587491065914) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579221) (lf 1144008871808794668) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215151126) (lf 1135026961187274842) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089211) (lf 140752253534230) (lf 2089211) (lf 2089211))) (node (node (lf 1252013892092182534) (lf 7516979207) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 9224218816401005428890) (lf 7896134307331279798330) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12913288357932668993614) (lf 124806382223408) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3178773) (lf 118757993988184) (lf 3178773) (lf 3178773))) (node (node (lf 10805772432) (lf 102261024309276) (lf 10805772432) (lf 10805772432)) (node (lf 8486430125394151096454) (lf 963882476886474828) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108407095464) (lf 140752723673156) (lf 128108407095464) (lf 128108407095464)) (node (lf 3227975) (lf 1153025970560024632) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1220741) (lf 3416479) (lf 1220741) (lf 1220741)) (node (lf 130304812884133) (lf 7896125292435443646508) (lf 130304812884133) (lf 130304812884133)) (node (lf 1071971074416656582) (lf 1144039658134208596) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2023651) (lf 7231862348601457147924) (lf 2023651) (lf 2023651))) (node (node (lf 13892706443) (lf 112159112298572) (lf 13892706443) (lf 13892706443)) (node (lf 134702322458773) (lf 918833288083767348) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 1144052852273938528) (lf 1777753) (lf 1777753)) (node (lf 139104127525053) (lf 120958896783386) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3825410069) (lf 126452763590758) (lf 3825410069) (lf 3825410069)) (node (lf 1564859) (lf 1144016568389894202) (lf 1564859) (lf 1564859)) (node (lf 59930430971941) (lf 124807187562532) (lf 59930430971941) (lf 59930430971941)) (node (lf 3178789) (lf 6789194543922755797030) (lf 3178789) (lf 3178789))) (node (node (lf 125905424130211) (lf 981897974504865820) (lf 125905424130211) (lf 125905424130211)) (node (lf 14027399367) (lf 9371972922318135263308) (lf 14027399367) (lf 14027399367)) (node (lf 1941675) (lf 639588119208902668) (lf 1941675) (lf 1941675)) (node (lf 3473749) (lf 120959433932868) (lf 3473749) (lf 3473749)))) (node (node (node (lf 598041) (lf 126450682527749) (lf 598041) (lf 598041)) (node (lf 11142328850567661961230) (lf 94565516869676) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 114912858316945) (lf 1026938369496318038) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566517) (lf 990896381558767636) (lf 8389566517) (lf 8389566517))) (node (node (lf 11879587985) (lf 9060483156) (lf 11879587985) (lf 11879587985)) (node (lf 12819259543) (lf 963869284357554228) (lf 12819259543) (lf 12819259543)) (node (lf 14564262040) (lf 139646433427568) (lf 14564262040) (lf 14564262040)) (node (lf 1153061709118619838) (lf 792724804620124198) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 50029725442059) (lf 139646433427463) (lf 50029725442059) (lf 50029725442059)) (node (lf 13624729795) (lf 1035930175722487866) (lf 13624729795) (lf 13624729795)) (node (lf 65428391796839) (lf 124809335144496) (lf 65428391796839) (lf 65428391796839)) (node (lf 3457327) (lf 972880885416919088) (lf 3457327) (lf 3457327))) (node (node (lf 1035920284480454790) (lf 139646433132572) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107521091) (lf 8486466157483194499150) (lf 6107521091) (lf 6107521091)) (node (lf 7315693613) (lf 120958896668684) (lf 7315693613) (lf 7315693613)) (node (lf 3162463) (lf 936853182406590526) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1646761) (lf 94566926385196) (lf 1646761) (lf 1646761)) (node (lf 97318323159184) (lf 1026915279752134700) (lf 97318323159184) (lf 97318323159184)) (node (lf 981902380672499858) (lf 9372081014206750490710) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2089207) (lf 87970997321750) (lf 2089207) (lf 2089207))) (node (node (lf 14161240211) (lf 117655797940229) (lf 14161240211) (lf 14161240211)) (node (lf 11511308765289616048152) (lf 1035926877858742324) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 138553297944780) (lf 124805308383252) (lf 138553297944780) (lf 138553297944780)) (node (lf 3383707) (lf 118759873577048) (lf 3383707) (lf 3383707))) (node (node (lf 156132597465100) (lf 927840484519739420) (lf 156132597465100) (lf 156132597465100)) (node (lf 1026932878448541828) (lf 1144016568390123578) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454243941) (lf 118759873077336) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375425) (lf 990906279042613296) (lf 3375425) (lf 3375425))) (node (node (lf 11879653541) (lf 7516979228) (lf 11879653541) (lf 11879653541)) (node (lf 12249124496039062568972) (lf 9371972923417646891086) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449927759) (lf 87970460450830) (lf 7449927759) (lf 7449927759)) (node (lf 3424615) (lf 140750642462788) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1204363) (lf 3539315) (lf 140751984640088) (lf 1204363)) (node (lf 11068532857727317475340) (lf 8412526040109193527340) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232238784527) (lf 1135026961187029076) (lf 52232238784527) (lf 52232238784527)) (node (lf 958515) (lf 972855591146553358) (lf 958515) (lf 958515))) (node (node (lf 80999653353768227677749252) (lf 963872583899070522) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11363716796102272647188) (lf 7896044232040197341236) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 119311441748119) (lf 125351842578528) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436586065756268) (lf 972865490777735194) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 118207768879251) (lf 138546787385349) (lf 118207768879251) (lf 118207768879251)) (node (lf 139100906021037) (lf 927843785336537146) (lf 139100906021037) (lf 139100906021037)) (node (lf 193520556818512) (lf 124807724400708) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162391) (lf 17181671584) (lf 3162391) (lf 3162391))) (node (node (lf 11476967587) (lf 1135009369000722460) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 9298122895628379537484) (lf 1646665) (lf 1646665)) (node (lf 909411) (lf 140751447810128) (lf 909411) (lf 909411)) (node (lf 3391821) (lf 1153035866164822072) (lf 3391821) (lf 3391821)))) (node (node (node (lf 188423) (lf 3539325) (lf 188423) (lf 188423)) (node (lf 8707709976289488486540) (lf 9371864818334892130348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071971074416623758) (lf 138546787516500) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2056403) (lf 7674638249566820237332) (lf 2056403) (lf 2056403))) (node (node (lf 3288473615) (lf 1135019265209892940) (lf 3288473615) (lf 3288473615)) (node (lf 9002839869819446395028) (lf 8486430114392524308532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769431) (lf 1135032458745348196) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445872513899808129212) (lf 990899680496353306) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10805780631) (lf 1135033558256893957) (lf 10805780631) (lf 10805780631)) (node (lf 4228325425) (lf 963872582355566650) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076771388835266596) (lf 124809335046180) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309861) (lf 8560118003799113007142) (lf 3309861) (lf 3309861))) (node (node (lf 125905692598437) (lf 113257214492700) (lf 125905692598437) (lf 125905692598437)) (node (lf 14564270277) (lf 1144026463994773580) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 990876589812301836) (lf 1859787) (lf 1859787)) (node (lf 3424599) (lf 120960239239248) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1253511) (lf 139646903238684) (lf 1253511) (lf 1253511)) (node (lf 7583703085) (lf 8043744281021662281772) (lf 7583703085) (lf 7583703085)) (node (lf 114912791199888) (lf 1144031961552781398) (lf 114912791199888) (lf 114912791199888)) (node (lf 16980549861) (lf 990906277163565076) (lf 16980549861) (lf 16980549861))) (node (node (lf 1543675923) (lf 8926396500) (lf 1543675923) (lf 1543675923)) (node (lf 16577257623) (lf 8486484157588052852788) (lf 16577257623) (lf 16577257623)) (node (lf 12765696389844703002650) (lf 124805308317708) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17249059068) (lf 855780696961564720) (lf 17249059068) (lf 17249059068))) (node (node (lf 10404368996933625331722) (lf 810742494416699420) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1613893) (lf 1144016568389992506) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 140754334122032) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473717) (lf 140750106263600) (lf 3473717) (lf 3473717))) (node (node (lf 3825541159) (lf 117655261069340) (lf 3825541159) (lf 3825541159)) (node (lf 14698520779) (lf 981897974907617358) (lf 14698520779) (lf 14698520779)) (node (lf 16980484325) (lf 1153025967607234572) (lf 16980484325) (lf 16980484325)) (node (lf 3440993) (lf 1153040264614051902) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1812045835) (lf 1144008872278605868) (lf 1812045835) (lf 1812045835)) (node (lf 3959840803) (lf 1144008871808598060) (lf 3959840803) (lf 3959840803)) (node (lf 12544182333624451366932) (lf 1135026961187078234) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 66528440295513) (lf 846773497035620374) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 46731190542357) (lf 1144031962157006934) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 1144013269855240244) (lf 1531963) (lf 1531963)) (node (lf 138553297944780) (lf 124809334915092) (lf 138553297944780) (lf 138553297944780)) (node (lf 3260681) (lf 936853186835775550) (lf 3260681) (lf 3260681))) (node (node (lf 10805764239) (lf 98962489376796) (lf 10805764239) (lf 10805764239)) (node (lf 56630687948871) (lf 7896134317226884448332) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243881) (lf 127555966140515) (lf 62129454243881) (lf 62129454243881)) (node (lf 3506497) (lf 972874282844225584) (lf 3506497) (lf 3506497))) (node (node (lf 15637815465) (lf 1035953265466703900) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323589) (lf 113257751642190) (lf 130306155323589) (lf 130306155323589)) (node (lf 909391) (lf 846773496498749454) (lf 909391) (lf 909391)) (node (lf 3342697) (lf 972886377472131142) (lf 3342697) (lf 3342697)))))))
set_option maxRecDepth 524288 in
private def p33273 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa2c19b831289a316f488e44cd899a01d42684273825a063a137c27300de09ba88ec69b067240a288dc69b06721b6a88cc69b02d2411a88bc67d025a0baa259c12d095b12cc31c84ac87c70f9c1f1802a8d3f1a3c34f90cf222b1a3c33685f50d8d157e293855ea22714bc30183930cf215ca888c3db21b9443e2ec86a98caa1aa2886c1f503de1532885c52f0a66075a400c6f7100216b2884c6f30fa5441e289868f220e1a7c41986f70f96210483851078a260f542fd868f0c321874362845f09b9441641b87cca2070fac880c3e9005543fe10790bf8d360a2c85f43dd87c20f7401550fd8d8a117e22f87cca1f7191c87cc09506b603dc01550f7863e179c11d50f584ce1842879c5770ab943c63fb8846a1df14c4299802aa1db1a6c1458318a1d719bc28a86c4a1d320ec3d1c8130f45439e2e88447079a02741fa50e58c22438e41a88371019438681b880aa1bf1d4c421880aa1bb17a484650db8bde436634786c6a1af099c30950d58a5a197c2ef854c8877110c058843aa1a714b42f1908ca1a319f409682e4a19f42bc42050cd8c8a12d2861c68f21851fde41487f6a197082c12950c9840a097c1294803900616b2863c37f0abd431611d824101a609d2861c2050666097436690ab04a543062d687d11026201285fc337062141f683e86cca17b1a4426e861d0d4542ee2ce85ab0c26091c21250b78b7216bc85b50b988da19f409684b48d8b1a3c36250b78cbe153285ac14f05f942ce105826504a542c63e590af908620ca3abc8130ead42b6347820b066a096436690ab8eae204c42450a981ce043a37fc8090dfd429e1a88396a14b01242b181d6858700e40f7819d03910ae615c86350585428e06b8196814f00d411880a6a14311b4276509f81da03ac323405180a6014403f809ea13b0a14188509b85060b9284cc037028e01e22b5c52f0ad6171a84bc19d038e071433182bca12b06740e3435780960d5c1ed8394a127012410681d6a12307c40f7823aa11f0ed41db8408a11b1a6c10785c6a117180c1ed85c6821703a4085508980960eec03c50839e461834789506f806a03a4155810aa0cf417405485e90475417601a80a68e7320c439c40018016000c000805b07021be43c9c82f0f25412637b86a790661a9a819c59b0d4d32e6107824104760c5c04480d301511bc60d686f099171a542ef865f0d75319e1e280789773039c08847a18d32419a378c3630cb20274292853f0fda1bc43a687a120b216ac1fb493980da133a49bd033191628246668bb9065a0cdc5b5905d18ce11b433e812d096a12bc1dc867d08da04b425a820b127224dc824815120fe14345fc838d1972418e0b18167005532e6299828d197141262368699209213cc1f48396a0bb17f4347866f0a161b1c844884099731a64347893908da19f40968647096a0e5c8248151060e32e4829c8430ed14146835851aa06b210c3ed445f8dde211222cc45900e2117a817c445079a0fd265cc68f1066418c66588230f621d6432486610cbe332457b8cb91872199c261827b02021a142438539053d40ae81584f2977340cc6458ccd17721ddc37b8769108240bc8419030a05f1a3c0a8816916d60cc483783050b4618943634bb9a066322c666903516d60cc45dc8ccb20ba33227d7c38d00552ee68198c8b0d32422c666850d17f20f948178a09206a2dac7d7815106621a3c27a8c39177241443728fb2a0a3414c3b486f70e6205c40b98101013a4142845cccd2066322c81a8b6b1f5e421e0a8907e9f5f3334198903319163ebc84350898dee1f6c8445085888a147a7d7d08521063ebc3598fe0a1071a6484150898a3a12e461c5087a066322c66686e3210b1a647f290838a1a142c5fc904918cd417634786670c961a8c41986f70ed2210483785a30d8d40d60b49082a067282466690330dee1ddc419903502a205645b5905d21070ccc34d908105162a2c1078318a0bb1a6c347832d05164204545820f062e0c7c82e8ccaa10309741a250598bba416283fc68f066a17f410586cb20fb416c1835035a06a333282ac5250cb6175c82a50358a0e1a3c81888450dde1f3481a50338a0e21043e5868f127230e423484dd09be16840a881590d8a1b2c5b586650cde0cb434d828b18ce0c6409682eb042640ca83dc12d095d41e614282c0a0ef12e428d454b8a5a152a83ac67d0c8d41ce34c83df09e141c634785fb07aa1b1431184dca0df1a3c18183070c4a054436485070a1a142c6458bf920ca319a3c0c84d068a1bd637a8780a0db0a2c323506ba06e1f6a818c68f206141a634c846d20cf0f9427550658d324122831c6a30caa30e2830c6570bb61a8282fc69b05160c4282ec6a30d4a195c2ed8af706362a2a82dc8450ed720dc3b55059813a087a82bc27b060541560d6853ea0a70c1c182820904f64146545832115ed413e222851aa09b0f042ca504b8d1e1f2c3e686f70dde20cc422869f0b321b12824c3e5208f11b427950458d1e17f410286c70b5a2114401c8371005410e32585d90d41410625f866b207f19441778688a07b1a4423484dca07709742fe833306821b1c81cc777206f210c420503589be11a461c503385ca07cc0eb50318bfa0ccc365502f8a1613ac2368c66a05b13c4815c47308ea00aa814c6770db5163e036807304ed16362c680770b1d) (ReplayFast.packedGroup 6 0x1cf2385c8090e151c4e40487128f3320243d6479790121e623c5c8210f151c8e41087228f0720843cb47618f061d823a8c7830ea11cd63c18734869f1f941a747c18fca1f023dcc7e50f711e963f287a48e671f9439947fd902620123f6c81310211f6641488268ebb20a43ae47b590521ed23c8c8290fd91dd63ba87908faf1dd43ff47c98eea1f223d7c7750f5d1e6e3ba879a8f131f643fe47458fb21d1239fc7d90e7d1bae41886ea8f0b20c43c4472d90621cb2374c82f0dd11d0641787d68e0720bc3a0462d903e18b2380c8190c5916b640385ac869f1e141a7405b8e06016a37dc70100b51be637d805a8ddb1be402d40118dda0042375c6eb0021472e1b185d50cb20fdc04c8241034e14fa83ec3350bfa1a3c0ac820b20f91dce3b98783109a1b32879c5ed0a4e43ca894c68f22510c0e349830286171a4c18543058d260c12184c69306111a9634686a4a0871a3482146cd8d1e1b32270c69109c1139634884e489bb1a4426e44df8d22137a271c69109c514f6292853c8a7f149429f46f18bba1bc28b0c04b22c147260f890a4814f034c053510d8a5a4432854c0372151429e02590a6a1ef083c87b50eb8bf643aa823c699208d428634c90a0a13b1a6c84e509583de4252085c037021541be0a3906e83af01240eb439980960e621cec04b07390e5e0258396872b012c1ca439b80960e6a36bc6970dad1b5634b86d48db31a5c36c46d38d2e1b4a36dc6970db540a634b9028838f00e40e344ef8d3213ba276c69909d90c6634d831889e71a6427944eb8d3213aa278c69909e11af634a86bc815b00d405640a9806a02a20d2c53303490d76298835c822300dc088410d806e043205cc045017115ce2978572977300dc5dc40ab806a02aa057c035015d043e01b810e822700dc089454d8a5a15322a8c52d0aa115c629785708adf14bc2b7456d8a5e15b20e2c0390389072601c81c8839700e40e5437380760dca1b8c03b06e10dde01d837686eb00ec1ba437980760de2188c69b06210c4e34d8312862b1a6c18a43178d360c5a830c68d20c1153e296854e8aa714b42a946c18d2a1b0235fc6950d7d1aee34a86ba8d731a5435c510b8092442a374c6e90021471e7c58f810d063d328e2c26504ba2a4a8e1c26519a947061cc853106b2191a8ddc64701f246ea8dfc5c1042a084c32391bd88de11c401551bb8b8216fc04b90eea37317d42ae51b78bae06b410d51b585160cdc88b51b38a6617040e4823c884b0f342228424a36319b43378c689e83383c1258f4097cf46c4286850717cd46c65f8851318fd3afe1f380b7012d396e0a681969bc30d8c72d8ebf02de3782824c68d2091452681b87e8a15f082c19a90ae906b452441a50af8bfa1da634690ae8def1bdc3b446a78d1a1a9a8d7c6530ba61a8634686a08e9f204c3a7513d87aa40f26ccc37f1b311d4e89e8752a35b40e41a146a38d1a1a8a82bc20b20ad46ae11185c6a35338d46e2816f1d45469e235851109bd42be3508841a15e21023d3c8130f4d469628886c49b8337040b78e9ca09341243b447ef907e1bd41a0474d835a1d3214dc27b05351d7e14d87ef10261d7a3a6c65b0a4a175c12e82050a7a086c3f688290e99466e12e919aa3471d5c3b751a190861d4a8cfc06500d209b28ced0530eed466e10282528f971f2c42187db0a35466629c8f34a32f204c3f751958bea156a37ec8210dfa016a8b7d16f00b545c602d9171035d464e0a08078a3231f0c38fc82f0e3d463e3fc87d0a2ff052c8bf481b906e206c316518d8922231238cc8310e31462e06f8118a313462428185050a0e2f728c4d18917e6143c62f51898a22144c5ea4bdf97be14546244be998aa14245f44bd38a1614345e95187996e31fc2888c5ca30b011c02482ea903b20a440e862c8eb720dc3ad470d905e1c32383c8310e0d460e09682e6a30305348bfc0d700f145f6023804905cd45ee06c8078a2f31c1c41887209897141c625517786be11f28bac7b1090145ce02d81b122e31ce437d516f8dfa20843d5473b90421cea8b6c931126a01e28b5c0cf00f145a681c8340a2cf053c03c47d38cde144423584df0fa61f943b8884b060e168c366516584120c1a8b1c1330276125a819d03d0caa40ca8b0c46d06b20e528a8c69909de13b42dd9150a2bf176c352515d8ee61e0c3ea515b8d2e19cc30086d4a2b3147c81ad0350f951b2e34885070d951efe41487bea2af036c03c51558f061dca3fcc8130ff11b2e19886ca908321043b486c78d1e1b1c3128302a2a7414c41951518c721b6a8a7c5b30b5e0cf4814514d88d6140c26e50d78ba2435a8a5c79f229320dc3ee50c78a4e431a8a3c66d0bea1b128a2c37f0ab5450e2bb8610a05f177404e902ea283163c89fc1fd05f944f64218776a2770f0403c472b905e1caa37fc6ff00b540b634d85c504260854816513983f616523b2c7d90ec944de2358496a26b15a42c946f78dee1d22899c5ef0d89201640285aca2031a6c32282910526440427946ef8dde20d2898c4470c2542f614590d08f9b1a4442088450dee1bbc41987cd217a166c352512f82a2447a896c8430f9544ae34786ca82d71a6c10a816b062d44a62fd86caa24f1a342ed825d0d4a44961a287e3906a20dc3bc46f38de61f8a891c21502ca43b619b90eca24312e424b511f8d36)) (q (ReplayFast.packedGroup 6 0x4d26074810ca68f151c1ba53458cfa12ba9a1c0e102de04129a0c08901514cfe38f8812a67b06cc99dc1cf0e061cda387c07d01660284383870ea673040c9698118a66f0a3c0155307a60e1c4299ac54306e91b1e81b90530d8d4cce3bc87770ed640dc36353318c8618dc173532f8d264cb43fe876f10921b1a996c6210c524cae86c9329a0b60c0a993c3e509e53ebe8de92f9095604a47d7532583ee0722872d0e50d414c8e0fc81c6a27700ec89d53218a8e0de298fc46d095d4c763338836a6371f643435319a06e4c5298bc6590cb6193456653158bfa4362989c46b08ce307a988c70110454b369668340a61f1a1c986c62506054c2e0a382a705f94c2604180b2a60f1c8c08b53058cf615ca83ec66f0a2241f2981c5fd04161da2980c199039d4bfe1058306a5fb01bc03682fc8ea71d4c1a052fb8bf2156a97cd1bd095d4bde336911521e2204297ac63b25e7191425752f18416095a84bc3b5212d4bbe3ec8846a5db06640d74c4b98ca312c62b52eba2564ba6835851e82ef05dc39a87baa5c7083c97192a6a5cf1a6c1459074a5cb052408952e38c6a0c5a970d0cf0d494b7e1e690ac835309f40d4829ea5bb433c35152db8972040496cc46709014b5e06880aea5ab180c0ea8572a5a71c6439052d18c06171a82cc1a720b14b3e330831d050a1aec2db8316a59b1d2c3bc52cb82020a72964c44517354b1e14582e4a58b0bb41a1529da53a1acc961529f8c961a8a94ec28b06724a7494f52c385160ce418952c18972147295fc5d525014af613d8304a57701b413a52b987a20fda95bc10109094ad68968730a5672ba464f81ad14f14ac633386c8a55f1f7c28e52ada556303c2618c6ca55712fc25c8c3ca55346fc18852a78bce0c7c35d52a58bb21a92951c6230b421372950cb1f088a2c3a94fc67706721b5294ec5bd06314a6e2f386baa53303ec17682bca52f069c29e52958c0619e41c9856ca52704045095291835a196c29e528f8bfa44aa946c6550d454a2e33086baa5130bb41725287851a075a942c6630c8d4a0e23484dea5030d8c29f527f83860b0293ecab5088a2b0293dc285237e427293cc1f704e947c633191f0a4ef1a8486786c8a4eb19e4323523b8c0648ea939c6630a9549c62d284dca4df021c01547d382b21f4a936c6570d4149ae25d8496a4d3070c2a650ad8bfe42b218ac2150629499e2ba856ea4cb195c35152638c96195461e526180ee01cc26b512188ce448292fc46b08d2303a92ec0d1081943ee36886cf21f6423292dc6f3105949661c7802aa4af01b42314237846e171a92ac1c30bc6154a929c06d09ad49462cd86a0a49f0c74360524d84f60c22925c7d90ed9492625b82ed0d11491e233847ca48b19bc25c86c920d61472921c20f062149061428646a2df195425c86a3106a1472229d16f08a548fe32986a0a47b083c84e522988d248a291dc393086d48e632a866f097248b6916851ca46f0d541b852358ce61804369504ba09613742cd85a124671a8486786c4a463197440e52298caa40cc82584dd108a48a2917c4bf0a391eae3c187aaa45b1f743ed86ef206e1a842cc86c4a45740dc26e92298b421b12913c57506f615b2912d10909bd488e25b8684a443433c350521f8342071290ec7b91079486e1a88394a433175425c865908ce485e1b1847d07e648563d187b6a427193423584bb23e548462b9856d03ea165a907c47b1cd9483688284dca4170d943ba805aa41320c4903c685240b1ef4411520385da0aea900c5df23c947ce1b191f2a3ff1bbc41251fd829e135a8fdc64d0af21a1a8fcc2010b2947de24a87bf0f9d47468e884e0a3eb15e48a2c5d5228947ce8bf903ca3e3070c15d51ef908a441481e4fa79f4e409a8f6c5db0d4140ce88286ef206547ae375870ea3d304648f3c71f0dd9479632f854aa3c70f443ff51e1a06a14728efc53b23bb11f48edc7b90fe1476627c86b8a3af176435051d58bca13d435c51d3a1621a8a8e7c20b239d474685886a0a39f1a848a98306a39b1e9c3e851b98bca1aea8d9c4bf203d469e261851aa32b0f4426e518b87aa13728bfc47d22cb1ed43e7515f8c9e130c342514d88da13aa8a2c3630a75432625f8684a18707fc2ca50bb8c0a1b4a856c2050ff910e62dd84389f4f3e9c341901ea12f0d441cc507189761a1281ec3d12079419e2ff90ba99731a6c65c50578a5a46ca3e9c6930fa540ce3469032a0571a64815503b8072425a421c03520cd20de347903a906319c48a2482f8bfa430a414c5fd2159209e28990709043149c8dc481f8cfa41ea40cc69320ad204e01f918a9023149c8ca480983fa45fa403c68f234d201634991648fff1a448a647f58d1a457a3f5c5f321910c1e34983068a77149429d4103805e040a2adc5270ab506c601881b0836700c40d941af806206ba1b3c03306cd0d96019836486d300cc1b440a3805a028a04fc02d013d028601680a0823300fc08c411d807e047208dc03f0235045e01f8116820f00bc08340b3807a02ca0e7c041039d0dae019836a836b00c40da4105805e04121c1c04307050e1602183848703010c1c0438780860e1a364c68f0d911576293855c8e9720dc3a5479f906e1e7a3d9c8370f651f9641b87ea8e03210c38047bd90861fd23d6c8430f79004640480108f1b20243c6473d9012) (ReplayFast.packedGroup 6 0x1d4a4b549983e6075aa39c52d0a5e51caa4bc07705f952560be817905c9524e0a28112a92330cc2bb8c3aa90704648c884c6a8e751cca41948f8af616044ff548d8aee2bf2a45c0e9022142a629982c3039201cc8549330a91310642294ca7877a519a64fc52d0a6651a264ec52d193a15e42bd8c9e993b14b42978c9d0b02329aa42d0530eb151d600f80a8a70b0b0c99850578f1a1c92680cd01064214b429785e7290a4e14a3a90571cb6065c03a80730b2652243598da8a91336ac6b3cda50d06359a6d4cdb11b521a0c6b55485a90a34baa43c3c70b2552163598d26a90714b42979481941215e4500547f816a10f2a3ec52d0a5e1632a3dc3090b56138aa3cc52d0a6607ec0e451df8baa0d8c8ef54778a0611ac26f54678a5a14c41ba4d4187fa0ef41b94d018bce0c8468086b31a8234baa31c1f505c545f631b864322f935a601b94629a834e14a3a90571a67065c039813f122318dc321852f0a662442680c5e7064214b429785330a621634693938528ea415c0cb807500e605140e483751a022be457a946715f93406297852d0b1a3404a398d3f19fe14b408082991a6630ca680cd411a020a646b4547580ca019c0cb54738a5a14bca38ca03141e15dc505546f828e044aa36c3bd01aa1004231546b8a5a14c41df83749a6734cc29c8d64a8cf15dc6d55385a8ce052c03281969b3303549c2491183ae0b9a477c16702c643ba464c6370b7216fc320852f008e01140258911096a11044778d99119151a60fc81c897bf1b0c8c48bdea8cf415c9c0546583e2075aa31c0e9011243baa30c52d0a5e01d40398590a0af01bc06b80d120ad517e0378196a8bb1f548aa8304a8b70f542704d998a2a3662a2cc0db08c1515e32f86c0a8ab46741a254538bde199c86c52698cc649a289ac5110a0e2cea703cb390a162d1a6f8c3bb22691f1e01f8e071be113261d2834b08f60e1426487970f8d51462f1854aa26b07d489a544f86a20dd2a26c1432897128c707c3b909a5381e6fc80411bfa0b6c1678e0f1c0e0cfc70281f101ae09d2a24c4a70952191aa23c19d03895116069905c86230a441098310a887154c0fd854aa88317841b78552a87f17a4120543d8292042a9dcc64d2771497606c925ca877130c33393ada75a1472a1cc047008a0652a1bc169220205a4a1a8318a203191488054358b8a084c10a902aa867035c72d543188d613929eec36327b950be0a582fca85b0cb4a02511b8cea446aa15c14309ad50a619b8faaa84f1c4c3975425863a4a2aa11c8230d115086337846b2095507e2729109109643aa418c5271061507610783392139506e882918aa8331a84858918aa34f1f2c8c55035a06a469aa0bc6ef26b950568f690e321e9504e35091ff0d0950469f6860ea80319cca0052098be2149c2bd9208a81f1814814540d8f7a20caa05c6052235440627983eb2201502691090d8a80f0e4c33c84aaa34b19bc8d25405a23205a42e28318a8071604342540186724e22907c1690625422e297908a9fef3fdc907901ea0db1a6c83653ffa2aa213486c53fd87be411a9fdd3b70a794fe62bb85ed21e94fde141867d05c94fd60b4911ea7e74edc34253f18512427c16053efa1b2168c18144798eba1f6440e829d08f21a229f6c7d9101d4fae133821a85370bbc14d53e981ee11da87ac5d121e90c062d3830110354f9e341847ca7cb20043a453e3a5de43629f0d23706e20d4425553dfa32e1f429eec53b07e64f6e3d287f0a7b30f041bc53d78bde0cc499753d5a3164f4e884883d0d494f468ce8340a79f1a5c33b934ca79b1e9440a53cb867a1b6a9e4c20906054f1e33d8646a78b18049e1c33d20514f0619e9388a77f0cf49d452039092211c8cb87d90a7a1a1c0d39202a7634ec442453bd850a41e415d814702191f963f2880ca6374c6c42353bb8b0214f49db8686a773160429d53b78fca209294bd197252d4ed681b90d8902f1d4440b53b3848608fc0dc821100554ec63f68610a75f173435253ada0d61b129d5d0e10d8949a62f19268a7530a0c868527b8d3649ea9d3c937194d047e012801f023e4be29d2d09f27354b461cc839506ae4b429d1c0f301e2191a38ac79b0e291e0e06080a10e121e0c20d8380a7434e64376539f88f64e7606f8106882716bc2dd840c8817104c2da840aa6eb0e841a5810526ea0d929cdc14502194e6638f8116a72f00b406286eca72b1594250839886530094010816d09ea0ca29c9c14b019644ea9c8c3c508c5043e155810ea71f06ac1b4538d8cc6154a9c5c79b0e5110fe23d834b06c910e621c843ea713180436d538781b6118a9c2c40308c54e0e03b8073099d4aee03992baa703052c0cb53678cee4d9a9bfc6770dad4df60a6937326f701c40cb53798b5e16ec2075377a6ee130c25f8a4ea6ef296425c8a66a6eb1dd438e5373829a13529b8d05322e71ddc1a1457d806215f42bb9172a6df01dc0378460a6db09d40fb8240a6d7039c086536981ae09d40398196a6cf0cf436b536581a2396a9b1c5cd21c94d861d386fca6bf036c230807704e94d762e6926ca6b719f409690cd222d4d663f6877c85d3179c33086c085c30ba431d82e0a6af04e406f9355892204629a9c42f01714d4607a8646a69f037c082534d8506191a0d0c1a103910ade0fd8025213e0adc9a5c5450391))) (q (q (ReplayFast.packedGroup 6 0x54dc9ab87210e3204c4169939f0a6a0a540e442b7826200fc028801f078a0f047aa8f51272e53846e442af88323d6a028c0511e8a07b47ae81e51e52077c79c81d91a96353415780ed056e18bc2a442af80a23d140ef8f3903b2009415781d685e346f49a242d388f60d2c9ab905706d10abe01380511e8a079479481ed1eba4d1c7a88e3b03be3ce41698e7f00aa15542b48f53278e3d5c157849105e213229e3c02700a23d140f28f2903da3d749a38f5103be3ce42b48f530696155426682d31cfe016402a80dd09120e143cd872902314e3e0a694ee8a9300940eb828f278d0abe1a5805900aa0abc9cf847b0a6a1c6c3c68368855f124402c8055273e11ec38b871b0e3a1e4c3c687c9271e131a028c01f003a005401280271a9635340288f2903b6079c79c8f5d05a20abc2b494b1237a37c494285492a13053ca8445499a9a352c0288f2903b63ce4168828f003e009400a801d004e079c7ae82af0ad252c48de86471be2150c7a8865f0a6a03741698e7f00aa12242a48118855f3d4c0288f2903b63ce416881e71eba0a3c1698e7f00b201540ec80dd003e007400a8025004e352c6a682af029e0f1ca988489237a04643238725266a1e5c7a8834b070a15542c992852a110abe7a982af1ead4e3e02c81d906960e041c283650aaa11142c983c51ea90abe06e82d31cfe015424881190e421e1438c870700a23ca40ed8f3905a2079c7ae828f055e54e47a8834b2a42016402a939f08f64e3aa9cc053004e352c6a683c106ea0dc42a183ed213e191c71d80f71d523d642028dc92a2705bca8942af80a23ca40ed8f3905a2079c7ae82d31cfe01540138d4b1a9a0a549f88663055e38ec9cf8f512a670f041ba405185a639fc02a80dd004e014433d82d10cfa3ce40f08f5d2a623d5ca588f530922046439087190f0a54cc14a82ab1c764e7ca9bd3471ea154ce02c81d9004a072429a85471ea20d2c1b4847b2a4351bc71d54b187760e622a4d5331ead01466a68d4b051e5484028864703b20a8c1698e7f00aa037485a8f57022e00940ec81c90a923d4429a94b12a673d64390878500b2532471d847b06d60fb428040518c6603b423880f71c763aa402884cd1ead51460e294510391014602a82d31cfe037408b87210e32007c0288295273e040c7a88edd2a6a3d62028c05505a639fc06e81170e421c1c0ec801f004a07140e482170bc6152c7ac8edd2a6a0144a99553582de54ce6e480d12a5b10140545521aa5a5482a98c14f2a5d54b66a58d4d056e38ec013829505460bec23893471ea254b47ab952f878e134aa96c2d31cfe015406e952ba73e4e669cc8716aa435484a91c14b1db954860ec82fc85a707646a58d4d2a423d1416782d31e7207840ed8f5d26963ca2a90d5211a9635340ef81e503da3ce47948f5d05be548aa94c3ed2a4b03440545523a9b64e8aa90c0e72a4203c415e86632a4a3d7414a8e3b03b2548c2cb5521aa4a3d74a9081d91a963534167867b1e724d2c0ed8f28aa4f034482e5521aa423d74a92c1e103da3ce41678f44aa430a540738e3b00b201540ec80dd003e352c6a695252746198ca908592aa4b039c078862f05a60af2a91c05900aa037400f952180e20eec1e283c707823d4c7aa8f571ea211ec083871b0f1a10fc1f683f12a3f02a46e4534b81e600949d182a32695547623d951b86e23d42942c283250954661a883b506e1545e200845aaa2b03141f880a0aa2701fc05055118cea53a2a87c3a307010b7603e80bd01650b5e16b82dd0c8d543604380c901510b362498380858b0b341628646aa1707ec844550984020bf2a83c0e929a14d860219360aa0b005400e80788037004c00d8078aa07427c08642a3855a0a8c32355018746106422854ff80da01c426b437386a60dcaa7ec40506e1482e021834b2415022e045808d0b8d53ee20f80b2a68f0f049a3544783de511aa7cc41b016553de03780770156008c1b854bf805e52faa7ac02f02720ebca5f54f3869615641c140a380fa0fc405154f181924172a77c03501a201e2a76c42b0862171aa75c3c308c553a630286daa9cf0cbc40c54e58c961a82a71c33104121b1a174c32105d110d61aa8376886710cc21a85c6a9c30e7c0388787087e0fb405454df81c20a6408154dd8432028aa6dc545058553663a281cea9af01c4037837500520722a6ac6b30dc1534e1cd839d00e2008c05c54d18292043249cc0711271533e0ed81990365533610081f90a99319e06d8c66a99700cc1d586fea9930abca3754b18cc2197c0e451a7811e43ba6b1c469234d33ee67d8d62a95b52b4a5882bca98f40dc36454c58c1a348aa61d36b1a0953062bd8c2e95eb04c406f811695e71fb43e84af18a5a14bc5788af50af62bcaa5fc6ff0e360412a5ec039006a0902a5dc07f013d4c962968533264952e60a484d6a96f043415e537b80ea4deaa5ac2bd05ca4dae09e936aa96352c40a290a3047d52ce06b948d828a065a57cd48d15f133ee67d82991a6d52c60a280d1032d45c60cc9170a95f051c9a454ad8296065c06b80d1047d52ae00f810ca95310141bb53cb8c624f2aa53c0870171529603b807104e9528e06682749a03179c3188d0127971aec31b85b9279552866928d2b0a32348a9e5d3cb0dc9527e0a7949d8772135aa4dc725023151cea398db0a92f) (ReplayFast.packedGroup 6 0x3c7ae82271eaa015c71d80ef1d5200bc02882af02fe37fc06093610e224c2202bc00f1eba38ec012812f00ae04c409c81371dba39fc7ab8f4501de03cc754809b1b9205bc03f81b51ea2512c7a9834b01e23d54113c3c326a506d61df812b09a503c66a58d4d07e25454384878b06ce14d429c8f2903920a8c25284cc813738ec0988e7f01e204dc7a281391eae3b7402b812f001e3d7400f801d004a53bc1dc83bf07863d4c7a88f5506960abca94809b0f2a1e141b385350a723ca47ac81c9038e549420382ad044e52b204dd4f3059e3ce2007ce3b003a0adc00781391dba06d47ab400f813613247948e3b001e3d5c1e384d70286053c73f8f4505320374121d3990205003e15b809b1c76014406e8027098a041438b871b0e061e3415c83ed04863d441d5843f06d60d947a98535001e0eec6f885931e7215540e742b99c76026c15c82b7004e1314a3a805101ba02ec06a94f51ea9131623d8f511eb20f04a7e42b79c76026c15c8dc9056e13142b28f570272210c06e81050e3618bc02887830a8654147ab80c5017a3b747aa8dff027e159c39e8f529087014406e839f078a54fca5f478381ba04e4082871b0572014405d8543a9963d442a185968acb037401383c7266a3d442b28e7f0262041438b871f02624b422b2c3c70572014406e801d002a050c03c80bb0aca52fc1d0944d1ea515960778ea900fe00541e3801d028601e402b81371dba3d149a99523019654c47aa8dff0912128c7a9834b0f05131671d8d4b1a9a13140988139026e39fc7ab8f452a824e8a262cdc9056e026c71d80dd003a005401381050aca02ec06280bd1dba3d546ff83c526a601e47ab813f0e7a3d4c21784c50acd1cf673f87170e3e4d5a2b3c01d002a009c217811f072915966e482b70136037471d82b900a2009ca5f839f0aca0fb42b383ab2a35159e71d809b1b920adc2b283ed0572037402894bf073e041438b871f004e3d5ca8d839f004e352c6a683a11ea64e549d192d11cfd159615c80dd00a252fc1cf81050e361c2c0138d4b1a9a028403f807d1d5237fc07780f701ea39fc32385651eae4e547a983a329c1159606e8051297e0e7c082802729ea54ec7aa8f53085e13162b28396856f0ae404d84c91e5238ec017805101ba007401382b71eae04e423d8f511eb20f041b883ed07fa3d5406283af0dfe1be438d87070206028414c807d1e8a37fc9c98edc857300fca958e7e856f026c2648f291c760f1c15b942b1cfd0ade09880dd056e040c14a82992a123d1215bd39f0e2d026e2648f291c76026c07f81011dba0ae46e4816f1d523d6407780f701ea39fc15b84c51eae15060a684d6898b0adc01f802f00a2009c6a58d4d08f654747a883fd06ea3d5429a8543018a0ebc32386ff0df21c9439c94cf1e72159c33e935729623d4a15cc01f003a034405481b51eae11ec7a88243880a3d620dac3c7271d026e76e8e3b0a82415c73f84c91e52026ca82952101b23d5405d8131007e00bc02880dd075e1bfc38d8107052a0a64a178f44813738ec264854120ae39fc4218dc91eb204c401f8f29005e014406e814d02963d5c7a282b90532041c38d873d013606d497685351e7254ec6f88f528137014404d809d0dfe532c1d78f511eaa0ff455984c5156d08e611c85b70485210e0988f2900a2037400f801d29de034482e814d0296210c10b8f571e8a0a6408387170e361c7c39e92ed1e72424c2b493571ea5415e00e80ef1d5205bc76e8dc9027e53ba2a0c071073e0eec1e283c707823d4c7aa8f571ea204e415b8e7f0a823b7215bc3c71eae04e41dd8f53073e0374a9c82b68a8300bc028801f01de3aa40b78dc902fe02a46ff83ed2415132671d802f00a2007c00e84c91cfe03bc75485411dba04fc9a5937520ae05bc6e48f5929de03440bf80a9080654d41dd8dff07da3d547a88f53241703049055375827e009c9a38f5108f63d5c844c3c709ad415e71d84c91cfe4d2ca958edd027e150402880dd003e007400a9057297e3d4405d807921120f147a98f5526ea03141f6951ea697352c6a68139026e3d5c7a2934b2a831294a98552b804e010c0208f531e7204ac1dd85690731548626b8f568a83132473f839f2a423d4c82b8f5107563d5c0a184a3099d13262648f530776415c7a8854107560ea47ab94e19eaa3b749a9c14d01b254122a0c4c91ea638ec098803f005e01442a0954126a54e7e38f92d0a6a70054a709088a5a3037408b454189923d4c82b8f511c7600947ab952b273e0714aa185410a6a11ec1dd8131007e00bc02880dd003e009c6a58d4d2a8a0dac3c387850e3e1be49a9822701524b44aa3c48902314d4e6e480c5017a3d549a98dfeaa8b007c1f680a91b920fc49c88f54aa8704c401f802f00a2550606e80bb2741548e03694ef01b237241f88f54a73f54ac2a28e3b09923d4c82b8f51026200fc0178051002a0a54144939f057a1c6c37f80bb2a464222a95d0571ea238ec09880dd004a072414a952aaa7f03147aa553d82620374012834b08f654ec9cf8295039214d41b495390f0d54ee06e87172a731c7c9aa44c9899254861d090571ea1132671d8131005e13247ab952109263d6aa9bc4031eb154861e3803f00a2037400e801502321c9437f80bb00f253860a68edca78f4e2c1c25057804e4d1a264c025004e)) (q (ReplayFast.packedGroup 6 0x41362a6904d0aa5518e2a68553078241348fc9462aa53048417e55238b36138aa90d3ed0d090bc632782f0aa3f154ca2181c4aa3b199c3378c10a41b46942358511241a2112a8dc0890159545687a950f9002202a94bc5810c9a172c9d8945304b6212494b823aaa130a14a8480e920f24c8c15e5509850a4ef40e3807303f252daa7ec5750c2153ee13293b0a9f302d421c54f58b021c32a79c1a70ba6194c29e54f187be13ba881c6450512440c279470d8be61c32a70c4ed09de11d41f5802aa9bf07540d254dd88e60fa427554cf8c8a13aaa64c58126374c6ca2953b18bde172ca29858127615216a42829aa9830974a5fc205236d52c6236881ea94f083c82f514384ca450aa15c5fd04ca1e0489551d187a247429f2c5d50bae28d29eac25f040a4f9410e52efa5de514a830c20504be41848db8751107d49b6936915310314f2613d93c88aff1604a60457d8afe15f2954c69b2551491e28293d4a48b142c92251bf8d3646fa8e0c04b238144d6331942a9c0f195492347838b9a1e0a386c5cd0e191526885854885a7199c16945a9a26a381a08fc067023d0c062d48300a65b167c99651f38cb247ca81dc1ef2075482609a9208956f011c55b454389ea150aa46c13729bd0076060801ca6ab030ca6e52858a5a4a12852c1f521494c8609a935481470304051470f817a1c3a8fdc66923f50d3e294834e83f7034c99041c983f60722794c3bb1e51131618e84c4859b0f8416652ed83b64bb29dcc5cb2771043e0a3810e906317dc41852e3863e4b8a96ac67b25a920863368820902704c440948118cda2042a2fc08729e1515e0a293488f8f00f43e3544f876a513aa25c0c9294d503e19e940ea71319cc9c452558cc6495290dc3b52435429e1da90a6a12b00e484a543f84ca4e5aa17c33920bd387e1448e1ea857070c92a8405287d4e8e18f90be8c17309c2e68c2b0ba2294c30593751655182e61385cd1856173c5c593a309ea30544e5859b0b3216740ac860b185a0cc49a983070c464ffe3b893d1a212138a305cc270b96308c2e78b8b0b9a30ac4e593a309ea30540ac865f0a5a166c2ce832f060e1db43b890530fb244243bb84e308ca1874311860b279e2b22305cc2718520bbc1a0860b0d0d0a6e328829aa747309c2e58c230ba2294c2e68c2b09920c7c595832f184e173461585d114a60ba456485cb184630a417784c9063e2cac13d859d273f0c0c8298777273309941a05397865e4f44a735395a2aa20fc351539382b21382945c32125154b7696e90d8a6eb0c7c87f536187be4d5e27a84eea6a70cc40ac93ff060d4d461ef9118a69f4574184534b88be1b3299fc5fd0666082c3638833267e1864351533f866617f499ac20b0d8e20cc86c88450ed60c0c30f86a2a2cf07f48b3532183ee08b413b520b828e482a075c37101d60dd2939c3af018e1bb2920c0d5015d48ce1e184d2a4175324a8152098922038c08c46fd807e04d437e517b838a49cc0e35097833206c282bc5b508793ffe1e093208393151c0e44f5981b2396a7a9c4012a3102ae06a80aa98cf07fc6334f51812a024c2e34f3981b2118a794c561085a0e5a70fc287005537fe067845a9a9b09eca73948505392ade09f917a90871a6c92047c3850e0a241f1478d879a0fca3c1c26723da1cf687186128e1b09943084567876e0e5a2b2c5f304ad150e1ef85e509d618cc36044c98bbe515a262d09d0cc212962db86c0887f2134895436b81a20d96044905c85e319c425d920885a7192c91942cd814a084404b42b99c3e402c20d8ffe856f06b479442af82fa13ba156c3a90696106416642a382624d3a113c439212e54641ab8603087902ae20080aa836b03dc9a840019dba0004078c07328bd03ae2f0854c81370d2ca87405780660ea437f400180023b72028c3b900f1007604194f88003000407680eb003a009c6a58d4d028a015c7aa809b2a0a53bc6e4805107620ea41d783a31eba3d447ab8f53266a4e54323405181d23aa40738e7f019637fc03f802d017600fc02880f11ea653e438886fd026a52e47ab40f181d23aa40738e7f005a00fc02880dd004e52e47ab81350dda1c3438f9309023210542448394813701c4a46800080af000400ac145001f03640cb4001824e39fc01f800f1eba00047ab83b300ae38ec017805101ba00547a9849101e23d4404d80bb23d103c60008f57001e3d741d98e3b2a7a3ca429c82d28137026c7aa83bd1eb20ff4231409b801e3d740008f5700ae38ec01f83b300a2007c7ac952d1b924cfc9cb40159cfe003c7ae80011eae0ecc02b8e3b002a0edc1da8f551ea211ec04d848f1eb5026e7ad8519098e4cfc3e140158002007c00e8015004a0bc473f809b004e0e5401f800f1eba00047ab83b300ae38ec0178051003e007400a87250e521bfc3e480bb00f23d6c24780f11eaa10bc6ff80bd1b9254dc05440f18766146476e84cb02961a0c7a2409b9cfe015c96840019dba3d6c0788f53013639fc0078f5d044e3d541d8814d00ae38ec249841900020efc7a8834b07021e6c394881280031064249803f00a2007400a94ef00f2372405d80cb272e00046ff870d29f103c604d8e7f007e003c7ae82271eaa0ec40a6805700a2007400a83b929de01e46e480bb01964e5c6ff870d00fa53ec7ad409b829a026ca258f528137) (q (ReplayFast.packedGroup 6 0x193c5ac8aa305de59a4b37c7d90f5259b69e28b56acd7173c8988611163215d494a56698b9e203cb33c2652262503c58c5665a81e2c7ab31cb592af62d528bbc64f0f6a1f6434586890aea188c8bb854aa3e711a48f950cd867a19dc9c490d1025a53348665661867a04b40c9565f899a43448fed49723f9563e233958eacbb4a3441990532cb7054497f526b88ce49aab2cc3df081d595e1079628acab20e4b29c7d92aa136f62ed91ed04ba08146de883aaca31a8c419905325fd04ae095847101f14f9e8a2836327cd589e25d90712c4e11f2b27c67d2305593631b828b066e43b40b2918502c243bab25c67d237d5926318852d2a1144fe0a0913eac47588cab25647840a0974abc5645813a375c1868ddaac87440cb20c5bf0c8d58fe19b9436ac7b05a4ab7563ba1da58e688f820f0655440e1439102ac6f11a40ac84e2ac6b180c2b656338b4e18a418156318bc21032b17c63309e158b60b78dc2ac57040444a562982d243b2b13c57506be152ab12c343253205c2b11c15121d95886a078bfeac3f0f343fe561d8bfe1ff2b0dc1592b155866829912d08d2585e0ac95b68ae701240258572a86b17b4a1a56158caa1734350883f2c271bd4b08c2650689583eaf7958a8e5b1c84396815cac1b0bbcaa8560b84ba29c2b04c3d107e9581e1b18484ac0b503c4e056038b9a1aa2b00d5ef2ac957fe0ce81d6abfb2a6c9348b1aabf705a426855f9867248f2afbc5cd29c94e6637a9398abeb0cfc78055f3805e00cc24255f1931e266494a89928f5315ec33486868e8317842a745178a2e1d043d455ef82a2134614584d0abdb15ec3865029867240a2af5c32d271157a6107942eabcf056419795b90ef20d12ac1d58304a5565e2939596abcb427c08855e387ca13baaf0c2672b9d577e223878c8a7f476c29f55dd82b24bfaaedc2bd2bb303ec24055a5ab4a152a97fc32f25fd4c3e105832f06821dec3bc87d90ed64c3aaebc47b1e294b2e17792caabab02740b955d380221c929edd3db257157463a08516ab9f027413795abab56372aae6c09d1bad572e197820b2b89572625b881eab8f4c44aa85059813a08240ac95a702ea1f4407d874f20b20afaae2c1592b4e457418355c388da191aae0c5f71001547e014836f2a3d41c63279070aa43548487a55bf8b1e044aadec4b7296156ee177943eab7344143b595b789c656d62d58306aaa3193caa8547ba8f61d62ad9d5a7225a1d62965c27b259556c61b193b8ab5f0cb488b55ad811205b2ad5d2d71dc956a60a884eea8f744b4829947aab4f0564ab250718cd641c240bc8170c250a76312829cab4b0d7c9f3538d836a05b28fcc0730b2d36f63a7821c8a9b39040578dbc86ab0a941b8938d0a9a0db41aa91f90cf64a1295ac5d1035a16049dd853d0c4a1d7a0bad565256a05d2ad1c5cb0b02183aad0c64f06c64ee48ed8484ab3f111c30747e58be216042e58363088e4ee43f2860eab3b51bcaa58e3aab373e44a378e52a69f4d3cab2559984ce51544025267865e3d3a3f5c5f30eae1fb43f5926721e9565e338881cab2b1d5c3f682530c22499e0e69266ab270a0c33181c328c556463b790530eae1ddc12983412aeb073417682e2a73f082c9cf46218aea49a2185c4690be6082c34985cf2aca55d431086290615563e25d8480ab1b080c3fe430b8d261f3c3ea881d22aa169c18544798c9e11e2ac5c46907aa138aabac3d12ae956261aa957eab0f099c1a25585807200d411c5583839a15ba1f7c3ef0c250dc69c683710a99560692a9269250a0d541b8526b8cd649aaabfd25524d20dc61e08370aafb17cc87a527f8cc649faabdc5f304ca557e1b1955eaaf302742ee821caaef0cdc91e5575a1825592ab9c5dd0ff955c60fe826caadf083c142831b062d48f618d923ca26317c489854358af61842880d43522020c5aab6c2ef1e8955ae302911caad30c642de85c50db618e427944d18672134418c55679c823ab40b78dca81a719641b180d32acb11a4ab0554f8682553c14e5563a32e1e8c8e553bb8b964eeaab0c3d109c54db6a8680cd26d9557e2e5858127721f9430840d3a7be14fa057c0d3015d55762d785bb08110d4e1a98376aab719642e5858108d20d8c1e8853b27be138a252c4a5062d55662f98610aaaf20943ad829caaab06f40155553866e3d3a3d7c05b0f5e1142aa8c66b09761a22aa7c75b0ef1553612e826515293ac67248eb102de373a1c8c04b072200aaaa5d2bb227d55262dd84f2aa8b15eca8a554381aa0d929fcc5cb0aee4fe43f292908f7b1ef44055541839a445aa9fc5810e9954f62bd8cbc9f333e84724847b1f3154ee23484e2aa73011c0228192aa6f111c7aa54cdaa32152c1dd90a4a8870cfc7ab529381b609da1adc35b08ed07169498afe836f43b40b2816105160c7c18e85df0cbe14b434d918520da07140148477222e07540db50b7824e00aa852d4430b2a152a0e2c5df0cbe547c01d852d0c8e06d487c83550b8e11dc0e282e3288e429485b41c58cbe177ca6681c505fa42dc09290a505d5443614583190b8a084c10a84f12a3e18e423a847300764614015505fa21a075a814d05f0b7a40a2a9ac6690bda15ec2ae92050d0d54b62e8821caa53102c207803b07b906de14591850a5a41b4a31846f0072511c01582e305d606dca94552ba21a) (ReplayFast.packedGroup 6 0x198434b8d01064257548ed8b1aa61f099c76e800127352ac6a07898e8f531b9c55887a918f64c3c5368c7b04ce1b9cad9c26f065e5a42987c2830cee198434b864f1a020c84aea93cf18f211942c091db09763124132930f17db0bb4adf47a98f5227dc0ac92ff0ee24424b0d940f17d91ea63d495b32bcf11a49df55e18e6605c2ad9c28305da0cbc13295b304de0cf4adf89db099a59eaad9c2830cee0bb43738661064256ca3d4c4690dce4efc3d455cf8576482c16047a9850619dc23486610d2e193cae78d01064257544f985250b02172c8ed84bb13b61a4c197820b04ca17ccaac880f101a202c3ec880323421ea41e583d525e227d44dc80b10c025a6aaead27f241647c2ae7c6770c9e25ac133930f0af65a844fa53bf84ca579a9c6cf5127192ac63738ab10a9a2d62558c6e70cc24efc3598ab105da19dc14195b3867a52d2558c6e706aa4efc359864f156212ecad98b3b05060cf488b9389039a54d45ab55b38dce56863599028956319842f29029156209943bd8346a77f1b9c17496a51456568425d8b3b2b660bb49df55bf867a4342ad9c6e72d4a0ba451582670c9e56ae1a3966f0ef556863279253aa4259b255acab10ef657ac1a04ab18c9e1f648bb868b0b022d522a6c31d20510fd633a833925510d5637384f906aa15341fa8ab1098613e457095a113d92ac626184f9156a494cad08ab0a4a7130c6c4c44f0b9e148c3f087ed2d110a7614e8688956b130c4d3897d089e5a1c2e782ef13d2197c2ef9177101e5a221fac4c307ea2ad46c48159278214149b896929b13130c1fa89ad2d022e9255ac3f5098636244d68b0f156a0bbc08094eb05160ce4b2f946f1cc536261fa84c32d022e94ad0969287eb40d41fa8d892b765a5a1fad03509860fd492996972b430bbc08094eb28de47f473154eb9f42556c77743f5a06a11a4261864f089e0f442e7967f0a0653ac29187e10fbe1f743d187b5220a0fd4240816f2ac953ae2e7864f29d60bbcb44880f101a1f6488287a90d1655942ba815109a257c2a75c97312f659dc4bb454d8a9a40bc724914b956656ec5d6502f98f656ec56e4e498c9e392457489f72b664b2a724d5cb190756ec4bf454d89f21b9c2a68ae9175a27dc5ac82ef0202566c18f8a79013a09bc12e95aa8a9b13e4373854d13522acc58582ef0202566c18f8a3b04ce2e9ca3791411c812e9e7a495bf1c91153627c86e7174e279c56e8101170629b4133809d2b5656fc2a64ba78dce13e45c18ba72cc60c8c2644ba788d219dc27c86e706722e9c64184bb2bc21a5c50e8a6105de0404a8895a108b2291453b84470a5a3e6c9058e5e990711a437394eb2bc219dc50e8a7705de197c2ef91770f9e583ca058a44974f0ce4327896b12fe4ad44f9865f0bbe2e9c25b84bb2d06276a5d3c64f2a424e244fa4b83ace229c61458a4386720c7c921435589f21b9c17496a506aa28e42618a4314e226b45d3815927821414a078b8294e3320c53889ed281e2f8c222902f2296148a641d681161228cc5d2d40f137d2c26a078a4a94872c3c5a696812cc928e65d68c7b14f22d644fb8a3382b2569c3ea87352ba90d5637384f905d2193c3f284c314660d5451c9521278a2e921aaca331612130c373866109f21a5c327844f2d0e290ca908c830bbe13241aa940f219a1164266900899074f146414a4389f21b9c1748a4294672c2426184f90dce0ba46c4826f1466099cabdcf7d1dca556ea7f8e5aa78347849415253a81e268a6c4c5cf089e0f44b424b0989861b9c27c96a505d236245848a290b9e113c133967920b35a342914d898dce13e4b5284c305d240d46c4844f04de288c1338f7d24a63dda511d40f14453626a078b028fcb13e417486610d2e5aac3f285df09920d546c4826720b2279cae78ba2a0b3099c33b86970fca4a14232955b0412174433b869305060f4482c9545278227d26c4ca3b1b1229b23f2d6ad0fca2e8cabd8c788fcb099c23487e52ab7579c4d447e5ad5e556c3f28159281e26e2b57d5cb13e55ab651d8a6d14ee25ac0ac955aad5713e4b5282e91616265caf08a2aad531f7c29156a78ea21f52b52c33b09894e5e12e93969f8b3f148fe8f90ad431804b5056a3a81e1182b50c267065e0d04b4fc7eb0ef940d62258505206a59cab4ecf7d23fa3d2295ac2ef25695a6e1c98440a3f342241e391f8946709bc1978265067a503c22c8a3308963d82b4cc6010ad95a5ea078aaaaab30994aac51db8c9e16042e596970d160bb415d91db05795a5e4158825232e1ecc29e8481034e03ec16056959f7a1acc8045371865e0bbc9b894e6ad1f0974b475693a81e2b02b48c33d2d1f3d943598f4ead1b1fb43f04a43889e173cb4283cd281e290aa90c5ed0af619a4a904d8987a23622b45c65f0bbe154a6c4c33d281e11646c48a44aa8b149c2f69544ad130994b3c56878986193cad8858129d6465c311882b0d095a16349832f041609942f98613101a1dacb198802ad070cf40969389299a12b26c4c4470be2173c349832f041609946c48801101644c2b40c4450a0a59fa58dd40f163559fe3e5903cacfb1ea45ab567b89763d8ab3cc5f30c25555601d80390aa5476e07d81a70902476c29e4371aaaa0dc2b3bc33b2a2159d633a84aaa9d7193c1b191dd2b61494ea7583c324a559ce282913cace3))))) (q (q (q (ReplayFast.packedGroup 6 0x23c05c4bf3866632da50dcc8114362fcaa53c4fb1fc54e569ca8818a61f1d6c370930f19622d6419b947b89f650761998fe2a8032d745af93978cce4b762fe833325b94d467e48fb908f6395298cc5db28112f9e5f38cb6a61f1d6c3278cb1195e4bc63338331256b1a8c959d3191065494e1df84d6a3b712bc256846f072d39aea25818c9c8f07c41364ae78a4e0f54ae04125824a422255dc4bb1c8d1d6e55d83df0eb639fc27a914d15ce0cf4a0784ef271205a48604ae795760f7c735875b1cfe13d48a6833d09de4e240a892ff0eda1f648ed955120e20bbc2bd8ae6a3b756ec569475b9cd62ba417791db18b21d6c8f0c8252aa11d6e73591db18b212ec73f85e508ce2ba4177864f0f661d6c8f08b5914e227dc08082a10906069c959835f0cbe154a8f0c75b1cd62ba432792cb13ed476e7358ae915760f7c236914d09e613d4a4589f726a21b9c19281011ca939ae7359366a1832cec58c82f116ad3f162bd826526c539ae7358abb07be193c37384f50bca19848a682e90d820c745ac8b3b145612ec9294f498cea1b5a7a2c4bb1f9139ae9b386e7157613d41748e6b04de0cf4132832f1ec939ae7358e7f8dce4d9a735cabb07be13d48a682e9099a316453c84bb04de0cbc12e833d1ec5391612e8f8099072bb427d89fb05de2f860808ba79f4a51bc7354001800232bc5ac8a7114f227dc574810105de09bc12e8f4d28de390a58dc67716362d1a5a4c2651f0d2c6e19c86d695bf09bc7c34abb80024d9a55ac66123a91b6619e86d89437474c89e4a01867605a4ab449f588ce12ec14e49f3ac66206a483cb3b2c1a2a8a3d4d1ed0d42176451d4761822a2d22000c64f000206dc26187a913ea1d844838ae105de040455d829c920f130c32789f31436548456f86730c02280488e8aa08ec3130c2348e7f120e5a4c14ec64f05de040424087bb0f721d84416829c920f27cc2618e7f0dce09bc483826505160ce4ad0965f1ef927d63d486e713ea2ad45708a7126e22d3255ac4c3156a27ce261864f05de04044f98abb8c4618acaab8688956b09942f98a7115420cbc1a2877d0efe1d5c379940f25e2148c28e841f157527d637384c31cfe27d4b4983f514e2599254dc159278127d623489f3098639fc3738a71120d27ce261864f05de040424087bb0f6a1ee437a87df105a2c6c2914907abce503c54d47a98986193c48387a913da25a4a9089eb0c0225f4add911d132924263598f7c8f53241c26187a9130a25b417786e704de09749cb899b13e640a23d4c9070f521b9c13782ef0986099448489f38d665a72484cf4523fa3d5a3d4d0350f51241e373890712fa27b4add8a711329241e3738907130a29c44cd94e70ee24424b398ba4920f40d437387a905de50fc5388ab08f53503c4bb41b7800206dc63d86e715ba0bbc4f38101205e2d1c5388a6d04ce09bc48386b3156906de00086e7036e2ba44fb82ef02020fd45ac8a7114f21b9c137825d120e1acc4fa8ba6836f11a400081b7277e320a1fac15908d2193c13d947b259506de00083550dce193c1fa84bb036e1ea4373826f12121acc19189f305de04041328ab59e9227d6a378e4093e70ce43488a1d15a609942f982050ba254446aa8abd07aa4304b07490984de40a45518a2b05de04041338907ab3a3d123d4c0010c9e1b9c1aa83f5097606dc3d4831f15460bbc13295aa8f531b9c68086770d2e57a455182ef02020994acd86ab2b3a579472241b790a621544bf899713b619d414583390e6225ac95a89f30cbe4aa48df81b68e630c7ca5343f58dce0fd433b87310dce09bc3d486ad0d660c8c1458339120e0bb417282651efa355c266849f20d9241ea7592fd23fa4e0478a47a98f520bbc8148aa28f5317943278fc50d5640a451582652a422ad45ab47318dce1794234864f0f521ab418f8aa305de0404132873109011ea6234864f2bd22a8c177810104ca3f1424086ab0e631ee455a882d2cf90fd6327899714e225aca90940113e9000637383550f52130c000873107ea2d34483890896930bb484d4909ac1656ca483c2830cee0fd45a686e70cc20c8419e94b505f60cbc7d58ef329fe065a1fac909120e1b9c330831d050a5074b05826f1eae0fd426647318e622d24373826f065e0994b484b498dce0c84584c32f04ca0cf47a78a23a6d23bca500c32f2d3e4202398c0010dce179437384c30c9e1cc4330826f1402099c98782ed068e1dec3bf87d922ee1bcc34585230b02112c5a4956b17c128062a68a288e630a0c33b86610d2e3404190941d2baa4f3c5a4846523b5000626186e70cc2288c8f0800102b239fc141832f2c321cc43bb90812c4a0c84584400189861b9c5d296730f9e1f64500896d04ba0002500c33d050619dc33086971a020c84aea94b514020bb48fd93891411478651184c30dce39fc2a696649cff14148f096729447288caf384c3206a11a4373961b2cc6099c000c6e704de0004359957a8003198414a8d4b1eae00049e784cd093e534473f8e3b0487037c0988242acc7503c4b1561b850619dc33086971a020c84aea91db2be3503c4dd4b1b868e18343454a23a06a11a426186e70cc217942a695f11446099c58d82ed04de4c3e1338283261e1acc7be95bf09994c3e330930f05792c6e32783470ef61f648bb868b0b022c6aaf8c2830cee) (ReplayFast.packedGroup 6 0x3f2a87ac0d1270143c6289913c93e713d4360462d903a441493842af8d1e18b2150c9f3104909b613684cd055e0cdc87890f509760a841998fde8eb70f7c0b49356854343c4199875b055e09b426682a121ea4acc19b84bb277f3eac3598fda9c9b199c4bf82ef1c994ace25d86e1256647eeb1481692c7143d68788667055e0cdc150826d15a60bbc87a8731106e298287ac26d21e2193c9cb8c5ca1e31d6c1508aef04da317c25d8467053a27f2157c2af06660a8413684cd0eb6317c5778b5f194709ec34982ef0cd612ec233864f2aa2209440d87d38dca369a157d0f50542328c3e984f507be09b487884bb099a3f6c1578f148fa709b487a82a121e247844808add0fa6240a8f0c667120e16a4a638822a1eb0a84136875b0c9e317c5778b5f08ce19ac177827b23c227ce349876b13e5328e150826d099a1d6c370830121e212ec1928fc89893144491443018dc213343278c5f15de2d7c23384bb0cd60bbc349827b1b4e571a150d0f506660c0419b923d21ea09b4266875b0c9e31240b4911f063a1b847ef84bb23f60a82624c301066e1d6c91086e1294d0c0687a833306010c1e80f8fc70d66406a180c301060e43d4141826d0eb631244cb8ca3265b1b9455a4ca38cc212ec23386670c9e2d1c2d486c91092211c422874f0f6a1f6488284812aa2201c26e80fb02de0bb42d5859b057a0afc19081a7043e28aa624c30121ea199c6248ca2a63725ac1058e418bfa0974999834499470c0433083070976119c87a82830c9e328c3e9820b0bfa1b1c99987b110465544176834504ba39045364ca38cc212ec23386670c9e17f486c88470f6a1f64aa882ed1946390619095da994717f486c884d0dea42044b54301a1ea0ccc3ad864f280209b426690f5060e12ec3ad86e10c9e119c3338fc9064e328c838882510460c047204ca38aea49a410585fd0d8e20cc3518ca30b0232ba180c301261f17f436352cd908a4362959c4fb20390c1e87a866704da2cec19892b313b60c1c624c3df09ea17f486c88450ed656a497f43078662199c136830718914ace327826d21ea0cc48fd86a318b947ee33392b2a1eb09b4266875b18be43d419b923d14fe47ec910c5e5240b1b94a1251fb93fa0cdc25d84670c9e1b8465b8fdf0d46176c80e883b107213ec3a787b50fb258a40b484812aa2080c766816f067e087287ac26d099a1d6c62f90f513fa2d7c25d8cb10dca2ad47e48c810642056453f832f2b3143d63ad84bb08ce193c3708cb71f921a8c19388390f6a1f6423e907106be49546528581196143c6569890116750a8662e91ed14c109b63ad864f04da0f7c1509119229a13d48788331280143c613683df229a13d4823815122320a84333875b0c9e50047208845262939063b592fe943714b432f906c9207265c480897e85431d6c13683df0c9e4464823914d16be054427a9651196d09b6150828b143609b43338e41066e4344176946f06660cdc39890f112063932878c8371439393641b896a90a70bbc4294e418542286c2a7c5e50cc20c74145867d236a0cdc85f911f009248f418891bf2aaa5422136c2a114361d6c2a78aef13fa0404726832d0e6229fc14591b521a207cc97e946f04da09747218e3b0d663902726c54f13fa2bbc080828b066e434439892fd28de29fcab8825d1c79214ea60825d2599153e4918925051619f4330831d237e42fa150ca1b0542153c4298b4708d2393455182ef0666199c2f2864f28a6532498d884716aa15d43da865f0a960d7c95b89969c9b286c150854f10a62d1c234875b0dca179433086bb064228ac19982670bde193ca2993b11092211c4268b550fda1ed437a90f5068215d4ad2485386622404a298845109a44143b586f510a62b74234961712fd214e3b591050eb61b942f286610d760c8442984692b6e0564ac3896a90a7561c536454f8eb632042348b5f05424efc4fe42a190a6286c2f2864f2442199c7268b47154611a417783330bfa436442387b50eba1f643438575132e04041508485034e0d7c29c854f16a93936333890115ba082c2fe935312fd32ae13c830297e743c42af49038202396472686b31cad240619886670d1e0bbc13d85a708f221563b688548c5b169c316881d22aa215642393ee8b4f169c99648538eb62f9c5ac812d17e6199c4298855060f11a40ac95b9108a43642d185a127fe0c1a42ac6671436082c2fe90d92666212442287570ed64bfc0a892c51202240c33082830d2a19f417381cd04a6096412e80b1195629b2429ca1b17e6199c2fe90d91092211442687570ed61bd497f820b02a24b1442a88530cc20a0c34a867d05ce0734129825904ba02c44b58cab859a0c8468082bb0c8e06e48de4bf38eb632c2410c57923f648144104adf8d663a7250dc75b261e2b7c0968a1b051646d419b90d103e64bf417e814b04ea506c5f994eb066632aaa0dc6e104ca3daa910c75b16be32045f8caef07ea27f256fd30f0eb61b8450d833709f648f41328ade94371d6c50d8be7865e0ccc5af4a1ba61e1d6c50d8c7f16ba32dc33385ef04164d4c4fd4a1b94364c3c3ad864f0b9a32ac910945294374c3c3ad8a1b2c2a2f9a50dc75b261e286c63f8cb717e211a4a29941b108932ae32782650be64d8c2ba857b252a32aa50dc64f0b9a286c2f782d2a9d70cdca68c193031e)) (q (ReplayFast.packedGroup 6 0x14cc2e09649062d32de13681b700020a2c0b580ad03822fc448186610b4e57347264853800209b47d28ca510a62bba0e0c1c104da193c51d8a7d23ae20cc81b8cb714fe36f633387a8996f40a40db41c1836e00043278bf10dc207043338fad099a3f2425d8c5d066617f498c4bab8a0241a20e0c001036e2fc43708bab03812fc60b492c2975706dc136864f17562ecc65b8dbd013a27f25d5c3390fc90fd6b219046836f2fc4515826d036e0fd45d584cd167612ec5158b0b132e02746ea92d71ded2eae333800104da2eac33e846d16161a6482292850a623d145aa4bf187ea240419881b70cce0004136864f17e228743308283205e298423384bb041617f436387b11046120494c8688a05f28ec34c846d0cfa411494285311e8a29da5f8c3f512020cc40db86c300021b946c18c8b205e41142668fc9097631645f88c56a08b1a64236867d1f6d40be5748bf115c93fd601c803705813f3e2fd83cd265d3ede330934c836f0fd436186e104da06da7d6c46d0cfa04b485c84af07722e9e26b814d1df928ce1b18fb487eb0fd4519826d065e2c2c5158b5904ce09bca0784592a6e2c621fac3f5000209b45d38bb316be29fc7d68aef13fa02747d284cd18be12ec6ea80af04ba3d5a7d2c69908da19f47d24fad8c9e4f243b6875d259627f27d2cbb30cc20a0c9428647194a14c47a2c36306ee35c25d3c33d174d320e33093ce974f4acc5d1c26f1e9d2d1e2668a61148a29e425d84471fa92c6e33a86da87eb0fd473f8a33865e2d7a3f2c6e71e910fd61fa800114fe1b840e0825d08da19f409690b91ebe12bc2c7949c87eb0cf43738fb2838313347a28c5e836f14047e540018382000410793a3036d0a7627c82e880030fd400086670fca0a740a895652212212c3d4c33326290a7600083f50fca0f4413681c1036e1ea427c828b053a393419b90ed042a02b419985fd1fc6376c90686ad013a50e4437964b14c11f96136829d0b4e00023d4c001038209b419b84f906663eb22d3c667147628cc55944f7a3de1b221fac0010cce29b414e8a3315b90a760db80010d860704136831d0cc22d1a0dbc00104da13dc0e086c302eb1b8419b941c80030fd40e085a7000224944918c8108d206dc18e831f13fa2bbc53f809d02021bc414e8175194a12ec0a8828b0cbe317cb2590ec836f0fd400085a7038209b432784f70dc232dc8eb883b10721d3c3ec81b715de0bbc7d29551292e47f462f901d0cfa4f847fa847b174d06de18d8a7f2c8e27f2000c5a703821ea434e831d063e06dc13684f903820bfc1378b4900011ea62d381c10fca083c1fa87a90c9e0a2c19c831902a22c6cab29109107a1a8c0db8c829637070417f81b716351f962d383f506561ea60e0831b0f521f924fdc4bb1bcd1ea632787a914fa475c419912d2c011ea6136864f09a20544ab287d122121d3c41e87a92c8e27ea3f2c64f18fe29b44f3809d1b79169e2d3940124e209b427c8aef05de09b43f245a7a4e209b433085a7168f13e4481c6e50d79169e938866127fd0fd61fa826d1766169c55982ef036e13e45f089a88b4f09b45d181c10c9e0c6c18e8a3b176247b4419912d0cee583ca058b8087eb09b4a008bb283830fd419981c107ea169c2fe8aa305de199c8d690d88b4f240c2d381c107ea17f41368b0b064228ac4cb866721b221243a7964692070fd419981c1120628ac2d3826d168e0fd47db8aa323c20bbc2fe85e716160f44333868f0c9e436442488471f221f645aa86870d12197c2ba84b70a9654642594fb78bce1b0c33086e50d753e463d191970a4a1754ac691ca92070fd419989029c9343f481e4bab954628ce17788369207169c1fa81c10d861b945ac8c8b04ce4ec45aa45a7838209b458583f50c9e2d742ec86a1106640dc199945316b107061fa8667066224045198bab03822b742348e49120507060e083f514662eac19886670642169c536896b08d239260ac95c52b72168c96645a78662169c33385dd1c920f448224e4993ce31e62fe94e30e92591a0e0c3f514662eac480833118f20f4472481c119163e4435d866115ca175410585fd265d3e462f38a7914ee514c8a495b083832e0c1fa41bd838206f40eb4e4987ea28cc63c8bab07a20cc433385dd0b4e4112658c511242531e6480833115ba19845c18c8b0d7631e42f38c7b17e229b239bc28104fe1ba439b81ae97572404198866704da2acc5d1846917560c844d48a3b02b2082440293530ee216849e84bab84da2404559866106622e0c64586bb1756179c5d68a3b17e3099c9d84b838d861b92519c3f50c9e28cc5c183d10662082c2fe95cb265e17644fd4b83866231fc51cc5d9260528ce13683310cce193c95a8bb087eb09b49f783f5176632045af8a3917e20c844fe8a3314fd28e61368bb30dca322c65283631916329465885811f9e4f647dc47e5976613247c88ca5292e0d8c1bc8fb687eb4fbc0db83f50fca2d641368b0b0b9e2d1c1e88691170659a4515826504de1f642f982052a8a356c483880316ae2034b3543f58fca40bc72483f48fcb50049f7826d06421f9451c43f584da2acc1fa89a8a3b319848ec5401836e09b427c8fcaa7ff06dc13684f90d794fbe136864f1cfe2ecc6408b5f196e1a8c419912d2b4e27f29abc4bb20394ace132825d14f149c613684f70dce) (ReplayFast.packedGroup 6 0x119c25d85fd21b2212442391970f6a1f64aa890710aea193c23e93e706be4794572430185420f4c0b5810d0c9e0c04198890107d50a860b582a108f20f24a7395bb0eda594c62c447985de0f269b3810d15a612ec19784cd07921acc19e8fda8793043456984bb065e13341e442a182d611e42d3827b0542539c327876d22aa1f6441f955123ae3172150c26d0c9e2e5c233866b2aa20cbc15045a7821a09b43278ab315da2b4cb2a91d688f304340b584cd05de2b4c19784bb064a0f2619e8faa82d704341e48aa305de0004327816b16be199c19985fd21b2211c3ec95bd0d1105ae00083c90cfa043455182ef04da2c2c23680ad0d32193c0b585e71a022d642f982652abe2d5432f864704f2265c080954f065a4e2421ad4cd21710f2619783c907a619f4000810d015a193c21a8d0108f20bbc4808d4d020227f223cc46d0d322bbc10585fd0cce4364422876b25fe0c0c0a8827920ca191c55e865f1f9e17545724473851a4cda21ac10d064a0f2437083d30cfa0004236810d0c9e04b425791fd1f2a0bbc1f5caed14722bba1e9c10d04da2ecc4808ab287930cbc1e443cf8d663e321e4c16b000219f4236810d0c9e0f241e783d325961d743bd834287a709b4086914b015a3404000869915d217cc9cf826504f2557c323865f15c90f3e136810d229602b42f382ed05de2ba42f982652abe2b9432f90cc879325fcadd89f6858b0cf40e0410d815a0004b2b83c917ce0fac23c80ad06420f24330847306c609b4000810d1a0241142668283042e1a6416284bb079e2cea162c2831f563ed41bb8379086a009c03a82c5296d0f3e2ea82950c9e23ac4768c5f0cce082c2fe90d90d8e4cbc42292030fd20f4c1e7876b0b0a4a0439b830288e70f241f580ad0642000468090450cc209b408682830c9e2d54652847318ad0436141957f23e249fc01382fb021911e600083eb015a3404822866106420f24141826d0c9e2ecc5cb8b0b08e7119c25d8331041617f436387b11046120494c955087d702b4000965707921b84136864f0a020fac266901d0976317462f92f116750fae1368501000219f423683c90dc20a0c34c8fcb1b5a191c15490a121a205f478f43c9815a000434c826d0cee560423c8e7f0cc2179c174832107d611cc23a84e7086a0a0c7fa84cd0cee0cf4a0793c3230a4e24a5a84590b7a0e742c682f905f60f24a568079032203249b693b288f302b4000846d02d60fae6808c8282d70cf43f240af8b8a0fa41f594bd005502b60578479015a25ac50e89f514c102b623c816b015e0c8c000826d10a61bc445a9629066e08542d380ad013a13346f48ddf09760ccc62f46f190a605ac05783230656000413686b30d5a1ac445a962902d20cdc10a910d0b4e02b4378809d0666376a45ac853015e39344fe4853800205ac057832b064605a442944f195d2111c55e4479800205ac057832b064611b423c86b525ce1704b144479815e05ac191800102d242821b8c26729c61d24abc41b78cea191a057c16b000209b414180af063a1404b148169066e16dc2e28215214239fc27880ad0dc218cc31c847308ea06dc8c28371205a10d401b88b71bc2243a0dbc4cd0a024d5c4ed40af82d6000413683270cc202bc23c86b70d6606dc26688b5097622e45858a2b132e02746f492d71e3122e625d846704da193c19888b9147617f410586c70f62208c23e907106be0d8c2ba854b14ed22e610483311c8122d64ed8b97167631e45304485a9c61d220dbc46d0cfa411409690b9196e14c429988c9095e0ee40b18167036e00aa23cc0af02d60c9c000826d17e2133423c951b090a2c2c4fd8a2a890b05442668331090a298425d8fdb02fa3c52242c3310cce20148aa884d262911e626680012bc611e45308a450976145480d4479899a09b423c8b0b1676265c04e84bb1bce4b5c78a44798002578c266866704da193c1988479090a119c25d82af050209fc45a809d143522d625d84670662199c13688b511722e042fd90eb0a2a538c423884510461efc3b59551092e125440282f5022e0df40aa95d2890b08245cb848517a911e6198931a815f05ac193800104da02bca8d847914fe24945d9892313fa02744779045099a317c25d8b479bce1acc6f4447982d60c9c0009367067a503c359938917e22d1c1978478968f09b422c8dd3168e28ea6e9c26f04ba3d924fdcb3b132e02744fd4bf1a08a16fc8a640af82d60c9c000826d10a629fc5d989fd013a2fc43598cb7099a317c25d8de9015e391265bd0450b7e411a5f8ca7f04da2ecc4fe809d000242842668c5f0976286e6f380af04ba3df2429d367067a1acc8a846d785de4c722d3c5a7176512162ee8fce86e355541b84479a1822d620e0c6e70dad06de03384d682d706dc0008bf102d629fc19981c1099a32dc53041c184da00040db81c117e205ac53f83330cce17f486c88470f6a1a3c51d896b0c9e11b433e902f1436287453b82ef020214941b184790c5612120b5c1b700020a2c0b5832d241d05ae00081b7051609b40b580ad10a63d1419b84cd1f56374c25d809d13b53d16266826d172e32de25d942890a700040db828b285a214a378cbb3194a27f43788aee90a700040db81c11e8a09b4145816b08da02b433e8a1b17e2214c65b85a71c9a02746ec8ce70d564b9a7a2c28b208a))) (q (q (ReplayFast.packedGroup 6 0x2dc681e93df24f52dae266901a96af0994827427781ae09da59ed0e32d112cbe1778340963b0bbc32886869147228c5ab4999899a0c1a483c6b31f8d228e4cc8b1d11462cf45b5890723de1f6a483c90716d6113c4cc8b1d11462cf459784b90a36142c5b84b6d897e40fa5b0c267209d2d2e222850920ed266648383cd088a228c59e850913322cbc25c92190a362d843ef85df0cbe1ed43ec88c916d92c362228509082a0fb425c901b202224e422d49079332228c59e8b0d120e44b45b684bf165e13349148b1d0a1259cc5a584f5203548a64838b6b11462cf48f7d03716de2dc6a078b7096df142c552c66f2265241e4838b0c945f0ccca15490791462cf459784b908ce1f6c3d88a2f08fa0d7c4cc85e511462cf4291851d088614242818b1d16960f944834a2f8c9e2db24ccc8a3167a2dbc5ab8e7f16e2142c91c8b2e91db19bc3d448a58cce1b12451cb57004b2db49b68b71004a14349ab943b165d0e262839228804b2c749ab940f16e200941968b5707122c3459788a31696141c8f7912a914719f445288a3165e1a64236906920ca42e4477815102ce0e344cc85011f6e11cc552864702021aac35a88ec87132c74a078b7116ae4d5c597838916de27d45178b4a8713009419686550d4620fcb098b6a804b503c5b8812d0cfa228c452802526b6445c1c68645051e0a3401584af016e06540a8906316962d5c25b8388804b503c5b8812d0cfa228c452802503e607448688645051e12bc25a84b7071a00ac05b819502a2418c5a58b570713141c9e08b2e8347199c28393ac804b503c5b893572216075c0108025051a068c1c490b916962cbc5ab8a2f96da141ca1d43898cfa04b417282ed114a228ca078b7107124e840c980b500f2053c5b684af0cce18fc41b87a9086628bc42485e70bc61fb45b78b6b29ea2d829d0c67d025a0b940a58079019606540b684d729614db619e8b6b16ae4db458685cf0cea53a458e844b16da5a249d08814a6db19d4a748b1d16ae112c9b685cd16de27d45a585050a3e4e8c3ee536d8cea2d5ca748b1d27624db45b753b1889627d45a59689101a4e8e8829673165d4db633a94e9163a112c5b6936d107a4e863798b2f273f130c291536d8d522cba9abc5eb0bfa4f0c5b85339804200940b6517183b645c299bc647036a139c0b6532b8456511a8b3c3bf007601140669166a6373e04721847b1edd042e0a2810aa62345141b193daa60714647c652f180221cbc0ae52cd88d6143c8c552cba9565112961c1590a0a516a95fc57521a94ad63f6876ea5334354a23856e921f14b44874ae78d222b9a948c33b286d3ede34a8fb6a5171784a8f5285866653ea940c5072841047e02f811e97cf1a645f3527b8cb24afa1e9c66d07a549d62e0964ca28b19648a25271851a537a928c041274143ee34d90fa8adb15d42bc856d19991d7e03785968baf175c94881ad0ebd489ea6880cd032548562ea916488b70f0c22d52138ce65a625afc3df0bca2d7a907c443081d480e90a83f6a3eb010c01f8498a3cb1ed43ec88c8a3c311a42338c54a397177caaa516586c645928bac06d08b5265e2bc8997276e457a8b2c4450f1928ee34c8663050e28ea8a6c5811a9a4fb48a651318bda15ec898514d8be2112c307514b8bda183a8a4c35f0aea4802898d41122bd44368969672a1fb14949888d4ca19b037c99c50c18ed642161058302a09f173c898502f8be2112cad14c5f8cf2317a7edcc15097e302a7dac5012bc53eb622586129f4b113c2e7861293e717ec4f94f51840608fa7a2c50d2109393609a94829c8b1764b0f4e418a4a17546f0c6930bfa374e10587fc9a9b1934a0148558fb22152555c44f155532de2fd850d287532962f3928a994712fc28d46cda2aa21343b8910908d6144436685a109c920c62bd883099070564ab04c798a1a413a62fc393096908be286844b0a350886110822f0b8d232632788c898bb179427a86be98af13e4b5246f78416027412f83030dee54b25f8c25b29e608ea5f3c52f14752e060e19255080a08e25afc4f514721ae25aad0cf235d2cee824830295db048c26b4ae58c9e563a559c5af15652af62e686a095674de420883bd08c12a8e2de911a948b0a1416080e9277928ee2369274947318cc2754a2b8416125250ed1530605286e2c093f3277127ee18e909d0b6e50924fac3df09ea45324f9c3cd2ae5265e32791f492ff15ec2ad496b825a19f4319863504d9117e403845f23492496330831d24f5248e7a8816c8c5b1a4436288470c5a2112487c52f0b1a36c2483c4f5081123b672a948b1d7123ae33d96349193119cb1348b98112549245ad1bd0961214e2f289f28ef719ac3bd47e5866a17f4105932a8ef7193c23384bb0e0245d2136c26d21a11bc62e885cf1475169e40e87cf09b9157e240916509b913c60e69534892b17fc1e6880088f30f54b0e43eb8b7a08fa1e9c5f50abd0f2688286ef24a254ea150c31103ad09b6257949f096906f613d820b061105ae33181bd057d043633584bb08ce1efc3ec8495244e41c2056c4f115650006056810d2cae0002086c10d02d60a8459d866b04da2d7c4838301904640dc3d4426d854209b4585816b021a241c41587ed16b2173cb3342a1854205ac2668301079224046518c5e879302b42f383d3021a2bbc56986670662) (ReplayFast.packedGroup 6 0x12d436f8df1289e0acc7f3409b92b22104154402592b20aa431980ff07ee0f7c279802502d20d4a012c2a9033617bc0aa89590c660fdc1ef91af106640dc2798025013619bc86c816906622d6a04dc0250552066c2f7815512b21aa41fb91af10761fb43fc919707da03fc2e9864918b62de4654857726c614ec3078811018e026c3d59500804b1aa4154850b12b218cc1fb83df09e605a401288411681009631983f707be13cc0b482a9033605544ac91af1076174c5bc844910820092224c5770ec1066e35483f707be25641548cad0a1631b488c819a87ef03fc35482a90cc20fdc285844918da2eac5ff444987ee0aa436186610dba03fc2248b8508b2113c28090128893198431987a087ef03fc33086330f422fba1a9c8411641066e4208b7281ff1aa4154850d0a2a316c15486a90a1a256407f819a856b0f34720419ba23221045ad40ff85521aa428683df175e0f7c3318353079616d415485fb02aa25642e986c30d1e1494330829506c6443c46d883b1286251c8cb87a31c8a451493d878d07ee283c0f383b10336112404e8a91035e3e4439c82b50df21b7c07f8e5c92b31aa43308cb302aa198466a85cb0712325c15486330a1614346398c05264e2de45b48ccf0ec221244b591148ec317bc319862f0ff21fb4408860f06f6110c25a818508711aa63308c3519661d843548c0508964ba44ac46a98cc230d465986a905521b0c36e8761189231cc2668bc898930aa436186610dba05543318b7916d2163481347a18a021e824b5c32d12d51aa615487610bde05542e583890cc2325c3548833206e30bc8954c3585521d842f78155185e2d548954c318dde46ba617c3330551236e2e5836311b6443a49bd1af02a91d860aa866119aa174c15486350c6618bc3548833206e24dc5ff912921d60cb43b08c6c926f32b415486c30cc233540aa85d30d5220cc81b9147126e1b741c48c9116f213346368bc98972407a5bcc60307ca198c319862f072648eca0383c324210e2615486c302aa198c319862f16f2174c5e48c3d195a2b9c1c4910718da19b45ff8c2f126d2f261548b7902aa174c32486350c662f2428385130a222fbc62d8125235e32a441d866d0d3e1fe4196954121e52f265e482a916f205542e986630c9218cc3178c29250230448d7910710662f3481b9147187630be94a83930c0648441e3940697932de415485ef20662114199912a96f30aa434781550a4a19846218cd51966172c2f7850716f230141ea844b2ce61f443d387ed20ce1ff25bcc2a90cc233540aa86c30dba13643318b790b1a333c2bb84fb20492de630182a90cc232cc2838cd502aa172c62184690c5e33542f791c3066644ac42488450eae1fb4882955909ba15d42d5958296d315d42bb9295199d2b9e3378c4892b30aa41999128926717bc895483588961aa441a907691b743a4aef42b382aa3ecc7e982b323310aa66318cd70cc2336c0aa837d05522de21bec265065e44948d742a9866e318c66b82650be6198466d81550b9625644aa86df0c9218d43179437247a326454b826f040a1e0c7af8f8726c6236c22182a909fe15dc60382e505c60f6c668812706f9236e346852508f220ec8d746d5979a112cb44437d8c06075421e8437016e49620aac66302aa0df46318cc486fb198c0aa833306fa2d9436a8337247a449c542437d8cc6055436a8841186505560aa86630daa1924317837d12662cb446d8c17197a30dc19c95f914aa0814a058ae696771924a0448db82aa198c4998b2d06fa236c46c9291186e0ccc36a86490cce17f4a04493386fa055433186d50c9224cc8578c3692670554331820b06fa1b543248933182e503c19e8ae797921a844198ae7271230ba499c93302a218cc49ad549278524ce36a837d125f4bfc8a994e486fb198c0aa86d50b9a30c20aac37d106640dc6de81548e6f07348f7437d8daa19243514155986a4f140aa4125a52a501c0928c5e82ab055436a8663066e2da4b2e86d50416198c0aa832d0d1a1924319837d0bb2443c59d88330c5212545fb93271912572c503437d8daa198c0aa832d0c9218cc5db837d191212661ef84f286fb1a8c4199619140d0bceab290b1221d055649a866316d2281c36a928d1072082c41990530f7e24bc4998661052a18d4319862f0dc24bfc197815102b205547d9830319120aa415983270c56189499382e521a23e5c79a821717ee045463282f30e6e12ec1be8498926b198c330923d0dc224d449894371512097413784fb1f0d30d661a8cbd8cce1b5465dc64925b921062fe820b066a21049464c358c92318c3318cbd0daa30d46604c87871a12d2631cc8726cd30d62fc8fc497eb4344924881e8dab198c3308c63198e330c61a8001098618bc643833d1986456c36a8cbb0c0a32fc2c68bf504ca15ec225902120323e2c1e19458990f19843734805900a0974a2a42c58c5e0b12631c6630cc2330c61a80010986192431a862f0cce1ea442488470ff21f648af86890aea0bb48f9850d0a16141c5fa8c63190e4a5409690b919760b9c1bd81cd07a547ce3318661198630d400085fd28751d86096826c892f192431787bf0fb2125c3b08688a0b71ea482d92fe900f14449a58806a3df0bb41734c39986230f42bc8c388aff15fca4850e390761fb43864b6796a22cd45b391f31621)) (q (ReplayFast.packedGroup 6 0x54418d820f0d36194c8d7883b106620448cb912d09c616841ea8bef211632a42bb8bf126c50bce179963d18f920464199037195a48f4196862321b62042179d56f02a200941e882f30b62179c2f18cb3194246bc419912d09c6119423588430cfa316a179d56f02a2207c65982f31851207e012831b07da55bc91e8285123a246c6808ca5197220760dc90fb0dc92046afc8cb48fc705a463e47aba50630a23d0c6992b851dce3158623066a1dcc182478d8ec232d425c8c748e6f063c04781928ddb009401c8037057d115e22b947e8dab46245f4468b804a573a342c025278616e49e7466392123d5a330d359068916168ad8cca8ae30cec0e0456d83324cec9764497808245c2162d5490db50ad63f694f48503503c58a41558a4a0acc40582b4804b1984162802481cb47b43f19080804b039401281550502198462391af10761fb43868c40871319ac86442b58be20ad2159c693145500960aa8571092e0a040728025071231c2012c1550ae2174c14080e5004a198432486332b921614159856d0d0a2ddc312820b065e2874a7242b3904a1bbc1594585850205542b883898ba616141c4883a8b0b24dc2b8c4970502039401281550cc2192431a86330c5e336463b85cb0ae22decae4812d0be6082caac832f04ca203c40587d923421a2c39b82528ae3055433080e519b2172c24b8c77050215c42c1c80f2ab115c614080250fb215b632486350c6618bcae4812d066e4a24345449782aa198401280e5050241c441286ef0566172c41583898fda5562159d1af19b10a0601281550b02039424b82b3177e15e46668c410aea120c63892950502300a159c5830ae2055424b85d30d1a00942c0857501ca149433186610c5e310464a86e7235e20ec419912d056615b42b78389289e4254137954d0b090ace3018c0307aa562c15990ad02a22ddcab78a948b0b3dbc29c8f2e8713055401284970b0203946208571192a46bc419912d0ba618c41c48b77125e05645094389aade0e2486e458382aa00942bc858101ca33322b8c0e5004a05542c08633092e0f7c2e984f302a205a44978b76892f0394330802502aa160466c42f5819a391a140c1550ba600948d7883b0f46459400042638c060e4c62f81850881039614080e5004a098c286800085031e3424b8333004a098c319876102aa198417a8c6f050231bc600812519950bd633382f4892f039401282630a160002140c02502aa15e433386490c6618bc140448389760d861b1910f243a381a17ad2ef1a990ad62c0959e85034bdc88a837b108e12ac3ec922284c700940aa86610f1a1b5210ec0c7018a0872072c0250cce039412cc5fd0d8903960aa8b550f42009412c87610c5e19840aa80250f42125c19892b1108e199c3ec85fd0f6a21243ab86c30c9218d434286890aea160c2c282ed05ea03940e6857105ce1b7ca268fa681cb0cc441490cb007a098c83f87e501ca020c315827f050200bc019848285031be4375836108f909663d58025092e0cc495888470fb21ed442487570f420ad433381550cc20a5432486350c6618bc4a0893f050231a409695c90d0a1a242c1858505da0bd42fe82e704160734129825904c61bfc376907f0fca1c6c0a880e5010618ac13f93fd0dd2323c1b093530206120a140c6610f5624fc4a08025092e0cc495888470fb21efc42487570f42199c34781550a4a192431a862f08ce41c4aa8926b103a458c2c1858505da045414085fd05ce045c10581cd0e4a094c13186fe8f57009424b83312562211c3ec87a10cce055432485790ec21a1224bc7a1004a199c33086350c5e0ccc95888470fb21eac19b923d092e2044534882f2aea20da408c6490c6a18cc5fa47ab804a0554330928516e91e8601281550cc21b569428c3e89ef44b491542b58f1a0094333868f02aa198431982b509ee05a4ab793270bfa1b1442486d50f561e8446088bf2c7d1e8633385fd0d8a21248cb85252b621e823d5c1692ade21ec43e963e8f431a3c10289f318011b562928b9327ca296c96f8bce89ef0ad4330833709fe0ccc7f042b58f1a00940aa86630cc218cc15a87a109ee2c445a88b67196212dc40f8b4289ef19843c68155004a0ad43d083310daa199c3648849232e56c427b8c928f430ad4012878d0cce0554292866117262cd460f85d507a20cc43648de110910ad601286670c661e8419886c9108a1dac15a965b264d0ad615a86610f1a009436a8154856b009433386c910921eac8cb878d02aa1984ad88c01004a055433386c9056a21223d5c78d02aa14943308b93179e17541e68de08f4319843c68b35004a18cc5ae87a1196e2c8a3c6c0250cce32ea3b0c4c300011b569428bbc892f009425d8467092d1aa641990372061168e19883528a7719bc4f0444989724b621fbc5c52c510e260a883cb2a750d4e89586c90b464c32159c20b08f103fe23380fe855311a4b03419b8c6618bc25a40ff897211f204dc36327b649ea012c389055205543308025188630f460e85ef185e026ca8e866d18762de42e980ff1862203207fc6d51851026e0aa86611886174c59d4025804a0e24617809b17ca0aa464885ef02aa25642e986490c6646bc34f8833191a40dc86c866f024a314204dc2a906660e2401282a90d52145462886c30cc61984319862f01362d3c09691b5066e) (q (ReplayFast.packedGroup 6 0x25244a28675214241941fa904727fa1acc3558bff15fa16fc5dd8459187a57945078445105d19c682385bb163517e6179940f17fe19c463685090bf21334955832f1fb917e6a078bff0ce231b417985090bf205f426692ab1e2d19c61308c9108da503c5ff820b26ce0bcc9e186d121721a14a588afd077209ec1849155107e499466a89f5177611642a0832f088a3bfa2fcd36704c2324417985f917fe0f9483284ef18da133495586e70d663ad22fcc5f904c2324417984150ce211622fcc26119220bcc2fc8ec50ed22ffc2848c6d08da24d23b4c26119220bcc8328c6d099a4aac76045f984c23244179876917fe0f943029065087a4c9c2fc86390a3253a426681831d3d1da61308c9105e611145dd867187be4ff42fc850918d917e61308c9105e6411c63684cd25563b2a130c2f3141e098466b86e50a0e1da4422884d220a1bbc37a867119aa17e40a8815916e64b8c54885f786664202130c2f304c21414b104427804a0c8415e4261884e283c1798947128617dc5b9815925fe1dc482991090de61ccc3bb92c309c2147428f817102e60d141e883af0272031413084528bef17dc37384270ffe4da419d968f14e22a423ffc33b1e0517de3ff85f716e51ffe507815925fe1dc488485f9a50630f22fbc33926fd109e213832f16e5109eaf58cc9065a0bcc2fc940f17fe1ffc636837f0bee094421347ff851619dcadf8f4920520704359831d1e361dfe97e93808bef0f543ff918f0bed1da617986f78a0e40c2378c33127911b7623595968c3317f430c46c784ba3daa0c3c2e3030e0b9a338d2630d45109e1ea92cd239a109a314c605088113ae3da96a886e3173c2f9825f102e55e2179c8c109d61b3463e86c719660bcc1b885ad8dca47521b8c6cd18fa0bcc1ef86c7196613d451c42f3995a13ac65a85ef175e27e41798b5b0b5a29ec10483708b5b2ebc1798b5b09d61b943638cb3194a2bac13d8c29196a19741578c5b0b9e082c3f288291f9e19b42ba8bef252a32a2275c9f90efe1e9465684eb15d616b45d785cf0c5229ec61487692bbe2042314d6470e9e1df4b0845ad89d62bac3668c7d195a09942d686c7196613d41ef89f505d213bc62d84cd04de198c7b28f83091e061c74044eb8d9a31f4656826505e62d6c2f9820b0d8e32cca73943f0ede0bb43ab87ed04a6503c9e1833d0cee07345f785bb05c6413c3228baf09ea13aa2d6ccad0be60bcc5ad820b0d8e32cc3668c7d0d2618a457594e722aa2d7c91a8baf1952173c29386710b5918a665685f30d8e32cc4fc86cd18fa0bcc5ad8693156a32945d786f114f61bdc04e862927aa19c633b86dc8bef19c42fb46c7903a1b1a48ec6992c8213ca1fac0250d3211b433a83f491830bcc1978b5a855f119c33782ae8f57075498246cd8f561b3446047ab85e62d6c4fc81590efe44243d548c185e62d6c4fc8159118232d43bf9109185211a427185ab0b424d4a48dc46924611b364608cb50a262fbc3668c5b123a246c3368ca907264b543018125237a0f9e1f380b708811b364608cb50efe44241798b5b13f2139619885110cde11ac0ac84e50d9a56d2484c1592499236e19e8f4891831dfc88482f316b630a44fc81592b16204243ec5d12a29210e8248308905f04047274829a9ce4ad4aac45938a5e14b42c9476986be0d8c92a8ca08d8f32d41798b5b0ed216742cc83310d8e20cc4144769996a0bcc5ad8331196a17f465a82f316b6082c30cc7690c32187c9944619a1b218643b4477f85e62d6c1978cad0efe584236ec3cd0db920a69468c288fc7175491f46dda1762fba23cd10910961f548aa85a285230a44109831885e70cdc3f182f314f6097423c882f19660c7436e92fd2ae24e0476f46dd8fc620bc659831d15d627e44148cb50bfa0bcc53d825d040a1b7423c891d12360a2c87690d1042a084c62d866f0f5221243a78757298255e41298ca1175e073432f928b216e0b82417c829196a0bcc53d847901c920a636e84d08fc71b7488f40e58bfa420407287770c324ed236ec7e30dba32d419d82f314f632b41338479174630a41798a7b105232cc656826713f211e418e8aeb291604041378e3c90531b7465a881d8d3a39fa36ec4d90dba207427c85e513f230a436184790dca5094575948b020239541868e58903b1b7440e86c308f2179441486e51fc520a618686bf8dca1afa36ec6c309b211e427d86dd1fc60c347e5481d93f211e41798a7b175e546cb2245f78bee431a23cc333196a40a4179881d065620a41798a7b066632d4a078bef123a246c9488c7d24ea0974102832d195a09bc2e883d50d2219dc9bf84d11ab21ab40a8847920da1f4423284e4905320745758333196a503c5f7891d12364a4463e867705160cb41798a7b0a1e4dfc0e09389229e316c3568ca9195a46d49fc944728c6328240ec333196a19dc196854d0381188e1f4835c89fb11ac288866f20950a7e32e8101053d0bce179937519650bce1798aeb0cae1a74107869b066e43b4b1481511cfe32d43708c7d0d4620cc896869d25ba0ccc311952309f92046a078bee89fb32cc63e910717de1a7c7f18ca909fa17a484542f3923a246c01282852ade48f418d82f3175e17a440f8ca110223404652881d1489207e18d956f050a49fca5791f0902358f463e8cb305e62ebc2f48cad2ade) (ReplayFast.packedGroup 6 0x92c6794b118a5a14cc10b8219264634e2539ca731a3d029e6c680c7018203146a88cf319d2029c6b841f383e6442a587cb0f0596361c31b85b90db60ccc3a94b0f8e422bd46844afd8082078437c4aeb8af2365254cc4a31b152a5e321863112d60af49924a95846a517a053c087014d1e063c09114952315e42bb8260951b1bb444a40e9806e14cc298808f01d200aa2acc5591a4129ee29685311a8129ce0a590a28ab334542ac8d2c94d30a9ca374a5b9b62365c29c8d4292b314b42998958948b4e046994a3999be345c10c8d12945705e41754a1d83e2442a507cd571a7e086467544a38a5e14c425183988fdf1fbc8d749f38a5e14cca3293308ea71b94296852f0b1a1d4c4f98db09403350c6ae821919d927ee6a18d6b0532340a4fcc6370c82190c31e8631030205f48dd45918a5a14bc038806f0b2127ce29789f30b0215dc66849f38a5a14bca9e8cc4932f18346ae496b8a5a14cc115895983ee071a4a4cd2d298a345a3a9d47d0dca14b4660852f0ea6333245acd3f0a723642077c0ef234d1d4e13085791b611576334864d0af2481c2ae4571a9fe0f0c230429185220bca18cd62b10bd07160e28c4085432c0450c8101188d0a460008c2c842b0f0c8b5406d8ae201b419b90bd028e053c1e491b503e619f41459185025a0c64148812b042a22d2036c337217a15c40a78075079246d433e828b230a5014096816502c222d4150806d0ea61b84a3d49478c964b723a9d1b50792059433e828b066e461485e812d0ae2053c0b088b500da0bb40e687310ea5251676a8dc504323ba24a0c00105e522d633e81d5072222d2036c337217a15c40a7814b00ea0a2ca02812d0cfa0a84036869d09f61aae3708f1e8543502c8ed406da36a0cdc85e81f3054215c40a582fb00da0bb4145940512821cc43559571128a097477449458d66250e12e8ee492831b844a04571879246d419b90bd03e619f41459185280a0bf4492923d09f615c435586e104ba3e1c13b8f1e8ea71d4c355411b8e4a046a3aac74b0ea925066238b0109f62f8450c42918522075a49fc02903aa0e5a49bc0b529f203640c947798b5e415a366c3ad23cd0f2619b90bd05da1b3400b91b503e6075c9c4828b00ce0bf491e8937004a3fd418e8151039a50143558753121a25544ad825d0c9e0f243bc83468ea717f4199825d0ea6466a49bc8e710d24c7447146cd80ca0cdc85e812d2702063a355d1b5066e42f40f9812d0cfa1aaca05938903820a8418e949723fa476a355c337217a0bb41459405126e1aac3668a730cce2944410c64f0ec20c0434446cd8d9a19f41458337230a46d4283882110f249d4b2592e721da11940a8816509be46f488481d51096451c54648218d9a141c8da8337217a0bb40e6866710424b9c232833309ee45ca43ac6670a0e193c3b084f728452086297852d24ea21c441088748d9b0a2c19b940514da1b340008a52926f19f4319812d066e42f48da81f3004a0bf40a784ae926b1d8434446aba36a0cdc85e81f30cfa0a2c8c2887f152e24d4370892525fa0bf49c0814f126e1aac3568ef8926f21fc33e828b230a4aa43598a5d0ec23c5249ac28b066e25c48da90bd03e619f48c2893513f62884a4b92fd21324e0471a810114b924d643f828b066e501433e90bd230a24d454b82ed1532192c351883f0dea0d1c49b80252c9613ec876824d1e3e05ec7114937a5fa0cac9c08efc926b21fc49a86e1124a4bf49c08f010d663bca49acf051fc64e0497e892509f52456239907491e74044710841b2005230670e84231ff9229680b900508363892314c3e50c5120be30283db0881207602f806309ad133e031805f099d205e6f28ec702de39822fdc5fb11492046a6e906329c11f9e13286612d111c3e01c950a87ef0fdc285851118f50fde62c8507189d0b162ed833325c24c52131c2c504c60fdc38787e70a16245448c963e8fcf23cc47a963e8e1f25444a7963e8d8319a44cb43f787ee44621fac047009612d21e9d1eb0165098e1628b77114e22a41fa8b7516b2142c2868b3f163e11b41f2906502ce098c45186c1107620cc3fc9037222a42e41bd838d07a611cc0e695ae8d834a3459844358cfa0a3432343f5858a2ddc5ac850b0a1a2cfc2368b1f07ca419413188a30cda2cc44fa8b0f04c2265c5b1865f0bbe10d2162c33d05890f3e1e78f9a858b0b1459882c516b20fd433b86db0b7613cc4cd815129d22c7c2848b3f0d0a52c455384b70cba04040b88735107e1f9c351852316ea11144fa8b0e87eb0b1431c846d29d22cfc58f850916b10b160b48a010c7619141624305883e1c3a028c04b00a109861fa830516e609846488949128a50da2fcc5e70d810fd6182833716e50c1640e88110bf20fd466b826119220bcc4a489450a1a2ffc832881702a223bc422876b065e0c1413d882e903b0bcc40e8bbb07ea23045ff8459088a24be372901691830fd466b85f904c232448439064905f411457e481d9022098464889f50bf120464088c3c902f098464885f908da0fd466b83e520ca098c6648335222920461fa8cd7108233522fccc6d099a0bcc1fa8cd70a164aac372901e87eb0fd49b386e70bf20544130936119210fd65dd83f518da0bcc26692ab2c421ffe20a8509088a1da622c900a87eb0bcc9b386e70bf205441308c910d32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x192432a865316f2236244cc88520c2236244bc065006a00e403485e9041e1c3613a823c8d3f0ccc5dd870d0d3e238c5d594528d3f226444b869e91331c345dd85cd0bde2f2445e48979776443c419903728a6436c3378bbc8e1b192c32a88e28d3f2eec2e68619112e0ccc5dd889b221e20cc81b883b0fda19542e6869f21b6228c337889d04ca1c348278575252a22625e7cbbb0b9a17bc30c889b115619541998bc98cce502244bcbbb0b9a225c30cc333041618625ddcbbb11bd2ef61e488f897774a3441990370f52199c1304bafa2662eae8678abc974721ec54b88708fdf0bb43f74b79807200ec2f0855296e717bc3084b678bca00d401d8b6696d340dc5a84b6787be13d420848f1879223c25b1c88d0b02223a5aec92d0b02252a5adc03f23d12d5663c906b0bf52d4628685fa969f45648f14b3ba2b24b3259ac5c90ba61734aaa8926964717648e84b1ba8ba137a41ac5cd10692c4601b803b16212c56719962d1d412c4678395d71c652a3644a828315192c3e1778f9895fb19d498f48358a1220d257cc32715212bde4508a9711592aee334857b22bd134e17682ef110a0a0c376431992aa239c033803700d201ac44a82fd06320bbc1e488fd09a62aea578c65923bd21be43f850b10dd2bae33e802505061e8254cc36320a92a5e32f91ca952300941418ff495174b94012950294f725044e54a73a52a228a51cc5d527b91266280849909f5287650e8fef08363faa50ec423083e3fa2228c0350a6614c4228496ba78e204a029c19900a653622b3c52f0a62159a4a4c34b07011cee1d386fe8dfb080489d455980022b22255c0cb032d0dde35986e6803f14bc5788a7b1522160457b4003800629cc00f40ef81c6393200fc4ab000614b42988cef2a66329c696896b1a26079c01880450076348c1d880ef28d634942ac8d17152e031c00f873b0dfa341407390ef010e28e41678d1501d24bb200fc01f1a161c24693852d0a6252a41bb8cdf07da01fc9aa45598a62348c2ac80c519be14b4a548d268ab325ac50e80ef1a2a01046968d230762344c0f3803112921bec3a28d151a5a079c296944f0ab24c024a4d46b1a4a04d4a6140ef9a5a348c1d88cf71532337c062894901de04dc09c8d1922ce3492077c96b1a26287468a80411a5a079c018803b0a5a14c437c870701de342c575951281df287468a80450a6614c404780ef0056341406e925092932a64696896b0b8214b42d8852f129228e411e8a8315222a2a575c3ed06ed2a66a8684051a4d2a5e68c8d2d0d062a624b5cd2d152e3464653946b1a4a1a0c54c896b1a392a664a48260952f327c1528d1c94f714bc57c8af094e74deca334a45826243324cbcdb1132e3682263c05f032d12ae26384aa8e372f4c5ef44c78a5a000c298937b06e912ae05880030c6e16e42df86410a5e34ac263843d1a46429c20f8d2128d63494a5084ab09162f52263ca7b1a4d128ea13815e88a30114937439983be0bda0f9c23d065506be20185008207052491940e9852a2ee2053c4032481000e6c88a730005007e02280e88007347c00f8d8d1b26000c67e86370b7216fc320852f0a6205140cb80710196029c679843d1a1e107c1cb81791b1612d4684849317a9007e6c68d93000633f431b86410c8618c428c8d1f1b1e541c00f40a7800633f431b86410c8618c40a8801f923a16fc2d8939b09f613e400f8d01081a497482e403d8e0e52ea002c4c70ec2132a001cd1f000633a40688a44800707cc002800302de343c68f800d8c6e190ca4a400781ae2912002c1f31aca03ec0f481e51aa22a5c69c400394e636340f98d65026e000c68480df000e33a40068103000a031c4f98d50801b07cc6b2852d0a660a5414c8d391ae208d40e540078006342406f8a731b1a07cc6b281370a5a03140028103052a0a649c28d38800b037c01f8d8d03e6359409b802f0a5e14c438b871b0e3e1bfc1cf83a31b16551c1cc400394e636340f98d65026e03ec01786430a5e18c454c80030ec61c6c053800519e600f437c8739000e34e415f8299020600340d9898305ee51f4575400794e63634053802f153207cc6b28137000a33cc01e86f90e0e000c38d804701f614b4299853100722a5c6a88451052a040c06e800701c200ac687808919d2027c10b9095035d11460f980fb152e354429682c3035f092c6a3400594e6363405380030e362a6402381f31aca04dc017852d0a6611446a880051a7200e40778d0f01c2040c14a82c328f2072c6b88d471b2a085c11a8afd19d21c1c587400580061c6c2288d5114e636340538a99008e07cc6b28137005e0a64a4681031a1e001400680ef0df200d439c8ce9043206ba228c1f31aca03ec54b8d39291a061468740a7818233cc0bf8d1e800729cc0538a731b1a2a640f98d65026e00bc37f80411a8e000c03b910a800700bc5398d8d153207cc6b281370dfe00f467980431b16000c38587990a5e14c41cb84a3082a363c6c9851908aa11441f68b11013e54346744b11807a33cc0208d47042e099c17a8d5095330e7c1d783a31532363a587c07f0186027a539cd1f01b229120f9cd1f03e603649c041fd83fa4a4a515c3c309ad07ce68f938114e635440f98b15161e029c38386370c8603440658ce919e62c4403e809f02de28ac6874b1583e6351c5398d510306) (ReplayFast.packedGroup 6 0xe483c831b233e3b7c6fa82511dad00d600c802504720f2401b80350072256c1aa88bf09a60bf483c831b10f621742ee820504ba0274b238ce119c61d2424a845c85fb08e4456832f00320a0c37682ed0472009418c887b04ba252c2f982fd0b924d641a04319803208e401d831889a708e400c803b233e0c6692a831888bb503c4684355847200640128b790633252c17ec265047224b4032806900d6254c2cb82750dce220200cc23900320bf42ba8319117e1d045ae89528633006434f84d3063222ec459935d0b9a20ec3f69689089622da18cc2fd0aea1d041aa831910ee21c42c0887886330bf42ba874109a611742f98657063200d401d935d0f0620cc830844320a6104ca73911d114111761aa82fd0aea1d04032806904ea134c11c8039124e097419582b685fb019403482750032134c11c80670d4e22ec1aa887704ba0bf422e82608d4f0194034827509a608e4033826505660bf44a9845d85de1b9c7a6435580ca01a413a8239112e0d52159d0e326b9006634f8019119a17cc11c88d10bb2134c9ae826510761fb4309844f118d09162d7870c80330914159832d0d4e0194035869f07da117418c8013017200d400c803b27120e5c44683f11b6e10646da46a7865a0c6434f8017003201a4035841f083609449c481d7072e3d0a159c869048a08e44a585d90632134c01a803b24da229c159841f067637741f88fd08567004c032869f01720acc19d8318856700d401d8e0b07e236ca122c23910d2252c2ec84d30cae1a342ff806500d61a7c1f6845d0632004c05c80690d4e33d48eb883b106639141598275114e380419c82451c191a9e43482391296176426986570d1a0194035869f07da1174437824d049e220c24a86a69107019403482751aa521be11c894b0bb20194035869f07da117418c84d300ce49b4453833b032e3bfa434c06500d61a7c1f6845d0632004c05c8039088e21a469d8d3d1bf621bc19e8f3290df173c126824f209e1254405486990d2019401b806904ea099471f486989a60194034829910d209d41328f4690d3019c03482fc90cb097ca5f469fa81e0c661e4894f0472256c269935d1066414ca73831889a70f2444a940f111e08e444985cd1106222c2259689101a1bbcb01888486ab0c94ac2423986aa2a5c34e806700ca00d401c806900d62a442cb827505fa08e426988791746219443b82ef04ca16047a544d3952e0d54548803900ca01a413a825d09a624ac15b889089a70d54034806b152e165c0328275152209747ae806705fa55b45b1435580ce019403583550642065c26986b309ae467c588894310d10d5634f835526cd1c360328035007201a42de870c8dbb1ae42f3832289a74d9c34f435589a61acc1aa869f00d2019c17e801703ae19dc19e93c305c616eca6743558d66019c03584d7119e21bc349869f002e01a426981d70cee0bf454b8065006a00ec471846108160cf417182e104f204b4105832f06aa32ac495893d11f2242c3b693170db9238ea07869e89a74f1434f41558b9605521aac355110a237c269943e919f01a403382fd0d3e005c034867705160ce4171938903ad226e2618e668d3f1a7c1e4806700ca065c44d887f233e097476e88bd8d663b9234fc3c9117a1a7c44a48bd87920a540338065032e226c034895505fa0bbc44eceeb0d663bba44dc3c900ce019403489551136225417e82ef032e3bc244dc3c9194a21fc0338065006a00e48cf81971289223650e8e131c2a1064708431987920c6445748818b023e2a42cc5cb0a7255621e4c88110b2199c3d4884d0dea0ccc1e4888d11361a7c8408876911b0f2442c806500d209d4440803921ee21dc36b8905111d0f2642c806500d209d44408a97079200e4942889d15ee43dc43886d7120a223244ec859250a0ccc33387a9109a1bd44408a972b76223434f958710e12166034806b11022a5c2cb806504ea00dc130892b0666099444e893d0a5e23c43d489330cde23e494a88cf0a26242c5b38aeb11c622f422e889110b204042238e3e91e3220454b892b00ca01a413a803910921d3c47888ab21ee21e4a608891120b0c7454848f184c2220442686f5108a1dac19994e711221a7cac38878913b172c19985fd2286438488a489b8cce229c444888e91030f244a58265110122660b78eae910322641e489531136220443d86670792252c2fe92850dae1ea44968893109200943f685c891030f244a9806700d2561444088ad0636224c17e82ef1e99226e032806904e9172601c803b2aaa15442e494fc91331b0c36f488984f61f92443c27b0cce1f92440c6670bfa0f2419a820b0fca4ccc13c827b11264b14376486f80d2019c17e8037007622ac4408b0f113521ae274816c8d3f0194034832104ea56121e4cbcf05162eec34f889d07921bb41768abd107e0ccc9cc43c9979e1a7c44e8bbb0bde21ac12f93630aea0f24830886f0e8222644828ae711e11d0601c803b0e8121be4358bbb0b9a17bc12f869f113a2f3c55e883b0fda184c2218035007621ba1e4cbbb0b9a17bc435825f0d3e22745e78abd10761fb43098443006a00ec1e4888910df0f7c20685b72c510f264428bcf15ce0f24443486b97761a7c5e7889710ca21aca0b884490d72eec34f8bcf112e1b0c5d5886b10de2a925d5c3c9179d1cf639e8abc913b)) (q (ReplayFast.packedGroup 6 0xd5c22b8265085601e413a8121056e042453585e9211a2d1419785350dc61a54845820d042211cc01582e707c6073456d90cb2346539a29aca6b0bd2180c2b98d5f21160834108802b06163abc0ac89e4856f052c3728ee88213140c2838205042e048463882650be619ec3a984d9056e312c29a8adb0506426c08482e7065a069c0e682530eaa219a29acc710ba2085c132867b052a14d42b782e10aea0cdc4148b448a6b15a494c84cd0dce471c63a42b78a06141c10b812104ca19ec3a984d90a6a15242b7909502122b6c83082b7035a31dc79586b31e5d0426090828305760afc84d8109066e0c9c23b8fb68a9319ec2ba85690e9a0b9c1418ada885731c4132867b00e6074c2b781ff09aa1b947c0878d18250f9e7c286b31eb90f8e17d832102120af2185c32f0ea606d40128adb04ab0d148ce881881ef23ac3019305039a15d40ea8c7101ee0f6c22b8441086e02c422182550616082c34d8b448617110c2ba83e70406095207bc1d5182607546388ba1089e03dc4758603260a07d42ba87ab0cf615cc234830b016a4e441f180790b1624321f1cc71257609941acc6e51ef50c2e5d08c7103ea110421c85c307c60f14093854908c6192406c8937031a0cb419b815106162d1207bc6030f5623ac0ea867b0ae6136407b84410872229c1ad83db078a049c79c818c81ef0754301863f11d64c140e68575016210ac1ac843701ee17141ed90ed17422d141058c71089e0952486c78d15e23192215c0b5016223ac3019305039a15d40ea844308560f9c1018c7104ab09942f9825521be18521f3c4430ea6171c9c885e50bc217a463b8c6518e229ac32985f30f05075633d86030ae6444c1c9812d03aa0f9c45684b49217173413291250d4924160168031006600bc71c8dbb080a38da47ec5cd25c22dba47cc33126692376016803307a2173c90188ee90af56f41174177927605dc46e8033005e1d8401c417790ae00b4017817691e318ac184416582ca00aa477c4692be5085630e86a28027004c10a48e7802627e2028c01300a1238e00989149023004c40848df80264402239c01308e52366009906291a3004c49248cf802658fa1c8c013072123360099436918f004c88148c380262ada3e1c0130f8522fe0098e1e9177004c63348b7802623ba459c0131f5d22be00992f8915b004c8de48ab802646fa453c01321f1202600988089143004c81643e380260f8a1eec01307b9225e009902a8057004c0154079802601e2403c5fd100d15b610c856c912b372c7bb83f11ed906de34b81b686b30d6c23b8359086d224e30081d69123004c1e19156911f04cc08b41bf80ee1004a7b81bf06f11ffe1f687fe910300944404035875e00d2446c691123500260f18008892f00c424b488b89122c32403c66f100d2016197880490ef172c43b48858c7e091221ac53308691dce2fe87728adb076c2b6445787b6115a154c6590551220e2ea93108137175404d40d38baa034a147c3a1129104ae147812a8577009415d42c1804a0b0215ec0250579220614194b48bc7178cac9487f804a542243dc669226121e62dd8ab290ef17b48a148718ec23f6a2ebc65b0bad21be3268a1a90d3195c9ca40af8b6a02ba433c5d127d5217e32693ba90bb57d477247ef804a4fc23a0c5cf2bbd1c362998a3a8ddb004c1e381ff23011a9e158932a8d3f15a48e045dd804a536a005c13101be124c005949a806b146401a45c98cba4b6a2cbc3f11e0d154624882b88a8b3a3420d8e8e89c7012c0228f111bee106c78644d3a07a4f7c8a244d1ac06433c5b742bf804a0afa243c411081e0ef40678460801308649aa80090361120e5028a19250a2842005c7130f2e02cc005838088ff07e432385450b2d117601680c50df50f260a4925286ab01c4037859486330b8494382e485fb17c4225857b15764fb430a42b5805e00b46dc424582922a2a120c5cb0cd612fc8a642398cd612fc6a6406b889e478c281912d0fb6328a034c5d1040a4faa013c023004e05b2033c5e90422029411e4065826a046201dc44f088e2c6201cc4870c3a11fa01bc77122aa442441f84e30b361a9201ac139091e00148c888128033004c0239192802f16bc2de8240802700e40098877002e09149e14013806e006401a8025166a00e4009803b10ce229c455925529ca228415a883a806f09941978035041600640128b35006e46bc350861f0caa42143b787ed11be23642f985c88073085c009801904722be201bc019106620fc82986f506060d0413c82ed0dd9005e0098035003200941e48039007622bc197803710fe097400b89310aa2253c2ba85f30b925054406861f218100de01a80370bb20f2400988af065e1d4c00c806700ca00ec034806b24aa45b4329885f239e05644868aeb12aa23f424188e6806f0f2400c802500ce0194034806b11862de48b6801704ca253a00bc3c9002622bc197803500320a543f78a8c802700d400c80250792019c0328037007201a4035828520f21bb418d82ed002621fc2ed825d002e230c5bc916d0ca61a8441f86f5068d005e00c8025006e00e483c83c90026217c01a831b10fe591c3a7883b2549004e00c82850cee502c17e8339002e01a49c484d103ae0bac0bc801285fb00640128037007241e418d825d04ca21da009c01300ca02e400c8025006e) (ReplayFast.packedGroup 6 0x7940f68f2c94df1ce40d94a6d809207c403c4a63818a3712498c137026239ca439c0451261185e0248078874f185c80c83a71ff9185e1d883a3200d185602280c900f1006e1de801a8b33185c2cc861486bb173432590e48037035400d4289850e0a2445f839106b902ae10c88728037006c055473b80861cea171c67705060b8a478c50b0a0627c2475c8f111d5298640992d30545046e5318a611b5d015e02b811a94c71a5c34a86e094c31a6434a84fa94ab16c42df840c8e2b106c00e8715051d291e28c901c947728ec52381eb03ba3cfa523ca3b1e6e07847a54a3b83be07b40f48f3a870f1244990938b070d0c5618a802a90eb11a443a4a2d9282309a50fc26307ed2876234835894370984227844b170912c633c84b0940b3704717400b8746106400549f9914a107c20c8e1893ef01bc18c49bd83ca07a47974899913237323e5c505097e1f2c966462d8a0e2762313c693041617cca87968887c70f8c316461b8bb6081434683d50bfe186c3fe87d11076462c30e91ec8c37189c30d941893530ef4231462382da188c015495b88d647dc96649558b9e1fb43d183f32292183a4a9c65d256d253e012852f0cf64d3222bc6b31d45004e022801281df038c1d780ef0ec2115a4a5c139027638b24a4c41b003a1c541c1494581aa0ef4a8b4547878a11821b9c19d239201241e08547212a08841ee83729287009492744e588f2139212ac32f04a924f625c8b6f0a164142485c6c3126e242c536493b93b614444f34371840a113c1b84937926e141c2858a5e926f29d42818a6a926b2d142818b529263033403c492d8e6e05b2495cdeb1d9e05bc7344927808e01241704925a87206540c780cb00f1246e3ed851c922b01240fa8078921b46e427c490b8a222982220c5b50b5e0114025844091e323c4283850b15a123c656e851115a523ae5778ae30a062b6a465c44f088a26fa453c9f71352111c4dc48738a7208ba01dc03b25422d6201dc03b1616112c5814805806600c40168dc680730d7c01c471ba3121c6a3aac01b2a0a05b238dc71b0daa3202357c76b220a05649c984df0b5623c2252c025050a0c7425243138b36187426e422f845e28b419b831289fb113c974422f914e2a24542866706261ea442586f3108e1f644248757041617f452a832d150609bc1328253039a29dc372876115763e041178a81099a444c5234313950a29dc1898a2d114e2a2419884fd14c61abc3bb90370ea91abe1898a2d114e2a24198834305da0bbc9d48a1e89fb229c5448313145a0cc4357431389fa2a143258651150e287c18e831289fb2a144538a89100a2a1c439806d14c613f44668a6e900b0c4c18e8a1f05de229c544866706661ea442686f5068209945414313914e2a24333828b06220c4c19987a9109a1bd443f8a1f05de0d0a3aac8a715121d5488a880514de2a042868427148d229e4538a76836f11b40db48a7950a29549e1940f0c02291c5408a8304ca0bf244ac4cd1efd20a684a82be900b4ac454247ab804a0c74481477184f60c0a3aac30b066201b4516474d8a1e112c59d46afa48a2952149d03f24964af20b0c29302c20c4a343c64f1269192632687910fb214f434381a705da0aea2ecc46907a20d8c93d8b710b4e1fc428c87a507e5169e1b191dd24f5167e3da92ae87df17bc10482670662538c084932f10160fba157c65d04f60aba2c5c07524ad15ce2e7844f229515be2ec93d323c515a62fa88f88a93142c81b8aa48a6b00b406186fe890b00fc90483a523cd001609a83a50922001222bc13509964644032442b8cce141c36244298a1a2d52213c46d02490f8e2d0859f0b4d0e2e2da85bb07f6022ca924359849e141c912435785da07340c3430b8a0e093c364912b22124a8a15bc283057509b61db842f1bfd093e283884b251d042610485ef04ce1214a9640b5816a4f1405a85050a06503c084421582b22b7c75041098cee13645eb88cb067a4f0c036812d0b72228c5fc832f04ca074c5fe8bfb2b762afc1418fb72136445c23882f903ae0084084816d137a4da40ac8eaa83a70cbc48540b5816a140c2838c6b00da228c10a8cd303a605645064215816a140c2838c6b00da228c66893a70dca56ec57d8ca5151e085450640f783de57fa05ac0b50a0e14148c480f7180e01b4592832f049e29344e2815925fe1dc482987330eee05c41a180fb05da0bbc5618283084d093e4e2821582b2201207bc06d164a302407b81d3a5fe455401b883f04290426096806d0e6e063c013816d08e611c413640f782b2271205ac5070a0604240ea8c711742173c22783d10be61a441329689101a202c37780b5042e08143fa826f1002352463b8d5b0d66355205ac1d5174231c422785cf2d1220343cf960901320f441f9835f04ca17cc07b838f071619ec30185730d2229ac05a8463056e074c2b781ff06b102d65358ba118e2113c2e79689101a1e7cb04809907a20fcc1af8691016a4e1c06b86e51e2502d605a8c710b9e113cb44880d04ca17cc1858d5b1c0a200c105824f168a0cdc7b5430b98e209943a986e30d2a179c18585c7047e10a43598894861702d42e2820d0422083c21e802b168a0364093830b03190ade23182751ef622546a986e30d66200c3578f508213141c3a981d50a0631c42f980f7071e0e2c33d86030ae6))) (q (q (ReplayFast.packedGroup 6 0x2fec5f4417589ca595c27d817497f717bc2a985cd17f350241968bee97e30ccc7b54bef82d250e44664bd39f923a242478fcc89cb2fbc1488bf11282303460a8bd309c92fc65f8829097eb25046064bf190d20bcc4a08a2d0dca56ec5648ca5156a309c5c583ef14a52fbe4a08b2a86bb15ec1ae4be9928230aa5f3c001184d154e32a8552940b0a0c175491d962a1acc50245f9863e17e245bc6410c6e190c45b891c94ef3f847c1833f1f4502a653b80a91e62078c7a541eb9786130c5ed40a983d602a252ac00306be29525eacf551f520cfc7c64bcd979a12fc5e14ad797aa2b5a5f0cb33097e2c9a56bcb8909862e72566cacd098612e456b4acd958a12fc5664bd797ae3c625efc3bd246d0b0e82f82c297af3c8428c8f1297ab12fc25c8b90918f231c15e4bd3981a30b42888c14979f130c25c89e0977b2ef44e94bc989862ef625f89c6977721c460e4b599d423c5473a8b591e163c1c071828f271601925d5c46b07aa507a386c8a70e192e8e2f296588ebf01c43af4b85959e12e456d4b67804a4d325b1cc47097231da5acce751e16124478a4b0ba242090c2244a3b8bde117a214c4c3085125ae3c68c13129312fc25c8c4492473c5478d85191e1d232e03a91749133083401541b983721a2a434c2f300020a443058b2b0c3230aa209d48525790e461c88413271921769e1812d0c022a1242aced11bda05bc73648279cae3aec0b78dda8e1b232c4d646cd866646b43d4467990ba3bba1f1c50707c5170e333833104f6215481f43e388d20f8a2d9cee50186370a21fd155087d1646022804b0871157e234855e8ac70cbc43443138d4a0c4c35145538cae2b22298c32f21091136234917f2ce5103e81b8826880f1abc1988845061501ce03992bb294a135a194c5cd0c3102e627d840e80e702e419486b300e618dc32085330a62101c27d83f511b1101e05c83290d6601cc2df904709f50ca60398329132e3d64697432980e651842c881971a5d0ad67a08249049a37f2039c073029a422415a430f874625aa144c3a31291061e72c8ddf02de3af20a7c8991c850236366850080e70ad41e3908900e6165433c814300be47e405c808d029e140427c86950d6a1adc23684e902ce2f9c25a8b59051215845858552829f0ad41e3908900e6165433c8143029e47e4a7f80b9011a178419486950d6a27d40da81870bc21cdc0b6830f211653420c3c679124615842b18186865313ec0b48328872316cc2e1840c8653178433c84fb14761a641ef816302ce15841c885c70e1a0834194408d96ce02321fdc2f300022e2a046c2b5017211341e394ff21120234039814327fa101c1fd859509f61a5404586031cd5113609682b5078e52e4844814f025e12247748e351de2371473c881303d200fc5b1872507da14d42c5844d1e25125e7148e851d1639ec73e83a9092d061e25a8645030d2d8e2448ee91b8a030c71a8dc51d462d8c73c4b798a0a358a15acb7916ce02e41e194ff08c60ff426b81430a8252e46cc8489056a39e2046d341011a13e25bccb6729fe396c57c4b6786ee02e251dc4b508da13ea366d3fd09f502a60f381ed14760b0c793408d8152023482342b5856a00fc6e28e351e463ba47848131102607ac06186cc96c7204c8bc951288e711cc17248e78306239a435c1f104e9025604a886a87df173c1f74b1183b64c02072c33301c92c0e098939c93f303444fc4a8b8cee2a2a53bc1e914ed0e2e2e1838a9557076c84b48858c7222120f7c1ef155527f62f995949277193487e408b811624ea05cc0b913fa2c44065938093fb02e44fe94ff270127f65b180b9029e42244fe8b0296c702e40a78a2a96bb517c11494ec817302e45ae8f1f029a42245814b5d81723d6478f40b9aab602e25acd2372a3212d2139c0d908c102e605c827316930cf43724b1184ca3b9253fd4ff268102e605c8b4893ef291474b40b994fe023c0c281890dca19d4a74938913ee02e253fd55b13fb598437249e793ce27f44e28507136d27f6282850d13e1279e4fe89b90a26279a49dcb1120b9242e485893714fd23c64c695bb12e90b4e2e682d28c5b18b44fe88f113c918b649d88f10c59165e2cb8dc296ab4eac3094b25a6ba47fc81f49f9a8ea4e6a460cb251ff122964fc88c111492d4e1938325046a0afa59dc0c1018e381236ec6dd06492cd60f281df1e491cf62e6873c964b108c70d4b19917e0b02125cee91bf2092c76d4b118bd208a42e34b0f82de3762306ce9b1d061834748463b8bd2083411e40f98c7603e2586ce431cde18347304b0b844a487a581d0131f0e1834812456584ca159257dce5f1bc605bc7614af9a1063ba257bc64505cd2bbe1ed85e5081d2b7e88e832695bb4e2454244098b6216fc20443158622058418a4ad385060af255fc69706764e3255bc20d112d2ace368860529a12aae0ce8892846708cc8d5403b865e00ea439c1ff10e52a960a7949709a92a5e1f593c2952309949334923836a0c3449143eb8b5e0faa453c8a71196112c4d14237a91e51c2112c225046d125e14c8496951f0a0c15f4a8d8b9619349fd8d4c95170ce49634a85867a2a1212ac26504a92a26b46861295030f1c89c41a1a8a2068454049319262389c0998e2c815b02b42258aaa950f4dbc9494a858cee0c62541d40f28952a06299864694ef) (ReplayFast.packedGroup 6 0x9bc8918345159e2e147c493c10d6644ba1b8d375069901a612f843700d232545168c7080d30dc412f8069069a10dc2f98c55066e1cc405a8a6b0a4e17441028c551826197408091e109b61e3424044db8d221edc3dd87fd0e6a136c0b84371869a099419b873104de1b947c4406984be10dc1a6806906e2140c2cf85a88c23140c2278b4e8b5311ac28183370e622e543468a5c86e34dd41b8406984be10dc1a680690a061b542cf833722461cc4aa6826f14ba17cc2e88a3d08860d147c486b31eb50d16772952715dd01a612f8437069a0d1419b8731121601a43db88d680d3174413285f30e9e1fb403494c10c22069c95f8c88868b097c21b859f1841097e21b834511d6097c5178ad484bf10dc1a288eb0cde097c570846b09ee1f6c28e84b91595097e21b825f068b0d342d48345066e1cc4532826f06665a3c363460b84ce174451e43458b5210dc1a68a2f0a0e1c6c1998265068a1e043be8c4d0cf6180c19b87310fd6297a2d4c50b0b3e16a430545f7866617dc81c93148c17142c3378437069a306c23584f70eee0cdc39885f714ad16a62858a2e8a9309bc363443784360d361a68549086e0d342d485fb967e313c1fb84068b5310dc1a685ef0b522a7c4758ad10d5e211436545a9886e09542d48a2e8b171b94645440f8896147c3ee87db220a103a21bc34d086e152656d8c7104aa2d1221bc437069a152456a8a9f155e0cc42e7844f0fcd152621b834d0a922cfc58385cf089e0ccc3f34549869a09543058c0e89fb162c00744378dca2d7a1a6c437069a13f45548acf170a23ac54d8ae289fb28ec4934437869a142c21b89fc869b1b9427e8b5f069a2bfc5c28d8915710d3637284fd16be287c4a484cd1b4e09541a644fd8dca2d7c2a486e516be17ec27e4a7596da496c91744fd8a1613f251eca890a3d28ee12a8c95145b3104281859e8dab1b542cf8c2118821d345e844378a1628bc21b4a1f96ee2c4c2278b3709d7172425c84ea89fb167c58284fd166127f633789fd15422a7423584b9123713dc48d49fda0fa0cc49228ac68a93142c4fe84b9248a147419887db0a922a9a4fecacb09fa2ab2493c935166e167e2e484b90b3d13f628584fd16dd2486b4a900e923f247c5bf844f17b1247e22592c8923b05bc76649198a12112c6514917889624f223ad48b022211d4839491389722f323e5c44b0f9510fe19a843f2109240625f83068ee72f0464c856f19b50d660ac877306b1237e59c888718a110de285866f086e11ac27b85fb0f621724598443791122d32194c3290ca2199c5d7888916850ca61308b41065231ca1a6c69304c20d34620438f8bd21a641ed8ad911f62d0c44491b1071e422c21b8ab691b320e43da88d78b9230821b8ca75192a0dc45d446238656139e3718fcc88e7009c493816d024e11ca21bc0b705990e3e2f4816702c60f9434c86032116083440888d909ce0e3c31183fd086d2336419912d21da0544a3b4831a89620c2450c25d1479210e12e8a649063063c5dc891c8fef0ccc98a90ab23351b1e19986c68f7b0544b1d47afa47a09bc7b5477b86663eca346c68d23291d260b488de8d432b446288657272d1a36b5396468c57009c9f445fb8cde2222289c51321e2442442585fa8c27160454643ef87de2902305c90104c1160e9eb861301320f2c9074357958e3294528434182a2099419792ff0ede414c3ab877721660d5c1a04569a56a5a222b2c2650b9e27f22adc20b065e15922a9d0cf253d0d3613d834c8a2320c4a068abc882f149c34685cd0c9615ec3348abd10761fe43f6855b0c1e105c6e944e58cda15a225ec84118350fee3ea91552bb90d36080877a858b1ef4a1a40398072503c16282f300023034613860b178e3094418857b0fee160a162c039067a4e2401c4291a3a60564148859b09c10a463508833225a056427084df0b5618ac421403994f600e4148425996c24f34873421d8cae2c8a10dc33717dd054e81b82588073139401c8153063a087413792b30666554a0f3c31d21fd06a618e93f482af5264175415397ea00e427282ff0cde079c10d89171226287c5748c7b08d64dd453c82c507da17f43628849108e21143a787b50eba4414613865d0202254c0d48481250648341d5834d02ae054c374878729820d9a162cc7b175a0f442fe920c8437079c01c84e5043a086c12fc8eb145d086e12f85ef058a233423591a51092211c3a787ed0f6a0fec2e885e50bde43b495982030b8a2dcc309952d236e086c2ba84430132069c20690d506be254c61143fb9282294a162c5ef119a144423591a5108a44148ca83fa84bf054451d88cc843b00e49ba84e483cf28b4272803903ce139401c894102d2235c5298267066e58a488f88a104de1acc5f841e782d205d618f911e80732fd4337817509ca55dc01c8caf058a29e201cc4e502ea55dc33785ef0aa613ec48c891f12424c4c53e8c2b230e31fc2e88e4909ee117c9068bb10e921ec440585ab07aa097c034957d0c2654b40f384430762087404c816f0f5e102c25e8038923313940ba866f2aee154c2f793af106640dc8d288cd928230522a9cbe90bde17342a9865517f1154e1628a5282eb2fd433784e505fe05d45fd8919195e309c50f8a790aa6176c573927718f60cb44664bfb82ea13945fd84fb0dc60cac7e54bfb8cde)) (q (ReplayFast.packedGroup 6 0x13ae0718b5a805700ac4568c8681f312b402588ae816f0e3405b8433041a03e2273c62f0c6612ba194cdd706523ada26dc5fd222a19b45f9445f865600ea056c0ad0dc90e464608419083e385a080c0cf020104a6a9c812d0cfa04a21a6c5191dc507ee1a681fb201a0eb47f6434d875e0d321c7c94b071d03e645688b301f200aa094c73702510a8633e82a0820310bc080438f9dda04dc718434d87520ec47f941fb87560ecc7f841a583f621ac0d24129a67222bc094816c865701b419242a1825a4bcc868421d825a39aa0c8c04b004e1a541cb8071023e02241b28d0111c5047e0138397076e429c1c8856714a9044e2ac82f28223044c08892e5023d054e1d784ca82030edc23040ad8076503c19e812d020202b4a684101867a4e24a07812d0cea01c403791db216a2172056c0f10efe2172034c4cd1e3100ee0349367015a054c15086b300d200e401d8acd099a0a440c881011dd902b601c806902a6087427e877f01e20a84359803b067a503c22f80ad02f22ee41c78afa843b01a40a982a10d661dfc078833d281e4f0c22f8179027e0e3c10e8196854301a40a9803900760cac078877f069a117c09f8181032e035c150445f867a2b721c7c0d12896065c09f8194815b02b493e432b959a0dc2194c16f1ca500ee034936700d200e4194815300761acc266829103222274080c33d281e3c049af810083234bf4a4b96a282030cfc772403b82a60ca401c8191007601a477d8543099a522c77b8e2f02022eec2818505281e07aa194c19100d21dfc0be817901e22b7210ec0d926f10646034936700720874034833d281e39fc4188190843b01a419e8069271203c4194803b278639fc542813f1772065c06880d926f21acc10e432980d24bf4a4b833d281e4dfc01c8e7f154a1dfc23082908567392c759816f1ba108769be93690566087205cc0b91d710ace159826525590ace7c7833f1f550a8606c893917aa14647c794431f55087671d8dc902de3aa205ccb0f1ca900ee01c806926ce01a401d95fb02a60acc05c845905421dfc10e82ef04c209545a042b380d2054c01d80b908b20a843bf821d05de286c13084eb2bf6095459942a1899a0a46150844312461acc77d85191ded00ee03480b900760ca422c891f05221dfc7cf82ef17b609846288b9d067a17c428285cf05663f62194c03b0172054c0348459123e0a843bf891f08b208741778bdb04c231445ce833d0be214142e78fd705670cfc51e42a19e1e1acc77a403b80d24d9c05c806902a600ec3bf8459067a4da410e82a105de1acc50d8bd48543087453b82ef0a0614245f2403b80d2116419e82a10d6640a477a803b1de50a864918939154a4e0c13a86788523116448f8f12843b22749be84fd043a1acc7c993031f1d08767d18fa10a323e6a0b8c6e72025003e465800e82a739fc03440b9a81e01a605c815302e22aa40348b0103a62bfa0b8c0690072054c05c8adb160205c48b78ace82e32c044758bef065a2b3cb0a8afe8173054c034803902e202e462a8c7724ca195c41d883d0fda1bcc15082910a3e2d1410e8ba118e2112c5ee86230d36083c2f4908b18d657b463a421d98ee1ef410e42a182a601a401c8171017231dc62a8c71056602d42bd8c74817301a401c815302e202e42818c9b11b2499205cc0690072054c0b8832924ca20f4379922f0ee601a401c81710652499441e86f30a3e110c39982a1017201a401c815302e20ca42cf82a10656083c61088cd24c90a86034803902a605c41508503126a158c64d42a180d2054c0b882a124ca20cc82983250dc63bf4a73936916ee09947af42a199362dec235827b02b20cbc58d417182a605c447f88cf00d2054c0b88c7724ca20cc82994e7168905c610d803902e2499441c87b50b9220cc829815329ce2cda0b8c15300d200e419485091812257434c8753188e0a845b185c90f761cd40b88151264e18cc31c95e5119e0c94717937d1ca10ca60a980690072167c623415382a60ca40348039071e23ac56c8ad10f9a1bda0a9c0390652054c1c7c32900d200e41c7850b15b22b14420821b153d0e3e03491fb00d20c942734329865201a401c838f0a0e142c22f890b01ca314a22fc06900720e3c28583290656117c5f78749065a21b489388fa88bf01a401c838f0a161434194832b08be4994419883d20a61ccc26d85a9164e1bc452745a98d3204040b88151264e18cc31c86412bca1b8c72a44db962e1bc4520445f871e01a401c850b1686221c63940b9a23e42fc0a885b70b8a05cc04c80b8871f01a4370806906520cac7e6432980d200e41c783290a0e142c3508c52865301a4194845f0d52499222fca2f18dd0ca60348039071e0ca43378a750bfa1b1442286ef24ca17f410790ed02a2117c64b438facae0ca61c7806900721b8419284db0bf6237c283832889b7142c7e6438f80d20c943718efd09b60e3c7da817d0ef50e3e0348039064a1b8c26d8fcd0a163bf4a49838f1caa040459381d3181d136e03486e300d20c9401c8efd292639540808fcd0a1a142c5e1406980d200e2263c05d098d10de0b78e6286e3133477b415391d619bc566851d02a61f6a1a6cacd13310d1656b809d26ed097e17786670d9901a612f806915fe10dc4758ae3069a2b6c3088ab90e9a2b0c2f9826506e228842e88a3d0886) (q (ReplayFast.packedGroup 6 0x1c32181891a02256400f81fd03f5007e00681891a02256405580070c8607ec00681891a02001c0a3801f2596295427c41898dce360c055c00d000e52cc15d400d801a02ac2d893ca8157001c0c480ab001a1acc00a823b01e24c2a0c4c00d1a5e1acc68e40ab800e18dc32084cd29720ee49b584b4803f001c2df864105410036003801f002a0034125401f9a3a001c697800d0a5a07cc370801f056242a200fc5b9001a16c42e0823d15bd003600386411ad21262003c2c3000e0b0c00681891a02007c05582b30585007e68086430a5a14cc0689381057a072c67d82b3003d06260f5800d8586003468086b3034651f40c4800306be16c429980f122f609320d1c6b31a0243d405393650475003616186370b72068ca3e800d038a5352006d4730312340c676816f001a34420d1c6370b7214b4297863121ea0694a3e86e70da6265c11d875304c24e9c25b85f51b6232740d188b70af232120f5c6e71b0502ae0f580aa803f007c6c042c39a3a0aee1bb8d2e83fb34040fe41eb8c8614b429981eb039502ae0558d4a85674dec078859285434d24279424d8c860afc2e241a18a5a14bc2bf824c831306840c441eb83d60af2146c33113390936296852f1871092e52a8631116e13fa0f9c2a703e508ee296852f0b1a265c6d48260843b170429685b1047a283c11741898b8216c411e800306be14b40c441fb85762ee44f941a180060d7c31b86410c7a14b431881f9054a0682055c0030a5a339c69b80ab1b0107ce2e085b1193e07ca0f5c00306be16c429981f922f507468b486c8838b239c36d41af8a161434462410788f6041a0d2c1af1a02029a0cdc2a50479064e031805d08c506463b08be08313296c500822e82cb37a448e8e66824b0a0c84d812505c1055e33b909a82ab2bac27c412ba5a62c0a094c28310520b8a092c67b2bfe0afa08fc3fd0a01044648981ea81f3379c21b8ec881eb055c17240bf89ea11d205cd62f0d7102de179800117162f1c5958c2702aa308a056c261255a2f9a054c0730999024e33e82e6811b423c1cb408982fa445a02bc165062900ee01d877f00ad021e33393e30d1100ee02b91fd0075019e12682491be500ee02b954b007619f409684af0b5252c4056806d0112019c8d481890251019e01d80570cfa04b425794b109ce02b40368087011a1b7427c86b7064611bc256818d0326054404a93390ac60cb403381a728d2024c5eb82f3022600042098b2a81270ff4794854a811300ec0498089012b04b433e806d29620252049c093007604b433e821d0256063425684af08a20114a2f950d0c7e17a405b4095a67203e2049c03b177216a49a2408d921a3be2043c3251df9015e01d8057010e05f4aad82a0810f00ec096805701e22444263937b015a236c036867d011a1a542448093010e075418c832d0306524caad84b309ce12bc1bd838d0b6a191419186dd0d6e460c27c81cd03ae424c0ce83db0b8e413448293690b2a10b41ba863b015207eca77812f012a2c3430680df16b62cec05f8f7a812b09849d38be709b6071444d8c4081271504a584087815a015ca49803b011a021c263937b00da19f4096955b0172139c25682a1095e0c8c36e81830c8a13e48c182cd127e22b2043c12d01e224449bd806d0cfa1a549b284e7095a12bc8ed85b50c8a0c8c36e86b70452460c1c5856a80af00ec036867d025a023434a80ad010e015c77e8f1f06461ad468081b5012611b40b383f5086a00aa049c03b0cfa021c056808d00ae024c78f806d0d2a3bf435a83231a0206d404a81d50d6e4ce40b684f9271a023c07a926129fe075c11d40f58cfa04b425984af085a19142069183289e0b0ca954093834a0224036867d025a4ce4ad680f901ea11c49309183024a075a02bc03b025a19f40438111015a01b4046848903363bf478f83230d6a34040498b5f296242e43d094ff2a32116c7898a6329a23c2410b8ef11dfa24c40c482d50f8e015c115824a80af2cd402b8496812700ec096867d010e02b40cd8f1f00da023434a8efd0d6a0c8c68081b5012a1adc778816d09f2024c047811f24c253fc03981d1093a06442b5823b84ea092a0e8c57104c222941778ac0823f19f425684af023e15ac57b419b810e022401d867d00da023405681a508e6066c15941a596be29fca58419b811a3404043803b0cfa02b403686952b5a06d477e86b51e3d04462d4943d095d021e01d80ad11b601b433e812d011a1a540c6804508be087419580c92a1a10542f38d0107da0f6c0ea8111025624c47788f1f010e100c146820d1e26460c21985c7034a07340ce81d1095a066c2f58ee9047626f4482904d096e01cc063948704c24e9c1d3855d1252114a22fc0ad007604448d442b3815a3bf41868322830f0acc19f818686570c8c77e41bda2ba06f2046c03b0656117c2fd94330076159c04645c989f63f2a043c18d010e00aa22fc45f0bf602b47ca8f5f011a05f42e445fb815a117c77e408d815a00ec0468fca8b930cfc7d945c5921e27ec00f45b783be16da2dad1b90d761af427c85b5208d02fe05f8e1c8b6f04cc5ad459f8b3e3dea2d4c6330c7e18e432095e4856b0ad47b58f3d04a238122cfcf731c0a3dbc38a8eae8ac719f427394b1095e18fc32085628acf05f415043198cfa0c622b1c67d00da4e322acc26504c1) (ReplayFast.packedGroup 6 0x1740cb8579008a011c2bf8851067a218c42d866720b605440c6457f866e15e626395388aef17c47d6456b8a0a462a086c67302190e461c888f28ad3380c20d8f788acf09bcaa6800a8ac709744b6455d925a063a2a5c5191f051526ac4925489470f6c2514545804a22fc126453b8bd20834150450f808a012c2c8882f032513fe22783d10c4d128e2f482a0884744949d7441f8bc24292202c5cf089e15a4a7343b78bba09321cfc44b0be2182a1a9c46907a2485a1a5c76f10920d4a182c03b130d04262f785d104ce0824a7181091016160a16ec40513f10a3e88992950ebe24520d2c26f0015053e3029298820f07340d240a18662561a03ac2ab288d002e0058ee8803b04b401c400b80163e22009c03b1425002e1828e83076e01d47c0814d00163abc071801d1c0a0114065801300a201e47bd8f73077e124c7b782ad0f361ca408e401d80ea3e041828e83003a12242498f7307724dca00ec0b1001601d47c0801d07860efc1dc859e803b0c14741800b1d5e01d47c0814d076e007403c8f5901763dec20f93090e221c8c409834a803b002c1828e831d5e038c025805d1ee6108c00e872509464e047a6401d8e261e5c16e801d051e0e7c6e6400b8a1e05ec70280a11ef6107c59d80751f020c1474183b70262037c0058f7300960ee49c78dcd260e0b72050c17d1ed605ec70280751f0205341db80d9078613fa03ac3051d06123c0a78eaf02f605f47028107028a052c7218813006a1c843928f7b0e0e1c4c05080751b9902861db807d017a0b7420a88cb07da0284092803a820f053c7579457020d053e1828e83091e03bc7bd83051d06038c03287210e3203640a884b726f600540a78e4305463e1c98d853387fa26a2077c48f0a3203ba083c17d1ed605ec70283051d060edc72180df006a3dec06c810709ff185c1288f3c89470c144478e82876f03c4774439f9ef651b47b7434ba972390a0a7c4ff029d041e721839f07860ef41db8f811ede4c6c7b981390696108c24583810f2a1c64082849d020d0c160bf8e05027e065c2978e4302f23abc0708f8901a203646e6814f1ef6128c18284d91f0e0fb427c452f81ce4e6a251c17f1c0a2cec041841f0167128c059452d878a245228bc1ed0e75143ea2b8e4283934d1c01481c880eb01d427fcd991f0d13ce2a28dee89cf0cc494744db86624912259c32d096511be36186df0a9110de9558cae86fb15ec2bb8b64825704ac40940b792820236046824b165502366138001185a1b9405b808d185502de361869d05fe21a2046c2f30cce02345648ca514a6272c0d28837039a0bb421b408d852a136a000c677281e0cf4179800109ce02a41258b2b011a39fc32f85df00723d249e19389025a1acc2dd84ad23b6423ca66408d85e6000461184e701520bfc1be80390cee503c19e8f4927864e2409686b10d6616ec05b84af095a11bc04644e7867a0bcc00084e71846160401c806d27122cac2c6832f1f61139e17980010072139c0368b2a89cf19dc19e8a7b00764e242f1826f15210df61be8c2a89bf0c7401d44db8076272a207c50d081d021633591210d22193c23391050f66021426e845f04f6169440d408588ce44143d984df09ba2b9404280e30e5a2bd2259c1511439127614a803a892f2e7420b8ba10cce269401d849706661ea442686f52102114451b44978cce251c5cf44078a0e101a242c46908ff141c48d4417973a11fc5cf8417160e0cec4d2803b253e48f441d8a370fda176c5cd8267286a4e245cc447f934a00ec23f8b07067657ec27c84c488ff2e5c5cd832f04ca503c19e8459123e3bfc9b48f60882f2e7ca078b7f0bfe4f0c3008b99082e2e6a23ace950d663a1a239c44b16f1117e2818b0a88a7099495988a1088a097452544518dca329221fc28305cd10de01d80390506593a043c2ef010d10ce0f989e50cd6285a1ffc21111310fe61ff83f90541104e3259412803f0dfc00f440984ca582a1fac5750af629ca1f4d5bb13150e9e4b289790dae274a1ccc6550ca630ca1cbc31500750556036898e8007000c0aa41b9800606e21c5c00316cd0e1e0018b5c8117000c0454233800608ca1bbc003157d0896001822486eb000c9c641b7800606da1b9c00306e5088600182208657000c23f43198006221218ac00315d50916001824485cf000c34542e580064cda170c00322210b5e001920a836b000c0da42d58006540a166c00308650b1600194488587000c3f742bb80064e92159c003213d0a8600185c6849b000c323424b80da00e211ec06d138d08ee19a8992843b145c22a4023804600a41f4889680af0c4402b41fd8cd215ec16292fa83f719a42f6897e83e7199c29d41eb80060b5a0e5c50b236507162fe843e834b17f43fb41a382660e62006c5f30019068627a8ba2831304d424241478cb21762055c3a5070d007e287895a801b0cbc85940078cb2169a001c003000e51f46d5800d015650cc37380ab0a5a14cc68080f126ca071c0a34003800e02ac001835f0312102400a801e8313001c055800328fa36ac00f89f919d606241f880151b39062600380ab2926000c1af852d1af629a41588d67116a2ed20a3c00700060d7c45a821c8157001c693401f8a5e14b42c68007000636946d58cff08f60682006cdad000f0b0c003805d270245f2003c0ab001a))))) (q (q (q (ReplayFast.packedGroup 6 0x19cc161416b841617cc34885250b961604aac880d10060f54a0789b282530a6c09482e909ea1b94afc8321004a1a540b582650502070ca20913505860ffa140c0630d2a0a0419794552bb90a065998b2d0b9619342c09559101e1e4429e81a7087d05ae33b86e482530a6c094831d0dca44740abc5bd0da24272094c42b166e28942e88267011a04a43be87ed0aee0a02094ca2504ce561c1a3832d05da0a0c171815726d64e240b5812888570a6c04686e50856018c27a94f1281e09941378ee526f60dac13981a088571b94000835d88964b0c2829158853732949b3856684eb0184361808d0dca039455a80630a0e28ba072c0e50d861b941ae827516be018a13ac6670d861b9404685ef0856211c3ae87d904ea00ec4bc8b1d0aea16044e6865f21aa4a9c0d3829b13210d7607286c30dca085c133800b0b1e45048518ef105de12ba072c6c30dca039452c8ca506b903962f784d516660cc407244d58bca50941ae44af807625e2211c81913210d7601d89d284eb00ec4b24061971e0184132827504de0c6e372800a84eb01845ca8333171e09d4a298b9084eb0c6c582827517260c7c10785e700c22e541998b8f06ba2e3494b8b9086bb213437a831b160a01845ca8333171e099440f8aad165e2e4218dc061063509d60308b95171e0994199842280c301840468ad7171e2e24266940f16fa11642258509201501860468b8f04ca17cc0308b93281e17340e98b7d160a112c19d8bef00c6141451e4061971e503c5be844b08b22e3c5c8826506ba12bc03185051ef24aeca52806101ae135c7ce827520161a0c0ff9014895f2e3c13286752bf611b458293692ab612bc19781811ec10d765c7936704ca3b8495d94a509ae0a421abc03b0c590c6e5ca831b172618642e68b8e86372e443338889155a0cc43618b8f0bde114451a80e584124cccac34063983a018c594832f01ca30842fe866711f2436460f88450ed6539c18d86e506ad0c6e2fe806316520cbc33390d903df213437a908081cb018c5948c1b03a607bc60f4063939230740318c210cce1ea442686f5066603948408a5081cb30740318c210076207c60b92851835018e60e803b050a009407281ef183e1354605867500c650ba072c9c900760d74610831d0636307c0728a5086bb0d744e444df881206921aecc1d06720d7426f8c1e86bb13546059511178a306c9c485ff04ca0d7460c44d589aa1a7427984e31841135660d940f178a13549e28c1889ab192c28841ef89aa07bc0368b2883df306c046940f178a112c19781ef14a217443f341ef98363074add8ac709aa179c190828327860cf488b85bd03de424486244d598364d9c60e8c0b099a21c426a84150002272226acc1b04ca023426a8bc489c7307c3258667183e17f4199931914a213ec2718b292ade0c6c91e817d1df1138e2728833206e414c2718c1e89e700ec4e444e389c6168a272cc1f253e3072271c08d0a1614346058bc503aa139460c41c584f60712173c1c305cd1356225850920164d7c7bf44cf899a248a022c0450a890ffe02283fe804701140114057808a015a263c045118d00ae022802a89830114a944441808a2c621f3c0450df90f76022889086fb01149c74355808a1bb21a6c045102102be02280ae86830114468430d808a1f0a15cc045117d06be02294ee8327011445d418d808a44ea03cc0451159018e02288aa80c30114404405f808a0f72025c045213101260228078808f130428e401d8dce00069e28049281e011c025826f04ca000400e8b210af60f9a00ec03b050619dc19e85ed04160cbc54883412b223da435991512bba15ec5f240018092503c025826504de0d542a3805d06aa4f0c00086b30152248c00e8ab280bb03c49bd8594800300ec1418677067a0d5434b82e70002220454093811dce0d34770404b808e00ec34b8321009616340e18677087d012ea07803b052a49a419e828300962c84afe837d0cd2172c43b8649101d012601d80490642011c58488a280972a441978a228093011c451940f14922fac2e88267067a09bc548832f0d6602a47b1854b0fcd011e2a6803a808b01242c88047008a012c0c6843911fe06bc2c880450096063421c88c5098e138a023c0450096063421c804711a60114025818d087216440d7881d0b220114025818d08720c32023c05d12a2164401c8193008d01762c8818d0096011428a805d0072017c26782b880bf16442bf405d831a145402e806104ea09942b440478b22017c031803909aa011a186c4c70b25011e0c6804b008a011c225855109e5064e022804b031a10e42c881af11fe142446940498af2012401d418d80ba063402f81972a710636221805f00ba0184031818d08c2064c287859f0eaa0c3422086e30b91110602e80610326018c230818d00be15e4221859f0eaa110428792050075167e2878579007600940a8832d02d216442d6859f12a222a44a6884111c1167e01c859f12ba22c447485cd0caa473a2cfc59f11aa23f4472459f927a227c42088fa831b131c0c645938096011c7868e771e2e138c8c641af835e00e222bc4571d39164602f804b008e018c26b84ac831b011c022818c862f0c7c18b45838bde2d52024c049008e19dc19e8a0486a717541a945518aa23fea2bfc8f5097223822b4c04b008a15a47b8457980be) (ReplayFast.packedGroup 6 0x26ea0789b4810b276c040c6c3010a264c19b80810e62259c043c6e5034902060428993066e020442286ef0d86278c371935d04ca0ccc3d7897a810b02140e989e2810b020442686f510921fb42f786c304ca02847d2896701ca125a040c6c3010a24cc86d91150c5a143433289dd043626d44c986030416026c4f180810fd6259c2b280868137021449986c30c5a086c0e98992810b02140f99132810b1b0c316821b0475020642481f30f5100f641280851045004ea7389a080231c044118686800f09d4003801300224d7441d87ed007653d450b400784ea001c01d8a1301ca284c50b953f12e1004601d8a18800f0fa4003801100762682008c20706c60f4407e8275041e00f43e887cf22121ed441e809b0fc6004450c403d81fa083cb11820680230c7c2f39562800f004413a80070a7200f43d88081172a26c404dc46912a5020601e87b10f3a0044003853904ea06ac29b803104f603f410b865b07a20fa423492b912a608d423e83f3018a0ecc43086f90e0e52ec04f8081269d00f61f4827504f6196c292869108d21c040088007007a44b4ad3903d07a214dc2ba820b1002155c506809b13ca4a544e2841d142e19fc1a9409b891210ca01ed053225a2e544d889090b5658da003c0070b5606b4896803d172a58dc4d8403d835a001c2d5859d04ea09ec07e82170022196c1f4912d0a4a1a442348363028e034c93d809b16e2569c38083f70fe2123433f87a50f720fcc11a80c5007a054a0d6c2750fd206b493d83e8800f001c23483e8800f09d413d865b0a4a1a4410e80070e01087613a87e9035a49ec4eb8c8322ba24220d6c75904f62e5414f89b0800f09d48298909136209d482989090022149434883d10baa20044eb8363028e49ec04d8b71000e1fc41d9848d0f4a0fcc0628609083a087207ec2750076275c4d8897115321fcc3a894c08023081c00882750cb6149434883d107d211a446e83631106134c8a28af10fd21fc489687b92aca0aa44a9807f01fa06b4245848d069e1c0413d827d10c24bc20d6c27500220fa4234888309a6196c1e88a39018a113c8a287e9225a55943f887b906c6254c22381ad2976574438241ad87d211a413a91450fe21ee4578801106161fa434882a9035a196c29285d70d021c020d6c1ad0c4a0a5c42f430b88d2220c578865b07a228e4062844f075e45143f4912d2aca1fc43dc823506c6254c03f87f30ea2132c3e2870710ca027a008c3e90022081e01d89b0802309d48a287f10f720aa407e88830fd244b4ab2807f06c611a44a9905309a62bc41e8865b147214641d785d50a4a1a4443080110e5e539c0ae4011818a00b43cc870b08aa027c20e841910020d3c103801084eb00ec4c5423588d20d8c154813908f905ae031816b046a09d419983a72ade295c04681ef06150e9e0b582750666018c0a8806d100e303a13ac275225a1f6c11a831d02d6018c620833b281e023484e8bcb15461414956851c84eb018c0b58235063a01b488f8151011a51dc607423582d608be01d89d082d705ac18f95e902d6179c18f86bf01ca13e20b5c22f02d604a41f68c5682d700ec0b5822f845e0fa4117803b074d08be11a806307fe08bc61b82751866199c13385d1011a141c227858287ff0c742c54235846a02321f4c03b13ad0d363728566846b04a4031823514b201ac0368a4e846b099c2f982050252172c292869107a2543c7d242238a1645ba0ddc3390075069613381a481cb0fb4171833307da021c07284af0376279c3728fe4837711442f3869503750396228803b07da021c22885e70d2a03940ddc4f50d7e0f7ca7894dd069a058c1ff853b0c0e49c411a81bb0822535c43c40e587da021c171845126ea0cb44f38933108a44143b583e901ca088c234913d09ba25dc2d5877087d326544c7913d13210b8e04384af05c60c7c19083e885c727144eb8a17016e1b9481a8c5d13e1021e04384af08a24dd41f4428f80722f3c5de4087a6ea021c1714223884625e2072c97d10322652043c5ef0dca329401d80b70666039411184b5108e21143ec876b09aa193c3b08abb010e260a111c5e70d2a422c65280e504ca002c11192bb294a322c26b828f179e3f2226ac30529ce267225ad453222a282a21fd61310990fa64d083e9142d0b8e228937505c60bb401d8975287e2632171c43f0bde1b946528061007626bc4ba864f0ec20b8a257c6e5194a00ea21fcbb3136210fc5d4803b06420c541418ad300c22e848f880fb176e196422487b9105a08e45e0443f89b226c4215c4f905d200ea1fbc6590a7e11f21e0c063099a314425c892086db59cc5798576807b00f43e2434180f20ce2042c7ad01090ce633e838a85c70ccc04342c38972314214dc67524aa55fc2a4951906da12d45769674847b0fdc64a850318e104a613a8129007608f2140c6e5254d08f64eb816b811a274c33b814f92f256ec4c8826514e225942e8953f139a05ac2bb957d286a26cc2ba814f139d05ae40787d9208208f2094c27500c204a44eb816b12ca099c2f2826f0502250c4c8832f067a3d92140c67702d62594133826f001602344e984f500c60a0419c834129d2271c3e589b285031acc4b2826713220cbc19e8f4e82d700944e9869505d20c8427a80632bf226440b589cd24d22e0492a81c3288244d41e083ff2186)) (q (ReplayFast.packedGroup 6 0x13429585290a4e11ec057878f0f0e1dd43a287930e3a073c0f081dd04a235fc6a48cf110e60eec0c28d731a1a0e0c9a1841528963392074c0711a8a01546bb852b0a4e35840ef81cf0e861e149b58cf901d235bc079c3ab015d03a66b080711a8a077c2958527039e1d0c02a8d770e8e1f5c0748d7f26d633e4569873901e6072469a40f38a56149414c81b281d3149c292868303da0ecc2c4407185b635b41678d6105b201546bb804d0a4e14940388d7f0d0607b41d985890ff61f5c3c487850ece0bdc19f82951a3635245dc813f01ae07c467c8049053234d481d822d19ca02bc6b783b5077a35cc6ba804308b902be294852508f60da2038c2db1ada0b3c6b0811d025a0b3c6b082df05b201546bb8cdd00e209341c585dd177234d467c8299159a044a038c2df05b2337431980f3015e01c46b983bb0d3d02be0578d75009f03040278d1a815f02ec090852c80e301546bb83a5008601c41678d61009a33742958525015e35bc1b982b71a6a2ee40188cf90df20a6453740af80aa35dc1d28043009a14a429385250066532c02d87630f361dd41c28369097611ec17b80e919f101c60fa82cf1ac20b6466e810b03ca07a40798d351a9206748e4812d015e40ec09e813100e209c2057c221015e0d6a098c04901ae346a02ac14300aa04c46a282cf1ac2042c0f6849f2a5e35fa098c05519ba077c0ed81e10262358469a8d7f0cfa127c16383c7065504c60ef81e11ac254c46bf40559a3614ac29381311a8a073c3a1804126d633e4017852902f2343407080550dd504c616782db1ac235b468d81791a1a050c2948527067e352406b81f100a20f740bf8d731aea0a24678411d867e3522085ccdd03be07b40f28d451afe34d416c82df076d01ee0ee81e11a920d546bf404d809a346a02ac083009f05fc678404d80aa14ac2938525009a35dc09c8135027633e46838d61059e35140e787430e722ee414a82ab02e1013609b8d07026635840988cf919ba01346a282d1048901360998d61009e013402a812f0a5614a42938525039e1d0c3a287390e4e042c67880cb02f635f468680e30dd6047403d807f092633946b9952700a2085c0fc8aab1a69042e39c81331ac204c467c80550a5614940a7808300fa3434672810b20de0a540b8c1b31a69053e027804d0a5614a412886eb1ada038c0be8d0c826f06040bf8d6d19e204dc1288d44826f337416782df1ac204dc1228cf881fb073c6a2406b86624baa006c00d07da140400680fd07da11640b8400d801a03f41f6806b028e06ac22c80b7035a0904b4389c71f7e19d405b8003029d06b60d680b70b9e07cc4e6887b278a27fa0f9c0b7079a17c432f89550ede1f8448c939f138e06dc9fa82790a6226420d6c3ed035a13e426489cc835b02dc81a84f9099227a20d5c147001a0f342f880fd0b9e0fb422c80b70356280c4aa87d10fc206b44f795fb13a626745a589e104ca10143138d53060a0a6c13741ad8a0a15ac8f1851b08ca278425b867520f506ae05b89d30b9e48543d288152d11051e035800d01fa051c50b80b713a606ac50192150f461f847a241ab816e274c48b89e1079a17c41f684c912aa13e43f08856834b021c4b7414780d6162c05b800d028e27342148a06828f5a1c81789d716d2202a035c0fd07da01ac35686b508b2404a035c1a5028e1acc00680fd07da116405b9367142e1a3c6cf806a834b051c359800d01fa0fb422c80b71b46367c0a981a500e624843b089d700d702c4286806b1091069605b8bc9099a24820a9c6b326cd051e07e83ed08b2051c0548153034a0ba42fc83ed08b203f48048761132256ec4bc41a5815240243b0896482a702a405b821704ce248c07882771eed051e0068147041602dc1f68459001a03f40a9896f05d2101418241538d260f342f885cf16c220346cd8802828f26742fc831d060a25bc1338b61101a1e7c3a58147236e219c50181a72d160d7c3a04147840a25ba069c14715f901ae1e685f10b9e1e9c3f687fd084a091c2bb400d938200344e280d3001a054c4e189c50cce02c4228884712ee1f6417786871365003600695fb00da26dc4da806b14f500364c780fd0b9e5a2440591a1001a0734add8977065e0fb4141833d222e26d42668459137212fc7ea41538be627040d2858102a626ea0d2c0fd1382173c307880d0dde410a0a9c0fd1382192c3c189630b9e15d49348977167a4d720a3c179030219c207ec3ed114d034e043896281630ccca2980fd01622704069903081fb1ea4337833328a62782069c50d016d02c619981d509690286036899c810f085c3618086800f281c00389f0813f4a7c41c87d9013e281c11c8a12813f12fc3358489013e4a7c41c87d9207e262c012864b071215d43da869d24d20c9c05089b10bc223244eb40a18ade086c4f8409f8d3a1b842668fc88137278404289e51326276c4ef809f0136259a042c08513bd026e36189e10142034c4bd8025064202c420b8853138e276481a809a8163034c4bd95f91326082c34982650be6173c7d293c5101627748d0852703fa156c24a84ff06f602c44da862913b1034e36180a12b7629c44c940a193c62794afb86ef101a57b49e289dc80af058402b409f84160cbc349821704de06949e185d104ca17cc30286010da226d44ee8d4f1ece15ec0fe842110f9) (ReplayFast.packedGroup 6 0x124694862f03d639d40718eef00663c5409d8ef91e36123c08c87210e0e00141f684ed1e3e370c367807f06ae0ac476986e326aa0ba41378ee4800b012c31c80491a5218bc0f58e7501c63bbc0198f1502763c6c276804d091e0464787872904da1f2478584ad000a125c78f8dc3013a1b3c371893705d20d5a027cf1d0b66145a026ce7501de3c6a019c035029228ac01a804b1a5209140a480331e1612847074033809600d418c80491a52091431781eb1cea3bbc01984931e3500ce7878ef907923c1c1d4840b006604cc071803f1b86165c06284970b6e01cc76c8f1b291207940f48ed30d4e3b92025c04b0069012601a8049009705142554049809239d49b58034809304540c74035962a032c01a81831cae065c9c08eb1067e4aecab34035809205bc58a80cb0306065c9c092bb0069012658a80cb1b7e38ac0bf8e710092396c07c4049827203ec04c8b1501960ca40b7818300762bd4413892b052a1c9c2478765025601240a58eb10ec20cfc17b81a31d5a07947538ea504560bd2024c0fb0132065c58a40359b96376c19f8dce805f243427d401b816e00d47e4801b00963f0a00dc03500363a240178e5517a63bf47e580d90092298424e812a806b00d400d8e89005e39545d383bf07723eec57a8fb91f86006c74487250f2e0ab47e640359eb23bf2017cefd005e00547e1402f805e13347e4802f006a3f32025c5191f9900be77e8d85273603b419c949280373bf409681791d7200bc7e48fcd02fe38242978e551f9600d47e180d90092006c587803b0806029c012929b0a01006e72a80e11f9204e404181050e2e1cac0ae82ff003501262999350806b146401c402f825a049c0bc817f005e4e6c72a402fa6ca3ae40708e090106447c7e68dd9161e02f405b809b0a12140c059401b82be02dc281809a8033017cb1840098032341c01a8cf901be012c6bb807100ca1c8400d8d6f0012149c0178415015635cc0248f5319c900be294852b0032341c01a8cf901be00bc01f86eb003635bc00483bd128a339403e8d7919e20ff46ff404b80a60022024c0191a0e00d467c80df005e002401f8415085e33c405e807d00a100d602a8008805f006c6b78009005e33e40188d35005a339401a8d7701aa10042938177077a00646838f53037e2f7c7ff8d73009612c46bf84911ac21a0c47b403581aa0ef40a481bf0091002668d801b1ade00d46bb83bf1aea0064683803f009a14ac294814d00123434071805919ca00b4062807f0dd61ba4382805b19e2032c02481d9009e1be467c83a300ea544a02dc0191a0e038c02d404f8a5214ac00c8d0700123434071805919ca00b401f807f0dd61d0c6ba80c5003635bc01a8d77077e013403781d90df2013c1d88d7e80b300d49b28d768013006c6b780351aee0efc00c8d07001212246be84931ae6486c0bd822680130064683945719f2037c017803f0a5614a440987210e4a1bac004805919ca01f403d4059803635bc01a8d7728ae33e401783bf1aea0064683803f009a0df40bd81d919e2030437f4009803635bc00c8d071aea00d46bb945719f2028c6b9951907da0d4440987210e0e1c9c39f852b0a4a01641d88d7f06aa4d1c6a48d350362002410b836b19c9028e2948527061d01ee0bd8cf080eb0fb4a8c8d72806b346c6ba801b1ade0064683803f009a14ac294803519f235e4a2b82dd2736343467280dd005a01fc3758721023201c600c8d07091e35f202dc0c1003635bc00c8d07007e013429585290dd601443908415083604646b98489243500d601a8d7c80a314ac29483d2806b006401a8d06803714a4292801b00a235dc1d580f306ce33e41f6805b1aea0fc467289f91a35016e00d80511aee03cc67c8055802a346a028c0511aea014e1e185411a350146294852500360ea41b383f119ca4d9468d404f8a56149c0a4891501f9006e68d804f00a235dc23d801b19f101463c7874500aa1e2c38487750f0e00cc00c8d07007e013429585291eb235d402880bb01ae032c068805b1a9233c4672807b03d2078c051807d1a8a358469a82170dd201d406f8cf880a33d646ba814d0f1e1d1402a87870f2600cc00c8d0700a235cc1568d7c80a31dd43c780191a0e00fc0268527077201440ec805b018e352453681f71a8a014c69a40558a4e0eac1d483ad074235dc6ba8d7f1ae6053406c852d0e1e35145888d34809f1dd438e80191a0e006c67c82a3093a2c0a00dc7870e3e0064683804d25a24e6a00cc0711a8a03a40a082cb1ada02bc6b7801903b207840ee8d7f1a920634066825119e100660738cf9005e02bc6b780e900e2351402080551aee01342958527039e1d1400d81f90216352400c8d75075e013c37d4019877a036c00c410b81d2006c0fc852b0a4e01c46a281cf0e06039c67c802f015e35bc02080551aee01349398d75077a230c68d401b8a56149c0388d45039e1d0c39c80af1ade03a40a080551aee149469a8aab042e042c1d783b31aea35fc0c982011a92006c10c8ce4821714ac29380711a8a073c3a187390a4a34d455580e9058e039c16087470fae1d1467c802f015e35bc0a08041009a1bec05d83e71afe161c134913f1a91039e07480711a8a14ac293852501ce2ee408782951a6a076c99e40af815e4dac67c40af80aa35dc1d580e9059635b40a080711a8a))) (q (q (ReplayFast.packedGroup 6 0x1b94043807b016e00f403f84f501222f5c78c80a71b8a0c541a24091807a032403f4087807a01fca078450810b0a3c00080ac80f700f403f8055281e1b9201ec07b052a00ec4e88085007a503c199899b04f61f94157866d13be109c9d34085a81e284a03dd40f052a00ec003803d142e17cc13280b7010e02c442488450fda1dac7d294e7012100f61f293f502d20c7c27786b300b1004e1378559063500460de84e0800f001c008940f2bf6004c9b88295007602dc01e89b7137e05544da84cd097e02ec03d8a7112c64504133866280f7001c05b80110cd6410425f88230f5a01ec89b403d882a001c05b80112bf60a5401d806d007a02ec28289d8807b00440368007016e57ec14a803b007a277c4ec903502d500f600380b7002257ec14a803b208212fc412882d220a1bcc290844b13da59cc0b54011a6e20a5401d80b7133600f404d9041105a1bcc0088919131d00f69b882950076266c05b8007156200ec20a809713ea265481a899080274d9c0034011a81e001e14a803b000e199c0088dbd108e1f64177868700da221c4c84011852a00ec0038085016e001c33380e4800f004414a803b016e27c417789d7000e1d842ef865f22ee1db4009843313ca00f43434013852a00ec0368012807b140c01e4011843602dc14a803b0022199c070809b01cb0c0482040e18022199c177829500760384410899081c356f42e14011816e0bbc14a803b1342275c3b08011217227d4a58846d293e53fc07081d5264e28340a88669065e0a4a070c9b1138a116c22283cf1f3d004614a803b13ae1d844d0827b0d260bbc32884330136133423387d30021037625f8050812f022400688f0812b2744006806081270c8c00d4089801a26ba024c03b2d4a1eaa00bd279002d00de35186a50c3a187c2ce80370611011608d803b26f603c402292f508720e4c024808921ea06bc0a282bf01ee024a024c03b0ef216ec1f283db2786000c37291d90091022697a81d50076009408d843d0b7a18143728089012a19f415d8165102e146442a408981e2008404b81d70111011621c838d004a129c09182c5095205e402281af061a0372024c6e70091037e372801a81bb10f42de8ebe81b7014400540af8b7a16bc0cd823e80af0c6424c401980760064262817d0949006601d8285015e4fd487f9123066e447ca93831102c2015c43f84f906de0062025c7610c9e199c283804b08d221d413c84f705da0af43d895d881ab051c4df40cfa3ca1f7a066c19f0541032618a84cc818f51dc8f287ce818b1604326915f1276184c4128279034e1eccaec82c081831c3405b40bf8a12125a05ec01d163d02ee2848503136d02ce3338761090902be06c801527020af2055c4fb1e3d028e193801a812326340728960811708dca4082608107020c5f1850317b1020e2848505189d01fe01d802a80fb04b49fb803a80f704545454075849e1bcc283922e805700ac4be807512ee016c4c583050a2625e203ac02b12fa016c4c580b70a0e01d44bd866f08d613dc3ed92c112f101d60ea898300b6262c015897d016e141c2fa897928760c12015c0b7060a00ac325805b1316199c03a897b097e142c916407580b6262c0378427130617d401583050cce0f9488c88f912e500ae4c4830500de1a6405b807509ea25e44ba807b08da419421389830d82260432f816702c619f421a812d005501ee182805b131601d44bc80b712f6142c26684c3120e072a03ac06f00b6262c05b906912f6142c18284bf16d501be03780b7060a016c4c5807b12f612fc4bb8b51108e1efc333850d00ea26244bc84cd017e448412186e51ccd01ee03a89f5131101d64c2800d12ea0f7c4bb80b700ea25e441a911912f501d602d80658d3a1b8c02fc3250035016e4bc8305130a01949b386c312f602dc25c805f0dce016c9e2898280e312fc0344065816e2614a07897700ca25f4182903512f10196a0795fb12e601944c489f500df25d4006898480cb074c4c2405b8c9e17b455d95211056257c3ab87f90fda07ec2b9837b12ea01944bb82f1206a016c4bd40658d2e181417084a307b625cc101832f04ca095c21d859880bf15d44c583050af6260c9098581130225e432786e714f648043b0835f2a32503c4bb921b089a016e4fa897c80ab009435c85af0db2015202cc26f00a6002a02ac2e904de159c00592b32046142c2838051062a1022029c2650ac500160bd800480a30994421404f8a0e0d62026c29117ad012e34883e28093408c52390128067199c19a855326290016002803328be00ec0bf82e915061aaa019c033031e001401d80c9032e4e040788145024900d615c8045037201e2019c005006600ec0c1818b006a512c78d8e751df2038ca8683db28be17a40648a95045208c404583871da60b34772955d1e1e00c40f18f0b018e124c0c483a31e2a2d6c1df812f0266185417c8eee806b060c694403383063a82002c00500963a82002c03500963be4534800500963bbc0198f15027600d40248d2926d639d40718f1b009a123c08c8f0f0e4a1e5c0288dc3005a040478583a500a601dc1e294a3009d014e067936b08c61184a78841508622d641c083f90692024401d8025008a0acc23b405183160142002c04b00663c5469480490c5e18e40f5804d1e1e0014028c1010959001602580350c72) (ReplayFast.packedGroup 6 0x26748f187d522aa539a02ec00d000213e477c404d800e011614e802a803f0034000842a801b003400f8321007500d600088710586018a00fc00d00761144006801f007632949bd8009099a02dc01a804500120004a0780831f8d011600e8415089609cc7de4035801a007c01d95f9194a4dec05b8009000202b401a801d082a112c13983c10e9a0d745a04035800221c40c8835d281e044200fc0b7001a0024000801f000e01fc01a84bf0ec221c40b58b2702b2101c74e896b007b18ac342403580120dc200fc00d00761144652801f0012133405b800d0002098400e800f1f8d007e006803b194a02dc00480011df6003c0428450801f14242828c50801b0024006800700560a3c05b845103ce026c335800f003e00d401e89d1139a08e4437861310561fb442c403d8012026c23586910cd6001c0158321016e57c40628ba4806b11441748321004a179c34a925524d2070c89a8b8106de07fc8268211257619cc16a8440803f002404d866b000e00ac19080b700021a544ca806313da1a4c23380c5050619dc17389e8801f001c0158025016e00242f38001001e018c4f682411232033c4f4400f8a1219ac3e5925f2316007c4e887cf14121804086400d800227bc00689c1001202dc4e9828f08e60982006c00d281e285a006c00913c202dc00089ef0a061b0c81888450ed6003422884d4801b1b0c14086350019002601a800900fe001c01d800f00fd00d61458009007600240158007006a09845f6943f1486267201ac009000200ec03f800713de002403f8007007600d450b400d80020c7c921816b0966003201ac009007601fc00380a1016e008628381c4802f59cc4e9400d841e0c5a004c5e70d2a003400482a1042208341a04009994a0c84174869500060ce4096867d001201e405283eb0dca005c30286d101ae489a006c67d05d2000401086950642003403c838a80430f8427c400d8052008401a4009850e06e2000c00d00760c54006803b035201740228009016e000401e804d0bca13d40308b17144e14341cf40618bde0424520850d089601aa026c05d001a000402285ef016e002401e8497123e013412c850d00d6289a02ec00d007600043618450801b011400480b700020034040404d87de2c5a006c0b700020114361803d13ea1164453800d0a1a24ba022c04500760c54000804d0662011401d8025016e0024361803d17b21434894884b0de63d142d68496809b011401d8009009a06a459f404d872e011600480b700021b0c01e80450a1a277c4fa8459018224ba022c03d137d003600086c3007a03544d140098012000436186e5016e142c244803d099a044480f400980021b0c37280b70a1612240048ca500761334147901e8013000405b90eb10961bcc7a28009000202dc285848915ae1472004c0010d861b942f284f507be2ad405c81690125000605b8001001200f402289b1001a284a022c75b0002002450985e509ea1afc1f682e306461b9402a4009807a0024022937b04e5011600495fb007a11649af84f50a863b9402982650642266c130937100dd002600495fb007a024404a8023000e1d8403f8025008a26fc14189ad036e026c26687fe808b003413289a305fa4f0c30089aa804702241304009801257ec01e806f000e003e4ce825504c10026022955b001201a407882772ab60c5414780531ee90026012803d0642214c060833d06424e2402e926901163f02000c03b001e0134078955b0012000403080690642008c9b48a9680d303c401e806904ee114c043c0870d66198c28c8f5a810f152c7be4061807a2ad46528277010d00269bd803d04e5000602680d3009a00240348001015a2482000d36700c20002034d36106d60682030c92126ee096456b4009807600941908ca510a601840048fbd010a02b456b83cd0b9e189a030c03b194a009419088532bf600f405e806900c22cfa034c509201612e45f040619682125c0c8905916ad013601d806106420094034804c812313d44fa84ce810f114c0054061807a018404384f513ea13349af8ee50ab2014425f8f14810f00f422c4069807a214c22c406180760136064804c804700ec012885301a227e445c9381098d003e01d83150046085c01d8025007a13344b5800f10a63bdc96b8fc71baa027405f8b86801f25ac2668023007600f4007932d042e2e1c04e8b4725ae4904026400f92d6133403080870d6601a4266896b00c2021c359803b004600f434a937b001e02441cd9161129d024610b92d701e24dec452818302f605fc492814502c9021e01e94dd1e2a4dec0078005072a0e42030d32d0075008e01d803d004613d44fa82e9099a25ac5268a6b0a12406a011c03b007a008c5c38a3f178201841908761062a133424b85091f8d008e01d8315007a00ec043896b099a024404b8a4d05063bdc9bd80a72afe49fca2b8022814f2f445fb83791465025e01e803b099a25ac0438091004a111429187e10fbe1e8c04b8c75182629ac90a85e718ca070c8bb82ed056d025e4b58445007a1334284876881231acc190901f149a1424535408785d22974526888b14d501ee2f8844b04ce198486b4045994a016201ec03d00fe503c2288045281e1b9402c404580f602dca0784f5010e1b9404880f12ab613f413b800b2a9a004c0e5805120ca05ec0224091a81e)) (q (ReplayFast.packedGroup 6 0x3414191170cfa1b9444986da800700040138009003e0dac0118019002a4dec00680250d2a0154141800321a219f417285e523720f842069381054a53fc1ba80eb095a15848ed4023825a006200ec187000d006600c801f26f64dcc01186e500560074130801f007203c40048277005a021c4808050805b007c01c801501e2002413b900b01ba3de200ec01900461b940158007003e00e400a80f1001209dc00e844b04ca3de2015c007007200240008083003a14142848a5f00862ce2011d3670032007c9bd93730072000438d901f015a00d44b5840f0221006600f803901e2002413b940f06361b9400480010026008c26f801900a1005600f80f1001209dc9bd800d09fa09cc7ac801507da503c18d86e500aa0ff405b802d0056407c7fb8129015900b6006802509fa00249bd8273281e1b9402a83fd01b24e041ed85e501e2230c00a8f590d2a075497a84ad083e0afc21680cd038d007e05b801f0dca00040048f210046141c26f402b8012000448582670479007e0168153016e00b4000801f2672003402a802b0d6200bc05480310012503c006802500021a547878f1b010619d40da826f0982114c7724031805e503c2b8402f805a003402a86b1003e000405b802b26724f0c004940f12462a1c772936f08b2003402a85bb0da2224c24380671e0100b60168001003e00340128695005e19d40da816d011e5982017c02d003e0034000803c805b000400680250dca00bc481401f803e00b476e802d117a002a016c007001200b401f80010062115a01fc265001200fa016c00904ca00b401fc25d146100b6006802d00a900c60ac8408805b00240008409042a001a015c0092a860d94a7f89228043001c333803b0022002401087610bee2892010c00700760044aad80b70cce002400080210bee28a2010c507060d0066333846b097e11fa008c007063a0062006c03b000f0024003896d001a001c0048001016e25a4018896e801b02dc008800d000e00244b780b312c900460038009000225a2006c007001225c2003c007000205ac4c8800d13ae02dc4e8940f008626ca006c0b7000e00340008695138e018c0b5850713220824198847906961d5c0088283067211944e9866709ba16840104011800e00040b58991016e00444bc402184ba094c41b81cd05da593a008c0010042018a003c00d016e00b40228007005600fc008809b136a0c74025940f13c900460088045000e00ac05b802d00021a5402380b50cfa01b4096833905062d242aa84712136157417d82f926f6249499c80f4808f1a54022800700560ce4238812d00da19f43b0800d00022d2484d855d05ae556c7328a451d2500fe02280070c9e1d8405b802d001a14141ea96730abe44244258b51007e2794522812d08ea3a6201fc0b7206a00344ef80b7206a1414003802b001200fc029826f13360cbc19e8f66808b00b405b800904c217440d28267142e0db4b024043865e01ea016c00d000227644f780070c9e00ac016867505064f0c19e812d2b7e180417582ed13d613c44f6403f80120c7402c8157223500b600089ef13e2001c0158283001a27643338dbd108e1f6434382ed020e593a011c0090699005e13780da8023002402c400d802e00b401180110019005e0168023016e0024000826113de25bc2e88267281e27042bb880d220a005a016c0b709120004316940f0175008e05b84bf003e1224266800900a63dfa00fc00904dd00461998a16801b122426680010022007c4f780b7097e1224316800d1fb9007e0008011001225a400680b7091227b42668267003e27bc25f802d1ec5007e24480110002133405b800d1fbe12fc4f7401189121334008801f091200340118261016e12fc9df4023899a0a3c05b8009007e25bc13380231ec500fe05b8009005a3d8c133803192ca40d4b31402d816e0024011c58f2146503c54389230d663eaa00fc6e50023003405b85031fc90036006866f016e142c36488490e9e0044235824f0f8200b4884800909ba16ac2cd8023003d00b6021803f0935008e018802d043e213a00fc0b7001a007c008880702b6142c127910908d613741ec83d70b561bcc023866f0d9221143b587c109120c0c13f86eb0e42045c1479136803f007c00880b7001a142c127910908d613741ec83d70b4a201c33786c9108e1f043dc802300ea2672011c15108d602dc00092cf02d600ac25c91210cba22348fa80e311de09f4978401f97060032008c001001225a400680b70a1619bc0f786c8801b0004006833d13e1003605b84890a060cf450b84bf001225c412e826f112900260048001001a007c05b801126f64dcc01189ef13b2269c25f936909fa27b422782651ee9008e00f800d00020114011801f016e0034004800714e201844f04023803e02dc00480010866008c02680690056001c4f08a1708d6478c23f9109179e05ac146824e809b007c0068001009a27ba011c01f0002003402689ae8023007c006806b002257e40158007281e008a008c06b00ba054400f80b7001a0024000809b00b627bc4d7899d0a060f4403480110055016e000801f001a001c14e805a80d7007c000805d02a20034026801f001200044f089ef142e201c19683310e622672034c00d00020a7202ec01f016e0034004800102ea026c02e83210056001c4f78061935e) (q (ReplayFast.packedGroup 6 0x64362801d108a0f2c37790d326ba00ca00ec5fd0d8a2114882943104be27ba00dc00f04be279200ac0050bd610cc00a80190d8a2114377935d00960ccc13282ef03a1006650b802f164a12ec4eb4015801e010c16989e4802755dcb2b806d06ad00460088009001e00b42858f208023002400880710055004600485ef0cce01c40228331087e4362003c0c31b8900160038005011a00140098011281e2f2c282861b14ae0064598801513a10066002806f13a1001e0038005011a310400c806d166100660088507002601e442284e6802b0f542828159006e4e4a008c0070022001418a822e802300140314007800a00440038c408023001460782610026154c4764005802a004c0028019002212f464a4011816e005400986550d4620cc829801305fe577400840198036004c05b940f000a0064627808322dd006e00980b7251a20cc829912d10721efc3da940f002a1954234856b0a62539caee862508be2f6400cc00911b5001600380150032004c05b86550d4620fc37a883d0de620e43da82ff009e006c00e8c710972112407f80fb06be007c141800524aa45bc2918cc10a12110c1b08c03177e0f942f4840d065e4b1402e401f8026005417f8064803b004c00a82ff062a019200cd33f0025005600a82630032007200ac01d002602dc32a8015169a503c3518b1f221a20ca00ac01d2bde005200ec0130caa1a8c4199037003e008405b801d007d008605b8b4d16ee141c010401f802619543518833206e098c10d8020802b004c32a801504c6007c02786a3106640dc01081691da100868188b76803f00541318019802602dcafd803d22de2cfa00ac013016e195400c8469003e11a400980b70caa1a8c419912d28ee4a0ca9d859b003a503c0368014803f1a8c419912d250615ac2838b1f281e2dda00ccb4d002602dc00c806d22de313a00cc0b700320076036823c803302dca07806d010500560098bd918b2491c6274013808e005400e8013006a0064010840700da007a00cc023006a005400c806f00620142011c035008e005400e801f281e008c1fd92c28033005400e8019004614140234019802a0074a0780210026075400c866d00da007c10585fd26a600d200ac01308da1a640dd80348027004c00a940f0041005602b8015004e05a400e4027804e11ac009940f004219bc125806108fd004e00a8151004e008c00980210a2a00a45d5801c805300a40b48014802700a400995fb0039004e0118027008e1424966912d0fb6004a014c01f004e00e400380530041005600a8021004e0cf4a0780230012015403084cd06fe00a48004013a582004a028c26f00a23e0a00ac01500af007c013804700a7136c0094015866e43b41078067002900a68ad94d3073a0e6c0148077294a01d2024c6770676014a005c009001500fe0278031204500f6afd8397000500de85880368007001c001403380b6012a001c0b70066012c0178667009e001400187a9108e1f6401e926900b500f62ba915f007900ce05b801180d6001c325803f01be013c008829500ae00c40248033253e36bc244833913ae20e423287610f6a04b44fb848080af037c00883150093026c01f80df0022192c02480570c32021411185d310462734310838880d700fc0e982608093013400b403f816e00fc00389a0807f267401f866713221d844cd85cd09a20124209809b07ea263a024c66700d6264200bc0090035003e4f082f300f600ec0078c7500fa141c628963d002d003e024807b00de503cafd8a6717b63144007861a80f72d0403d8833010a31d4a07808117b502161058335261d020601c800718ea143403ecc7500fa2d0403d8833206e139a03ec03b009201f442286ef235e1fd4630881f14cd01f68188c7480f701249468c1080f34414377831280eb075c15a406f867648f401d40178012005a035c6550a1a2eba02bc02f013e285a000d5070002015a034c0010155019e000846e80c3000421b405f8002047a02ec00116a5016e000848280ab00042c2405380020702028c0012389013e00086e2809b0004193404b80022852024c00118e5011e0008cae808b00045a140438002278a01fc001133d00f600089d4806b00045084031800213ea017c001143100b60008cda8057000463b4027800231ba011c001180100860008cd8803f00045ba401d8002324a00cc001199500560008a928027000461f401180020c92006c0010a01002600086e6800f000473f40058002028a001c05f000300140018007000213e40244005801a000c18e8025000217948dc801302ae0054002909d0d9e0dda002c0150012000c006831d04de0014109887f1dba00540a8800d004a000c05b80110bca00040b5800900a210240638558802b003400180130bca4a744a14013800648840064011801a153c0014005801a0044001c005067a000a002c01f000e000c19680f1001209dc000831b256655342048013009e0082001c01f01e2002413b800306360064a0780271e91000e0118019003e03c400680010006075400281952672075c1419116800b0064003801f01964e0403e40038046006400f800d0012000ca2f80cb02f6065c9c08e5b028a4bd415e801d003e001c35980048007000401181952672005400140278046006400f937b0dca19d49c4955b23b5005600c801f01e2) (ReplayFast.packedGroup 4 0x300020cdc002800917de01a2000c001000b00149b48265001500060048d31001200ec00c80b7000200140049367002e013401d828300224ebc41e883f0e661bd400380990462017400582ed001205cc0a8800d1db60b24167818e801b09241a14007802e02dc0049367000a00449d7883b0fda1734000804d042e00ec1418025052a46a478f800d001e2a3c17d80150466002c003801317ae37142218f191c6a3b5409c801b1db601042b681990bda15f4307401b85920b3c168873705c9004ea9892330025005617693af107e1bd4057825b068d003e0028009002e01349b380b7000246a478f800d00224ebc41d87ed0b9a00ec14a82a50456002c11285eb002a2f5c1c78dc508863c64778860f03d20ecc34182f7001e1d8c47e89570a69005600280a9002d00362748068800300040a880fb000a00249b3803b016e006400893af2bc220f2000c01700760a9c158800500124d9c02680b70002110c00d8f1f00be006492a800d0022100c9d78f191de2201441e8ea302761bcc28f8f091daa0eac0f2936b12d6005473c85ef0a161cf413584ea803701cc0814019862a01a2000cbd700023c7a009caf90009000e00180090026016200ac64b0731004e0249577007601b4219820f21da0544b2b807f0026005400d80050be6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33273 : (runProg 6 (evenMask 217) (s33273,get4 s33273 0) p33273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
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
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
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
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h32 h46 h64 h78 h79 h87 h91 h96 h106 h111 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33273 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3801,(R Z7826 u64 64),(R u1 Z4 1)⟩,⟨(R u68 Z1016 68),(R (R Z4890 u78 78) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1963,(R Z5748 u120 120),Z1963,Z1963⟩,⟨(R u117 Z2843 117),Z6976,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z181 1),Z4258,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u57 Z1254 57),Z5178,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2159 u46 46),(R Z5822 u112 112),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3062,(R Z7234 u46 46),Z3062,Z3062⟩⟩,⟨⟨Z459,(R Z4622 u112 112),Z459,Z459⟩,⟨Z1464,Z5417,Z1464,Z1464⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6162,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3357,(R (R Z7457 u16 16) u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z737 79),(R Z4793 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1787,(R Z5656 u112 112),Z1787,Z1787⟩,⟨Z2677,(R Z6562 u30 30),Z2677,Z2677⟩,⟨Z3619,(R Z7681 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R Z7848 u64 64),(R u65 Z29 65)⟩,⟨Z1103,Z5087,Z1103,Z1103⟩,⟨Z1988,(R Z5767 u106 106),Z1988,Z1988⟩,⟨(R u57 Z2920 57),(R (R Z7031 u46 46) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z250,Z4398,Z250,Z250⟩,⟨(R Z1314 u30 30),Z5332,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2223,(R (R Z5840 u112 112) u124 124),Z2223,Z2223⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7303 u16 16) u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4667 u112 112),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1544,(R Z5539 u124 124),Z1544,Z1544⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6322 u16 16),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3424,(R (R (R Z7487 u16 16) u64 64) u111 111),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z845 65),(R Z4825 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1822 4),Z5679,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2728 53),(R Z6670 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3674,(R Z7723 u46 46),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3880,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1127,Z5139,Z1127,Z1127⟩,⟨(R Z2029 u111 111),(R (R Z5785 u106 106) u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2942 121),(R Z7114 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4508,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1339,(R Z5369 u120 120),Z1339,Z1339⟩,⟨Z2249,(R Z5859 u120 120),Z2249,Z2249⟩,⟨Z3209,Z7383,Z3209,Z3209⟩⟩,⟨⟨(R u68 Z580 68),Z4703,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5556 u124 124),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2599,Z6394,Z2599,Z2599⟩,⟨Z3498,(R Z7604 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z905,(R (R Z4856 u78 78) u124 124),Z905,Z905⟩,⟨(R u68 Z1860 68),(R Z5706 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),(R (R Z6783 u16 16) u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3722,(R Z7757 u30 30),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4047 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 (R u23 Z1187 23) 32),(R Z5158 u112 112),(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5804 u124 124),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u121 Z2979 121),(R Z7162 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4576 u106 106) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1388 91),(R Z5393 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2319 u46 46),Z5981,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7428 u16 16),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4754 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1720,Z5572,Z1720,Z1720⟩,⟨Z2645,(R Z6493 u30 30),Z2645,Z2645⟩,⟨Z3570,Z7654,Z3570,Z3570⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4873 u78 78) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),Z5726,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2785 117),(R Z6859 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3761,(R (R Z7791 u46 46) u111 111),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R Z7833 u46 46),(R u1 Z13 1)⟩,⟨(R u53 Z1032 53),(R (R Z4894 u78 78) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1971,Z5752,Z1971,Z1971⟩,⟨Z2865,(R (R Z7000 u30 30) u64 64),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z206 65),Z4282,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1271 121),Z5182,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z5827,Z2189,Z2189⟩,⟨(R Z3075 u64 64),(R (R Z7256 u30 30) u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z469,(R Z4636 u120 120),Z469,Z469⟩,⟨(R Z1472 u30 30),Z5524,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2406,Z6202,Z2406,Z2406⟩,⟨Z3375,(R (R Z7467 u16 16) u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z745 79),(R Z4797 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1796,(R Z5663 u106 106),Z1796,Z1796⟩,⟨Z2690,Z6577,Z2690,Z2690⟩,⟨Z3633,(R (R Z7686 u64 64) u111 111),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1110,Z5107,Z1110,Z1110⟩,⟨Z2004,(R (R (R Z5771 u106 106) u112 112) u124 124),Z2004,Z2004⟩,⟨(R u57 Z2927 57),(R Z7052 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4408 u120 120),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1327,Z5339,Z1327,Z1327⟩,⟨Z2235,(R (R Z5844 u112 112) u124 124),Z2235,Z2235⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7333 u30 30),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4679 u120 120),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1551 u78 78),(R Z5543 u106 106),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6336 u16 16) u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3430,(R Z7502 u30 30),Z3430,Z3430⟩⟩,⟨⟨Z869,(R (R Z4842 u78 78) u112 112),Z869,Z869⟩,⟨(R u4 Z1831 4),Z5686,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2734 53),(R Z6686 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3689,(R Z7735 u30 30),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3884,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u23 Z1134 23),Z5143,(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z2034,(R Z5789 u112 112),Z2034,Z2034⟩,⟨Z2946,(R Z7124 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z361 68),(R Z4528 u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1372 91),(R (R Z5375 u106 106) u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2266,(R (R Z5863 u120 120) u124 124),Z2266,Z2266⟩,⟨(R Z3234 u64 64),(R Z7388 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4712 u120 120) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1659,Z5560,Z1659,Z1659⟩,⟨Z2606,(R Z6453 u30 30),Z2606,Z2606⟩,⟨Z3527,(R Z7639 u46 46),Z3527,Z3527⟩⟩,⟨⟨Z914,(R (R Z4860 u78 78) u106 106),Z914,Z914⟩,⟨Z1865,(R Z5711 u106 106),Z1865,Z1865⟩,⟨Z2753,(R Z6819 u30 30),Z2753,Z2753⟩,⟨Z3732,(R (R Z7762 u30 30) u64 64),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4150 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1198,Z5163,Z1198,Z1198⟩,⟨(R u57 Z2089 57),Z5809,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3001 57),(R (R Z7167 u46 46) u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4588 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1392 91),(R (R Z5399 u112 112) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2330,Z5998,Z2330,Z2330⟩,⟨Z3317,(R (R Z7433 u16 16) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z641 79),(R Z4760 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1736,Z5576,Z1736,Z1736⟩,⟨Z2649,Z6526,Z2649,Z2649⟩,⟨Z3589,Z7658,Z3589,Z3589⟩⟩,⟨⟨(R u4 Z987 4),(R Z4877 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1914 117),Z5731,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2789 117),(R Z6877 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3775,Z7797,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R (R Z7837 u46 46) u111 111),(R u1 Z18 1)⟩,⟨(R u117 Z1059 117),(R (R Z4899 u78 78) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1975,(R (R Z5758 u106 106) u124 124),Z1975,Z1975⟩,⟨(R Z2881 u64 64),Z7009,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4302 u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1279 121),(R (R Z5187 u120 120) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,(R (R Z5832 u120 120) u124 124),Z2198,Z2198⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7282 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4656 u112 112),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1495,Z5530,Z1495,Z1495⟩,⟨Z2413,(R Z6290 u64 64),Z2413,Z2413⟩,⟨Z3385,(R (R Z7476 u16 16) u111 111),Z3385,Z3385⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R (R Z4816 u78 78) u106 106),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1805,(R (R Z5669 u106 106) u124 124),Z1805,Z1805⟩,⟨(R Z2715 u120 120),(R Z6614 u46 46),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3641,(R (R Z7693 u30 30) u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3868,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1116,(R Z5111 u120 120),Z1116,Z1116⟩,⟨Z2013,(R (R Z5775 u106 106) u120 120),Z2013,Z2013⟩,⟨(R u121 Z2932 121),(R Z7077 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z281,Z4420,Z281,Z281⟩,⟨Z1331,Z5355,Z1331,Z1331⟩,⟨Z2239,(R (R Z5849 u112 112) u120 120),Z2239,Z2239⟩,⟨Z3199,(R Z7349 u46 46),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z548 4),Z4690,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1557 32),(R (R Z5547 u106 106) u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6348 u16 16) u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3451,Z7520,Z3451,Z3451⟩⟩,⟨⟨Z887,(R Z4848 u78 78),Z887,Z887⟩,⟨(R u4 Z1837 4),(R Z5691 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2738 117),(R Z6710 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3707,(R Z7739 u30 30),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z3996 u78 78),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u23 Z1146 23),(R Z5149 u106 106),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z2052,(R Z5793 u124 124),Z2052,Z2052⟩,⟨(R u57 Z2950 57),(R Z7132 u30 30),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4546,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1376 91),Z5382,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z5867 u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3246,(R (R Z7396 u64 64) u111 111),Z3246,Z3246⟩⟩,⟨⟨Z599,(R Z4720 u120 120),Z599,Z599⟩,⟨(R u65 Z1689 65),Z5564,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2610,Z6462,Z2610,Z2610⟩,⟨Z3534,(R Z7644 u30 30),Z3534,Z3534⟩⟩,⟨⟨(R u91 Z945 91),(R (R (R Z4864 u78 78) u106 106) u120 120),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u53 Z1879 53),(R Z5716 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2757 53),(R Z6838 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3738,(R Z7773 u111 111),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4166,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1231 u87 87) u120 120),(R Z5168 u120 120),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨(R u121 Z2125 121),(R Z5813 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3013 57),(R Z7184 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4598,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1409,Z5403,Z1409,Z1409⟩,⟨Z2346,(R Z6061 u30 30),Z2346,Z2346⟩,⟨Z3333,(R (R Z7443 u16 16) u64 64),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4767 u78 78),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R Z1760 u106 106),Z5580,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2663,(R Z6538 u30 30),Z2663,Z2663⟩,⟨Z3595,(R Z7670 u111 111),Z3595,Z3595⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4882 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1937,(R Z5736 u112 112),Z1937,Z1937⟩,⟨(R u53 Z2809 53),(R Z6916 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3782,Z7806,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R Z7842 u64 64),(R u65 Z23 65)⟩,⟨Z1088,(R Z4903 u78 78),Z1088,Z1088⟩,⟨Z1982,(R Z5763 u106 106),Z1982,Z1982⟩,⟨(R u57 Z2914 57),(R Z7021 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z228,Z4378,Z228,Z228⟩,⟨Z1302,Z5192,Z1302,Z1302⟩,⟨Z2213,(R Z5836 u124 124),Z2213,Z2213⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7291 u64 64) u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4660 u112 112) u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1499,(R Z5535 u112 112),Z1499,Z1499⟩,⟨Z2459,(R Z6306 u16 16),Z2459,Z2459⟩,⟨Z3413,(R (R Z7482 u16 16) u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z814 1),(R Z4821 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1815,Z5675,Z1815,Z1815⟩,⟨(R u53 Z2721 53),(R Z6642 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3647,(R Z7708 u46 46),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3876,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1123,Z5130,Z1123,Z1123⟩,⟨(R Z2025 u111 111),(R (R Z5779 u106 106) u120 120),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2937 121),(R Z7091 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z330 u87 87),(R Z4487 u112 112),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1335,Z5362,Z1335,Z1335⟩,⟨Z2243,(R Z5853 u120 120),Z2243,Z2243⟩,⟨Z3205,(R (R Z7361 u30 30) u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u4 Z561 4),(R Z4696 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1592 91),Z5551,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2576,Z6370,Z2576,Z2576⟩,⟨Z3489,(R Z7568 u30 30),Z3489,Z3489⟩⟩,⟨⟨Z895,(R (R Z4852 u78 78) u112 112),Z895,Z895⟩,⟨(R u68 Z1853 68),(R Z5698 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2742 117),(R Z6733 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3713,(R (R Z7747 u30 30) u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4038 u78 78) u124 124),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u23 Z1155 23),(R (R Z5154 u106 106) u124 124),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R Z5798 u112 112) u120 120),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z2954 57),(R Z7144 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4566 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1381 91),Z5388,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2295,(R Z5871 u120 120),Z2295,Z2295⟩,⟨(R Z3261 u111 111),(R (R Z7419 u16 16) u46 46),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z609,(R Z4728 u124 124),Z609,Z609⟩,⟨(R u65 Z1700 65),(R (R Z5568 u112 112) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,(R Z6481 u111 111),Z2623,Z2623⟩,⟨Z3563,(R (R Z7648 u30 30) u46 46),Z3563,Z3563⟩⟩,⟨⟨Z970,(R Z4868 u78 78),Z970,Z970⟩,⟨(R u53 Z1891 53),(R Z5721 u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2761 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3756,(R Z7786 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4178 u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1235,(R (R Z5174 u112 112) u120 120),Z1235,Z1235⟩,⟨Z2140,(R Z5817 u112 112),Z2140,Z2140⟩,⟨(R u121 Z3039 121),(R (R Z7201 u16 16) u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z436,(R Z4610 u124 124),Z436,Z436⟩,⟨(R u91 Z1422 91),(R Z5409 u124 124),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z6129 u30 30),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3351,(R (R (R Z7449 u16 16) u30 30) u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4789 u78 78) u106 106),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1764 u106 106),(R Z5585 u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2668,(R (R Z6553 u30 30) u46 46),Z2668,Z2668⟩,⟨Z3615,(R Z7675 u111 111),Z3615,Z3615⟩⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z4886 u78 78) u112 112) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1951,(R Z5743 u120 120),Z1951,Z1951⟩,⟨(R u53 (R u23 Z2819 23) 53),(R (R Z6945 u16 16) u64 64),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩,⟨Z3789,(R Z7819 u46 46),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3803,(R (R Z7827 u46 46) u111 111),(R u1 Z8 1)⟩,⟨Z1023,(R (R Z4891 u78 78) u124 124),Z1023,Z1023⟩,⟨Z1965,(R Z5749 u120 120),Z1965,Z1965⟩,⟨(R u117 Z2844 117),(R Z6979 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4270,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5179 u120 120),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2160,Z5823,Z2160,Z2160⟩,⟨Z3072,(R Z7237 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z461,(R Z4624 u112 112),Z461,Z461⟩,⟨(R Z1469 u30 30),Z5521,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2402,(R Z6166 u64 64),Z2402,Z2402⟩,⟨Z3359,(R (R Z7458 u16 16) u111 111),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z739 79),(R Z4794 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1788,(R Z5659 u120 120),Z1788,Z1788⟩,⟨Z2680,(R (R Z6566 u30 30) u64 64),Z2680,Z2680⟩,⟨Z3620,(R (R Z7682 u46 46) u111 111),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,(R (R (R Z7850 u46 46) u64 64) u111 111),(R u65 Z30 65)⟩,⟨Z1104,Z5104,Z1104,Z1104⟩,⟨Z1995,(R (R Z5768 u106 106) u112 112),Z1995,Z1995⟩,⟨(R u57 Z2921 57),(R (R Z7033 u46 46) u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z251,Z4402,Z251,Z251⟩,⟨Z1316,(R Z5333 u112 112),Z1316,Z1316⟩,⟨Z2224,(R Z5841 u112 112),Z2224,Z2224⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7306 u16 16) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4670 u112 112),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5540,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6326 u16 16),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3425,(R (R Z7488 u16 16) u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z849 65),(R Z4838 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1825 4),(R Z5680 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),(R Z6671 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3675,(R (R Z7727 u46 46) u111 111),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3881,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1128,Z5140,Z1128,Z1128⟩,⟨Z2030,(R (R Z5786 u106 106) u124 124),Z2030,Z2030⟩,⟨(R u121 Z2943 121),(R Z7117 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4510,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1340,Z5372,Z1340,Z1340⟩,⟨Z2254,(R Z5860 u124 124),Z2254,Z2254⟩,⟨Z3211,(R Z7384 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4709 u120 120) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z5557,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨Z2600,(R Z6398 u64 64),Z2600,Z2600⟩,⟨Z3500,(R Z7615 u111 111),Z3500,Z3500⟩⟩,⟨⟨Z908,(R Z4857 u78 78),Z908,Z908⟩,⟨(R u68 Z1862 68),(R Z5708 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2749 117),(R (R Z6789 u16 16) u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3725,(R (R Z7758 u30 30) u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4048 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 (R u23 Z1190 23) 32),Z5159,(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨(R (R Z2082 u112 112) u120 120),Z5805,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 Z2981 121),(R Z7163 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4578 u106 106) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1389 91),Z5396,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2320 u46 46),Z5983,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7429 u16 16),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4757 u78 78),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1729,(R Z5573 u120 120),Z1729,Z1729⟩,⟨Z2646,(R Z6494 u30 30),Z2646,Z2646⟩,⟨Z3585,Z7655,Z3585,Z3585⟩⟩,⟨⟨(R u4 Z982 4),(R Z4874 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1909 117),(R Z5728 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2786 117),(R Z6870 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3762,(R (R Z7793 u46 46) u64 64),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3826,(R Z7834 u111 111),(R u1 Z14 1)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R (R Z4895 u78 78) u124 124),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1972,(R Z5753 u106 106),Z1972,Z1972⟩,⟨Z2872,Z7001,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z207 65),(R Z4286 u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5183 u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2194,(R Z5828 u120 120),Z2194,Z2194⟩,⟨(R Z3078 u64 64),(R Z7271 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4638 u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1473,(R Z5525 u112 112),Z1473,Z1473⟩,⟨Z2407,(R Z6234 u16 16),Z2407,Z2407⟩,⟨Z3376,(R (R Z7470 u16 16) u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z748 79),(R Z4798 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1797,(R (R Z5665 u106 106) u112 112),Z1797,Z1797⟩,⟨Z2695,Z6602,Z2695,Z2695⟩,⟨Z3635,(R Z7687 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1113,(R Z5108 u112 112),Z1113,Z1113⟩,⟨Z2007,(R (R Z5772 u106 106) u112 112),Z2007,Z2007⟩,⟨(R u57 Z2928 57),(R Z7064 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z277,(R Z4410 u124 124),Z277,Z277⟩,⟨Z1328,Z5352,Z1328,Z1328⟩,⟨(R Z2236 u111 111),(R Z5846 u112 112),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3196,Z7334,Z3196,Z3196⟩⟩,⟨⟨(R u91 Z535 91),(R Z4682 u124 124),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5544 u106 106) u112 112),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6338 u16 16) u111 111),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3441,(R Z7508 u46 46),Z3441,Z3441⟩⟩,⟨⟨Z879,(R Z4844 u78 78),Z879,Z879⟩,⟨(R u4 Z1833 4),(R Z5687 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2735 53),(R Z6694 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3691,(R Z7736 u30 30),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3885,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u23 Z1135 23),(R Z5144 u120 120),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2038,Z5790,Z2038,Z2038⟩,⟨(R u57 Z2947 57),(R Z7127 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4536,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1373 91),(R (R Z5378 u106 106) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2267,(R Z5864 u120 120),Z2267,Z2267⟩,⟨(R Z3235 u64 64),(R Z7389 u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4714 u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u1 Z1663 1),Z5561,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,(R Z6454 u30 30),Z2607,Z2607⟩,⟨Z3528,Z7641,Z3528,Z3528⟩⟩,⟨⟨Z915,(R (R (R Z4861 u78 78) u106 106) u112 112),Z915,Z915⟩,⟨Z1871,(R (R Z5713 u106 106) u120 120),Z1871,Z1871⟩,⟨(R u53 Z2754 53),(R Z6825 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3733,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4154,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u32 Z1202 32),Z5164,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u57 Z2095 57),Z5810,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3002 57),(R (R Z7169 u46 46) u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4593 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1393 91),(R (R Z5400 u112 112) u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2342 u111 111),(R Z6014 u46 46),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3319,(R (R Z7434 u16 16) u30 30),Z3319,Z3319⟩⟩,⟨⟨Z645,(R (R Z4761 u78 78) u112 112),Z645,Z645⟩,⟨Z1738,(R Z5577 u120 120),Z1738,Z1738⟩,⟨Z2658,(R Z6530 u64 64),Z2658,Z2658⟩,⟨Z3591,(R Z7659 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u4 Z989 4),(R Z4878 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1917 117),(R Z5733 u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2806,(R (R Z6878 u46 46) u111 111),Z2806,Z2806⟩,⟨Z3776,(R Z7800 u111 111),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R (R Z7839 u46 46) u64 64),(R u65 Z20 65)⟩,⟨(R u117 Z1067 117),(R (R Z4900 u78 78) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1976,(R Z5760 u106 106),Z1976,Z1976⟩,⟨(R Z2883 u64 64),Z7010,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),Z4306,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1280 121),(R Z5188 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,(R Z5833 u120 120),Z2207,Z2207⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7284 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4657 u112 112) u120 120),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1496,Z5531,Z1496,Z1496⟩,⟨Z2415,(R Z6294 u16 16),Z2415,Z2415⟩,⟨Z3386,(R (R Z7478 u16 16) u64 64),Z3386,Z3386⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z4817 u78 78),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1808,(R Z5670 u106 106),Z1808,Z1808⟩,⟨(R Z2716 u124 124),(R Z6618 u111 111),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3642,(R (R Z7694 u30 30) u111 111),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3873,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1117,Z5127,Z1117,Z1117⟩,⟨Z2016,(R (R Z5776 u106 106) u124 124),Z2016,Z2016⟩,⟨(R u121 Z2933 121),(R (R Z7078 u16 16) u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z303 u15 15),Z4470,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1332,(R Z5356 u112 112),Z1332,Z1332⟩,⟨(R Z2240 u111 111),(R (R Z5850 u112 112) u124 124),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3200,(R Z7352 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u4 Z554 4),Z4691,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 (R u23 Z1562 23) 32),(R (R Z5548 u106 106) u124 124),(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6358,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3456,Z7533,Z3456,Z3456⟩⟩,⟨⟨Z888,(R (R Z4849 u78 78) u106 106),Z888,Z888⟩,⟨(R u4 Z1838 4),(R Z5692 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2739 117),Z6722,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3708,(R (R Z7740 u30 30) u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4022 u78 78) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u23 Z1151 23),(R (R Z5150 u106 106) u112 112),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2053,Z5794,Z2053,Z2053⟩,⟨(R u57 Z2951 57),(R (R Z7133 u30 30) u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4552,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1377 91),(R Z5383 u112 112),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2292 u106 106) u124 124),Z5868,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3258 u111 111),(R (R Z7407 u16 16) u46 46),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z606,(R Z4722 u124 124),Z606,Z606⟩,⟨(R u65 Z1692 65),Z5565,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,Z6469,Z2611,Z2611⟩,⟨Z3536,(R Z7645 u30 30),Z3536,Z3536⟩⟩,⟨⟨(R u91 Z952 91),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u53 Z1881 53),Z5717,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2758 53),(R Z6839 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3739,(R Z7775 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4168,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R Z5169 u124 124),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨(R u121 Z2126 121),(R Z5814 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3036 121),(R Z7191 u16 16),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4606 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1412 32),(R Z5404 u120 120),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2347 u111 111),Z6070,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3337,(R (R Z7444 u16 16) u30 30),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4785 u78 78),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1761,(R (R Z5581 u120 120) u124 124),Z1761,Z1761⟩,⟨Z2665,(R Z6541 u30 30),Z2665,Z2665⟩,⟨Z3596,(R Z7672 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4883 u78 78) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1945 u46 46),(R Z5737 u112 112),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 (R u23 Z2810 23) 53),(R Z6933 u16 16),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩,⟨Z3783,Z7810,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3835,(R (R Z7843 u46 46) u111 111),(R u65 Z24 65)⟩,⟨(R Z1098 u30 30),Z5080,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1984,(R (R Z5764 u106 106) u120 120),Z1984,Z1984⟩,⟨(R u57 Z2916 57),(R Z7023 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z242,(R Z4382 u106 106),Z242,Z242⟩,⟨(R Z1310 u30 30),Z5329,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2215,Z5837,Z2215,Z2215⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7292 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4662 u112 112) u124 124),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1531,Z5536,Z1531,Z1531⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6309 u16 16) u30 30),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3417,(R (R (R Z7483 u16 16) u46 46) u111 111),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4822 u78 78) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1816,(R Z5676 u120 120),Z1816,Z1816⟩,⟨(R u53 Z2724 53),(R Z6657 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3651,(R Z7719 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3877,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1124,(R Z5131 u112 112),Z1124,Z1124⟩,⟨Z2026,(R (R Z5780 u106 106) u124 124),Z2026,Z2026⟩,⟨(R u121 Z2938 121),(R Z7108 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z334,(R Z4498 u120 120),Z334,Z334⟩,⟨Z1336,Z5365,Z1336,Z1336⟩,⟨Z2245,Z5855,Z2245,Z2245⟩,⟨Z3206,(R Z7366 u46 46),Z3206,Z3206⟩⟩,⟨⟨(R u4 Z566 4),(R Z4697 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u79 Z1595 79),(R Z5552 u112 112),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2581,Z6377,Z2581,Z2581⟩,⟨Z3491,Z7576,Z3491,Z3491⟩⟩,⟨⟨Z897,(R Z4853 u78 78),Z897,Z897⟩,⟨(R u68 Z1854 68),(R (R Z5702 u120 120) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),Z6734,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3715,(R (R Z7753 u30 30) u64 64),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4040 u78 78) u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1182,(R Z5155 u106 106),Z1182,Z1182⟩,⟨(R Z2078 u112 112),(R (R Z5799 u112 112) u124 124),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2955 57),(R Z7148 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4568 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1384 91),Z5389,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2310,(R Z5872 u124 124),Z2310,Z2310⟩,⟨(R Z3263 u111 111),(R (R Z7422 u16 16) u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z618,Z4730,Z618,Z618⟩,⟨(R u65 Z1703 65),(R (R Z5569 u112 112) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,(R Z6489 u64 64),Z2634,Z2634⟩,⟨Z3564,(R (R Z7649 u30 30) u111 111),Z3564,Z3564⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4869 u78 78) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1900 117),(R Z5722 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2762 53),(R Z6852 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3758,(R Z7787 u46 46),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z175,Z4182,Z175,Z175⟩,⟨(R u57 Z1242 57),(R (R Z5175 u112 112) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,(R (R Z5819 u112 112) u120 120),Z2151,Z2151⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7214 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z440,Z4616,Z440,Z440⟩,⟨(R u91 Z1423 91),Z5411,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R Z6130 u30 30),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨Z3352,(R (R (R Z7450 u16 16) u30 30) u111 111),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z733 79),(R Z4790 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1765,Z5586,Z1765,Z1765⟩,⟨Z2671,(R (R Z6554 u30 30) u46 46),Z2671,Z2671⟩,⟨Z3616,(R Z7677 u64 64),Z3616,Z3616⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z4887 u78 78) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1959,(R Z5744 u124 124),Z1959,Z1959⟩,⟨(R u53 Z2820 53),Z6953,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3794,(R Z7820 u111 111),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3806,(R (R Z7831 u64 64) u111 111),(R u1 Z9 1)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R Z4892 u78 78),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1968,(R Z5750 u124 124),Z1968,Z1968⟩,⟨(R u117 Z2846 117),(R Z6981 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4274 u106 106),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u121 Z1268 121),(R Z5180 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2161 u46 46),(R Z5824 u120 120),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3073 u64 64),(R Z7247 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z462,Z4626,Z462,Z462⟩,⟨(R Z1470 u30 30),(R Z5522 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2403,(R Z6174 u16 16),Z2403,Z2403⟩,⟨Z3372,(R (R Z7460 u16 16) u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4795 u78 78) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1789,(R Z5660 u124 124),Z1789,Z1789⟩,⟨Z2681,(R (R Z6568 u30 30) u64 64),Z2681,Z2681⟩,⟨Z3629,(R Z7683 u46 46),Z3629,Z3629⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R (R Z7851 u46 46) u64 64),(R u65 Z31 65)⟩,⟨Z1107,(R Z5105 u106 106),Z1107,Z1107⟩,⟨Z2001,(R (R Z5769 u106 106) u112 112),Z2001,Z2001⟩,⟨(R u57 Z2922 57),(R (R Z7035 u64 64) u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z264,Z4404,Z264,Z264⟩,⟨Z1325,Z5335,Z1325,Z1325⟩,⟨Z2225,(R Z5842 u112 112),Z2225,Z2225⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7316 u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4672 u112 112),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5541,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6330 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3427,(R Z7500 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z859,(R Z4840 u78 78),Z859,Z859⟩,⟨(R u4 Z1827 4),Z5682,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2731 53),(R Z6674 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3677,(R (R Z7729 u46 46) u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3882,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u23 Z1131 23),(R Z5141 u112 112),(R u23 Z1131 23),(R u23 Z1131 23)⟩,⟨Z2032,(R (R Z5787 u106 106) u124 124),Z2032,Z2032⟩,⟨(R u121 Z2944 121),(R Z7118 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4520,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1368 91),(R Z5373 u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2259,(R Z5861 u124 124),Z2259,Z2259⟩,⟨(R Z3232 u64 64),(R Z7385 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4710 u120 120) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z5558,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2601,(R Z6409 u30 30),Z2601,Z2601⟩,⟨Z3505,(R Z7633 u30 30),Z3505,Z3505⟩⟩,⟨⟨Z911,(R Z4858 u78 78),Z911,Z911⟩,⟨(R u68 Z1863 68),(R Z5709 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2751 117),(R (R Z6792 u16 16) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3726,(R (R Z7759 u30 30) u46 46),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4126,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u32 (R u23 Z1191 23) 32),(R Z5161 u120 120),(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨Z2083,Z5806,Z2083,Z2083⟩,⟨Z2999,(R Z7164 u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z404 1),(R Z4584 u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 Z1390 91),(R Z5397 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2321,(R Z5989 u30 30),Z2321,Z2321⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R Z7430 u16 16) u46 46),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4758 u78 78) u106 106),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1734,(R Z5574 u124 124),Z1734,Z1734⟩,⟨Z2647,Z6502,Z2647,Z2647⟩,⟨Z3586,(R Z7656 u46 46),Z3586,Z3586⟩⟩,⟨⟨(R u4 Z984 4),(R Z4875 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1911 117),(R Z5729 u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2787 117),(R Z6873 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3763,(R (R Z7795 u64 64) u111 111),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3827,Z7835,(R u1 Z15 1)⟩,⟨(R u117 Z1056 117),(R Z4897 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1973,(R (R Z5754 u106 106) u112 112),Z1973,Z1973⟩,⟨Z2878,Z7003,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z208 65),Z4290,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5184 u124 124),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2195,(R Z5829 u124 124),Z2195,Z2195⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7275 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4646,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1476,Z5527,Z1476,Z1476⟩,⟨Z2409,(R Z6253 u30 30),Z2409,Z2409⟩,⟨Z3382,(R (R Z7471 u16 16) u111 111),Z3382,Z3382⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z4814 u78 78),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1802,(R Z5666 u106 106),Z1802,Z1802⟩,⟨(R (R Z2713 u120 120) u124 124),Z6606,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3637,(R Z7691 u30 30),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3863,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1114,Z5109,Z1114,Z1114⟩,⟨Z2009,(R (R Z5773 u106 106) u112 112),Z2009,Z2009⟩,⟨(R u57 Z2929 57),(R Z7071 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z279 u78 78),Z4414,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1329,(R Z5353 u106 106),Z1329,Z1329⟩,⟨(R Z2237 u111 111),(R (R (R Z5847 u112 112) u120 120) u124 124),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3197,(R Z7339 u46 46),Z3197,Z3197⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4686,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1553,(R Z5545 u106 106),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6342 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3443,Z7510,Z3443,Z3443⟩⟩,⟨⟨Z882,(R (R Z4845 u78 78) u120 120),Z882,Z882⟩,⟨(R u4 Z1834 4),(R (R Z5689 u112 112) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2736 53),(R (R Z6698 u46 46) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3692,(R (R Z7737 u30 30) u46 46),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3886,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u23 Z1137 23),Z5147,(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z2042,Z5791,Z2042,Z2042⟩,⟨(R u57 Z2948 57),(R Z7128 u30 30),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4538 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1374 91),(R (R Z5379 u106 106) u124 124),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z5865 u120 120),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3237,(R Z7391 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u68 Z590 68),(R Z4716 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u1 Z1666 1),(R Z5562 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2608,(R Z6456 u30 30),Z2608,Z2608⟩,⟨Z3530,(R Z7642 u64 64),Z3530,Z3530⟩⟩,⟨⟨Z917,(R (R Z4862 u78 78) u106 106),Z917,Z917⟩,⟨(R u53 Z1874 53),(R (R Z5714 u106 106) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2755 53),(R Z6828 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3735,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4156,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5165 u112 112),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u121 Z2121 121),(R (R Z5811 u120 120) u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3010 57),(R (R Z7171 u64 64) u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4595 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1394,(R Z5401 u112 112),Z1394,Z1394⟩,⟨(R Z2344 u111 111),(R Z6026 u64 64),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3323,(R Z7439 u16 16),Z3323,Z3323⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4764 u78 78) u120 120),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1741,(R Z5578 u124 124),Z1741,Z1741⟩,⟨Z2660,(R Z6533 u30 30),Z2660,Z2660⟩,⟨Z3593,(R Z7663 u46 46),Z3593,Z3593⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z4879 u78 78) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,(R (R Z5734 u112 112) u120 120),Z1924,Z1924⟩,⟨(R u53 Z2807 53),(R (R Z6882 u64 64) u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3778,Z7803,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R Z7840 u111 111),(R u65 Z21 65)⟩,⟨(R u117 Z1069 117),(R (R Z4901 u78 78) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1977,(R (R Z5761 u106 106) u112 112),Z1977,Z1977⟩,⟨(R Z2884 u64 64),(R Z7013 u111 111),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z219 65),Z4310,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1288,(R Z5189 u120 120),Z1288,Z1288⟩,⟨Z2210,(R Z5834 u120 120),Z2210,Z2210⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7287 u46 46) u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z493,(R (R Z4658 u112 112) u120 120),Z493,Z493⟩,⟨Z1497,(R Z5532 u106 106),Z1497,Z1497⟩,⟨Z2418,(R Z6298 u16 16),Z2418,Z2418⟩,⟨Z3390,(R (R Z7479 u16 16) u46 46),Z3390,Z3390⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4818 u78 78),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1813,(R Z5671 u106 106),Z1813,Z1813⟩,⟨(R (R Z2717 u120 120) u124 124),Z6622,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3644,(R (R Z7696 u30 30) u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3874,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1119,(R Z5128 u106 106),Z1119,Z1119⟩,⟨Z2022,(R Z5777 u106 106),Z2022,Z2022⟩,⟨(R u121 Z2934 121),(R (R Z7081 u16 16) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4485 u112 112),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1333,(R Z5359 u120 120),Z1333,Z1333⟩,⟨(R Z2241 u111 111),(R (R Z5851 u112 112) u124 124),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3203,(R Z7357 u30 30),Z3203,Z3203⟩⟩,⟨⟨(R u4 Z555 4),Z4692,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u23 Z1568 23),(R Z5549 u106 106),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2560,(R Z6361 u30 30),Z2560,Z2560⟩,⟨Z3458,(R Z7538 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z890,(R Z4850 u78 78),Z890,Z890⟩,⟨(R u68 Z1848 68),(R Z5695 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2740 117),Z6724,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3710,(R Z7743 u30 30),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4024 u78 78) u112 112),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u23 Z1152 23),(R Z5151 u106 106),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2055,Z5795,Z2055,Z2055⟩,⟨(R u57 Z2952 57),(R (R Z7136 u30 30) u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4556 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1378 91),(R Z5386 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2293 u112 112) u124 124),(R (R Z5869 u120 120) u124 124),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3259,(R (R Z7410 u16 16) u64 64),Z3259,Z3259⟩⟩,⟨⟨Z607,(R Z4726 u124 124),Z607,Z607⟩,⟨(R u65 Z1694 65),(R Z5566 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R Z6477 u46 46),Z2613,Z2613⟩,⟨Z3538,(R Z7646 u30 30),Z3538,Z3538⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z4866 u78 78) u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u53 Z1885 53),(R Z5718 u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2759 53),(R Z6843 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3741,Z7782,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4170,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),Z5171,(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨(R u121 Z2128 121),(R Z5815 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3037 121),(R (R Z7198 u16 16) u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4608 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1413 32),(R Z5405 u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2382,Z6077,Z2382,Z2382⟩,⟨Z3339,(R (R Z7447 u16 16) u30 30),Z3339,Z3339⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4787 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1762 u106 106),(R Z5582 u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2666,(R Z6545 u30 30),Z2666,Z2666⟩,⟨Z3613,Z7673,Z3613,Z3613⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4884 u78 78) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1948 u46 46),Z5741,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2817 53),(R Z6934 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3784,(R (R Z7814 u46 46) u64 64),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R (R Z7845 u46 46) u64 64),(R u65 Z25 65)⟩,⟨(R Z1100 u30 30),(R Z5081 u112 112),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1985,(R (R Z5765 u106 106) u124 124),Z1985,Z1985⟩,⟨(R u57 Z2917 57),(R Z7026 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z248,Z4386,Z248,Z248⟩,⟨(R Z1311 u30 30),(R Z5330 u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2217,(R Z5838 u112 112),Z2217,Z2217⟩,⟨Z3158,(R (R Z7297 u16 16) u30 30),Z3158,Z3158⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z4664 u112 112) u124 124),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1533,Z5537,Z1533,Z1533⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z6310 u16 16) u30 30),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3420,(R (R Z7484 u16 16) u46 46),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4823 u78 78) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,(R Z5677 u124 124),Z1817,Z1817⟩,⟨(R u53 Z2725 53),(R Z6658 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3671,(R Z7720 u111 111),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3878,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1125,(R Z5134 u120 120),Z1125,Z1125⟩,⟨(R Z2027 u111 111),(R (R (R Z5783 u106 106) u120 120) u124 124),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2939 121),Z7109,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4502 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1337,(R Z5366 u112 112),Z1337,Z1337⟩,⟨Z2246,Z5856,Z2246,Z2246⟩,⟨Z3207,(R Z7369 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u68 Z574 68),(R Z4698 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5554,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2582,Z6379,Z2582,Z2582⟩,⟨Z3493,(R Z7577 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z899,(R Z4854 u78 78),Z899,Z899⟩,⟨(R u68 Z1857 68),(R Z5703 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),(R Z6744 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3716,(R Z7754 u30 30),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4042 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R Z5156 u106 106),(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨(R Z2079 u120 120),(R Z5800 u112 112),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2956 57),(R Z7151 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z387,(R Z4569 u106 106),Z387,Z387⟩,⟨(R u91 Z1386 91),(R Z5390 u112 112),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2316 u46 46),(R Z5914 u30 30),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R Z7424 u16 16) u30 30),(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R Z620 u15 15),Z4732,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1706,(R Z5570 u112 112),Z1706,Z1706⟩,⟨Z2635,(R Z6490 u64 64),Z2635,Z2635⟩,⟨Z3566,(R Z7650 u30 30),Z3566,Z3566⟩⟩,⟨⟨(R u4 Z976 4),(R Z4871 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),Z5724,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2763 53),(R Z6853 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3759,(R Z7788 u111 111),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4184,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1244 57),(R Z5176 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2157 u46 46),(R (R Z5820 u112 112) u124 124),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7226 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z450,Z4618,Z450,Z450⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5412 u120 120) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2398 u78 78) u112 112),Z6138,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3353,(R (R (R Z7452 u16 16) u30 30) u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z734 79),(R Z4791 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1776,(R Z5653 u106 106),Z1776,Z1776⟩,⟨Z2672,(R (R Z6557 u30 30) u111 111),Z2672,Z2672⟩,⟨Z3617,(R Z7678 u46 46),Z3617,Z3617⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z4888 u78 78) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1961,Z5745,Z1961,Z1961⟩,⟨(R u53 (R u23 Z2821 23) 53),(R Z6970 u64 64),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩,⟨Z3799,(R Z7822 u64 64),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3809,(R Z7832 u64 64),(R u1 Z12 1)⟩,⟨(R u53 Z1030 53),(R Z4893 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1970,(R Z5751 u124 124),Z1970,Z1970⟩,⟨(R (R Z2857 u87 87) u120 120),(R Z6991 u64 64),(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z202 65),Z4278,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1270 121),Z5181,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2162 u46 46),Z5826,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3074 u64 64),(R (R Z7254 u30 30) u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z464,(R Z4634 u120 120),Z464,Z464⟩,⟨(R Z1471 u30 30),Z5523,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2404,(R Z6193 u30 30),Z2404,Z2404⟩,⟨Z3373,(R (R Z7464 u16 16) u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4796 u78 78) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1790,Z5662,Z1790,Z1790⟩,⟨Z2689,Z6570,Z2689,Z2689⟩,⟨Z3632,(R (R Z7684 u46 46) u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R (R Z7852 u64 64) u111 111),(R u65 Z32 65)⟩,⟨Z1108,Z5106,Z1108,Z1108⟩,⟨Z2003,(R (R (R Z5770 u106 106) u112 112) u120 120),Z2003,Z2003⟩,⟨(R u57 Z2926 57),(R Z7038 u16 16),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4406 u120 120),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1326,(R Z5336 u120 120),Z1326,Z1326⟩,⟨Z2230,(R (R Z5843 u112 112) u120 120),Z2230,Z2230⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7328 u46 46),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4678 u120 120),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5542 u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6334 u16 16) u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3428,Z7501,Z3428,Z3428⟩⟩,⟨⟨Z864,(R Z4841 u78 78),Z864,Z864⟩,⟨(R u4 Z1828 4),(R Z5683 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2732 53),(R Z6685 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3684,(R (R Z7731 u64 64) u111 111),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3883,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u23 Z1132 23),Z5142,(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨Z2033,(R Z5788 u106 106),Z2033,Z2033⟩,⟨(R u121 Z2945 121),Z7123,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4526 u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1370 91),(R Z5374 u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2264,Z5862,Z2264,Z2264⟩,⟨(R Z3233 u64 64),(R Z7387 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4711 u120 120) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R Z5559 u112 112),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2602,Z6418,Z2602,Z2602⟩,⟨Z3506,Z7637,Z3506,Z3506⟩⟩,⟨⟨Z913,(R (R Z4859 u78 78) u106 106),Z913,Z913⟩,⟨(R u68 Z1864 68),(R (R Z5710 u106 106) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2752 117),Z6798,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3729,(R (R Z7760 u30 30) u111 111),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4134,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u32 Z1197 32),(R Z5162 u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2086 57),(R Z5807 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3000 57),(R Z7166 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4586 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1391 91),(R Z5398 u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2328,(R Z5990 u30 30),Z2328,Z2328⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R Z7431 u16 16) u111 111),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4759 u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1735,Z5575,Z1735,Z1735⟩,⟨Z2648,(R Z6518 u46 46),Z2648,Z2648⟩,⟨Z3587,(R Z7657 u111 111),Z3587,Z3587⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4876 u78 78) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),Z5730,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2788 117),(R Z6874 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3764,(R Z7796 u64 64),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3828,(R Z7836 u64 64),(R u1 Z17 1)⟩,⟨(R u117 Z1058 117),(R (R (R Z4898 u78 78) u120 120) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1974,(R (R Z5757 u106 106) u120 120),Z1974,Z1974⟩,⟨(R Z2880 u64 64),(R Z7008 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4298 u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5186,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2196,Z5830,Z2196,Z2196⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7280 u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4650 u112 112),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1481,(R Z5528 u120 120),Z1481,Z1481⟩,⟨Z2412,Z6262,Z2412,Z2412⟩,⟨Z3384,(R (R Z7475 u16 16) u46 46),Z3384,Z3384⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z4815 u78 78),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1803,(R (R Z5668 u106 106) u120 120),Z1803,Z1803⟩,⟨(R (R Z2714 u120 120) u124 124),Z6610,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3639,(R Z7692 u30 30),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3866,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1115,Z5110,Z1115,Z1115⟩,⟨Z2010,(R Z5774 u106 106),Z2010,Z2010⟩,⟨(R u121 Z2930 121),(R (R Z7072 u16 16) u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z280 u78 78),Z4418,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1330,Z5354,Z1330,Z1330⟩,⟨(R Z2238 u111 111),(R (R Z5848 u112 112) u120 120),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3198,(R Z7342 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z546,Z4689,Z546,Z546⟩,⟨(R u32 (R u23 Z1555 23) 32),(R Z5546 u106 106),(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6346 u16 16) u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3446,(R Z7511 u64 64),Z3446,Z3446⟩⟩,⟨⟨Z885,(R (R Z4846 u78 78) u124 124),Z885,Z885⟩,⟨(R u4 Z1836 4),(R (R Z5690 u112 112) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2737 117),(R (R Z6700 u46 46) u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3696,(R (R Z7738 u30 30) u111 111),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z3977 u78 78),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u23 Z1143 23),(R Z5148 u106 106),(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨Z2044,(R Z5792 u120 120),Z2044,Z2044⟩,⟨(R u57 Z2949 57),(R Z7131 u30 30),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4542 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1375 91),(R Z5381 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z5866 u124 124),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3244,(R (R Z7392 u46 46) u111 111),Z3244,Z3244⟩⟩,⟨⟨(R u68 Z592 68),(R Z4718 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1680,(R Z5563 u124 124),Z1680,Z1680⟩,⟨Z2609,Z6457,Z2609,Z2609⟩,⟨Z3531,(R Z7643 u30 30),Z3531,Z3531⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4863 u78 78) u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 Z1877 53),(R Z5715 u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2756 53),(R Z6835 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3737,(R (R Z7768 u30 30) u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4162 u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),Z5166,(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨(R u121 Z2123 121),(R Z5812 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3011 57),(R Z7172 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4596 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1407 32),(R Z5402 u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2345 u111 111),(R Z6042 u16 16),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3331,(R (R Z7440 u16 16) u46 46),Z3331,Z3331⟩⟩,⟨⟨Z657,(R (R Z4765 u78 78) u124 124),Z657,Z657⟩,⟨Z1744,Z5579,Z1744,Z1744⟩,⟨Z2661,(R Z6537 u30 30),Z2661,Z2661⟩,⟨Z3594,(R Z7666 u64 64),Z3594,Z3594⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4880 u78 78) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1928,(R (R Z5735 u112 112) u124 124),Z1928,Z1928⟩,⟨(R u53 Z2808 53),(R Z6914 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3780,(R Z7805 u111 111),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R (R Z7841 u64 64) u111 111),(R u65 Z22 65)⟩,⟨Z1076,(R (R Z4902 u78 78) u124 124),Z1076,Z1076⟩,⟨Z1978,(R Z5762 u106 106),Z1978,Z1978⟩,⟨(R Z2885 u64 64),(R Z7018 u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z225,Z4374,Z225,Z225⟩,⟨Z1291,(R Z5191 u124 124),Z1291,Z1291⟩,⟨Z2212,(R Z5835 u124 124),Z2212,Z2212⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7289 u46 46) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4659 u112 112) u120 120),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1498,Z5533,Z1498,Z1498⟩,⟨(R Z2426 u15 15),(R Z6302 u16 16),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3412,(R (R Z7480 u16 16) u111 111),Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4819 u78 78) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1814,(R Z5673 u112 112),Z1814,Z1814⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6626 u64 64),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3645,(R Z7704 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3875,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1120,Z5129,Z1120,Z1120⟩,⟨(R Z2024 u111 111),(R Z5778 u106 106),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2936 121),Z7087,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4486 u112 112),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1334,(R Z5360 u124 124),Z1334,Z1334⟩,⟨Z2242,(R Z5852 u112 112),Z2242,Z2242⟩,⟨Z3204,(R (R Z7358 u30 30) u46 46),Z3204,Z3204⟩⟩,⟨⟨(R u4 Z560 4),(R Z4694 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5550 u106 106),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2573,(R Z6362 u30 30),Z2573,Z2573⟩,⟨Z3488,Z7567,Z3488,Z3488⟩⟩,⟨⟨Z894,(R Z4851 u78 78),Z894,Z894⟩,⟨(R u68 Z1851 68),Z5697,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2741 117),(R Z6728 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3712,(R (R Z7744 u30 30) u46 46),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4029 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u23 Z1153 23),(R (R Z5153 u106 106) u120 120),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2060,(R Z5796 u112 112),Z2060,Z2060⟩,⟨(R u57 Z2953 57),(R Z7141 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4564 u106 106) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1379 91),(R Z5387 u124 124),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R Z5870 u120 120) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R Z3260 u111 111),(R Z7411 u16 16),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z608,(R Z4727 u124 124),Z608,Z608⟩,⟨(R u65 Z1698 65),(R Z5567 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2618,(R Z6478 u46 46),Z2618,Z2618⟩,⟨Z3540,(R Z7647 u30 30),Z3540,Z3540⟩⟩,⟨⟨(R Z966 u87 87),(R (R Z4867 u78 78) u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u53 Z1888 53),Z5720,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2760 53),(R (R Z6844 u30 30) u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3750,(R Z7784 u111 111),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4174 u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5172 u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2131 u106 106),Z5816,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7199 u16 16) u111 111),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4609 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1418 u27 27),(R Z5408 u120 120),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6110 u16 16),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3341,(R (R Z7448 u16 16) u30 30),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4788 u78 78),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1763 u106 106),(R Z5583 u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2667,(R Z6549 u30 30),Z2667,Z2667⟩,⟨Z3614,(R Z7674 u46 46),Z3614,Z3614⟩⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1949 u46 46),Z5742,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2818 53),(R (R Z6943 u16 16) u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3787,(R (R Z7816 u64 64) u111 111),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3841,(R (R Z7847 u64 64) u111 111),(R u65 Z28 65)⟩,⟨(R Z1101 u30 30),Z5082,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1986,(R Z5766 u106 106),Z1986,Z1986⟩,⟨(R u57 Z2918 57),(R Z7028 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z249,Z4388,Z249,Z249⟩,⟨(R Z1313 u30 30),Z5331,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2219,(R (R Z5839 u112 112) u120 120),Z2219,Z2219⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7302 u16 16),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z523,(R Z4665 u112 112),Z523,Z523⟩,⟨Z1535,(R Z5538 u120 120),Z1535,Z1535⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6318 u16 16),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3422,(R (R (R Z7485 u16 16) u46 46) u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z843 65),(R Z4824 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z5678,Z1818,Z1818⟩,⟨(R u53 Z2726 53),(R Z6669 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3672,(R Z7722 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3879,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1126,Z5137,Z1126,Z1126⟩,⟨(R Z2028 u111 111),(R (R Z5784 u106 106) u120 120),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2940 121),Z7112,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4506,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1338,Z5368,Z1338,Z1338⟩,⟨Z2248,(R Z5858 u120 120),Z2248,Z2248⟩,⟨Z3208,(R Z7373 u46 46),Z3208,Z3208⟩⟩,⟨⟨(R u68 Z577 68),Z4701,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1611 32),(R Z5555 u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2585,(R Z6386 u46 46),Z2585,Z2585⟩,⟨Z3495,Z7586,Z3495,Z3495⟩⟩,⟨⟨Z903,(R (R Z4855 u78 78) u120 120),Z903,Z903⟩,⟨(R u68 Z1859 68),(R Z5704 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),(R Z6775 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3719,(R (R Z7755 u30 30) u46 46),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4046 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u23 Z1186 23),Z5157,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5801 u112 112),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u121 Z2977 121),(R Z7159 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4574 u106 106) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1387 91),Z5392,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2318 u46 46),(R Z5970 u16 16),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7425 u16 16),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4752 u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1712,(R Z5571 u112 112),Z1712,Z1712⟩,⟨Z2639,(R Z6492 u64 64),Z2639,Z2639⟩,⟨Z3568,(R (R Z7651 u30 30) u64 64),Z3568,Z3568⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4872 u78 78) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1905 117),(R Z5725 u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2784 117),(R Z6855 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3760,(R Z7790 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4186,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1253 57),(R Z5177 u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2158 u46 46),(R Z5821 u112 112),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3060,(R Z7228 u30 30),Z3060,Z3060⟩⟩,⟨⟨Z453,Z4620,Z453,Z453⟩,⟨Z1447,(R Z5414 u120 120),Z1447,Z1447⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6154 u46 46),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3355,(R Z7455 u16 16),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4792 u78 78) u112 112),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1782,Z5654,Z1782,Z1782⟩,⟨Z2673,(R Z6561 u30 30),Z2673,Z2673⟩,⟨Z3618,(R Z7679 u111 111),Z3618,Z3618⟩⟩,⟨⟨(R u68 Z1015 68),(R Z4889 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1962,(R (R Z5747 u120 120) u124 124),Z1962,Z1962⟩,⟨(R u53 (R u23 Z2822 23) 53),(R Z6972 u30 30),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩,⟨Z3800,(R Z7824 u111 111),Z3800,Z3800⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33273 ok33273)
