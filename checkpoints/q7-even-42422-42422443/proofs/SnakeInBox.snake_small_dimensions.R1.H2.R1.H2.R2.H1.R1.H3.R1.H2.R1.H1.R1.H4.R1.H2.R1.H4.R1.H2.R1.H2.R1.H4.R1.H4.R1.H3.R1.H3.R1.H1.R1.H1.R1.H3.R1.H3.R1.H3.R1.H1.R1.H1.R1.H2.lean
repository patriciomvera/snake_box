import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s27841 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 86870479208478) (lf 90117) (lf 90117)) (node (lf 11879653543) (lf 139646433361964) (lf 11879653543) (lf 11879653543)) (node (lf 13893197963) (lf 15234940950) (lf 13893197963) (lf 13893197963)) (node (lf 7315693613) (lf 1153018272636338212) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624254603) (lf 9060433974) (lf 13624254603) (lf 13624254603)) (node (lf 11879694480) (lf 1144013269855060020) (lf 11879694480) (lf 11879694480)) (node (lf 6107603027) (lf 7674485122781442850828) (lf 6107603027) (lf 6107603027)) (lf 16443547861)) (node (node (lf 117108257235091) (lf 8926396506) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911276699) (lf 1144016568389943354) (lf 105015911276699) (lf 105015911276699)) (node (lf 977398781112287384) (lf 1153043559927758862) (lf 977398781112287384) (lf 977398781112287384)) (lf 3293449)) (node (node (lf 34636696838159) (lf 86868935524382) (lf 34636696838159) (lf 34636696838159)) (node (lf 175926021685304) (lf 1135023662652194900) (lf 175926021685304) (lf 175926021685304)) (node (lf 57731139018789) (lf 101166210285606) (lf 57731139018789) (lf 57731139018789)) (lf 3277145))) (node (node (node (lf 1204363) (lf 6040158213) (lf 1204363) (lf 1204363)) (node (lf 12550791339) (lf 7600977388355065577518) (lf 12550791339) (lf 12550791339)) (node (lf 1062963875027697860) (lf 15235416144) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8523735119) (lf 7010609521500759752752) (lf 8523735119) (lf 8523735119))) (node (node (lf 43433863667727) (lf 102263641817146) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339638464533) (lf 1026932871938015286) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530437) (lf 122055186694156) (lf 119311307530437) (lf 119311307530437)) (lf 17248886969)) (node (node (lf 118208171532435) (lf 1135032459349426276) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 954875277229064268) (lf 4094074925) (lf 4094074925)) (node (lf 8389402701) (lf 17181081620) (lf 8389402701) (lf 8389402701)) (lf 3195173)) (node (node (lf 999886538786652302) (lf 98962489376812) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125907840344261) (lf 1135024762163822678) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608413863) (lf 103366441533496) (lf 128108608413863) (lf 128108608413863)) (lf 3457383))) (node (node (node (lf 122887) (lf 927837189810274350) (lf 122887) (lf 122887)) (node (lf 34637904994319) (lf 95663954804782) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300559) (lf 936839988602601510) (lf 114912858300559) (lf 114912858300559)) (node (lf 958547) (lf 7969876246530466807864) (lf 958547) (lf 958547))) (node (node (lf 1187857) (lf 112159112429644) (lf 1187857) (lf 1187857)) (node (lf 103915996881045) (lf 139646433181750) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 8191237151226128269324) (lf 48934106488855) (lf 48934106488855)) (lf 14020088513050675347516)) (node (node (lf 14563877013) (lf 86867458752542) (lf 14563877013) (lf 14563877013)) (node (lf 4228341807) (lf 1144026463994642508) (lf 4228341807) (lf 4228341807)) (node (lf 53332689936415) (lf 91269531746326) (lf 53332689936415) (lf 53332689936415)) (lf 3522863)) (node (node (lf 88253503491431971867082756) (lf 954875276826345516) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7896134315035445444742) (lf 138546787516506) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1049465172316979368) (lf 107764890763326) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3539315))) (node (node (node (lf 1187973) (lf 954862085975212084) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715651750) (lf 837768492777685044) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 1022425979412856888) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 1153043564893814872) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 116557293027412) (lf 1812127763) (lf 1812127763)) (node (lf 3825655849) (lf 918836586081779770) (lf 3825655849) (lf 3825655849)) (node (lf 999917878962176150) (lf 108861181181966) (lf 999917878962176150) (lf 999917878962176150)) (lf 140203773386943)) (node (node (lf 1812111373) (lf 837756399626174494) (lf 1812111373) (lf 1812111373)) (node (lf 69823216672799) (lf 113257214640206) (lf 69823216672799) (lf 69823216672799)) (node (lf 122609909481630) (lf 101165404979226) (lf 122609909481630) (lf 122609909481630)) (lf 3522875)) (node (node (lf 8486285992611741450374) (lf 1144031961552699436) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270279) (lf 9372081021903331885156) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 118761215164496) (lf 1941675) (lf 1941675)) (lf 3506559)))) (node (node (node (node (lf 286731) (lf 1144001175831429150) (lf 286731) (lf 286731)) (node (lf 12416524453) (lf 837765192095285294) (lf 12416524453) (lf 12416524453)) (node (lf 42336231399437) (lf 1022408385213284378) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484325) (lf 6789194543922755797030) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476885643) (lf 126452897726518) (lf 11476885643) (lf 11476885643)) (node (lf 3691421747) (lf 9371972909123995729972) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 82472767504396) (lf 14295916691) (lf 14295916691)) (lf 8523800663)) (node (node (lf 954846693886673028) (lf 139646903238746) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227824150619963546) (lf 1135009369001033786) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510305357) (lf 7674539170375017906196) (lf 6510305357) (lf 6510305357)) (lf 3244303)) (node (node (lf 10551960982613777399822) (lf 86868935573534) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13356277955) (lf 1035944470044786772) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132901) (lf 122056931524646) (lf 130307766132901) (lf 130307766132901)) (lf 3473755))) (node (node (node (lf 1597587) (lf 125353251864620) (lf 1597587) (lf 1597587)) (node (lf 837765199679471754) (lf 9298077843139431333934) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062962225558880396) (lf 15571116136) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040911055) (lf 7231979457584931782704) (lf 16040911055) (lf 16040911055))) (node (node (lf 81605370723245044590043142) (lf 1035930177802911802) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 93091568025198314593337364) (lf 116554273030198) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307415701) (lf 6936714439023520940044) (lf 119311307415701) (lf 119311307415701)) (lf 140753864818872)) (node (node (lf 963857191877664902) (lf 1135033558861054054) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8389107757) (lf 963882476886474828) (lf 8389107757) (lf 8389107757)) (node (lf 696397) (lf 8191093040436098662420) (lf 696397) (lf 696397)) (lf 3162407)) (node (node (lf 1335331) (lf 112155286749228) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 9371972927815693402198) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1071983720075411622) (lf 118759604551736) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391851))) (node (node (node (lf 1171591) (lf 95666437881902) (lf 1171591) (lf 1171591)) (node (lf 91277957943850287122169870) (lf 1026916379263762478) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131406606508239) (lf 846773493613166640) (lf 131406606508239) (lf 131406606508239)) (node (lf 974899) (lf 1153025970828460092) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 113258623877198) (lf 3288473613) (lf 3288473613)) (node (lf 9002839869819446395028) (lf 138546787385398) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215052822) (lf 1153049057351761932) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9445872513900345131196)) (node (node (lf 6107160603) (lf 1144001175226777630) (lf 6107160603) (lf 6107160603)) (node (lf 4228309023) (lf 954876377143345230) (lf 4228309023) (lf 4228309023)) (node (lf 52232909938719) (lf 104463671476246) (lf 52232909938719) (lf 52232909938719)) (lf 3408183)) (node (node (lf 1026913085091496068) (lf 112157702848556) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486466157489704943750) (lf 1135032458745249888) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893003) (lf 122058542137406) (lf 893003) (lf 893003)) (lf 3219847))) (node (node (node (lf 1253521) (lf 1026919680013271092) (lf 1253521) (lf 1253521)) (node (lf 8781505959233624260750) (lf 7600977391653600460852) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192781) (lf 140752723673156) (lf 62128917192781) (lf 62128917192781)) (lf 8389566549)) (node (node (lf 14161191059) (lf 117656670388310) (lf 14161191059) (lf 14161191059)) (node (lf 12416622745) (lf 9298086856935755857978) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 17181032462) (lf 1777753) (lf 1777753)) (lf 9445881521099197104318)) (node (node (lf 221197) (lf 918821191845249054) (lf 221197) (lf 221197)) (node (lf 140200551866527) (lf 1135020364117442638) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510338137) (lf 114359544709146) (lf 6510338137) (lf 6510338137)) (lf 3473729)) (node (node (lf 1384489) (lf 7516930092) (lf 1384489) (lf 1384489)) (node (lf 15638012101) (lf 1144052852273938544) (lf 15638012101) (lf 15638012101)) (node (lf 1958059) (lf 122060286967896) (lf 1958059) (lf 1958059)) (lf 783713205641134110)))) (node (node (node (node (lf 1138821) (lf 8925921324) (lf 1138821) (lf 1138821)) (node (lf 15637881001) (lf 95665028251694) (lf 15637881001) (lf 15637881001)) (node (lf 5167947789) (lf 15235072038) (lf 5167947789) (lf 5167947789)) (node (lf 1957999) (lf 8560081975002093977638) (lf 1957999) (lf 1957999))) (node (node (lf 5167751181) (lf 139646903238710) (lf 5167751181) (lf 5167751181)) (node (lf 12148170915) (lf 963872580610506806) (lf 12148170915) (lf 12148170915)) (node (lf 1744981) (lf 96766418878476) (lf 1744981) (lf 1744981)) (lf 7986667575)) (node (node (lf 1237015) (lf 126452763508832) (lf 1237015) (lf 1237015)) (node (lf 4094124085) (lf 9371972912422530613306) (lf 4094124085) (lf 4094124085)) (node (lf 8389353557) (lf 101165002326036) (lf 8389353557) (lf 8389353557)) (lf 3227925)) (node (node (lf 105014032031887) (lf 918829986595848236) (lf 105014032031887) (lf 105014032031887)) (node (lf 14161633475) (lf 117654187360342) (lf 14161633475) (lf 14161633475)) (node (lf 9003056068993060733092) (lf 104465416306736) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3375457))) (node (node (node (lf 172037) (lf 138547391594540) (lf 172037) (lf 172037)) (node (lf 33538393350157) (lf 9298086850338686091310) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232238784583) (lf 1022413883442593828) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040714415) (lf 1153029268558086192) (lf 16040714415) (lf 16040714415))) (node (node (lf 113810124955787) (lf 927853682350473292) (lf 113810124955787) (lf 113810124955787)) (node (lf 101716973740181) (lf 1144030862041055286) (lf 101716973740181) (lf 101716973740181)) (node (lf 972894631594852500) (lf 7674593209172499939340) (lf 972894631594852500) (lf 972894631594852500)) (lf 1024123)) (node (node (lf 5972893719) (lf 138547391594608) (lf 5972893719) (lf 5972893719)) (node (lf 139100906021045) (lf 1035940071327088716) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690034775) (lf 7231952420594004721684) (lf 53332690034775) (lf 53332690034775)) (lf 3391789)) (node (node (lf 11476967587) (lf 139646432886828) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 126450683084890) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243881) (lf 104466221613116) (lf 62129454243881) (lf 62129454243881)) (lf 3408241))) (node (node (node (lf 204817) (lf 95666572230702) (lf 204817) (lf 204817)) (node (lf 105015240155303) (lf 1144009971320225838) (lf 105015240155303) (lf 105015240155303)) (node (lf 131406606491847) (lf 936845487771353136) (lf 131406606491847) (lf 131406606491847)) (node (lf 2007267) (lf 1153035866970128452) (lf 2007267) (lf 2007267))) (node (node (lf 11879456911) (lf 1026933973664432206) (lf 11879456911) (lf 11879456911)) (node (lf 34638441930775) (lf 1144040757645852726) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110881991) (lf 7305586271203111387150) (lf 122610110881991) (lf 122610110881991)) (lf 2089087)) (node (node (lf 102815008776339) (lf 810734800788160542) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341855) (lf 963883577471844430) (lf 8523341855) (lf 8523341855)) (node (lf 69825364418639) (lf 127553416003606) (lf 69825364418639) (lf 69825364418639)) (lf 3178809)) (node (node (lf 1368103) (lf 113257214492716) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 1144040757645852768) (lf 7047028807) (lf 7047028807)) (node (lf 909355) (lf 118760409858116) (lf 909355) (lf 909355)) (lf 3441021))) (node (node (node (lf 1646745) (lf 1144013270325116980) (lf 1646745) (lf 1646745)) (node (lf 3288719377) (lf 954862083089530932) (lf 3288719377) (lf 3288719377)) (node (lf 114912858316945) (lf 1022435876628267088) (lf 114912858316945) (lf 114912858316945)) (lf 7852433461)) (node (node (lf 12013756563) (lf 117656804786262) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 9371900854828492554298) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12691760790363645214744) (lf 7305703364793423233038) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3416479)) (node (node (lf 499733) (lf 927828392173748254) (lf 499733) (lf 499733)) (node (lf 139650796044446) (lf 9298122900026426048596) (lf 139650796044446) (lf 139650796044446)) (node (lf 1585320401457315920) (lf 17181130778) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3342661)) (node (node (lf 7046766631) (lf 7516979244) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 1022431474018287628) (lf 1663051) (lf 1663051)) (node (lf 1663147) (lf 17181687902) (lf 1663147) (lf 1663147)) (lf 927828393717252126)))) (node (node (node (node (lf 1138823) (lf 113258623778860) (lf 1138823) (lf 1138823)) (node (lf 3959791659) (lf 837765194645454894) (lf 3959791659) (lf 3959791659)) (node (lf 130306155323589) (lf 16845865020) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584210991) (lf 8560289140584953397286) (lf 7584210991) (lf 7584210991))) (node (node (lf 918813498284261508) (lf 954865384510095418) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 837768498751226002) (lf 1144016568389681206) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5973385285) (lf 107761535320076) (lf 5973385285) (lf 5973385285)) (lf 16443580633)) (node (node (lf 84023517546404981246148614) (lf 138547525812320) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 68723570860085) (lf 8412643151291691417676) (lf 68723570860085) (lf 68723570860085)) (node (lf 1024091) (lf 114359142055956) (lf 1024091) (lf 1024091)) (lf 3293463)) (node (node (lf 122606218043535) (lf 95663954444332) (lf 122606218043535) (lf 122606218043535)) (node (lf 97926090784102505085681668) (lf 1144031961552732246) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798918) (lf 118759067680816) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457381))) (node (node (node (lf 1220741) (lf 95666437537838) (lf 1220741) (lf 1220741)) (node (lf 1433647) (lf 9298113871936450363438) (lf 1433647) (lf 1433647)) (node (lf 52232104501263) (lf 140752723410980) (lf 52232104501263) (lf 52232104501263)) (node (lf 111225344864161882050265136) (lf 1153035865627951152) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 7600770206283894702214) (lf 112159246467148) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103916265447589) (lf 1144031961552699446) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098997070629994644) (lf 8191147079233580695564) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 2072827)) (node (node (lf 10268893333) (lf 1144052852743716988) (lf 10268893333) (lf 10268893333)) (node (lf 16912982202) (lf 1026932871938179148) (lf 16912982202) (lf 16912982202)) (node (lf 53332690001999) (lf 1153029266679037972) (lf 53332690001999) (lf 53332690001999)) (lf 3359023)) (node (node (lf 12013887651) (lf 102262098051116) (lf 12013887651) (lf 12013887651)) (node (lf 127008023060679) (lf 125351842578522) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257865) (lf 118759872987196) (lf 15638257865) (lf 15638257865)) (lf 3539313))) (node (node (node (lf 1187975) (lf 98964972421172) (lf 1187975) (lf 1187975)) (node (lf 131403519221903) (lf 98962086740020) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781587041621250719886) (lf 1022420481854636088) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056403) (lf 8191327255104513048646) (lf 2056403) (lf 2056403))) (node (node (lf 14027202705) (lf 1135020364721520718) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855638) (lf 7600977394952135344186) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976631447) (lf 96766553096206) (lf 122609976631447) (lf 122609976631447)) (lf 14093884496544365527102)) (node (node (lf 102265185853586) (lf 1026907583170396190) (lf 102265185853586) (lf 102265185853586)) (node (lf 69823216705583) (lf 1135020364117262414) (lf 69823216705583) (lf 69823216705583)) (node (lf 122609976598687) (lf 8191291199919214952470) (lf 122609976598687) (lf 122609976598687)) (lf 3391803)) (node (node (lf 127004935774371) (lf 116555749425196) (lf 127004935774371) (lf 127004935774371)) (node (lf 7047094345) (lf 1035953266137808996) (lf 7047094345) (lf 7047094345)) (node (lf 1958125) (lf 118760544075846) (lf 1958125) (lf 1958125)) (lf 3383707))) (node (node (node (lf 1812062219) (lf 116557158711350) (lf 1812062219) (lf 1812062219)) (node (lf 7583703057) (lf 9371909858729212428340) (lf 7583703057) (lf 7583703057)) (node (lf 114912791167120) (lf 1044959922616074328) (lf 114912791167120) (lf 114912791167120)) (lf 2007221)) (node (node (lf 3556941843) (lf 125353251864666) (lf 3556941843) (lf 3556941843)) (node (lf 105016045559979) (lf 102261024571450) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564384969) (lf 7969885230639977381902) (lf 14564384969) (lf 14564384969)) (lf 3178761)) (node (node (lf 34636696870935) (lf 963857187716382750) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228325425) (lf 1144030862041104468) (lf 4228325425) (lf 4228325425)) (node (lf 1892579) (lf 103365099356196) (lf 1892579) (lf 1892579)) (lf 3178833)) (node (node (lf 3825606697) (lf 126451354222636) (lf 3825606697) (lf 3825606697)) (node (lf 13893214411) (lf 936826794463068174) (lf 13893214411) (lf 13893214411)) (node (lf 8389533805) (lf 7010555471708161441828) (lf 8389533805) (lf 8389533805)) (lf 86870479028254))))) (node (node (node (node (node (lf 155653) (lf 1134993976442454046) (lf 155653) (lf 155653)) (node (lf 12416524455) (lf 810743596478529582) (lf 12416524455) (lf 12416524455)) (node (lf 927853687049044106) (lf 1022421579084578838) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389501005) (lf 7231952429390097743908) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403045515) (lf 8926265398) (lf 10403045515) (lf 10403045515)) (node (lf 97318457376912) (lf 98963563479092) (lf 97318457376912) (lf 97318457376912)) (node (lf 6107619411) (lf 81373255860236) (lf 6107619411) (lf 6107619411)) (lf 16443547829)) (node (node (lf 117110136283283) (lf 9060614234) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911211163) (lf 1026922976333529146) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 82473304375316) (lf 52232909840411) (lf 52232909840411)) (lf 3326217)) (node (node (lf 52228882882575) (lf 1134993975838195742) (lf 52228882882575) (lf 52228882882575)) (node (lf 175926021685296) (lf 1144030862041153620) (lf 175926021685296) (lf 175926021685296)) (node (lf 107598678076773038304280644) (lf 103365233573926) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359067))) (node (node (node (lf 1335435) (lf 8926216236) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 918829987535618094) (lf 11745452171) (lf 11745452171)) (node (lf 936861435992506508) (lf 15235481688) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523735087) (lf 7231970450385677025328) (lf 8523735087) (lf 8523735087))) (node (node (lf 81604190059559036492267526) (lf 102263507648570) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538661720085) (lf 113255738097718) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311307530389) (lf 127552744914956) (lf 119311307530389) (lf 119311307530389)) (lf 17248755897)) (node (node (lf 711652314142883974) (lf 1144039658604183652) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 499765) (lf 954875277631717452) (lf 499765) (lf 499765)) (node (lf 794701) (lf 6493992585651732906004) (lf 794701) (lf 794701)) (lf 3227941)) (node (node (lf 999903581552459926) (lf 98963563118636) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377247941) (lf 1144031961552781398) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071984270166999238) (lf 104465953177656) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3539303))) (node (node (node (lf 188423) (lf 954858787440328750) (lf 188423) (lf 188423)) (node (lf 34637770743823) (lf 95665028546606) (lf 34637770743823) (lf 34637770743823)) (node (lf 122609573945543) (lf 1044959919260631078) (lf 122609573945543) (lf 122609573945543)) (node (lf 958515) (lf 8560172056890246201400) (lf 958515) (lf 958515))) (node (node (lf 1140973581) (lf 1135019265209892940) (lf 1140973581) (lf 1140973581)) (node (lf 6936804533563976614036) (lf 125351037239350) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232641372183) (lf 1153029266142167052) (lf 52232641372183) (lf 52232641372183)) (lf 141304224719037)) (node (node (lf 14564139161) (lf 86867861405726) (lf 14564139161) (lf 14564139161)) (node (lf 4228341791) (lf 8486529206778466173004) (lf 4228341791) (lf 4228341791)) (node (lf 69825498701855) (lf 96767089967126) (lf 69825498701855) (lf 69825498701855)) (lf 3424565)) (node (node (lf 88255274414891845003001860) (lf 963882476215304236) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486430125394151096454) (lf 139646433362010) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909421) (lf 108864402407486) (lf 909421) (lf 909421)) (lf 3252619))) (node (node (node (lf 1253509) (lf 963869285229969460) (lf 1253509) (lf 1253509)) (node (lf 8781442908838841073806) (lf 837768493180338228) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750412365) (lf 1044959920468590648) (lf 53331750412365) (lf 53331750412365)) (lf 1126034062429536434)) (node (node (lf 10134659219) (lf 1026937272199315540) (lf 10134659219) (lf 10134659219)) (node (lf 3825655833) (lf 9371864826031473524794) (lf 3825655833) (lf 3825655833)) (node (lf 972895731106496662) (lf 114358739402766) (lf 972895731106496662) (lf 972895731106496662)) (lf 1153061709118554334)) (node (node (lf 4093861909) (lf 9297996769550045495326) (lf 4093861909) (lf 4093861909)) (node (lf 69823216607263) (lf 1135020364117311566) (lf 69823216607263) (lf 69823216607263)) (node (lf 139652943757470) (lf 103364428267546) (lf 139652943757470) (lf 139652943757470)) (lf 3350935)) (node (node (lf 1035920284480454790) (lf 6443188268) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012103) (lf 1135033558256975974) (lf 15638012103) (lf 15638012103)) (node (lf 1958115) (lf 122059750096976) (lf 1958115) (lf 1958115)) (lf 3539327)))) (node (node (node (node (lf 548875) (lf 95666437472300) (lf 548875) (lf 548875)) (node (lf 15637749925) (lf 927837185984872494) (lf 15637749925) (lf 15637749925)) (node (lf 5167996941) (lf 1022418280818081818) (lf 5167996941) (lf 5167996941)) (node (lf 15906676941) (lf 6936768496512700645414) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624369291) (lf 8926396470) (lf 13624369291) (lf 13624369291)) (node (lf 3959857203) (lf 9371981916323250487348) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 84671790792716) (lf 14430134467) (lf 14430134467)) (lf 8523800631)) (node (node (lf 7822230218758660702340) (lf 139647037456474) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9224218816401005428890) (lf 1144016568389992506) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389402715) (lf 90169885884436) (lf 8389402715) (lf 8389402715)) (lf 3260687)) (node (node (lf 87421577519247) (lf 1134993975838244894) (lf 87421577519247) (lf 87421577519247)) (node (lf 13624713411) (lf 9371981933915436531796) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 17181229094) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3490139))) (node (node (node (lf 1597603) (lf 126452763508780) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 7896134300734210031662) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062963875027648652) (lf 2097379) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16040911023) (lf 7305766433879904206896) (lf 16040911023) (lf 16040911023))) (node (node (lf 96216999387275) (lf 102263507779642) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025196665124454420) (lf 116554675683382) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704738771093) (lf 7231862344203410636812) (lf 134704738771093) (lf 134704738771093)) (lf 140753864687800)) (node (node (lf 963857191810515078) (lf 1144040758115811430) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1024061) (lf 963882477960216652) (lf 1024061) (lf 1024061)) (node (lf 1024085) (lf 7674593213570546450452) (lf 1024085) (lf 1024085)) (lf 3227943)) (node (node (lf 2617548835) (lf 6040240172) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 1035945569556414550) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 122058139484216) (lf 1908841) (lf 1908841)) (lf 3457387))) (node (node (node (lf 1237127) (lf 1026916381478387758) (lf 1237127) (lf 1237127)) (node (lf 91277957943849737030778894) (lf 1035923578652721198) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609573945487) (lf 1022420481317765168) (lf 122609573945487) (lf 122609573945487)) (node (lf 811059) (lf 8191246185913173721150) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 113258758094926) (lf 5435957261) (lf 5435957261)) (node (lf 9002857884217955877012) (lf 139646433230902) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110882003) (lf 81373390077966) (lf 122610110882003) (lf 122610110882003)) (lf 1153060609606975676)) (node (node (lf 3959644179) (lf 783713203023888414) (lf 3959644179) (lf 3959644179)) (node (lf 8523341879) (lf 963883575995449422) (lf 8523341879) (lf 8523341879)) (node (lf 69825364451407) (lf 114359276273686) (lf 69825364451407) (lf 69825364451407)) (lf 3424567)) (node (node (lf 8412526037914533249156) (lf 1144026463994478636) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4899528773) (lf 1144039658134208608) (lf 4899528773) (lf 4899528773)) (node (lf 892971) (lf 17181425726) (lf 892971) (lf 892971)) (lf 3375485))) (node (node (node (lf 1384593) (lf 1035926879268028468) (lf 1384593) (lf 1384593)) (node (lf 1450033) (lf 918833286070501428) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 1022431477910601798) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8389566517)) (node (node (lf 10403111059) (lf 117656670437462) (lf 10403111059) (lf 10403111059)) (node (lf 101716906541208) (lf 954865381624414266) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287348821) (lf 7305658328797149446158) (lf 53332287348821) (lf 53332287348821)) (lf 1148555359906676926)) (node (node (lf 499739) (lf 7896134291938117009438) (lf 499739) (lf 499739)) (node (lf 140200551768223) (lf 1144027563506401358) (lf 140200551768223) (lf 140200551768223)) (node (lf 6510338129) (lf 118757591285786) (lf 6510338129) (lf 6510338129)) (lf 3522881)) (node (node (lf 2751782949) (lf 138546787336236) (lf 2751782949) (lf 2751782949)) (node (lf 14564335817) (lf 15234859020) (lf 14564335817) (lf 14564335817)) (node (lf 1859787) (lf 127557845188696) (lf 1859787) (lf 1859787)) (lf 810734803271188510)))) (node (node (node (node (lf 1204357) (lf 102263507337260) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123428) (lf 1135002771930923054) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724082885) (lf 15235153968) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211047) (lf 8560118003799113007142) (lf 7584211047) (lf 7584211047))) (node (node (lf 81000834017446539126980612) (lf 139647037456438) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 102260621656118) (lf 12148170899) (lf 12148170899)) (node (lf 5704933445) (lf 101164465455116) (lf 5704933445) (lf 5704933445)) (lf 17248985321)) (node (node (lf 47832447049751) (lf 8926396512) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124077) (lf 1135009369001164858) (lf 4094124077) (lf 4094124077)) (node (lf 745557) (lf 103364025614356) (lf 745557) (lf 745557)) (lf 3162391)) (node (node (lf 122606218076303) (lf 927837185984806956) (lf 122606218076303) (lf 122606218076303)) (node (lf 8338874188302428700867) (lf 1026938369496268886) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 107763951239216) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3514795))) (node (node (node (lf 303109) (lf 139646903238700) (lf 303109) (lf 303109)) (node (lf 33538124849165) (lf 954858784554647598) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523106831) (lf 1022418281489170468) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129454063665) (lf 7674737344151785357360) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 113811198697611) (lf 927853682484691020) (lf 113811198697611) (lf 113811198697611)) (node (lf 103915996995749) (lf 117653784674358) (lf 103915996995749) (lf 103915996995749)) (node (lf 1098997070630109332) (lf 6936768482219049484300) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1040507)) (node (node (lf 3825410069) (lf 138546787516423) (lf 3825410069) (lf 3825410069)) (node (lf 12685099188) (lf 112157702963276) (lf 12685099188) (lf 12685099188)) (node (lf 53332690034767) (lf 7969822183543728963604) (lf 53332690034767) (lf 53332690034767)) (lf 3440941)) (node (node (lf 12013838499) (lf 918836583665713196) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 7516979290) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282160193960348811304) (lf 107764756545596) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3441009))) (node (node (node (lf 335889) (lf 1135002772535476270) (lf 335889) (lf 335889)) (node (lf 97318524477583) (lf 9371972905825460846638) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532684431) (lf 1044959919931719728) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007251) (lf 1153043563551637572) (lf 2007251) (lf 2007251))) (node (node (lf 14026940559) (lf 1035941173053407310) (lf 14026940559) (lf 14026940559)) (node (lf 31339772698647) (lf 138546787516470) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 8191029986742780477454) (lf 122610110881943) (lf 122610110881943)) (lf 14093884496544902529118)) (node (node (lf 102815008776331) (lf 9371756724247253647390) (lf 102815008776331) (lf 102815008776331)) (node (lf 34638576148527) (lf 9371909873022863589454) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364418591) (lf 17181098006) (lf 69825364418591) (lf 69825364418591)) (lf 3277113)) (node (node (lf 56628540203047) (lf 963886874261880876) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286981) (lf 138546787516512) (lf 5973286981) (lf 5973286981)) (node (lf 811051) (lf 122058944790596) (lf 811051) (lf 811051)) (lf 3473789))) (node (node (node (lf 1646761) (lf 102263507337270) (lf 1646761) (lf 1646761)) (node (lf 7583703087) (lf 954862083492184116) (lf 7583703087) (lf 7583703087)) (node (lf 114912791199944) (lf 1022439175163199568) (lf 114912791199944) (lf 114912791199944)) (lf 2072821)) (node (node (lf 14161240211) (lf 1144031962157006934) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 963872580879171642) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12691792317210438467608) (lf 7674638246268285353998) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3514795)) (node (node (lf 499725) (lf 9371873817837565493278) (lf 499725) (lf 499725)) (node (lf 139650795946142) (lf 116554675732564) (lf 139650795946142) (lf 139650795946142)) (node (lf 827491) (lf 1153018271965249562) (lf 827491) (lf 827491)) (lf 3260743)) (node (node (lf 3288670245) (lf 138546787385388) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 1044959917515800588) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023323630321834) (lf 17181769832) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 954849991481524254)))) (node (node (node (node (lf 1204359) (lf 113258757996588) (lf 1204359) (lf 1204359)) (node (lf 3959808043) (lf 837765195719196718) (lf 3959808043) (lf 3959808043)) (node (lf 114912724033677) (lf 15235268670) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735143) (lf 7010591507102250238000) (lf 8523735143) (lf 8523735143))) (node (node (lf 112159649513604) (lf 954865384644313146) (lf 112159649513604) (lf 112159649513604)) (node (lf 1482805) (lf 954875276826345526) (lf 1482805) (lf 1482805)) (node (lf 5973385237) (lf 108861046964236) (lf 5973385237) (lf 5973385237)) (lf 16443580601)) (node (node (lf 84023517546408279848181766) (lf 139646903238752) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4094124077) (lf 8486430127586663841868) (lf 4094124077) (lf 4094124077)) (node (lf 6510256205) (lf 118757188632596) (lf 6510256205) (lf 6510256205)) (lf 3359007)) (node (node (lf 122608365592727) (lf 1135002771930857516) (lf 122608365592727) (lf 122608365592727)) (node (lf 97926681115943860034904068) (lf 1026938369496318038) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214782563847118798886) (lf 122057602613296) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359079))) (node (node (node (lf 1351813) (lf 837765197128482862) (lf 1351813) (lf 1351813)) (node (lf 26941189349415) (lf 963865983809404974) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929465414) (lf 1022413883576811558) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488510795824) (lf 7010609525898806263864) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7600842263877932630150) (lf 112159112298572) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916265447573) (lf 6443188278) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 1153018271025725452) (lf 1761367) (lf 1761367)) (lf 2089211)) (node (node (lf 12416393367) (lf 783713199668428830) (lf 12416393367) (lf 12416393367)) (node (lf 16912982196) (lf 1035940071327137868) (lf 16912982196) (lf 16912982196)) (node (lf 69825498701911) (lf 1153035863748902932) (lf 69825498701911) (lf 69825498701911)) (lf 3408175)) (node (node (lf 8338730055520019054755) (lf 1135009369000722476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393151171) (lf 1135032458745249882) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638257833) (lf 122058407919676) (lf 15638257833) (lf 15638257833)) (lf 3359091))) (node (node (node (lf 1253511) (lf 837768495663366196) (lf 1253511) (lf 1253511)) (node (lf 105015105872015) (lf 98962489393204) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297806) (lf 855785090914435128) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056371) (lf 1153043563685855302) (lf 2056371) (lf 2056371))) (node (node (lf 936845489248256140) (lf 1144027564110495822) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93696104730988573316399126) (lf 7822338323837052616762) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 118211661586583) (lf 101164599672846) (lf 118211661586583) (lf 118211661586583)) (lf 115457101795695841518534718)) (node (node (lf 102265185853578) (lf 1035914782559354910) (lf 102265185853578) (lf 102265185853578)) (node (lf 69823216705567) (lf 1144027563506221134) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202699579551) (lf 1153043560464629782) (lf 140202699579551) (lf 140202699579551)) (lf 3440955)) (node (node (lf 127005338443943) (lf 1135023662652096556) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047159881) (lf 9371981942711529554020) (lf 7047159881) (lf 7047159881)) (node (lf 1941731) (lf 122059079008326) (lf 1941731) (lf 1941731)) (lf 3408255))) (node (node (node (lf 9597722763) (lf 117656670355510) (lf 9597722763) (lf 9597722763)) (node (lf 97318457376912) (lf 98962489688116) (lf 97318457376912) (lf 97318457376912)) (node (lf 114912656949392) (lf 140754334498910) (lf 114912656949392) (lf 114912656949392)) (lf 16980549861)) (node (node (lf 3556974613) (lf 125353386082394) (lf 3556974613) (lf 3556974613)) (node (lf 105016045559963) (lf 1035930175722438714) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564384921) (lf 1153030365788028942) (lf 14564384921) (lf 14564384921)) (lf 3211529)) (node (node (lf 52228882915351) (lf 963857188119035934) (lf 52228882915351) (lf 52228882915351)) (node (lf 4094107697) (lf 1026937269984690260) (lf 4094107697) (lf 4094107697)) (node (lf 1859779) (lf 104464611000356) (lf 1859779) (lf 1859779)) (lf 3244369)) (node (node (lf 7046832169) (lf 1135033558256893996) (lf 7046832169) (lf 7046832169)) (node (lf 13758980291) (lf 15234924564) (lf 13758980291) (lf 13758980291)) (node (lf 7584194637) (lf 7231916400593078714404) (lf 7584194637) (lf 7584194637)) (lf 86870344859678))))) (node (node (node (node (node (lf 548869) (lf 1134993976576671774) (lf 548869) (lf 548869)) (node (lf 15637749927) (lf 9297969756748374245422) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 15234973722) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 8191201135623248773156) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476787339) (lf 125353251864630) (lf 11476787339) (lf 11476787339)) (node (lf 11879645328) (lf 1135006070466150452) (lf 11879645328) (lf 11879645328)) (node (lf 14430150867) (lf 7231790286609372577804) (lf 14430150867) (lf 14430150867)) (lf 16443416757)) (node (node (lf 117110136316053) (lf 138547391594586) (lf 117110136316053) (lf 117110136316053)) (node (lf 9224227824150620029098) (lf 1035930175722487866) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825607806998102042) (lf 7674521155976508391444) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3178765)) (node (node (lf 52231030431759) (lf 1144001175227154462) (lf 52231030431759) (lf 52231030431759)) (node (lf 175925887434800) (lf 1026937270790029396) (lf 175925887434800) (lf 175925887434800)) (node (lf 107598678076773038304280612) (lf 104464745218086) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391835))) (node (node (node (lf 1597579) (lf 6040158215) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 918829987938271278) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 15235530846) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449731119) (lf 8191201142220318539824) (lf 7449731119) (lf 7449731119))) (node (node (lf 81605370651179753903570950) (lf 102263641866298) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 64324987297813) (lf 113256140750902) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112149942421) (lf 17181016076) (lf 117112149942421) (lf 117112149942421)) (lf 15638143161)) (node (node (lf 7895918115861830975622) (lf 126452763590758) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389107765) (lf 9298113888429124780108) (lf 8389107765) (lf 8389107765)) (node (lf 1024097) (lf 6789140490831622602772) (lf 1024097) (lf 1024097)) (lf 3260709)) (node (node (lf 999903581552459918) (lf 1135006070465789996) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 7822338331541218279556) (lf 8486529212276024311894) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1071984270166999206) (lf 107764488110136) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3309929))) (node (node (node (lf 319495) (lf 963865986829303854) (lf 319495) (lf 319495)) (node (lf 34637770711055) (lf 1135002771931217966) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967751) (lf 140752723427366) (lf 131405666967751) (lf 131405666967751)) (node (lf 974947) (lf 8191291218610912624696) (lf 974947) (lf 974947))) (node (node (lf 3288473615) (lf 1144026464464650316) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424759972) (lf 126450683084854) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151174) (lf 8191291194421656813580) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141304224653501)) (node (node (lf 1269787) (lf 86868935147550) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 1144026463994773580) (lf 8523341883) (lf 8523341883)) (node (lf 52232909938767) (lf 101165136543766) (lf 52232909938767) (lf 52232909938767)) (lf 3473717)) (node (node (lf 125906229436579) (lf 112156226453548) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466154191170060422) (lf 1144052852273938522) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893027) (lf 114361960628286) (lf 893027) (lf 893027)) (lf 3449251))) (node (node (node (lf 1384581) (lf 98964972716084) (lf 1384581) (lf 1384581)) (node (lf 8781505959783715651726) (lf 837768494254080052) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434573) (lf 1044959920737026108) (lf 62127843434573) (lf 62127843434573)) (lf 2007157)) (node (node (lf 10403094675) (lf 116557158940756) (lf 10403094675) (lf 10403094675)) (node (lf 11511025036863824265240) (lf 927843784262795322) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 999917878962077846) (lf 118756785979406) (lf 999917878962077846) (lf 999917878962077846)) (lf 1153061709118554302)) (node (node (lf 221205) (lf 9371783745845017919518) (lf 221205) (lf 221205)) (node (lf 105015911243935) (lf 1144027563506270286) (lf 105015911243935) (lf 105015911243935)) (node (lf 139652943691934) (lf 104463939911706) (lf 139652943691934) (lf 139652943691934)) (lf 3375425)) (node (node (lf 1035923583082487942) (lf 125351037190188) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027399365) (lf 1144040757645934694) (lf 14027399365) (lf 14027399365)) (node (lf 2056431) (lf 127557308317776) (lf 2056431) (lf 2056431)) (lf 86870478651422)))) (node (node (node (node (lf 286739) (lf 95666571690028) (lf 286739) (lf 286739)) (node (lf 12416589993) (lf 95663551856686) (lf 12416589993) (lf 12416589993)) (node (lf 5436448837) (lf 1044959918455324698) (lf 5436448837) (lf 5436448837)) (node (lf 16980484301) (lf 7010555472807673069606) (lf 16980484301) (lf 16980484301))) (node (node (lf 7453250302387237781643) (lf 9060614198) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959873587) (lf 1144013269855240244) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 90169349013516) (lf 14430134419) (lf 14430134419)) (lf 7986798679)) (node (node (lf 954862087049461892) (lf 125353251864672) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224227823600260169882) (lf 1026922977138868282) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794715) (lf 91269397528596) (lf 794715) (lf 794715)) (lf 3178773)) (node (node (lf 105014032031895) (lf 1144001175227203614) (lf 105014032031895) (lf 105014032031895)) (node (lf 14161584323) (lf 1135023662652325972) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229092) (lf 101166881374256) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3539291))) (node (node (node (lf 7158066364012550996100) (lf 8926396460) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350181) (lf 927837186790375470) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695823) (lf 2097403) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 7674701315354766327856) (lf 17114718415) (lf 17114718415))) (node (node (lf 113810124972175) (lf 102263641997370) (lf 113810124972175) (lf 113810124972175)) (node (lf 103916265447603) (lf 116555749425206) (lf 103916265447603) (lf 103916265447603)) (node (lf 134704470204565) (lf 7674584201973245181964) (lf 134704470204565) (lf 134704470204565)) (lf 134155989614776)) (node (node (lf 1677910037) (lf 1144040758250029158) (lf 1677910037) (lf 1677910037)) (node (lf 4094074925) (lf 112156629221452) (lf 4094074925) (lf 4094074925)) (node (lf 1024077) (lf 7674638249566820237332) (lf 1024077) (lf 1024077)) (lf 3260711)) (node (node (lf 2885984291) (lf 6442893356) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167501956) (lf 1135024762163953750) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129454243941) (lf 127555697705016) (lf 62129454243941) (lf 62129454243941)) (lf 3285391))) (node (node (node (lf 1368199) (lf 1035923580733145134) (lf 1368199) (lf 1368199)) (node (lf 105015240155307) (lf 95665028595758) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405666967695) (lf 1022421580829409328) (lf 131405666967695) (lf 131405666967695)) (node (lf 679987) (lf 8191291221909447508030) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 113258623926350) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424645268) (lf 1144039658134208566) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 7674512145478718750734) (lf 119311441748167) (lf 119311441748167)) (lf 1153060609606910140)) (node (node (lf 6107389979) (lf 783713204097630238) (lf 6107389979) (lf 6107389979)) (node (lf 4228243487) (lf 963883576398102606) (lf 4228243487) (lf 4228243487)) (node (lf 52232909873183) (lf 118757322850326) (lf 52232909873183) (lf 52232909873183)) (lf 3473719)) (node (node (lf 1026919682161262724) (lf 113255738097708) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5436416071) (lf 126451354222688) (lf 5436416071) (lf 5436416071)) (node (lf 909411) (lf 108864805060676) (lf 909411) (lf 909411)) (lf 3391869))) (node (node (node (lf 1646737) (lf 98964972896308) (lf 1646737) (lf 1646737)) (node (lf 3288719405) (lf 918833286473154612) (lf 3288719405) (lf 3288719405)) (node (lf 101553901283135817486237712) (lf 1022439174492110918) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 7852564565)) (node (node (lf 12013723795) (lf 1035945571099918422) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 954865382027067450) (lf 1531963) (lf 1531963)) (node (lf 53332287348809) (lf 7674593210272011567118) (lf 53332287348809) (lf 53332287348809)) (lf 17249067261)) (node (node (lf 4093812749) (lf 927828390697353246) (lf 4093812749) (lf 4093812749)) (node (lf 105015844126878) (lf 963886874932985940) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332690018385) (lf 122056126218266) (lf 53332690018385) (lf 53332690018385)) (lf 3547567)) (node (node (lf 3288670247) (lf 139646433181740) (lf 3288670247) (lf 3288670247)) (node (lf 15638077641) (lf 1022413881831981068) (lf 15638077641) (lf 15638077641)) (node (lf 1859755) (lf 17181638744) (lf 1859755) (lf 1859755)) (lf 918821194328277022)))) (node (node (node (node (lf 1335429) (lf 102263641554988) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1144009971319881774) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 15235219512) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523751535) (lf 8191246172719034187814) (lf 8523751535) (lf 8523751535))) (node (node (lf 112709673787531) (lf 918836587491065914) (lf 112709673787531) (lf 112709673787531)) (node (lf 12550824099) (lf 102261024309302) (lf 12550824099) (lf 12550824099)) (node (lf 5704933397) (lf 103363488743436) (lf 5704933397) (lf 5704933397)) (lf 17248985305)) (node (node (lf 84022336846697872777953286) (lf 9060614240) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 499771) (lf 9372080998813587701818) (lf 499771) (lf 499771)) (node (lf 8389353549) (lf 104463537258516) (lf 8389353549) (lf 8389353549)) (lf 3227927)) (node (node (lf 122608365592731) (lf 954858784151683116) (lf 122608365592731) (lf 122608365592731)) (node (lf 1613893) (lf 117655261102166) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 108863462883376) (lf 1892455) (lf 1892455)) (lf 3391845))) (node (node (node (lf 565253) (lf 139647037456428) (lf 565253) (lf 565253)) (node (lf 90673421238059478307651620) (lf 954858784957300782) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232238784527) (lf 1022425978070679588) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488510992464) (lf 8191246178216592326704) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 113811198828687) (lf 954875280114745420) (lf 113811198828687) (lf 113811198828687)) (node (lf 103915996995733) (lf 117654187327542) (lf 103915996995733) (lf 103915996995733)) (node (lf 9002984002601856041108) (lf 7010555458514021908492) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1007707)) (node (node (lf 5972893717) (lf 139646903238768) (lf 5972893717) (lf 5972893717)) (node (lf 138551150198964) (lf 1135019264605634636) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825498701915) (lf 8560117993903508357140) (lf 69825498701915) (lf 69825498701915)) (lf 3457325)) (node (node (lf 11476983971) (lf 102260621656108) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 138546787385434) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282160193960214593576) (lf 108864268189756) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3457393))) (node (node (node (lf 598033) (lf 1144009971790233646) (lf 598033) (lf 598033)) (node (lf 105015240155279) (lf 1135002771931398190) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781650092566125297862) (lf 140749300326448) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007219) (lf 8191291226307494019142) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 113258624057422) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 139646433361974) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 84671925010446) (lf 119311441649815) (lf 119311441649815)) (lf 14093884496544902529086)) (node (node (lf 837756402512576650) (lf 837756396002263070) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576148511) (lf 113256140849230) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825364353055) (lf 1153018271696814102) (lf 69825364353055) (lf 69825364353055)) (lf 3309881)) (node (node (lf 88858040197222780681601030) (lf 116554273030188) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028805) (lf 139646433362016) (lf 7047028805) (lf 7047028805)) (node (lf 614443) (lf 127556503011396) (lf 614443) (lf 614443)) (lf 3539325))) (node (node (node (lf 7379454317793767374980) (lf 112159112134710) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7583703085) (lf 963869282344288308) (lf 7583703085) (lf 7583703085)) (node (lf 941365585509941392) (lf 140752723771472) (lf 941365585509941392) (lf 941365585509941392)) (lf 2007269)) (node (node (lf 7748434236364146507923) (lf 8926265434) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124557991190806554) (lf 963872581281824826) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12691792317210304249880) (lf 8191147080333092323342) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3547567)) (node (node (lf 1302559) (lf 954849988461625374) (lf 1302559) (lf 1302559)) (node (lf 4228358201) (lf 116555749474388) (lf 4228358201) (lf 4228358201)) (node (lf 843875) (lf 96768029491236) (lf 843875) (lf 843875)) (lf 3342663)) (node (node (lf 3825541157) (lf 139646433230892) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 15234875406) (lf 6107537483) (lf 6107537483)) (node (lf 1941613) (lf 6789149506826970382372) (lf 1941613) (lf 1941613)) (lf 963857190736281630)))) (node (node (node (node (lf 1335431) (lf 116557158711340) (lf 1335431) (lf 1335431)) (node (lf 3959775267) (lf 9297996778346138517550) (lf 3959775267) (lf 3959775267)) (node (lf 130306155323533) (lf 15235317828) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927759) (lf 8560118009296671146032) (lf 7449927759) (lf 7449927759))) (node (node (lf 112159850864772) (lf 963872583764852794) (lf 112159850864772) (lf 112159850864772)) (node (lf 33538930286629) (lf 112156226453558) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972254741) (lf 114358605185036) (lf 48933972254741) (lf 48933972254741)) (lf 16443449529)) (node (node (lf 118207768879251) (lf 139647037456480) (lf 118207768879251) (lf 118207768879251)) (node (lf 68723570860077) (lf 9371873843126332932172) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389402709) (lf 122055723565076) (lf 8389402709) (lf 8389402709)) (lf 3408159)) (node (node (lf 122608365592719) (lf 1144009971319816236) (lf 122608365592719) (lf 122608365592719)) (node (lf 117111747289283) (lf 1035945568885276758) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563297027211302) (lf 127555160834096) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408231))) (node (node (node (lf 1613957) (lf 918829990421299246) (lf 1613957) (lf 1613957)) (node (lf 26941189349391) (lf 963865984212058158) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364581849158054887438) (lf 1022418281623388198) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 974965) (lf 8191201146618365050936) (lf 974965) (lf 974965))) (node (node (lf 7600842271574581174406) (lf 112159246516300) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 101716973625493) (lf 7516930102) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775721031) (lf 7674674273965792755724) (lf 52232775721031) (lf 52232775721031)) (lf 2056379)) (node (node (lf 14563877015) (lf 837756396002181150) (lf 14563877015) (lf 14563877015)) (node (lf 1564735) (lf 112157703012428) (lf 1564735) (lf 1564735)) (node (lf 53332690001951) (lf 1153049057888632852) (lf 53332690001951) (lf 53332690001951)) (lf 3440943)) (node (node (lf 1351717) (lf 1144016568389681196) (lf 1351717) (lf 1351717)) (node (lf 127007486173379) (lf 1144039658134208602) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638241481) (lf 127555966140476) (lf 15638241481) (lf 15638241481)) (lf 3391859))) (node (node (node (lf 1384583) (lf 918833288956182580) (lf 1384583) (lf 1384583)) (node (lf 131404458746023) (lf 1144013269854765108) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125265038) (lf 1022421581366280248) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1859795) (lf 8191327260602071187536) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 116557158760532) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 918836584605384762) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 103363622961166) (lf 122609976533143) (lf 122609976533143)) (lf 141304358887647)) (node (node (lf 102264984453258) (lf 1144001175226859550) (lf 102264984453258) (lf 102264984453258)) (node (lf 34638307647519) (lf 1026933971449806926) (lf 34638307647519) (lf 34638307647519)) (node (lf 140202699514015) (lf 90170288537626) (lf 140202699514015) (lf 140202699514015)) (lf 3473723)) (node (node (lf 127005338427555) (lf 117653784674348) (lf 127005338427555) (lf 127005338427555)) (node (lf 13490512069) (lf 1135032458745348196) (lf 13490512069) (lf 13490512069)) (node (lf 2056429) (lf 127556637229126) (lf 2056429) (lf 2056429)) (lf 3441023))) (node (node (node (lf 10403029131) (lf 117656804573238) (lf 10403029131) (lf 10403029131)) (node (lf 11879694504) (lf 98963563429940) (lf 11879694504) (lf 11879694504)) (node (lf 1728595) (lf 140753059471464) (lf 1728595) (lf 1728595)) (lf 16980549845)) (node (node (lf 5704687637) (lf 126450683035653) (lf 5704687637) (lf 5704687637)) (node (lf 103916399648923) (lf 102262098313274) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368585) (lf 1153035863346249742) (lf 14564368585) (lf 14564368585)) (lf 3227913)) (node (node (lf 34636696870927) (lf 9371909846634584522782) (lf 34636696870927) (lf 34636696870927)) (node (lf 1441185969646010416) (lf 1035944469373648980) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1859747) (lf 17181212708) (lf 1859747) (lf 1859747)) (lf 3342673)) (node (node (lf 7046897705) (lf 1144040757645852716) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 1044959918052671508) (lf 13758980235) (lf 13758980235)) (node (lf 7584194605) (lf 7674638258362913259556) (lf 7584194605) (lf 7584194605)) (lf 1035914784774340638))))) (node (node (node (node (node (lf 155659) (lf 1144001175697211422) (lf 155659) (lf 155659)) (node (lf 11879653541) (lf 9371756733043346669614) (lf 11879653541) (lf 11879653541)) (node (lf 44535388921869) (lf 16845586458) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315497005) (lf 7674728330355460833316) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624270987) (lf 126452763508790) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 1144013269855109172) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 7674512144379207122956) (lf 14295916739) (lf 14295916739)) (lf 8523800679)) (node (node (lf 810731505810817156) (lf 138547525812314) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227824150620029082) (lf 102262098362426) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510305365) (lf 84672327663636) (lf 6510305365) (lf 6510305365)) (lf 3162383)) (node (node (lf 10551960982613777399830) (lf 1026907583170740254) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4765294659) (lf 9371972926716181774420) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 118758396592166) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440987))) (node (node (node (lf 1335443) (lf 8926265388) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 918829989012013102) (lf 12550758539) (lf 12550758539)) (node (lf 1062963875027697804) (lf 16846143582) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114718439) (lf 1153024870511509552) (lf 17114718439) (lf 17114718439))) (node (node (lf 81605370723237347941498886) (lf 1026922978548154426) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93091568025198314593337380) (lf 1135020364117164086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771141) (lf 6493992581253686394892) (lf 134704738771141) (lf 134704738771141)) (lf 140753864818904)) (node (node (lf 963853893275631750) (lf 126452897808486) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 499757) (lf 963882476483821644) (lf 499757) (lf 499757)) (node (lf 8389304397) (lf 7674584206371291693076) (lf 8389304397) (lf 8389304397)) (lf 3309861)) (node (node (lf 999903581552427150) (lf 1144013269854748716) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8412634141899923931268) (lf 1026938370301657174) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1044962122311188646) (lf 114361557975096) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3359083))) (node (node (node (lf 581639) (lf 95666437832750) (lf 581639) (lf 581639)) (node (lf 91277957943850287122169894) (lf 1144009971320176686) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858267791) (lf 1022418282294476848) (lf 114912858267791) (lf 114912858267791)) (node (lf 974931) (lf 7305766440476973973564) (lf 974931) (lf 974931))) (node (node (lf 5435957263) (lf 963883579015348302) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424759956) (lf 7516979254) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 1153035863212032012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1153060609606975724)) (node (node (lf 3959676955) (lf 1134993975837818910) (lf 3959676955) (lf 3959676955)) (node (lf 4228309039) (lf 954876376740692046) (lf 4228309039) (lf 4228309039)) (node (lf 69825364451415) (lf 103364159832086) (lf 69825364451415) (lf 69825364451415)) (lf 3522869)) (node (node (lf 810740302977712260) (lf 112156629106732) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8486466157489772093574) (lf 125351842578528) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1007725) (lf 118760007204926) (lf 1007725) (lf 1007725)) (lf 3187075))) (node (node (node (lf 1646725) (lf 98964972765236) (lf 1646725) (lf 1646725)) (node (lf 8781505959783715618958) (lf 9371783757939645825076) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192783) (lf 1044959921273897028) (lf 62128917192783) (lf 62128917192783)) (lf 8389566565)) (node (node (lf 12013707411) (lf 1135023663256404052) (lf 12013707411) (lf 12013707411)) (node (lf 12416622761) (lf 927843785336537146) (lf 12416622761) (lf 12416622761)) (node (lf 999917328870719638) (lf 122055320911886) (lf 999917328870719638) (lf 999917328870719638)) (lf 1153061709118423230)) (node (node (lf 4093861901) (lf 7600977379558972555294) (lf 4093861901) (lf 4093861901)) (node (lf 140200551866543) (lf 9298194954321929224270) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144036915261587614) (lf 107762474844186) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3408193)) (node (node (lf 1035923583015338118) (lf 126450683035692) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270277) (lf 9372081023002843512934) (lf 14564270277) (lf 14564270277)) (node (lf 1958091) (lf 17181573200) (lf 1958091) (lf 1958091)) (lf 783713205506916382)))) (node (node (node (node (lf 548883) (lf 98964972404780) (lf 548883) (lf 548883)) (node (lf 15637815465) (lf 95663954509870) (lf 15637815465) (lf 15637815465)) (node (lf 5436448781) (lf 15235055652) (lf 5436448781) (lf 5436448781)) (node (lf 138554371768524) (lf 7674638259462424887334) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 1155085) (lf 138547391594550) (lf 1155085) (lf 1155085)) (node (lf 12550840499) (lf 918836583665713206) (lf 12550840499) (lf 12550840499)) (node (lf 963886882651390098) (lf 91268860657676) (lf 963886882651390098) (lf 963886882651390098)) (lf 7986798647)) (node (node (lf 954862087250813060) (lf 126450683084805) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1548349) (lf 9298185936127558189114) (lf 1548349) (lf 1548349)) (node (lf 6107603021) (lf 96766955749396) (lf 6107603021) (lf 6107603021)) (lf 3195157)) (node (node (lf 122606218076311) (lf 9371972897029367824414) (lf 122606218076311) (lf 122606218076311)) (node (lf 14161600707) (lf 1144030862041284692) (lf 14161600707) (lf 14161600707)) (node (lf 8707908163813707907236) (lf 103365904662576) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3318163))) (node (node (node (lf 106501) (lf 9060614188) (lf 106501) (lf 106501)) (node (lf 26941055082509) (lf 927837187193028654) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523139599) (lf 1022408385884373028) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114718383) (lf 1153025970023153712) (lf 17114718383) (lf 17114718383))) (node (node (lf 96217938911371) (lf 1135009369605242938) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740197) (lf 1135023662652096566) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098997070630109380) (lf 8191093036038052151308) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 140753059381432)) (node (node (lf 3825410071) (lf 138546787516421) (lf 3825410071) (lf 3825410071)) (node (lf 68723570810925) (lf 1026932871938129996) (lf 68723570810925) (lf 68723570810925)) (node (lf 1826911) (lf 1153018271562596372) (lf 1826911) (lf 1826911)) (lf 3375405)) (node (node (lf 11208532131) (lf 138546787041324) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 125351037239386) (lf 1630279) (lf 1630279)) (node (lf 62129454243913) (lf 17181376568) (lf 62129454243913) (lf 62129454243913)) (lf 3375473))) (node (node (node (lf 1630343) (lf 95666438012974) (lf 1630343) (lf 1630343)) (node (lf 97318524510351) (lf 1135002771931267118) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 936845486160740400) (lf 113813078204559) (lf 113813078204559)) (node (lf 111830139851395718072385586) (lf 8191291225207982391364) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9731956877) (lf 113258758144078) (lf 9731956877) (lf 9731956877)) (node (lf 34638441930791) (lf 1135033558256894006) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441748119) (lf 82472901722126) (lf 119311441748119) (lf 119311441748119)) (lf 1139548161054703804)) (node (node (lf 50031738740763) (lf 9371729702649489375262) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341871) (lf 8486466157483194499150) (lf 8523341871) (lf 8523341871)) (node (lf 69825364451359) (lf 122055857782806) (lf 69825364451359) (lf 69825364451359)) (lf 3522871)) (node (node (lf 1026919682362613892) (lf 113256140750892) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5973286983) (lf 1135033558256894048) (lf 5973286983) (lf 5973286983)) (node (lf 909387) (lf 114362363281476) (lf 909387) (lf 909387)) (lf 3416479))) (node (node (node (lf 1384601) (lf 1135006071070359604) (lf 1384601) (lf 1384601)) (node (lf 62125695688749) (lf 927840485727911988) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901350691461164236816) (lf 140752723689542) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 7852564533)) (node (node (lf 14161207443) (lf 117656670568534) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665770) (lf 954865383100809274) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103971162662587912732344344) (lf 7010555459613533536270) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 17249059068)) (node (node (lf 172045) (lf 927828391100006430) (lf 172045) (lf 172045)) (node (lf 139650796044462) (lf 963886876006727764) (lf 139650796044462) (lf 139650796044462)) (node (lf 6510288977) (lf 127553684439066) (lf 6510288977) (lf 6510288977)) (lf 3195205)) (node (node (lf 3825541159) (lf 125351037239340) (lf 3825541159) (lf 3825541159)) (node (lf 15638143177) (lf 1022418279878557708) (lf 15638143177) (lf 15638143177)) (node (lf 2056395) (lf 127558247841886) (lf 2056395) (lf 2056395)) (lf 918821194462494750)))) (node (node (node (node (lf 1597573) (lf 112159112134700) (lf 1597573) (lf 1597573)) (node (lf 3154485291) (lf 837765194242801710) (lf 3154485291) (lf 3154485291)) (node (lf 112713566560397) (lf 15235252284) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211023) (lf 8191291208715307974694) (lf 7584211023) (lf 7584211023))) (node (node (lf 79174300680324) (lf 927843786880041018) (lf 79174300680324) (lf 79174300680324)) (node (lf 12550824083) (lf 1135009369000722486) (lf 12550824083) (lf 12550824083)) (node (lf 46734814781461) (lf 104463000387596) (lf 46734814781461) (lf 46734814781461)) (lf 17248985273)) (node (node (lf 84023517438318590189256710) (lf 138547391594592) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8389107771) (lf 927853679867445324) (lf 8389107771) (lf 8389107771)) (node (lf 745549) (lf 107762072190996) (lf 745549) (lf 745549)) (lf 3277079)) (node (node (lf 105014031999119) (lf 95663551791148) (lf 105014031999119) (lf 105014031999119)) (node (lf 55531042086981) (lf 1135024762163773526) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 114361021104176) (lf 57731273252903) (lf 57731273252903)) (lf 3424613))) (node (node (node (lf 1155205) (lf 810743599364210734) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307651596) (lf 954858786031042606) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 43435743043599) (lf 1044959919126413348) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577312605488510992432) (lf 8191291214212866113584) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6420178585566483398790) (lf 112159112249420) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 99517816152213) (lf 117655261069366) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098995421161226388) (lf 7674638245168773726220) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1007675)) (node (node (lf 5973155865) (lf 139647037456496) (lf 5973155865) (lf 5973155865)) (node (lf 138551150198964) (lf 1144026463994593356) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332690034719) (lf 7674728321559367811092) (lf 53332690034719) (lf 53332690034719)) (lf 3522861)) (node (node (lf 12013854883) (lf 102261024309292) (lf 12013854883) (lf 12013854883)) (node (lf 127007486189767) (lf 139646433230938) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257893) (lf 114361826410556) (lf 15638257893) (lf 15638257893)) (lf 3482023))) (node (node (node (lf 79791760605869320014184452) (lf 1144009971924451374) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131404458762415) (lf 1144009971320356910) (lf 131404458762415) (lf 131404458762415)) (node (lf 8191291231262545068174) (lf 140752723509296) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056419) (lf 1153035867104346182) (lf 2056419) (lf 2056419))) (node (node (lf 14026940557) (lf 113258758275150) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407855654) (lf 1144052852273938486) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976631495) (lf 91268994875406) (lf 122609976631495) (lf 122609976631495)) (lf 14093884496544902398014)) (node (node (lf 86871821664394) (lf 86867861487646) (lf 86871821664394) (lf 86871821664394)) (node (lf 69823216705591) (lf 113257214591054) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699579599) (lf 8191246163922941165590) (lf 140202699579599) (lf 140202699579599)) (lf 3359035)) (node (node (lf 96218610196643) (lf 116554675683372) (lf 96218610196643) (lf 96218610196643)) (node (lf 5973352521) (lf 1144052852273938528) (lf 5973352521) (lf 5973352521)) (node (lf 109412288176133264657432618) (lf 114362497499206) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359103))) (node (node (node (lf 1006739467) (lf 113258757996598) (lf 1006739467) (lf 1006739467)) (node (lf 7583703081) (lf 963869282746941492) (lf 7583703081) (lf 7583703081)) (node (lf 114912791199888) (lf 140754334384208) (lf 114912791199888) (lf 114912791199888)) (lf 2007253)) (node (node (lf 1220629) (lf 9060483162) (lf 1220629) (lf 1220629)) (node (lf 105016045559987) (lf 9371909862027747311674) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564384981) (lf 8191210130727875624974) (lf 14564384981) (lf 14564384981)) (lf 3383707)) (node (node (lf 17044242358287) (lf 954849988864278558) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228358193) (lf 1135023662652145748) (lf 4228358193) (lf 4228358193)) (node (lf 1876195) (lf 101166076067876) (lf 1876195) (lf 1876195)) (lf 3457359)) (node (node (lf 7046766629) (lf 1144039658134208556) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 16845488142) (lf 6107553867) (lf 6107553867)) (node (lf 7584194661) (lf 6936768495413189017636) (lf 7584194661) (lf 7584194661)) (lf 86870344810526)))) (node (node (node (node (lf 1597575) (lf 117656804573228) (lf 1597575) (lf 1597575)) (node (lf 11745452195) (lf 9371783754641110941742) (lf 11745452195) (lf 11745452195)) (node (lf 130305886822541) (lf 15235334214) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927727) (lf 1153022671488221232) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171471) (lf 102263507599418) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 112156629106742) (lf 33538930286613) (lf 33538930286613)) (node (lf 5704818709) (lf 118756651761676) (lf 5704818709) (lf 5704818709)) (lf 17248887001)) (node (node (lf 118208171548823) (lf 125353251962980) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107771) (lf 7896161338824648720460) (lf 8389107771) (lf 8389107771)) (node (lf 794709) (lf 127553281785876) (lf 794709) (lf 794709)) (lf 3490079)) (node (node (lf 855771350710796430) (lf 837768490630152236) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125908377182403) (lf 117655261151318) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407277777095) (lf 17181311024) (lf 131407277777095) (lf 131407277777095)) (lf 3424615))) (node (node (node (lf 1105927) (lf 927837189676056622) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 963865985285799982) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609573945547) (lf 1022421580158320678) (lf 122609573945547) (lf 122609573945547)) (node (lf 958563) (lf 7674728341350577111096) (lf 958563) (lf 958563))) (node (node (lf 7600842271574514024582) (lf 1026932874152804428) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 134702591025301) (lf 138546787336246) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232775720983) (lf 8191201122429109239820) (lf 52232775720983) (lf 52232775720983)) (lf 2072701)) (node (node (lf 12416393365) (lf 918821190502809630) (lf 12416393365) (lf 12416393365)) (node (lf 4228341815) (lf 1135019264605683788) (lf 4228341815) (lf 4228341815)) (node (lf 69825498701903) (lf 84672461881366) (lf 69825498701903) (lf 69825498701903)) (lf 3457327)) (node (node (lf 55528894341157) (lf 927853678659469356) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023109831) (lf 126451354222682) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241449) (lf 17181409340) (lf 15638241449) (lf 15638241449)) (lf 3424627))) (node (node (node (lf 1646727) (lf 927840488210939956) (lf 1646727) (lf 1646727)) (node (lf 7010555477762724118670) (lf 7527109350565335220276) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781650092016033906830) (lf 1022424879901212728) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859763) (lf 1153043564356943952) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 116557158809684) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 918836585008037946) (lf 3825655861) (lf 3825655861)) (node (lf 999917878962176198) (lf 104463134605326) (lf 999917878962176198) (lf 999917878962176198)) (lf 141304358756543)) (node (node (lf 837756402512576650) (lf 837756398552432670) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216672815) (lf 1035941170838765646) (lf 69823216672815) (lf 69823216672815)) (node (lf 139652943757518) (lf 96767358402586) (lf 139652943757518) (lf 139652943757518)) (lf 3506491)) (node (node (lf 783718705347707014) (lf 117654187327532) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027399367) (lf 1144039658134306916) (lf 14027399367) (lf 14027399367)) (node (lf 1941707) (lf 17181491270) (lf 1941707) (lf 1941707)) (lf 3473791))) (node (node (node (lf 11476770955) (lf 8926216246) (lf 11476770955) (lf 11476770955)) (node (lf 97318457376912) (lf 1135006070466101300) (lf 97318457376912) (lf 97318457376912)) (node (lf 5839167571) (lf 78074720927756) (lf 5839167571) (lf 5839167571)) (lf 16980549813)) (node (node (lf 83418980840614172431630340) (lf 126452763508826) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916399583387) (lf 1135009369000984634) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564368537) (lf 8191327224318187470862) (lf 14564368537) (lf 14564368537)) (lf 3260681)) (node (node (lf 52228882915343) (lf 86867861782558) (lf 52228882915343) (lf 52228882915343)) (node (lf 1441185969646010416) (lf 116555749523540) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1876069) (lf 96768163708966) (lf 1876069) (lf 1876069)) (lf 3424599)) (node (node (lf 11342766245) (lf 138546787516460) (lf 11342766245) (lf 11342766245)) (node (lf 13893198019) (lf 1022401787874983958) (lf 13893198019) (lf 13893198019)) (node (lf 8389501029) (lf 8191147092427720228900) (lf 8389501029) (lf 8389501029)) (lf 86870344990750))))))
set_option maxRecDepth 524288 in
private def p27841 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x116a726c4fb09c9392e64b816f1a2933de67b8e4d0866392a6e1cdc319be10cc6e24f998032006c0ab47d78aea187c34787d68eaf0d643ab47d783a6166a3abc6230d621f5a37bc6f70ead3e5e32984cf0d553e5633385ff0d831ac43604f9386960d144394f918a3224223a2c7450e6b1edc39a4f8f82c230127c6c039007619e474648ff91fe142c4884f8b9abe343c0b08c909f1339b41c04f8784363cda73bc21b1ced3e166a28cdb02ee3582769cd21194a05846b847d78d823b4c3eb47778f6e1dda7c1c5470da53e0664a81611ac53dfe3ea8e8306fd1a1e35886870d813df626686628e6706fc39947998f321edc3a2437d9eea0df23cbc21906263cda399c66f0ae6180413682170642161411a87970f8a1cca3b5c76b0c9e1db43e04f7b8e7e1d7274cce990c9d1ce63ec87389ef307ac6214f77849e09541864f7588ee1d927b9c4f709bd3dc63db87989edf22dc7b6c50b11753dae28a88dc8e0f01043e3870701491bf63e186fd00ad3da63cb87c50fa13d9e26884d5034d1c4e3e387128f7b1f3c3de864e9ecb10cc7b1c4c1118d1c3e3e4870e9647142c28a851116453d8606f811696a73d8429885330a6a2d4a7b0cf6116ca15145d14f618a8e152c5a64f5f96aa15445c84f5d973214e45ad4b4b8a7614fc5a54b259eba2c9459f850f17012c96283850916493d765da8b350a362dda7adc13d02453d665eb8f57976a151c5d04f55878a117a3a5c7c50e952696191832713493d4e33787bf8f8a1efc3274f518f8e1c1a5c9c7a10eb923ee29a8b9291f323ec47c80749e9f39ec3a446ff80ae1bfc3c04f4d809209a27a5c7090e471f0c3914f4981a601d27a3ce6d06fd056e0a1807482b3056c01081589d23188c3448e9089730bcc3b08504896312c432984b89e8b0e3c1c484ae9e171aec3178f0a8ec31d843b6878c9e871aec31386e48eff1f143bf4f4181b201d279fc76d0ec13cf63a687a18f6e1e8276cc6b706ae3b6279dc26d04911f5e3eb87570dab1acc36a864905dd3ce623b87ca9e6f1adc19f8ed89e6b036423d8f3380e60a12798c5fd1ddd3b762ba8edc8b330ecc2cc4f2f8b5a18da796c32904da0e0a795c3f908413ca61f480749e4f1bfc02b47558f1e1d523e6c483098d1bde37b872e8f57185436945d78f56175a378c6f10f993c9611085f29e4702d422d4f218746108278fc6550cc212ca78ec6bd06ce18bc37547838fb21e0a36cc6b30db13a2635e8e889e370e0c78cc7cd0f9e1d9a78bc68b0dad3c56075812a9e27121c244802c85031af41b486ea84fb0a04035827c83af075c1344f118c461acc345835f0da93c3e20083ff00591a1e3a0861b8d661a1c30d86d48b3b15d42ce4f0d8af218a41df85a89e170d9c37247a9840a07fc2c647a78af215f40f0478b8dee1e9c2eb473b8bae091c3d487cf0e751bce379878a9e131f3c3c24f0787fa0fec0164f058052055a1c8c08b072203cc0164f0384ea18da780c57b0afa00b277fc6890aa21b4a77ec46108b53bee0a8815300593be63e687cf0f613bde73587ae9deb17f476f86370e721f643d74ef38c2a3bc635986d49ddf09d431d4eed8aee19ec304858c9dd706dc0f34ee9816a08841b282649dcf088413247419da61f5a37ac6f50e813b4635982171da13b961bd82d69dc71cf43cfc7c50f3d3b8610d82469dbf085c13782469ce339c42eb4edd8766167276dc0d505053b461a7826d0db63b441234e918d6a086c1ac814d1d221b6a76cc28d05dd3b5e10d828d05e91b4e35986d29dab086c13982469da71f643e5473f8f6e1cfa768c73f0f6e1f7a767c1df0c56078a766c04d03be18ac3ac46ff8f5a1bfa765c38907850b3601d81ff035e072a161c2c30caa0b32073c0e901ce198a764c28f06093b1e01c86770cf2043a762c66109bd376626586629baf375c6ec83cd1bc13b0e07984a1091d375e1e783d71bad3b0601c813f00e93aae2d083e31d553afe0d781c89d7b19e41634ebb8aee15ec1d34eb98c1617026eacc1f079a30826e6cdcd1bba0f2c6ea4dcd87a20f546e64eb78c523ad61fc85f28003002c000849d07313aae0268eaa9d6707ec0fb8d749d6303940834eaf86da18bc1b84ead81ca04fc0834eab83c600ac1e244d789ae198a754c3df088611e2753c04f07c601d26f9cdf30c66379a752cd9b0dbe367a751c5791d431aec3314e9f8cf20b2a04bc037012d1c863e487208eb307fc02681af03c51c763ac87cf0e393a7635c86090cf61b2274dc3ed00e91eee3e586f70eae1eec17785d30c9d17162e285cb0c9e0bbc74cc7bf0f8a1d6a74bc0690a013a562868bbe9d2718c422f44778fb21d5a239c47300da11da733c26d1ccd3a4673e82f29ceb15cc33786011ce93a3e16f83809d1b0a3c1654e8b834609540d0458b8aee162a744c307061219542f086ce9d0f1acc1ad8147063608641794e858fc60e0c741c6f50ed53a061f386a68f2339ac3c841878226061a73fc5770746164a73cc66b0c0a0cbc3604e738d6639e437b87cb1ce61d6437887db0dae1b6431e85c30d8139ce17886431ce539f63ed8e7b8f9e1d6273cc6b30eae1f5c17886490dad39de14582ee9ceb06fc2c34e7385e6172c3604e718f9e1ea2737c6b5029e0bca736c7651cd71f643eb4e698cfa1b3a733c3270705399619380911929398e034806f0509) (q (ReplayFast.packedGroup 6 0x33c04e4cdf82ee337a364c67f06620a3c36485e1061541de39887668ce319c416f828901fa0aa283ac3090bd21b92839c28b06220bc24dcc315064e26e2838c3711ac941be0348282a0db0884186506b9e4e13c2834c6231499419e0799065891e00940ab44f18f0213c2831c6730d4d4186075812495cf2b9c2318ae0a0bf05646b846858d0a198a82ec0690211416e31483bf0b4516160df866f0b0941661b083d2a0ab175417a436386c6415282bc3190f6d415631186d8a05f40bc829d0310d91414633986aaa09f06fc1534fb1851e3ec47644e8f864a3a3a826c2fd0cc5412e7d8830aa0931a0c2c54ffb8cea3fea823c07b00592eae34786911755411609c8122a087074c1234f3d9e7a0b5a820c5750d1e1efa81fc28f060d40f61138308a07716ac2d250398dfa1c2281bc28d05e1286e09e812886bb0d741aa8a1a8e8f1d1c327503587f21582819c20303c940c62ec86e4a05f195437285e9060940b62ea8504a05712142595029873a12ba813c06908f5409614782c6a0470bec0ac50218c160ea280fc3310d9d4076189821905e5406e31885f2a0330bec1b85017851e198a05fcabd0a1a2b1a042c085017d40561129013844e3c4a808c07f012d3f0e2db8fc2a01f0e341d2500d8c4e1b8a805c60506521b02804ce7d0dad401e0118298a00b16ac801c3af0b453fee2db85a30b4e176431587a91ff6077a800c7410d813ffe31585a29ffb06cc0e34ffb835e16327fcc38907813fde3608f3905e13fd631383e107de168a7f9c485095d02ae11180ab04c93fc61d384ae9fdf379c6ef843319d13fb610281de9fd704fc1754fe981ce0ac4083439987321d8c02b4fe79bda377c2608d528743182c1d0858a9fcb08841344fcd8c123f327f1c083016d3f860758fdf8276048a7eece631fb708341754fd984ca099c10f81e29faf04fc0834fd584420c127e9c083017d3f0e3058fc29fa3039c0834fcf8d02162a7e6c67b0b153c863058f209f97020c05c4fc98c5e1b8a7e3c62f0dd13f1630586811f870e8c2c54fc18c1a1b227bbc60d0d8d3d8633986090d8d3d5610381ce9e2f19cc3544ef5841e170276fc0eb02453b5e33986c69da32ab4761c51d158d39de31686e28fb3034405e44578bce115a3e7c38907891f26738879c8f8f06540ab44b98d6e12e2043c049010d1f1600c8f548b8f09bc77a45c58b8e17122ccc68d0b311f0e3118ed08f831af47bb47b78d6e39da3dac0431ec11eb609d82ea8f4b186476f41d7843e075a3cdc3531dad0f4e3598f1680030f4c000479589963b0a3c9c0d505090bce35b82f28b0715cc2c141c38066070a0e0c03303810e6601a8398812700bc04941198086046208bc043022d046e021811a822b010c08a40ff806203fa051c0410145029e02080a6814b010405240a9808202a20eac04503a90e6e01a839a876b011c1da46d78d661b5a2cdc5750b351cc63e787308f1f1f3c3ca47738fb21e6a38dc7d90e351cb63d6872c8e4b1eb4392470b8f5a1c2a3b6c7ad0ee51cae3e1872a8e2b1f0c38a47118f861c423a7c76d0e9d1d1e3b687468e6f1db439b471f8f261c7a2ebc7b70bad1dc63db87b48e871f143a147638ec61dc23bec7630ef91dd63b187748edf1e3c3d247278f1e1c9a394c7c90edd1c0e3e387288c9f1f0432740578e06015a380c70100ad1bee37d80568df31be402b47858a9e0d6c0a782f10c9a1acc17985d50c92174436d87db0f9e1e1428242ef8d6e0bba17ac6b705e90bc635b82f08db71acc36d45058d6a14122c2c5730b09161e2b985869eb7012c7ad4eeb809a3baa766c1ff1d993b3e0268ece9f7f035404b4e698d7239a23d4c5770f513b2e0278eca9dd318c47744f1580963c5277fc6211dfd3b2635e8ec89d7f07fc75f4ead80723ab2755c2051d553ac601c8eb09f7b01f404b41df809a077a0f0c04d03c1078e02681e283cf01340f343c5809e0f121e4c04f07910f0e02783c28783013c1e043c7809e0f1a373c6bb0dcd1b9635d86e48dd31aec37446e38d761b8a375c6bb0dd5079602681e4839300ec0e4430d8d7a0c32365c6b90d95026e01b809a837715f40dd43938af60e4a086c0390219042601c8108820f00e408340bb809202ea05fc049017d16a62bc85a8824b012c09241278096049a095c04b025504a60258128817b012405e40b7809202da05cc0490171026601b8098813b00dc04e410b8072042a091c04b0245043e01c810e8b1b15dc2c645918aee16422d3c5790b4d16962bc85a48b4715e42d141c78076071a0e7c03b039d072e01d81ca839b00ec0e643a7807a0e9a1d2c03d07490eae01e83aa875300f41d443ad807a0eb2182c6bd06090c1e35e830686131af4184430b8d7a0c2a73cc6b11cf1163e2bb858e8b2715dc2c946cf8d721b3a366c6b90d991b2635c86c88d8f1ae43634aff8d622bfa3d3c04d0f4d3aee01e8eba9f772b1c2858abc810f02dc04280870be53ee67dc827304ea266a7dcca5504da27fa7dbc3c50af60e3c3314fb59912340c0b08d3e9f67198c07a8fac9f6317b411382250cc63ebe245848d00593eb62f685eb011a3c027d5c6510d4d3ea6024804d04c52bfe35a86b715fd3e9e30081bf04693e9602784e49f4719dc27b86aa9eab00942008f549f43121425a4f9f89f6138a7cec6a70d52050c1754f9b87f2) (ReplayFast.packedGroup 6 0x46d408451bb81ce04221e6c3cd086211aa830c18f20c10e2e1c583a6a3731ef43ce859ca36f041c8dacec701cd0e660238387073146ce31485a4a36303cc0ae51af85763ab2040c07f010217ca830c4d320c144ae0ff912aa35b10cc05251ab82ee08fc05151a983223f8a857c0e5215d469e33e86caa0c304f4830444d888211342f951a587d611ea8d1c62d0dd51ede18883410f6d46861b581dea33f155c78e46d5868a086436a519d8aae39da8cdc68b06960b7c7a38ef0a3330e341d54b25964a14ac591852d1641114e22784530be5096612782590be5465e0c79060a32b130408b5193827a134c0924e9780da3a5a8c8c48509ee19dc25a40058eda3c9c00283b49d37036474d518f80f2028a8c6c0831e0145268c19148a31718cc6104f79825a037c08a4c2f985e3de461b5189819e01ec05b51878272038c0845185982a305c1bd8c12985f07dc0f88c2ea307006402c8098a30301ec05d4c43a302314c0f68c42a30307ec0f88c3aa2d30f848b4517f8e2e045a8becbfb22f70594602517981ca04328bbc0c31e4d44ce09c9132a2eb160460e51738042041a8b8c65d0af215ec27184e108860f0a8b7c0ad08b545b62bb857d0416072a8b5cc1d093a308a75dc5770af60ea48948eba8edf1dbc38051698af215ec26883c4a2cf06540ac516585a630028a5c03922951d8e09f810e8737015c3b1839a971730140b48bea970f15dc2bc8b87171e16b45c551638fb639ec1785161a28e1ab28a8c34522a1317e619858118bd457e5f5816902de30147028bfaa2bb16b4614515b8b823e728acc3df08bd455e2a8896ea2ab15545a64f5f8da22d4c7af5153982a303c1508bfaa2a30d2c54a514f82922be28a6c21105d5452e072914980fa3c028a3c5770af24516038806f0b81450e0a69072a2830fb489fc0d908f144f633d86cea2770cfc3cb91399eea0e0a89bc5470a6a2bd237fcaf30a762be2277c6ff09dd44d62ec85e104c944ce0718106a2630e241d444db89b6198a897c20303c544b60718139024d44ae0d781c6a25319f47bb42cd83960b3410585a49fdb0a5411283049c4b16a47f685a28b17164c105858a944311a42338a209c0b05047584cbf997e38141178e24a24f1a2c77841cf8412073a892c1950ac91a1624286849dff141437987e11dfd16662ba8598a24718b42ae8280a2431dc4781511fa0163be4781511d9b2e37141bc8da6a237044c6a75119877e137a7c1c6891f05445e23085ab0c693ade2bc8eb6a22b3cfc3f18ef09cff1a0473f51138cf20a3c16251118b5a184c781510f9de21744177510d84ea08d2781c5fd1e05102e20582368e8f3ca414487469d030eb41f48e80a217082c0e75109890e1a9c883c3e9074d44162db86aca20709d41bf5101868a086417750ff8b5609ac31b50138cc24374809830a86c30d840c350fd8226354a878c5ab1de209d487887dea1f70b0425850f986a23a1477850f78a32290287ac28f1d1a0b1409f81088f1f1e3c3d850f39cd63bc22dfc60b084210a42c580d70b7e16f403a50f18ee218da18cc66b06321b02877c3a3096d3ec635e8fb0a1db142c5194e959d2a2f32875c7a30e9e0b6a4edd0eb21da275428589daa1db141c28e89eaa1d7275c4f1851113e543a6239847b01a6117a873c6990cc504760138021023a4232872c12721c703bc0768662a1c301ec06780968e071c0c37c50df8bb2179c212442b8b521702211c42b0bbe108a86ec295044a0c2a75ac3a9074a182c75a47038e261c0c08a81d502ea08e405b50db804e008c0ae50d987da11ea75cc6830b2511761f185a11d723ad41e1445788ae1172868c6270dd528ae1a78341068e2a62049cdf1012643441398e771f9228aa86bc0d908f5435606b8478a1a742ec23d50d1a19e367a837c06f20dd003608a800d03a9433e7e4827ca19708341414f9b8c5a3e6a861c62f06d61ba2850c5d90bce109a515ca2b0a6214e45164a2b947614cc515470588ee1d941c04093a192430c13a827904e639dc23984051be2432c23c80d301ae33a4652807701261c147a880a30a824282866c07300d611e2865c3ed07be0fac26f86530d4d430e7e48e772192430c6cf470780f21c1a864cdf10ad6379a863d081021219e407350c587a21bf2861c0d908f243060398282a17f3a3c78c90bd8bf219ac19286c0a177105420e85f2a17307d40198043025e3c9a85bc5010cee198a253c4a1094e198a078c0f100fa0bf40ae50b581ae106c04e50b381e2198a15bc2b7020d42c60ff81dea15f12a408450ad80d61702855c0e5021142a62238478a14f01f404c50a58112055a851c06908f1428603b80a6817301ec06780b88dab39ac23b86d4a13f1d9c3b28e7b1cd61b5284ec6b70c8a175c3ae87df0da91916322864b21373bc473e82eea13308240e44f2985120a9e16f82a68eeb00f4794400f9e4e015c38b87750232003c1da509786de02d41b85095936e0ca458450938a76151c5d75077a0ee0dfa7b4cf690b05192632482eea12301a404b45b58e021dbc2da508f8c0a19a4360508d9f5e1382845c66109c1422607a802ca10f086c12447cf87ba1f3a5d4c1ab038123ee5d488fb1735421612a80d104f5420e35e828f0cf20c2c2f6866293470c8c19389a2a1030504087507f852e0c2a83ec07d02ad41ee0418156a0f3))) (q (q (ReplayFast.packedGroup 6 0x4a161399284a207402c78c91028b1f182c2c751038652440a771c5751dc53ca6073810c8b0f161c79452a18d6e0a343cb86911d314a7e0a6929d8682086c1795085a10a068294dc33f206d161e3cc8586a513086c1a09288a5331754179529780fa057294ac3a908454a4e0108108a52318c422a5139a166057281dc313203a09d489c47a58c321cfc3b887a520763c0a771c68d0f7d166e1238ee30b354a3e39f8771048e18dc81dc1d120750df610d827306fa0bba720c6270b490e961f383a49a633904698528d84ea0e0a382c705206d4a2e10f81dd03754a260a3928925094a1e22d83f10bad101e203863a9d733ae4943858ca5131d9c73d82f292c700944b1528787d20e924b1c02902bd251e4b18313128d4a161a68382846f0244303823683130d1c1c140a1814215340c452839b36357c0bd8d42a503181c2eb527f99ba351c0c18dba9c83126c24f8e409a672b4c1398a129a6334c424c8d32a4fb340c68e8183199549ee6508c7f0306322293cc3f70a0949de1b382210611105e20b841f0be5023e0479244a0db0d9c836527588c21dc431d527381020262938c20f050534d624f8d34a4df0b74356526d81aa0272935c5d90bce108291bd237061549a61f383a8a3cf479c1855267864e0c8c4d352658c3218da931c5b70b49491e91e924707493c160128f04a4c30d94917477d9abe059c648405780ae1df4235525f8b1a16441ee83890c160e92925cd0f02ca357a52bca57249628028f1c32123c5497606b8fbc8f1f16b45f345858bee16b4888878f0b09496e23084228ee71dcc3d7525981fa343a92bc20f0509295e13a826d14ad49566d483791b31442e31581dd0376442c2d25253811601f42135251a166055a799c06d1e65493e0258049034d493606c8284a49709cc4ce4ec59d8a3d6c2735249852a484c1865247a47a01cc1f481c70b1949162fe8236a487108c213803d1e0d490635a84810f7948fe13480d1050948f62c9858b038d3c8e3188f22a4770d2c893523984420d941865237a4260b1a91ac07d013548ce781878b0f5d0b1e147923301ca3a3484c82c6a4670a3c87a81c900de082408482c68e9b0b5c123873f0e9943fe315826121fe1692918c5ab0c6d48be1108ec8a45b038c092522b8d1639ac23b8ef10ba23cda89bc619226d4886016804f2441437690990dca453185419082752335489e190826d244b085c7d35223862e086c7ca8f391e6d485e18b86c10f9611dc1a2868b1e6e174480046478a9e053c36c86d70ba2173c32384b89e5f09cc79752138046009c0ab520f8c4609cc74286d8995302441968ca8865f0cbc10b826f1cf21cde7d387370fa940068008ef0a0af0c6479c9056a40716b43eb51b98aea46e2869c0d721a516fe33a85be88bb081422e50b78af242da001c0430005412e35e904aa21317bc90b43cb8bf2484a1ccc3cb07311c660978718894312848844fb7809e3eda88ac68b222947c6188920ea3570f6c9014ef98bf23be289bc5f923e11b5618986d480f301e48d546ffa26e1bfa08ec0630239191607190448b9b173432245c78c32171a90cc28d243148863138e24a24f185489351ad818e46b28cac1312329452601b9148a0b3150c82c51f981aa12b28f4c3e323f142be19891e89753050485741eb83d62ea22ccc61d0b31487e10381c89f8719d47e147b5825a1ed23cdc6b70f351e561c68794a43b08343c9513187ba44c28c0c0cf23013fe63068e689d9b0f747fc41af835e3b32765c3dd1d953afe01d8ebea43718c405a8268a22b0d5c88a8ed8a43308641ab82eea42f42cc045815ea42b0c44139920ea3ef0c941398f7f21790a4e14991f6a4274004893521196fe17f44eb520f86820df43db520d9cba2dca2e1c5c30b96426a8eecad316260d4c52a415b841a056a256c20705090afe09f810f057e46ea252c3a523ba0ea208cc0d70139003e3408590800b129425686628007003c00280030e2e0462905c04302621bf2824c1c720920722904c55909c93f2e069844b03263f2a903c5df08b548163188458a40707f409b86fca40303547de51ff8bd217c422f51d98282476408451fd803e0e9a74dc20f1d3547ee04580890be547e62cf84450785475606b91d4a3ef0a4401650b1835e42c280bc6bd202d47d6317836b0dc947ce14882931e1d021e12c80d1010d3be613a900b1df218ea8f8c2730c6d47be32986aaa3db15ec2bc865d09be099e1ef83c284bf099c2f4825e8493186412451eb8ce61b2a89ec609227947a6764867f23cf178436751e18fb639ec81b50219e8617021b0c55306c11e4681084268e3f15ec2bb83a88ae31eac3c8857086c341641b0871f0fc1397628691e09cb32dcc2958bb499ff33fc72e84331cb1479604b8422a3c706fc6fb51e18a32144c5c0471985ca1c6408a51df878246cc1e24e7f8c1639fa8eec60b0b19476e0d581d4a3b3006c009814107d601d28ebc3e100e946b603c91ac89e73c9c3c084f2a3ab106c04c51d38d2a438a859c0f32165474633b84b2a39f008404b51cd87d20ea28e5c38907ba0e928e4c3e70a011d562ab91a28e331d5438c51c780ee030c05251c5a1c604928e1c3e10781470607581269013038c09348079012201c03a46e98c5a1ba2862c047218946fe009801b00e906ce0d98298a37b004400c8074a36b) (ReplayFast.packedGroup 6 0x12f42608d5a8e9f013c8eb46f58c4a0a3419f869103a618743ce87a31cf61bd43a78f871dca3b829cac3f9073a4c6a875d0eb0b39091e30f8246a64f1a2499353499a9e1b7c6a9505583a21e8430e42f58a8e120c993905505ea1f6c2e886daa623120c93c468d87be0f1230ec68d0c390b5e34782d68497092c22f52bf880202c422f5299868a151c3448483062a05342829327253143ce2b993109db31adc36087d30f964afc76c47b78f6e4d2493247e186ae449a3c6c5f90d810d4e37987e10f1a3cfc1a28648848f0d4c7c381d31ef6091a796c20b0391089614a822506193b760408fbe8c7b188c796822b0eca18f4879473b842e09b439d45cf9cd61e0c24185470b9e3e0a30ec61d1db94e4e23e8504a0ff04348bc907ea7230d2485f4e8f86923a3a8fbc34723ed4e3e03e802ca71b188c1a786daa71719e401d8039059145be238916e9ebb2d4c7ae493b84ea24ea58dc4691635497e31392d324be169278cc64d0a0908ae8058f191e5906b60f9822b035a0702114c1b104514e261a38e66a70f17c421053859c62160470053838a822d6a9c0ce83258d448689087dea6ff0d2c1e943638a860d8a954c2171ce1192636c86d70ba21922227c5f1089e09a276cc21b25511d4e29b8d6c8e4b1c943a94e998d660a3474c8ed8a6fb185436c537b84e60c5c1a08f1b1f294de623392cc892b1a2c24a40a1869a0282944c31525114dde3e98771226d1dbe33b86aa8b671dbc2d953758dda46729b9c62d08a94dc622a936f87c20f129b6c4f70ac14dae041815ea1f3185413a832721f14da6333900aa6cf15749b2c6ed1ced4d8e2ae8e76a6c314ec3d5c6890f552c161a7920e95f72bec582535f87ca43a257dc50d15f54d7624284f709c11cae16f91f68e2b115422c80b50ac5003638a872b00194d6e03b80a2a6b30d244a95357852e0c329aac09b013a48d4936802100d2041c9255353840209a29a8cc9302de34423e4c7c90fad4d3e04d9235044e0c2a9a6c02100d2041a80dc221203543ee73f83a321f54d2e2d58eeca6931dc43ae52aba5561e5a9a3c4830b89191e776912b0b490d6e1ad8646a61b197c9864237864e08da924c225249101e60628078823b016c08e4703808a1c0a9a2cd1d02de328216bc28d05ae3e1a33fc67f1eed3abe3718eaf0dcd497e858925e836b06d40f3494d86a625329a1c60925954d0605a8e92a67f438c091533d9cf64cee10d82eea6470c54991533987120e9a82ace7b1e12415299bc4690bf618ea99ac6150c69415682a8504a667179c21453318cfe1b2a997c14713014cb60b98c969633119c2348b1894d311a4534532b86de0692994c3e7096d1e161ca84b68c8f1e1473e8646a64f3cfc3f1875f0de6120c2a386db0b9f173c28253258be2098a991c14d206d34e630d8e948b8708649914495851a0d5c2e14493892a124c69c53238c2a44522e3c1d30b8d4c860a6897ea63f03b409543cb8c2a0f2a18ec28d06394c760c9907a85970a3c16580e521e94c6e1dd8392a63318543108b60a1ff012c024819ea11f086488a42d783a61d6c3a582d6a00b0fcc31a900508753ce6871812a9727087c87f479b8f362e4c3eb431d84320c748478f3905dd4a061f992809f6319fc1988fb0a13718c496b5009a3f60572743c3590c46086c84d455386b63a1c2a990088b3316645e753178c4a0fcc3c552a987ee4aa298ac6e50dce4c4e31685608eaf0c7410c86050ead25ee2a3897aa11f0c7484753118bee175a987c07d02bd4c3632885771d7e0b12985d30b14d939ce1a28e72a6172a0c2328a6ea6131b543974d31807a00e469853078566198a821c21704da410a8abc27522ad4c16735872ea60700ec01c82caa60308a42f9522d827248b297fc3bf0c523892887c34f221d4bf619392fc8e7715d430f81d30e754bf619589f2a5f702d412f52f58aa62e42974c67f0d8d485e97089f122af09b45264a63a5ea298c1928b08a12b4ba484a51559cfa4a6a2e9c6b30ba5170e2e19216a21f188c7785077a0ee154c8ab5077a2aa25ea327c321244e09b483b45d38b9a193c3df8f3f0fba443a2e6c5d30b99092e04f824aa5f30d3c50c52f1a5e24be42aa854f16a94be65db854d16c94bde0d381a3010602ea97ac31706222a12979c32b150a0c844f952f1931a25fc2a5896ea5df18141949000a5db0d14975c34114a14ba618b831313e53c9635d862f1e49430603690c0a5cf051c6b852e586860bba971c3f908494b8613a827313314b7e0a38d62a5bb067c36f81a0a5b70dac96cc55d23454b2619892c8a5af47ec89c52d582da322a91bc331227a19fc19890af051e1b3c1b485e1246d3f561b38fd4a5a7189c2d1526584e64992968c3e707594b3e31792cea59b09cc96652cf8ab64b0a966c6190c754b2e01e803b0b254b261b3922ea58f0d241c052c58c5e4b0e1b586eaa583016401647bb8aea18741fb85d6846f085c13682368b8b0c5c358833f051a1a442e287bb0d814afe23b864aa57b051c94d464b8ba6192c17752bb8b5649ba87fc1dd21fd0c26186830925730a3c19d52b795820d1c52352b58cea48f2959c6530d594ac616f9102a55f27dc2d689fca55b195435652ab9e72402a954c6250bad4a9e026804f0b5107560ea872d8e5a1c5a4a2c94504da2532952c9e904da290a951c28f20d9)) (q (ReplayFast.packedGroup 6 0x304a0e6c1cd0b0608ac1a38856839b22442c1822b093a197c0e68a8d14ce24b49ac41cd8afa15dc0e68891136217b432f822b067a0c342c1849d0692263c6198835129220cc9d9498f8aee248c496898e9363160c24e8577162230cc4de48938b0608ac19e849d0bda197c2bb857d060a2c444de8347143e224c0e68c3314cd224e2f185ed0cbe194498682c5276a0982448c22b067e160a3e0c99d0f820ce22c1c89112a62ac444893b5136208ac19e85e30bda2ffc2c18a1504d2224c2bb8acd093a197c3288c37037e297416490e1133a2fcc0b48c0c956315e4568857718762b32448cc13093a08ac1bc8c148b072244449822b067a17b432f8a2b069a0c349d9895c845730ac1158577159a2b5456b8c3f0b5631741878f950fa63dc433385ff0b060e5432e86510a561a7c2578ab095ab317461f8a89045615dc56685e30bda15f44d88f2d12a62b546268c31037e2974198836f04c643847c74ad5845626c413a8ad498bb08ac2ed86510d9e302c56b4c3f8af208ac5688577159a30a461dc5ad15a9302e2928aca98131274601c5770af219449d886a897ff15e42be820103c524b6496804d0bc617b41b28f4d12592fbe33392aa97cf43845f7422b84561bbc615492d8cbe24b25edd1750d592a369c5887095173014529cc0102ee2fd2503c5ed0bc63ea432e865f0af215f42bd87590582098c1308371015e065c0c89088933b00e42be857b010603940164857933a15dc529849d0afa07346198a0684572f6c115833115160dbc52b885695172f6c1158331093a197c2bb85790afa19444fb8a8b03c61d64544807305921ab48ba8c2918264f2c9e493ae93ef0cc4187849d0cbe19449da82c912a609ac24e85770ca21ab48ba8a8d22764f2c4fb4a8d8aee4f2c5884a8b893a178c2f6826104c60dc48708191032e2fac0b48be6934f176c32886c6845708ac24e8c1492a74eec92b422b98362f6c115857912a60b7c54549538aee0b7c50389a705f60d944a98c0502922a02544c5790afa08140f149a794ce269c54487970eba2a343b8911097b7305c5ed926697cf30245ff82d318152f7e02e81c897b7197c328849d058a4ed48c249fd98ba30fc1698c02925730548b28c10845715e42be823903ce08ac1b78c3f03a627f4136885784fa3132115c85717be197c2f6830b276a24ac0e985790aee2f6c24e89fd18662a2c1988be70cce08aa619c2df037e30ca495c2390af215f40f38c1090af15e42be823903ce304411c857910ae074c4958c6897bf30ec5ef4c69a7660dcc60d4c3b982615e40e9826d13f92f7e2bc857d0472079c61d823914ad1e3e27b90808b0f01c403982ea893b319424e93c30cba15dc2bd86510f1e161c1ee91311d760e9c7fc8c690d46303c61484b317be31149578275041a304a634c577226215ec1ee8c6897cb2f2c2d68bd48b0f1e3c5fe93c317ca2fa424e871f0aee15ec1d38ff9061e0e542bc8ad117b627f43008c6f151619bc0df858698df127438f85770af631a61d38ff91d76197432882bb0d4612ca5f2c49d17fa4f0c2bc806d00e60f941428be923162f925f4cc69183d1e3e9e18c6f17d21bbc3c78c7c98df127463783e727722ff49e1865f0cae15e432886ef09ee3edc5c3852517a131be9e186ef1f5531a660885971851319e0ca8268970f2e1c63e4c65841215f42bb81c8988b04fc6804bfd8af215f48974b87988a165c637492da76648e242bc893125a074c42b449d8afa15dc84c849c8f1f15dc2bc878e94030834926449d98562ff4615849d14021a8c5c392af064e305c5c7916b17f52ff632e86510d4612ba5c7c2bb0ec528069e18c28893b30ac9e185770d46280463493cd171e30dc6338c7917be127417382e917fa340463253cd98562f543518c690a3e2e1a634c65d0ca212ba61ccc7d18d2160461c53cb97c230a29e4c27513ed4ece0a893b2a78f039483d53b382a63c025efcbdf27662a329e2c1950615253e50a8349129d3bee2f6865f0afa15ec42a8a1510ae0cfc50f8efb06194f0e3508c2aa7830354960d1bd012d31961938c649f1f2fac609822f181d31862be857b00c24b02623cf8f17f509ee032806104f52fbe6238c33045e2fba61ecc3d0b2e31829dfc41b074d4ef62bc857b09aa0f128bac4a927713dfe7bf8f9497c345d4607478f8f1e2f828c9c3ef085506660cc9192a77715dc2bc90ad80da42b2957c5770af24aba9dcc3e70e3d4ede2988bbc98af18cc62b53b58aee15f490f518b9852462c60953b3837e28029d8c6ab07de3bd28c6c0eb23194ebe2bb8bdf0cbe19446078581183a1c7c25482c922a62a329d6c6ab27570fbc2e053a987d611e29d3cd7102d232929d1d3a31a413d261f58f48a74b149472e851f16ed35f66be8ca5045e367a9d1c16f19494e861a782731c5d4e7e19d8306a73b1a746ec52078bb2481a9cdc26d04ea213a9ccc50d13a94e5e27b86a6a3af475c6c44d0185760baa67eccfd0872395a452ce5f1cb610cc68048a18c5a0fe422f489b914a226c28388a0a553189c9534f778ce63dda92fc3e107d61152907cf230d1a4d028ebcdef0b2e376a79dc323241d32f630292a8996332c465e820303bd3b96772853b0a8e2eca772cb9f0a6a2e52770c2171e7518f61a7863c9ab7012c02784e68f47235c46a802c8f3b19d42db925e897b) (ReplayFast.packedGroup 6 0x176c2be917518460f64610842707ae033c03d802d01ba038c080810318021dd48b6813103d20844102820f181e30546088c1300660b4c0d580cd0e0504e609c81f687b31c444de8bea83ef30a426e8c0f03ee00cc024803d0af215f461083d909ea45d4611870f1826462c50380cd08de1c8c9058c0101c63c0403d8f8f225e30444a481ea88df03343bd9175184615bc2378405081e41e45f5470f89ea45d432886ad09ea01242bd857d007a308438780cb17d601ec01680e3180245d4611856f0eb2034432e8579041a3b041ee8c1f17d2138c2608b9c8e1f13746078759182206ac06884f522ea308c3e08c2918420f640fb8033009200f42be857b133a2fac03d802d01ba038c60081310e060b541698c1b182a095486544f589ea13ba2d9cc4717d513d65fd84f5026604d460a86a3184513d6024857b0afa00f403d802d17f6308427a80cd182616cc8c6917a8b67197432f920101e913d661484dd181e07dc0198c2107b216cc79387810df61c3c024857b0afa00f403d802d01ba2fec27a93b9092203fc351915289eb2fec1ec8c230ade126c27a45b38cba15dc32880470086307c60083dd22624ef425944dd985201242f585db0272319460a81fd13ee2fec9da84dd006204cc21380cf140e308c9dc83e71842304c066918b18520f6401e857909ee13fc3e78075183e07fc0238be90b65281e32884e90d5927de632865117b504e64fb917502722fea4fbc3e50e3e1c445f5865d0ca212cc4dec7c1133b05a46024779885a14fc97847078ca21ab226ec65d0aee15ec32883ab074e0f9c259446b8dbe1592001c09f183a178c2f58003180a2e2c3888c21018e05945fd9175184615bc1eb899d080a137422c8c1f086611ac3bc8f51235a05245aa44dd818e027c2f185eb0af23b2c3e7842d08b611ac26e877914a61c1a4cec5770af60e9c036809c931f31f462b8c749123143444847a78f4e2d5428c8b628f4f14942868b588e2315dc2bd83e5277d13c628c8a2c88db2d2c7af40a7933a31cc2198c6c8007029c001809f183a178c2f58c2517f604e422d8c21086a15e47658bfb02723084612816f0ad611b45f5441b8096106a236c65d140e233c273841b81d61e9a09cc5770af60f941d3841b0271029e0018c1d0aee15ec05383e5074e106c27741cb8aee15e477a40a78006010460e85eb0aee176c2bd8bfb1842031c05383e7277245a483083a70922375460f8c01080a109c9298433025a037c7df8c1303961dec236918b0d3e30aa0e5c0310aee15f438886fd01fe07a40f9829b0396303a053c003013e30742f185eb0cba15dc32880a708b212cc89840a79842308c00180a7183a19742bc86511d96307c21984f10f4e03ac2718c0109822d3c4c78be917fa1ab24c7c65d0aee15ec32884b3239913c600184ef97f604e60b78bea8007307401e85770bb615ec328917501ca04e400180a71e02452c9298beb074e05cc1f48c17235e1ab2053cc211846027c2f185eb0096013c4c78c0108b23d9460f40778c8a138a001c0e509de45d42bb85790af60f941d3841b00063b2c61284910082197403b8c2317d6307c25d84e3005e030c0b983cf2266305c16091af181e30540fa813720d501de6118beb183e030c0b98c17214646bc60a8137079e124475891970582300460784c1217213c2001c5770af60f941d3841b22ea10b46128443137a19446118beb183e00bc03b80c302e6305c8d79161235e305409b83cf008215e42be8eb1232e0b046008c0f098207d437e80030e120b4c0538c110472079a4dec0e50cba138c2ac904489df1c7c0388108827314bc0728c1d0bc617ac32e8139229601f40278f991ab647540ae8455133a0a0446388cb0a8e073209ccc1d137a45d42bc81391d9627dc21c8c1e82730f9438f84910aee15ec1d3852f22ea010404f803d0bc617ac32e85ed0af2117c238804f0f9e12ec2708139226601d40f48c2317d615a401780c302e6305c8d782c1182a04dc27783db18523a6c5448c131f1e098c608823f133127de29791ed13ee281e29785790afa2d347af8b5f16aa15240e6896f258a28bc0f38aa503a630424fbc569184526f629785eb183a45d404f85e30bb615e422d84271d9626744d885690ad631c24d8cb170a2e2d524cec435087231aa4c7c65d0096013c27149658092411a4a7c519129d254e9498096929f143428b8b3e8333038c0cc4949853644ca449c5230a4a2cd2448cb910a4a2e5a3e0c04913391a362bc857b0d191e9e2be857b006e4e3a3acc20104a61e9a392d20b0e11160e1a58a1083830b9439281c0893b09a45ff826484c30d2c504422b8092013413441cd8456160c3ac8261039a127419f8a67162a0c9416f833718b11d66115833d04c207342f6865f06760c12130c58304560d1c130822b067a3bec4a74261839a08ac19e85e30bda15e43e0875904c21bbc60447c1893a197c32882c9058a0734115833d0bc617b43e0804d17fe09944ce8857861a0ce23e0c49d0cbe194416482c5039a08ac19e85e30bda098413480490f8120d61a4833f12c907362c1822b067a127432f85770af2224444981cd27160cc457d8b11137a0d241a38965143e20d442b93b5140d215e2f6857910ae2ffc4a9921b18c630f47658c5e90af178c2f68be704c920d64488893039a08ac2c1837913ee)))) (q (q (q (ReplayFast.packedGroup 6 0x1acc0318039007a019417588110d160d2c14482df1de634c43ee869f09261efa1cbc6730e8e125c3fb82a70922018c0308037007a019403382eb0d5a140482d8479084620b44088817104e0b7c1cb84691c7d1d1e3fb857f054e019403385c10e8e147c4884747892e203c24b87f7054e018c01c803d00ca0bac41688110b5a0b7c69a8e42892f21e419087f7037e2214153866d0ae6057c3598063007200ec01e806505d6222c34582df0e8e349424b8e02910b0a9c0308039007600f40328275050a37ec24f8d2290f30a9c432c8650a0e219a3fbc2a702be00ec01e87f710d2168433a859110de21b42d5880f0cd2185488f47f78fee20a4153803b007a168433a85930c16205c29388308fef057c3fb88790b4224c4914888e90f3018c033806500c223e41538507121921d60af803b007a168433a8591126216ac38847f7807600f473c87d30ee221d433a85930c161fda43ac15f123e48a444247f78d7e0a9c0af803b007a183c33a85910a4e16ac46087118c2a3c0a153c06300c2019403382a70e2221d43fb85a111f2237445f8509121921d601d88850eb239fc43a851510fd1fde38882a70fee24c443c88998a4a243243dc26b1dd121e601d8e7f1182207628a89008fef2074418806300c2019403387f7121a142c47c481d82be207491d815f0fc63a0c1a58329251920762fe86150d1600ec01e8921001e0d2c87847f7807639fc40b851510451c46153815f007600f443c88e30cea23942c885ab103a18547818ef724750a9e43d82a70e22220c43f850910ea2374285888e8e2300f401c91910e22057c3458a670fee1f6c369861512251fde01e80390cee12dc330847d02be1a2c2b986b30fee245c3338f950f7a0c3c144930310cd1fde47a88dd0a2e22ea388c15f0d1619dc35987110fb622643fb88dd0a1a148c45b48998ae600e401e86671f2a142c18784b708fa19843de930305122192388c15f007a00e48c88a6711dd0a9e0af8879054e1c4447742a790f221ec3ee87db0e8639ec40e82a726d2239a153c797113206fc144866f06420a9a477d37f02bd21ee52e815f10f61a2c01e803923221f2c73588ef0c2a299c36948ef82be1a2c3e58e6b11de244c29d8a8894cf299c475853511d12a261a586d694cf14ec2a388f490f700f401c91910f9639ac0af887b111618547c1887e94bb1f2c735815f10f21a2c472834b1de5226643088991f1a2184198889892130994767825e91bb018401b803d00ce2a220afc8dd02be24240308037007a019c52e88c514ce24e4544c60d08461e2e3c5842894cf23740af850b1235297646e815f1212142448d4a538ae63d4a3f6c2311bfd057e317815f06d647d496d92c50dda1fb4464c9170fef143448247ed80c2019c23c87ed11ea2324480846714a621943fb887f113e0cfc6e24a5388ce185c3358ef910451fee2fa85ff0bf24b2c48f47f784420184032828f24720a140c982648fdb01840338479006e00f428a84231ed9057e0af87f70ff6142c40186ed225214243f64a2d82fe05dc6a74a0999ce05ec66749499aee0a8c6d0489d807200f433c889d2715057e0af8677007a00e40ba80130022055c836889d8cc212da0afc89d0dda057c45188af0a16227a0afc89d02ea00f401c9191002600440af8965068625240a785371aca1b7c6b649498026018c0ba812511d221fc08989490dbe35224decd6519be35224b2c06302ea004c0928039006e259244ec62f1f921b9419e889c92cb220c4b288ea913b018c0ba8013007a00e48c88125140e26f444e90fd10e5281e03181750026049447490fd10fd26f629789bd140e209c2848816940f44a4413850b106126f60a78313043226f48948013002205d40af8039006e0ce44fbcf811a2526f633b803d007212dc23e84b907ea143445d49498a7a446a46fc6ed01c123764a488df0a1a23724cec6ed1ae125960898fb49293144c28f88f492571984186478b87f211e23c0c3311f190bd617a87168eeb229c2d088ae8eb322142d0888e8e5b17fc30288288e4715cc3c5872f1f4d1c4646e853511bd1c3e1e184e68cf7182c33d470387f2483a33dc6752595168633d93428aab013402485f10bce09a227ac4f50a9e155446544f58fe2152c3fc44dd840a0f8c2d085c087bb0f7499c446f82a20a5c91c43d987be42a217ac02f008245da133c06b00de45cc04b41f78d721af419b4117894612ac33141158aae4462028c051180103869d28e5d1cb1014e28c8bae80a3045c0608fbd022e014402980c10aee15f460280e103ee07545fa8a53018a304c90f8c0f243a09f414282390402304449581150e5a476a0fbc1170182473a0eac0370afa15ec4b2411797d6045c0648c12822f045c50081f6822f07dc08b81d50e0d040632e810109c507de0fb8bea83ab2fac0ea81f7819630820eac3eb17d6032406180c117ea304c0ea844b08f107560ea81170eb22fa46148c1f1802000c1ca865d0aee15e461284e709862e949da8be082030f7c8b8405580a2015408041d5888e06aa0e5c68b051a0bd20d5c5790af6099a08bc3ed0395040608081168273075408a41018e2e1db41da40dd8aee15f4621921f185d033632e86510965000e60e8c2b00062fd406685770af604e48e6865d0ca21a7c25940cd8aee15ec09c83e9074e4734024803d0bd6) (ReplayFast.packedGroup 6 0x18642d0886f0bf21ac415388710072004400b803d00ce02ec42f886708f2119c9668cf31c72313c3d8851d10c2464443183c10a7238cc71b84370dbe39c41218e2c8eaf0a9c43887570fd600440af8061016e21b441b827300ca0a0c031801319b23a940c181231a851d5e0af88370fd60d34030886d04e601941418d908d0f119c1d98e568b43057c03080650506057c3ab939b0d0e168401b803b1c4e32ec1198e008eaf20b42d0803702be202c343803904e6389c697816d19751a1e37686008b43180434386ed0b411a1e343815f04f60cc400980111076204c136815d0eb1168634383310c02057c00a801700ce1684313900d1e861d5c71245a18f02168403280670b811e06343815f0cf20c3c30087810d520b74407888b109e249416bc33f05ad203e18786010f02057c13d87f7101e00dc01d8d7c901f057c4058811048e20aa3c0c15f002a01943bac1df1c811d5e1b693630ab60f02123c21b048d1a1e30086b902be005433986ed0d0e1dd43c085790c4e40347a182fb05ee38943ab84d7140e14344b247818ce6180437685a100ca019c8ad47758c021bb433985a100ca019c1b48f4322b51d6601c80371f151d5e0af806100ca0a0c3f387ff04e6367a391c66f209d1a1e30086ed0ce616840af806500ce3e74343836d20411a1e30086ed0ce6019403182eb0d563e7400a80130532168403393630b82180437686730d72057c00a801700ce15e4313900d1c4a37641e04601854e057c42a8039006e20cc13d826d0b9b343c0b78c908813427c1c142a788120bb42c7860104e60d3c0af806100ca0a0c34385a10c460a9c368803b007a0dbc6fc8e290b9a1ebc39188290eae1d62391c5f70b0249922e6c4090b1e188c73586d50b9910262c7860104e60d3c0af806100ca0a0c3438623054e1b4401d803d08121e043ba881306de21cc6fc8e291e22160489044098812163c30082730c46203c191919b1021102619386010bfa163c10b827302be018403282830d0e188c3598037007600f43918df71966388c6248817037e160491983f1081221743068428902f1a1c30085a1054e21a491487588e47163c3008273069e057c030806505060a9c40e8723102e1dd240ec58f0c0209cc1a7815f00c20194141885b102f00e401b8e4b05f6492a391c6010b1e09cc1a792270e6a1da41c1460182be018403282830d0e16842c786230d6600dc01d803d123e205c455878110da20b419082170c021ccc0df939b270a329c6fd8df70e461b1420483f10852230240bc58f0c4620b444587578626423a343c75702be018401d8065102e0a0c3438e00902f0a9c49887f784e6163a3abc2a71262163c1398687054e1fdc437875710611fde01b815f00c201941418cbb007234bc2c782a712624e84368803b0cf20dbc74682fb02c235ca3abc687054e24c42c786230d66057c0308037007a019410b85fd037e09fc4908e311976315433a873710ca1ec446184091ce11cde01d803d259616442fa92308d0f1b44377466584da0d3c742910e8ba70534423458f82be212428688468a4f00ec01e858e854f174c2938665054e1cdc343881104e61d5a332c6650cd2199c43288e28d0f0a9c39b826f042e149c2fc8615006e00f43ab834f20160ca477c86870fa6118444390df251d1d5e29382a70bf2185401b803d1e221f7c3b8925b0c751cde15385d30c2a057c4218839101619a4345834b25dd17360af85cd1015149e39b85d30a4e3daa39bc5d30a5622d22e9c5d30a2a148447a45d39ede00e401e85d32322299a2e9c03d006e108c23082a70bf200e48c88737266a16ac2e94737854e1ebc73587ab11d6142c47445d3807a00e403082a7006e019c211847907f210a42ec803b1cfe174c44c85ad11fe168c7548caf02de34a22e9c2a70d7e1b4403088990b5a160447f85a31d5200f43778e52854f207415345cd9e222042153c82d0a56057c01c803b0b9a19e4472884f118239fc48f86670eae22ac746828f061e4e2c136834f054d1736295815f0076239442788c110da085c73f83251cf209b439b891e8927247c33d88c0872f1f7c3b89334854f0b747bf415f8fee0e5c153815f092619b433487590b9a174c3ba8781051e24c49c582dd10f1174e1cb85cd02be1d641a5908f245618543d78875123d173618783131f1a1dd2249c7f7072e057c2e6828f1f260c9c3fb85cd050e0e5c14788170b420a9c0af85d309261a2c8478ef1114e1f6c2b99241113d174e1cb815f0c2a208c2e9888a90470a3c45545d382be1a2c30a8287054e208c2e94817902e057c44788af0626423c30a89308b9b057c3fb839727160b7433c9303061e205c24988790b9a24c243cc34b04ea3d1c91d4865807600f430585928b9b0e5c33c9303061e124c3c0815f069621e42e6886490f30a9c44f8507114521960af868b054e08648478e990c2a208e24089008927124c1534817902e0ca40af887f06960f2c48048178a220a9a3fbc2a70fee20c428888228fef0e5c3c088131022208c14682a70b4220a4336815f06961a2c24083150ba5125e7a386d8872f125c1cb815f101e20b485e87cb1cd648ec40847478c2a18da1cbc2a710ca1fdc1cb8931111e0a9c336857302be1a2c1a582891de61f6c92089048927147c4414397872e125c4168497054e1fdc336857302be)) (q (ReplayFast.packedGroup 6 0x194c250470b867e4c8a33dc183025a037c261800b22fd18d64a38317065224f2312cdcb1be206146744601863e4af22e9c6ef1be1102e2e9840b0c02148c45c46058ce61b3a300c50d0ba7102c47b8517117913d624284f48817102c1fc8049009e163c21380590032025a2d0c48509ee47422c7c5d90bbe1162293c331227913d6027804b09ee138a260cf610d3e3f3223ac4c119fd102e2b2840b09ea11d421e88ce8927355c2198d5888eb13d428688cb087b013c0248de319ce10cc6ed443b8ade378a205c91d0a1a242a1f9c33906760bf4164c67905910f962698a1a876b04ec99f432f8852109c1f2832581a611e208bc42d0ef24bc42998984814b050408b90c680171c2c3b680a500160ed2153c0df23290a962428f72854702d431883651fc909ee0088631077e16a49a092bf03ba3c3c7d7812109cd091634b90b2847b0fac86b423b8282128c86341eb8c2e1dc43bb8465200907861f986170875057e2448156816719dc9cb40798bfa085c137823480cf086418992e480cb0094014815c80c3372c1bc8dae807b07ac7a580788077088c059808c806f11a42328ae4802f0cc47464015802201d40ad820f0d51004e1688f788023004400b867902be00ec01e8015107620e401b884b0b22004c405884f0f2e16dc3ae884d0ee2184c39b40378022057c00a883b10720a340308037062e17fc33385d31fed0186008815f002a20ec19f8838802b00540098341006e0c5c10d80170cf21fec11d8f950d82190c334933b0eba11dc3b8876506fe0b7444e88e511c6186439b4015802a00444094015802200541a0834710e50056030815f006e1804008801500ca0784453866703be22ac30c911f0b56390403341e180c2085c13680370652078411d8f95123d08ee00b87cb0faa11dc74182ef06fe0a1c16e938a83c3085c01b83290c0a005c0f091030d820b743e5938b08ee0a1c17741e180c200dc19480170c8619a4333837d11c60b7444e406183c20d0403041e1807600f400b86790b2216ac432821704da00dc194860500221ac445588950c321cdc88f87b10c7e1cc42058cbc80c300dc194806103c24aac44541e1807600f400b86790b2216ac321933b0eba16dc3d0888b0fae2492030c03b007a005c33c85910b5609b401b83290c321cdc88f87b10c864cf2008c037054e00447c8401382be4e6c3fb882c802300440af80132736202a009c01104e609b4416401180c2057c13d80130022055c3ac4061a2460da4032815f002a077c008806102be02ec13d858f00c7364466c82451afd00de2d088c8802f16840af801500ca0c9401b81e10b56005c49888c30a4e24842d687751251005e01b823b00c622c4460815f107a17e400b90bd0fa61dc49668467117508ee0f085ab02be018c00b85270e5a08ec416880b103242f43e9877126f2209a11dc0170cd6057c031823b109e20fc30b8ef908ce212211dc1e10b56149c00b823b0c3219ac0318ef9065e2344233890c847707842d5852702be01840328283002e168401d891f27360cec8f141e1806e005c0f0823b105a1ccc249423b83c200dc00b85a10476230c41887330cf6248211dd377217907860af8063002e1684429884f107e19ac30b911f1015019e45485ad114d00de031815f006e20fc46a86190b4223643018017217a09cc3e987710c7611a44664037806e057c4278617002e1684429866b08ca3be44054037806e078201cc4391c6500de11e806102be019413f806700c6101423a80110176005c01b8039047608bc21e8c808073181c10b806102be019413f862507e6019c031840508ea005c2d08039007631446968dfd189e0a941518e7125021ec43e9863b0d8224c20f0c5a1105a0784418423d88ca08f221ec15f007200dc00a803b190e32b465b82a1047e32c211ec463122508ee030806700c6101423a8037007600f470384111959078623285fb00c2019c031840508ea005c01c803b007a1ac433581e10d8208ec2088e07054634da11dc039006e00ec64382a31959078623285fb0c4a0fcc030806700c6101423a83250022057c05d801500ca1f4c3e587770ee218ec31a85ab047a10f45fc83af262e4b4c11d81e119d908f623285fb02be0054032823d047e4c5c0ef8c40886f09bc912406380c60c9615389350b4224e40af8855002e42f43e98771226e17e4966891b0b560a9c49a85a102be2154139806100ca0a0c01d803d08d21bbc46293850a4e248a031c15f00c6005c2d08853064a1f9c21b90bd0faa3a0c747883880c7018c1398436864b10dc03185a102be0c941398852864b157421b862d002e17e4375833d217e0c9221bc15f00c64e6c41642438302350a031c0170b42057c031806100ca0a0c1218853126210dc175888f05be0d1c70d8369242a22ba21bc2430b42057c4298803069a004403080b700ca0a0c00b80390076343c6c88cd91d4a35d40c182a11a861eb46c643258c5a057c2ae82811072415c4394243802e090c85e87d51d060c940af806100ca0a0c01c803b1a1e35d415083848487005c192815f109e244c21b91f1048622ac1a691230ffd10de00b82df1115090e7bf85210925005e0af88370eae0a9c438801710b2019400a81df0c5a21b413985a110de448c42d831726f6091c434926310d5005e436815f106e09cc03080650506) (ReplayFast.packedGroup 6 0x1d25f4cd0302ee332a4c3c9431316257c4c38bef12ad220e25b888323fa01d25f3d2d90ddd2f86372856285cb0b4c17240138e26004a5edc207041a0b0a5d2c67905ce1ab25cbc8311d25259e66c80c31921031e0638b96819711a42338966818f032c0638c7e972f32740618ce296a735c467481771aa52d3e2538428969746943a788a108f12cee02480cf00e9265e103820d0591060e66c8d430306366a1f4c27504e6265a1c4c3e907120f742db83c28f171e2c23d4b358bba17bc2134b159f2a199c7b4499384ea09cc4c94b1190e22646139899095cf36fc1bd8dae918b28844628a2495b3064c9b54ad580823342568c0c5019231fa1c7cecd07820e3c25b4acda58a02ea562c2751131203613a827310192ac62be85db0cbe41241644a8d8d76474c0934a898f0a1bbc35684ff0b421aec8e24125a3a60492533c0d708f5297609e81269193063478a47ed91921fb2516c25106dd245e48b8708944f1aec35c86ee93df1aec35c86ef13de15ac63d4a098a6e4e0a503cb01067e2b024f7c6bb0d721bbc63b49e5856a02920fec0450082335a0f8c1fd03e207ec0f68e1283e307f470481f11c3907f60f781fd03f238424f0c18f09bd274681e802c930b2b1c1af8a4c8cf7058c0b38c82847f26f40be8179199d001e11f8006887310e433d497d92fa28b4504497d99aa34fc0c18d6c92f72d7c5728a2f05ae2a9201ecd2b1a5a349c6438ccd1a123414117803c92f325e4207840d198525e67288411198d25b64528435086233ea4b5cd0d1a060b4c68846f784320c4c3cb86f70ead25961ce802c928f1bb48fa493985623ab249ac173194924c60b28d20925b053c3c18477205a39ba494c84f101d249633c93069247039483e401180920042490c3e702864e742538500837306e4331491f8362071a48dc6550cc212ba48bc1fd006204cc8624135826a04dc68849138bd6178c22c491181060224132490f87da11e2486c679203d21d61a99298840b42c41028874920b18ac93147158c621c52471c63111c5078e0db81e29203373c2088c9c85333edc14c83c491ff05344b048d18da223bc46848fd88c6274247cc071020e220a468c8d113c523d651e8547148123be47785350a762772477c9ed0a6227820d1c19f034602d42af48c388d2230a46ad0b311a923ae2a4932112bd15260a3914e846722d4119898d174615245db48e987f218a422c48e78b5a2cea323c6270c8d2396026820500e9238e05a8fd891bb3d5465448d9a166198c46ad00702b923462a389de919b177c2ec8049009e117a464c8c90a6a14ec53a48c994f6151c53b47ed950e2a042988a78846708cc97a897e8467153c4bd422d997e1fb4116823319711fb63f68cae918b29342328a2e918711944e747998e461e6473a48c1846622fe2c08898917b00dc5738b06806f00dc56f846715b122ee49e8149136922e605a9134916f2b141ab8bd0916b22d42a1853d0a6e2e6245ac8b5130a14c44be48b58a7614d44bc48b1a4be11b2115c5e10bb208aa457c035006600bc655435986b24bac5854359a5f20d641ab8a0e8c8f16dc32348aba0ee150c29f853b12d511b65a9846c853300a401582988ef31de429a854312d922a68de91bf02b901ce039806f0a0111b62368f5d176d229e33c828f0662479a451c3232335226644c89e4913f455491d489d8cc612bc1ca8002913314344f748958ce61bb47e047e1a3c21f82449c06905d50c1e14b8151060d223e0ef8203040a1aa2203c615043209d41a283130daa218c84e87af080d222e7a193ad0d51221e0389026910b082c10882c88c0f181c7774883a65212ca43fc2b9038d21d6162829103bd214e4a78b2d080a14b4429487386963e249bf487184ea09b451341398aee19d4331400d81ee12ca004ce6d1ccd001e0f6800d0e12028c0038009027121be0a084a9239121b61b486e690d70c547c348698346425c0d04867829a4072432c64d05e1218e10c861504ea4c24922485f8682217a430c21b062e186413985f9251e1d743e9933b0c861e3242fc3171db11f3e3e7845890bb0d241c1485b81360274010905c86fb0d041be4859a64a481242ac8fd0a1a243a429c94f10162ed2008c0111e91213e008892c909b00449d9474f80221d3a425c0111f6121260089220908f00448f9429380220a4a0adc01102b5210e0088e9a907f004480a483d8022404a2dfc0110b7d20ee008904a90730044846483780223eba41ac0111f6520ce0088fac872300441c8483180223c3a416c0111e0d20ae0088f1290530044753402d802200b203ac01100e9209e35e81588f0b19743c280028f7b15cc33782890f79208e32e86590ca63ce240ec01107d63d0240ccce90302354a40bc34f1e75204e0a090c690231984762476d8bee1db213dc55904f508ee32c823a83c311940f0480f8d7a406a405c50d11251de6368877890070d2c41a47ff87f245ba227c631089d128625091988077100401d40178cf2005a3fdc48b26351fde24593948fd7030c9ad47e78cf240923e3c679202d0b1633c82c48f5b0c6c94642c78cf20b1a3c0d1fb0f8d1dd610f910a8edb184c79747598e3e3ad2165c6790595154e34485528eaf17f488640a182920282341c6831d711cde1a5922a8e6717ac8844399806a0e62398c31322751cb633c90f48943))) (q (q (ReplayFast.packedGroup 6 0xa4c8db4ccf802618b42ae8281258a4d9427f84fd0cee1a7c35d8cb110de202415b842303420f143078049016202948db884705224c02658c0130aba4d94316828118fb0ce433d4a5d9f7a025c0108a5c98eb04bc6574c7388464ee41f390b30f220572637d3b911811e46211802507fa1e42627c3fd0119004e00988de906b19ec41a92b906712c3e147934e94bb29740d04a8d98ea05ac0b98c8a83b74b4c72081db04b6036c3a7498784a209f220fc31506560c9c4dd42b7895215dc15b800e878f056433d4039807233ca009c6bb0cee1a7c27e84ff0dda321c7e280130952107c86a90e1118227940528c5d01ce0a441478a8d078e2c3c0358fbd25ba261a587c28f21c24b043c9809502ba4b7463743c789fa435461d90e109fe1a7c36f86dd078e01ac7de92dd26d90f1e87092c10f26016404a8265105a0a7c63e83c69183176c2f58420883f004c254869f190e3f1437684ff0d4619dc35d842318a24ea4866801100b232a44f282b7014a31740738291105a10a42ec841f051e2a3446086eb02b20dac8d0817518fa313c5878cb1025e351a460cc87002612a421190cd09fe00449d4805919521aec33b8c5d01ce0294148882d0852279415b8c510d3e3f1437686a30dbe44d463e828f189e31cc4608b0f199b0de46c7441f895219dc35d8ca918ba13fc4f284a30dda107c4048cbfa10632f60d0897d0c6a31d2654c5db0bd610a220fc6df0ac2067c07181991519004e20f8cbd240201f487084fd21aa1a8c3768c87002632a434f86770d7632fc666815d230a42ca666cc5718d132fe0ab918b216532f66438013083e1bb46358ca989fa1aec19c8cb905fa1bac2ec85e70bc6129c21490d5084131be4be8c658c6a30be6378dbc883f30bc87084fd21aa107c009869f190e3f143768cbf0342319413e8f1d130f25f431a8ca9130d319661784fd21aa107c34f86a30e19318e33592b0985f19ec20fc0130dda0ce478e841e92cb492c3198c64883f09f40f8cc592495004e34f8c870dda1a8c27e86770d761b7c36e8cbd002607c47de805912ca303c3c284b7083e318a4b2c07d1fda1e141c790b3006907c634f8c870d461bb436f86dd197a004c6354035905a259414f4013a0c23f1427e849106720cec1f982ff05363afc7208c5307c200d486a90e10ac205d488e8949185e1e9c06f80131b8500d67e283f31d7e07c472083e106720bf483086770d76330c9d48fcb219a03040e4857d094e15840ba803499871e1462f49d19fda0c1c4e84cbd8ac232f48708cbf25b901fe03f9352997f13fc33b86bb0f0a439265ec6bb0d3e1a8c37686df17be19ea65cc2fb0671321e3768852893b17b424e4bdf86722f7c2f6830897bf0ce419d828f044a0c243e384a7190e178441f8fcf17bd31ee35d90b318f64b5a65bc1651ad125a602f805b0a01032e065896908ca25ba658cb0f19ba360c64a8da11a8e363c0618caf85a6001a656c14121552b560218ad4871b0f9c1c684a4995717dc5e44c7d9fea31f49694c6d8cd64d1a625cc4b084527de3768b248cf727dc33d92d51a0d2c3e18a832b15f6287458785ad04e6367260ec0a5056a3172386c70d18390f162bd85790bd60f146364ca99b6e15ac6dd48539016214a64ec16f193931b631690e926e5244e60b816b180901168b48912806b011409680351c96373437e87090b9a0de41398c930fd6336a386c70d18d9321e1648c86994f01f40af495992b616b44ac41e38402078a0ccd061033220ca643d39f066d32166db8173193927964f291b6990342cc17d900898fb39045aec3c10056077a58ccb1916ba2c642328b38856f050407382b7014931ee1b4815698f301f463bc0e502b931d664a81691ac531ce65181731b7931c68f2809898df363c3198db698db36f40b88d1e98d731ac0b88173190531ae64a816f1a2531a61b481a698cb25240b28d6e98c71aec96b416182c234621f0c3e1078d317e253842282c335a40b08c9c98bb05047e84c0f80fa46c2386c63324950f568e081a681ff05bc6514013825a252488e80ff185e0f54009870c92bb366c1bc8dc892ab200c4aa834512b92c6e2338b1a8a2b290428a8a2485331aec14c8c0f1142469262cd2e107d2142c7dc429f805a20ac1c9429d853e342c688829d1a25315e09e91c098ab19ac3c64045808e01140208cea98a7081c91f827c806b00c401a802f190923066d88d7b192e23046e04ad5808e2b52096c12d1a0604bc6884969819625a2534d30b08ce29a2628d0cd2499313e6d28da11b5a35dc4608c92989b0c043314c4b87d61e2a624c45707c2303a618d3cb1f1e22625f6c00317da312c62988c11861311e041845a988713442d44c418ca21e1261fc2d105aa360261ed1890aba460261dc5e1270d30de0bc8d62986709d44a14acd819e01ec56680b8985f350c3198d50927709cc49d4c1d9b2e369c1bd8db6981f18b422d845707fe0f124ded0d10c5e3f6211fc9bd047e33540c08d3e9293252468c4c0d84b209f2167c2cf1a8130260f981f91aed2ffe035878a9293343c3198d1e87ab36343198dac873700cc2c083d50735239e4738b38854301341008074853f252414f82a11af122ce23484671165206640c8dca93c327842714bf9827602cc0934be997d2341a096c133025a35125f9ce271a5e058c6b94bef809a) (ReplayFast.packedGroup 6 0x317e00990ff20ea005403a8c5f0d4a082c1618c7c98bf11e410f4c47802600f48948c470dca17a4894829883af13fc33b86bb18f64eec87281d7002600f462f819f06d2004c8948c87883e36fa63ecdbf133f0c541918327133d31ee35d803d002619dc3548c7d03ae47d413e8c7a98fb13fc2548bf91182035c6544c7b802619ec06b821e83af13fc33b8013007a1aec0eb93bb21ca004c01e8c5f2252311c0cf41d783ae317e03584ff002206740678c49a1421b920ebd12903ae311e1b48338986709cc16f91f09623035476d805d002900f601e801323d62c445924c2f84aa1f623c2c65f0f0a0b140834935926a36fa573cae71b3d2f6e5ed813897f346dc15880a497d3035400a4bdf804a4dba5edc00f055e08247fe4b11802600f4544c6770d96214a4c7d12d033d258e2558c1c918b32ec6648633198d0eb66978d3d0c6634ea085c141074a0eb4807802902720ad4085403d807a004c35d814113ca176c41aced710a51f1665b8d18807b00f474b8013013a4e8a399c6630d520ab47ce470d84e6092226ec5790aee4eac4c74441993a34620bbcd5f19b205dc6a1442ba5c20fa42848b1087e7034400a403d807a43841c7c013274500f6009803d03b749b49d1403d802600f40ed86771436214c31686c71ec217841f98263071e04642c784dd043d0e3e925842b04ea0e3a215cbe902de0594645438f9282143461941db807a15820cdc013262900f6009936309fe13f433b81db013a1104472842b033a066c1b486e106720ccc14d801323ea09f4239838f1ec216a42e0820b0e1a32dc01e470d84fa2314139924a8857004c33b86e50bb217a4363829883b7004c03581db033a1b947a185e9085642b47b08298885719dc37285d908561b1c19c442b8dca17a418486c91f39076e035801326c611cc8fa84fd0d7611049dd81db06d21b8413e833901b6026c01280230102470c8d086090855076e27f86770d76076a220c01326c647d413e8473043d0a661848338843f37cc6cf41dba1ca067a0ebc6770d521aec372819f0bc6438c5fc40b19882317a03fc2b31ff9004e46f80b103b6050425484a30dda004c0728eb102b2055c3e3807d1952214a009c6bb03b60a6425581410dda0fac00980b1094612a4916862d00fe1bac0eb821f08e20f148418441083a438480880971d6e1f12220c10308e21aec2548c4b19522334052836d052200ec01a844719790f1608391b70042025c654421fa45a1aec23d8a67078a034c65f91b683af0fac31686bb0672307478e85eb0d1a0f14654918908bd01fe37686a307d612ac0a0862d0d761b7c21f84430896214c238821f050a09f403f805d03ae00ec24e80e70069087e35d84ab0946087c19c83eb088240448c290d288831aec25584a3043e0ce42548141189632a42f09135236e0294073808d052200d44068cce8533076c14c8013094612ac0a080b10c5a039475881591f32484c7828157051e20c40418ea326de116214cc1db0952004c14c8441084612ac35d84fd078a307454642998d76076c0a0869f09561b7c05884a3095248b4009862d09fa1bb410f8c870846438414c8cd704f90a6611f8635067230ba10fc3090bda07fe3e38c5c83b702c40ed8159043e0fac05881db03fe004c31686bb0e1a3a5c23d86eb07f23c7417d83031fc6117c34682988e1b004c620862d03fe087c1f581db0d761bac17d83030533434c635421f843e3a5c00980b103fe076c316869f0d2a1bac14c89630e1a46a412d8e4126de1ccc22a470d8e66116a14cc62d1e3a3f8c22d85df0bd6100463d421f8162076c0ff80130cee18b435d8c412166484c7cc81571062311a0edc8df0dda07fc009862d03b609f478e8339043e0fac92680d90d3e08045ed8e410cee1bac12a8298843f09f48d1825104aa312434f8e4083b7076c870821f18f90fce92592e10a1a0fa20edc6770d3e1a8c0588a890026310431681ff09fa1aec10f833903b60fcc23881f1067232f21f9ca670cf507c680890d283b7004c31681ff0dd613fc34f84411892076c0f8421f83fe3c740f841ff91be1bb4058821f002607fc22586df0cee18b435d8c412166055c852807d07e609f49a9924c87e705643168ee718b217320ffc6ed0d76087c33b83f303fe02c4900815910a6330c17e8c6a87e74c743c290b283ff004c27f84fd0cee087c05886a30d3e3e649098f050c5a1aec02290b302ae20c403e845901b61d3c8ef81ff07e631aa25bcdc51a9605e46b442239b2205e46af421f91be310438683eb0026112c05886df0c5a1aec34f84ff0d461bb40928bdf043e09f403f867a843f08fc33b8cd104ca097c111821f009a20ac25b90b5106933469258cd1186531961fc8f208e1b1aec36f86a30dda1a7c5ef80130e1a13fc27e862d18ca19ec66bd0e100ff3efc03f93c098cb1bb434f86770d4602c454486bb0dbe2f7c386927717be319411f8a5da1c219ea386c6bb0dbe1a8c376869f17be09f438640b18162004c2ae862d14ba4d9437592c5197209f466acc59199d33462928fb8999f363c0b98c909963363c648816d1a1d02c6058801314bb1574870844101ae2972220d0e10c5a116c7cd8401013502c605888de87270fe430684268163333c27f84fd0026157431686bb196221bc2518809034201242238441016243a41c98ca9014a)) (q (ReplayFast.packedGroup 6 0x20d62218d128fb335b40b28d1c8f9f230460e85dd0bde1082370cff920f11a6685881e705220b121f7c3f90b1e1082009c8e900250f861f08c8b02de341a1f0c16902ca320a1c7ce4b01fe110445e8b190b5a2c6c45b43358a1a148c54e4035809a06dc01a41278b9a03fc3198c9d129103be4b287c4807b17dc2fe889880270fe485087cf08450046009803d1cee0042058cd711aa605ec6f8409381a63f8a008c0ef002600f435d8fc90dc6178c09380111026050425584fd16210046009803d01de0044093922d1f9240341f088351f92430437187d90bc61b9c35d84a90956128c1618663227e024c4be888b0dc20c040588de6824f03bc01e8013024e0044916900d07c20e3c50d8334871f1b8c35d85e3159a12ac27e80e721aa024c83e8b52866b03bc0a080130a020fbc10f4127807a004c37180ef0bc61aec0934011807a004c86780ef002600f489686e706d200445668c790341004601e80130dc603bc8968141066a00441c78ba905850e3e2398334802306848668010866b00f400986e30bb23b5c37383690bc63f2407781410d76087c1f786990a02128c3318cd5056a0cd2093c14113ca24d2077c8e5071e04f4009803d0d7639dc37181270bc600a407780ed21c604e433b9269143649aa472c38f027a004c01e86bb0dc6049c2ec85e31dae438c33b8b2481272294049896e871f00f400986e30bc60e3c4b386bb105201f4472867724a122964b68cfd114905c60b88d2092cf004c01e90c3071e39dc8c081a10dc6178c2ec86e706d21aec76b80e100fa19dc89c40ff81fe347a3eccc2f1f8e1f6221ccad112cd0f4621c83d11b29286e74b93a8926349ec0b7927c9243324c63f8c89195e323a21ccd9b1b2a336468784391a8520d60398e9705051e1687281a08c1f3dec84340b1806e29a41888dbe807b004c01e80b10282039430787852156041c5d484a300fa13f441a90d526c6055a41ac8c124d61f1c3728195261d1e1630780b102821e14437850107d6108a3c2c6bb002600f4058860f095212ac2518ca90586198c372830122cd1e0644c85ad13f51b863e381588c1f00f491a80b1007a050430790aa8c6b103c2068c988c1f1aec009803d016220d4490860f0c6a1b8407287850af21e0241aced723d6176c4454785816200f431a8835124213f42e0820b0dc21a9425580e502821aec30789310f0a1e02498c03d197218d2490c03d0c6a065405884a30d762f7c09c4635802618d241ac4fd0162128c25584a9007a050400986bb0d5246bc5ed892112620ac45fc8bfd216e3edc41a90d712f230e45c38b42906b20d45f649318162381401e4921857a073a445c14113c90a7e652840f1bcd066e637925082e305c46df40b1807a066c92e80b08337004c058819b1d2e4ea43169363234a00f40ac86e505f60a7a442c5210a12291228ac515149d066e0cd803d02b2004c01e819b262a0bec635419b83361a9433b80b1007a004c2ae819508e64334372888b07460b0a0cdc19b18d520d661c8ac48337066c41a89308337066c41ac0b1002619dc3548a01007a1aec2ae819523ea11cc3729129106a221462c8cb0910b0bf450d48358bc6248416140b1910a02c401e88350d321aec1f78a890a02451c859907c951320d434c803d0d76310485980b120fa2216058803d110a239674b8fbc910b00f441a80b1032a004c91a86e50bce3d0c79090ad1f7902c64428013262a20d434c803d0d760fbc0588501228e42cc0ac830120ca439a058c8e5110a00f435d8a8901622f7e180815895132394442803d0026056417d8a8891cb22140cd4835906a3a5c4728fbd007920d601e883511ca01f462086770d76494250dc2ad0669239663588e5106a24c6811803c91cb066c41ac835007a0654442807d0026239474b809691cb2fcc03e86e50bc617a435d867709fe129c85986a901e205747de8ec900d60baa442c835007a004c0ca8c48906b004c01e81950c6b1b942ec88348b7736bc6a982d31b15110e0b881651ac5105e9dc8416877b108c3068f61084e0fec1d4429f912a03820ebc3f9240900f601e81d7002607c67bb80e083af00f40eb856107f218b400986bb0c6a0ef4221844b08e20a7c61584fd03e10a7e25484ff09fa19dc6258ca90bc2182c8db8bf901ce029462786a905220a7c472805d23250ef625484ff09fa19dc1fc862d0d76108c4608c3b18ca43848db8bf901ce029422c86a90522013c75585bb17d2098c1de4635807a075c2b080130c6a4e8c238862d0d76107462088498102025a414c9311ae116ee03585bb17be025a1dec8290b8202541de88488c6b311c27f84fd0cee00f40eb856107f218b400990e108b2013c5f48c4721c2004c01e912903ae22146238a1b18be3c2c5a986351b7d317e0eb8a1b002630f45a98c7a988f221433d4b3b8d4a087a442cc47007a075c009912918be0cec35d80b10026286c44286a5243a087a442c6bb016213fc27e867722521aa4164888523f22cec19c8b531e1631ee49d8d9e98bf0bdc19c4c4783ae066a5f9d26b0dc90b0e2ec933283af004c27e86770aba00f489486bb03ae11e462382c30952128c4608c5d2106321a161cc4703ae004c8fa84ff09fa19dc2ae8c5f06d231ec93886a509fa13fc0098cb70586082c03a880d17e532de0098c7c98f711e435490cb043d) (ReplayFast.packedGroup 6 0x6ae3bc92f0824f1a7c03d8126831b048403d818d1eed02362df801d247901ee27b80e100f6001c27b84f90d723d844d38f771dae3c5c33992d114ce11ec23985d90bbe178485687fb00b2034c38f83bf0b52376404681b705ee0994447408d86660564046829280f701ec92e81ab0bc6195c27c807b01ae29a20d5c4f900f6299c20e90d501ae06ac37786bb0c5a21220d5c4f900f64354533841d01ae13dc35c88490c6206ac925407b87c201ec0038121066205620dcc4fb267d01ee03d84f711be173203dc3e103ee1a5427b8007124242cc83d84f701c213dc49083e103ee001c34a86c500f60fe40ac842902de203c3ca84cf126224ec2e6407b8d8a13dc49083e10d2a1a7c27c800708f2433402c8159242605bc1c881c7071a10a2003c00700f60aec27b876280f713dc0ea807b037207c483c41b9800e075403d81b901a6245a0eac6a3000d01ee27b807b000e1a8c59d41b98d461a941d641b1958a28d48768a3880f7001c070869d0d4a1a8c1f586b9134e1b1c7bb85d90bbe11ec239806b0ab2117c2668732800f13dc070807b0d72269c4098006832f176476b4007800e20a403dc07b024313dc070407b89ee06c403d81210bca31bc42d4121800e01ec34f80ee80f706c485a83eb14ce105486a87fb0ab21b0c36286b9000e20cc02584cf09aa04843768197031601ec0ea802d037211320cbc04b032e098c22f85e30cc520ce0d883eb21aa156400390e1034117be0a08952836313dc46281b1164912ae4d385e483631ae40d884ab134e204a2f2c6b9102512ae25581b10d3e1ae48c58812895706c400388c5234a11cc02c80d30ab2068407184d51066461c2558c1d0bca17bc22f426385ee098c99548c589ee06c44b589210282420408480e91189129634a8141210204241608029094a32a440985dd8bba17bc214496b89ee1ae44098921a77232a248bc1f123490b0e93491310916139a0d8c00707c1062e0cf84d30349001e00390e1058606c2003c4f7000e062c2ac80e10e3f3c5c7b08ed71eee17642ef845b08be43641df90ac8317001c0c58f97122e32b49d1418b800e062c0d382fb124203c403e833902ba03cc38f4921995a06c600393a28317062c00384cb0362245e07880e10e3f1ae478b8ed70bb6439a0d8ccad01b62a220c8ce2f1aaa0b4470f418b800e07c4239400789ee001c0c8819303164b643758acd0bb2179c19789f68317001c34a86ef0d3e1b1427c8cad0316064c0d890e1024d06c635c80830092034c9d4847b24ba111c62584e70e3e0e3441b81b10899238e22b82131ef9237e26182750e9f275c29489c689871434291851f164110ae28684670a3e2d1a003c007058713dc656400789ee1a5400342138bd6178c22d418d8d3e049a003c18d246a1a7c0038126831b001c0c68a2705f631bc8599297000e063451382fb18e506ce2ac8456831b1a54003869f031a012c07584cf0566057403e8126831b001c27c869f034e063491a8126831b132c637816f031a03c45138dd8831b1e4459a9138800f13dc003416f8d7a413202acc8902de340a003c1b305f6001c2ac83eb0d2a0154035818d088a084c3768cb884270bec37786b90d8a49743c5871f25ad06361f5806b08f622841614055800e1a7c34a81b305f601542ac8213031a11148e584c306d610aa261c2fb0dde1ae436292d715620cca0c6c0070ab206cc17d818d09ce196432e848d098618b495f815c89871a5437786c505f6426c1b7421389f60fac23883f916961d3c10941b380aa001c2ac83eb249e1d540d38f670d2a047c267869f20b606cc23d806b09850ace35e82b28987238c1c3895c80ab237c02a42c387d601ac23d83f904273a4c1b74055800e084c37786c50d721a540c682fb0ab205d402a844518264b5a02ac69f085a0152109c559085a0fac92781a71ece1a5408f84cf0d3e416c0d98a6702ea084a159c2fd109a198a109c4391a1e33646488d9d1b1a365448b91c6836703ac23883f900ea117c74985e50bc6198c17e8eeb04260acc0d9400787d6433486a8473000e173434a819509a21a7c161812d1c9609041e8cc7f02de332a1c3d2e114ae14d41f442c384be3ffc7ec8ecf035e0b0c01584a4800f1a541f590d501c21bb40038e4b0b9a037e1bc9350800f11cc070860d0d724ea406083eb21aa05d40c680df09ce197464085cd000e09740d5c273025b06ac286851f1465001e0968007124205bc4b541ab9482144c51a40df85f6019423980e10c1a1ae41e181ab190218ac1b7406180c2367a02acd9d1a1e350c06f8d9b1b2a0f44261843900aa42d41c38d92958b2b14283851d14892b165208511149d2a260708f77214e4e8a3cac44927721e5482692d694d30f84808917d21a523163e38338837717c40dd883087cf2f3c28c8bb0877b3d841f383bd25a10eb61d6816f118923be46888ef13e9286e34090ee92df30246ba81f51b1925b62158d9a92cf025c03581c8800f04b4490816f1a0634340038cca92cb36ac1bd8dba92bb25746d548fb91f6424c9db8bca8e8f3bcc77b8746929315ec2bc85eb0bc64dc2480cb41165a151c59448e9a1c222da207c40f19821034662440f881e104472746358c6a2402472c5250a1a291245bcd6d02d23282131c63123fe2e5c0db8262906b36ec0b58d6c888720d4221816b1a0d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9d4204470f972a2c9c12189dc8e130d14344853b0dae1f6c3f18f091d064a641a2852316661eb44e246a58cd21e322b5c0cb17a9056e174815a887715ac21d45a98b5236ea34ec69d06ee0dd46c6469d9b460dec6c846999bda15bc6f346718cee40a221dc43b1bd113ee27d8df08ad715a42b58de08c3741bc7ed44d389a64bf426985250a1a0c9c4f545ff84e6179613e8d9e8b5315a46dc45419b7215bc6db44fb8ad237b226ac519176d134e3778dbe899f146457c44cd8dfe2c2a1cdc00307360e6461a44ada68a3ef43ec44ab8a4a14345e044a593c6145c4e344659682145c5db44638a1a148c599445b968a118c5b540539f2a014a229c60b2479113e0018411081a2fc2201cb07068a2f521fdc8851446142c51443f38a162cca1c8c049009e115a1c7c6ed1e150b0e51b8b8524462ab212cc6e50bb21b1a12ac5070a3a2f02129c2530a6e15045ab4253930214cc4b84037806e2e32127cafd14863e1c55e41e396e60d6c4bb41db8a4a2dda0ddc1a705f606820dcc34b1525062e1a0933a82b70b9c03a413989ee001c03f84f7000e02be28f80ae8243143453e407f80fe2dfa068c2df10e502be2868b7480ff144c5d940378a162dd2003c0370bb6001c090807f015e1bb4974407f800e00dc03f84f901a249b413e85770af23bd40018395276a073409c804504aa4f2c31a8c1b06962a8209cc003072a15dc61093cb1631048601b807f10a603460018395118102be73186ed1fb6300a043c2d3154101fe00383eb227e01fc9ba800701b20fac01b865d227e01fc2ab8d5b02b6000c1ca93b50cbe176c27b84fb0f16254c164833a80ff001c1f5803701b211840018395276a178c2f6865f0aee176c2bc826b039a18547318a0104fa00f4150863b09ee1e2c3d792010bde3efc8708e6b059200841348333067a213c779861b1eb61a2c545895a806f13dc01b800702421ae427d867313ca04e4936807f099615640c5407f824219cc27d84f9006e1ae4161800700fe18c4057804901a2093c12983f3016a12b436280870372114c2738661091a06ea057c63111c6115c0ea845b077e078c19982f7089d01fe13e8006806f13dc003807f24da048405780370d72204c2ad84cb0ce6062e09383e080ff001c09080370d720b0c30684651dba1bb41c8403789ee048435c80af10260b0c00384f90ce637640ed86c50d3e01fc77683fb24da048400382c3015e1ae440984f903b61a7c3398dd900fe3bb436283fb0996062c12c816f006d096640983e080ff081c03f41db9eee076a057c4f70242001c05786ed219d00de725844101960d1401b40af89f6048400386b913ca04e493693a30d3e1b1427c80af066209641038925091a403c824802302ba0f8212cc121015e0cc4003827d05861ae427d89e5027249b49d1869f0d8a19cc776818b07c20e3c0d5c62b25ad062e13e926d0d72095c25240af82420b0c00386b909f6279409c926d015e11049a281ab019502be09080070d7213ec4f2813924da4e8c199827d0d8a19cc1b2818b04b202bc201848b02de0f8209cc1211eee1a7c30684f90d720b0c00383fb1dda081c8fc84ad00fe1e4402c84ab038a20dc09c44ab8586001c09084fb1eee1a7c35c84f90c1a0fec77691f9214209f44f28673066608848958c53094b32041f043fb87f63efc76e802524d249aa0c5c1a70316493c26782b311b10fee1fd842687e701241f9449d8b4a1c3a232c62f04f91136317822103c609a2065c44d0196119c58e4455848e2d9a1fdc3fb25290b0e00383eb21ae44fc1fc81210d721834606800707d644fc86b83f908aa0484306849d0ce61ae406c84a50586132c2248127183a21241f042c3800e0fac89f90d707f21154090860d1cc61ae406c84ab108620741038eed09ee0b0c2148edd088a1192255c05d009e3a4c14144a58ab2069a24ec6b904fa093612682570be5115600383eb21ae44fc26784d309aa048435c86730cc6438c22a881088cb09f46068e9288ab0fe426984d5268209f2226c4690195107614a82910665101e2ad900c87ff20c494843bd984e301c0bf8bf680171ed40058716875b09cc1234391a2520ef42114117822e4bc43bc8972871b40cc34c42938d6a1eea131c5ff1629090e2fd840684270c8c3384045808a084a0fac5e3093907c6104887e83830ffc3fd419b8c324a3a0c6c1f50381042e1a3873a81972d942328b4081531c24054407b9b22090c66c40078242001c35186a5043e001c34e86a31eee3b5c2ef85d9134e1ae435284f908f601ac39984cb099a43a2003c4f7000e01ec25580e080f713dc003807b144e204c34f918a80f701ec27b84f9000e1a7c533847b00d62c9435c88130d8a042c2be8577209230c203dc00709ee01ec06b85ee80f7001c27b869f09f21292003c0cb000e063403d9234831b001c414407b9eee0482003c0cb00f6001c34a8a27031a01f491a84f70335063634f807b01dd032e0c684f701962c92093c16f02b1032e093807b000e1ae44d38ed70ce617642ef80cb03e21c7c22a84cd07c242cc0b7936a83e3032c33981271dae269c35c807b099613442c781f1216605bc56c41f1824e20a2065c6b90ce6049c4d3807b031a20a4859800702b2055c0b782fb0106133c40c80ca83ab115c471845b009e211a065c0cb223906de97887791411) (ReplayFast.packedGroup 6 0x1ae413e8f23016a18c42ef84d290d309f42ef8f2289a7247c96b440f89fa005435c82b708da20d4236913f028a48049a28ba90846103c5948b2d1682134c58b44a38a3223da00ac2b70dde128c00a8e9700e60a0c41491871d15005615b86ef094613fc27e867710d24e9c7df8019002921a606a93a68947038415b84fd09461bbc434885307f219dc27f920127462ea421488cd002923161fc88b19e4609f2434c0d901aa37c443490a10ffd21a648093a3175225e2251c6ef11dd0ade25182b7118a24843398e9710d21b1c0a085d90bbe17bc28088b1116d24860398e9710a620a443781410212476401091e4918b248461288c518251d3e3a7809d1f1d248637786b909460adc4098869a49623143ec45d385f62572251c4a3056e3a5c6568fbd2689128e15b8cad1d2e3ef446285cc856f174c35c82b7094620d641a89210fb1128e15b85d30d7219dc23684a31ff20fe4434886f0bba258c3e790e108bd21a6462924a89470adc2e9846d0d7219dc27e84ff124a128c34691b712c6420c89688688d1b17ac2f189490d1a43a2492cc4107c241e43c24921984a258a2e9c6ef0ba624846df832b1eb1248615b86ef105230ac6168962923f315c0dd48ef88da37c215bc2b71be223146cf42b789fe1bbc15b88ef1ff248d46358e05094639a42ed87c691df1bbc1988e0511de1734462934491df43848e081ba856f1bbc35182b71ff248d46678965118b23bc13a8606856f19dc34f86ef0d721b1419988c5175203941608c1d056e4a5c61848c58d72310485992970b9a4d1480488c50c6211b248bcef3224e1a2455a43d587aa0692461cb9f17aa181c46148e38a2e2aea46fc315160d23760628c74918b181c2fa826f11dd117e2f1868d08bd06460c88e2f069e2b2a055cecf0155230e5838bb31d222932442c4cf161121fe19384a490ab2f945e845dd8ef221bc2ee888a908f23dc28c891890872edc0a68b0a907b01142af483797a620ce28c8bb282f7358c0bd8d46906333740bf8d62903b35146a183791a9115a62b48d9a84ab19e479c403784aa00da408c83f06191fee328865f0cba22723ddc07121451e569268a010f23083c35641799ad6371c0bc8d4c8ef3000c1ca8ca88e7749546e345978c0a1bba1e7c3cf0b2d1a6e34d8662837f00bc0df88548e67011c0208ce08d3b1a746d88ccd1b411c7e4c587098a3225fa370c82b205200b2046c6770746182c04646079dca2f522fac8f514a1178673c8f568b871a2474345a5938e230c4f841cb976a2e845848ac9029a072a26ac4d517ad165e1ed8ddc8a1f035c2878118845308a46cc8ce51b52353463a8d868a1f404485d44d389060fdc77f44c3a256247c90d41bf991e06fc651448f9b2e15bc6cc445b8d26198a1cbc39726f9032e065845a8823077413443f59b8e15bc6e2430b9bca15bc6f542299b32031467241bf8b2e326a0afc5f3010208a2015c02b0ca2176c367865d0cbe195c44e80e08057134c0af83f50c0a1834261830b0c0a18342f0913d0e9e06fc45382c70056009c24787c6837f104483f861504ea110c0a29235037d141e344868b156910465d98b3d0a1e2dfa1fac4d302be3fe423284d302be0c2c7fc867d0d720fd4453883d096646dc034809d15190fd60af84d31ff239a4185913d0bea12942ec8145246a141c30a8275037e42bc208851b067a185434484831f06151c3a387db0b563c2428283f511ce333c4c385a4882309d45c88689199e43e413e836512fd06fe0df84110a37145c59444118a8e10420dfcbaf14f62cb40df88dd199d141e7fc84eb9766145c59e44118906173c7c1872f0fb63c2428285d507ea2ce453683211f4d0c2e20886050c1a0c2c261cbb71706143c5a044119ff21194185c4a5061605a41ef8327029a218c5d9430b894a0c2c1efcaf90a2e2b7a185c345203a3cfc3f1830b048624049be430b973e4c9c5d9422da11e2b1a0afc4d309d6057c302860d0985057e89e8e691ff217642ef85e102be08b421d83df0a36246c182836504fa15a44b68462845b39a42f0867d1ff244f42af822d114e3a2441e830b033a12bc259829707ba041c443858e87bf16a46f48361864e23ba116c15302a239a433e8ff90abe06540c990af1fda00b44158f450966163c4438eb082bf39a42ef85d90cfa3fe489e88b50ac6437421d850708e6146c257883d02be0514041836108be0f7c23d90d700d6072411643618ac622d473485df0bb23fe489e843b0a36374c1b08507082232821b0c93f1386272c1b089a88a370f749af4509914e065485745079cd23fe423985df0bb21b848ac8a6689d7134c384851b09d62c04578850f0dae2b8a275c51b09d6170c33c86cf0c1a141c2848ada8b87146c302860d0e3d13ae5798aeb09d6170c33c86cf0c1a181a2e1ca61136a0c846dc451b8b8614345bc851b0dae2cda2e1c5c30daf183430245c38b861b5c399850f13a6090c5b747338a0e2c7a36bc3450a6a1a2428486d70fb639ec39987970a0e2a6a399c5071381170e2e1851b13aa090c5ba45c3938a2ccc18985c315391c262698ff90e121ccc580851715c51cce28686068e3f181c28489b315c2297c9148a8e8c0f2bf45798add136a18549b084691dee181a384c4d31ff21c24387c50d0a462cda384c3450e121c3c28489c316560c4c10c86150813)) (q (ReplayFast.packedGroup 6 0x392225cc6752209129e2ae8be70dd1125e5da854516c5105e57c854515c9103e5648bcf048e293a046ca411576091c5d8401588de041a009c0150a5e004c008855d011a1bb433991f5173e2d845d98a4d07ee120c207836904b1103e58388df029a0fbe10d83410971090e94e840e846f2aec5208bb10dea2d520ffcabb175e488c520408d8026004441b4013811a004c31e4191850e062a009c08d03fe1ae40e68013002a27d45ea82750abe06442328ff90c1a0fe4494896304fa492a0c8c9f517aa09d419386b9039a11947fc860d12c606441f0924b0c623b720ffc08d09a902b635e81fe811b02341218013002a08dc05680731d2e157c1428ee9242e492a11bce97046d090e12186b9002a157c04680731d2e004c14283ef0c1a125c7bb860507c2492c351869f0666404403f92e10c62212420b8ab0892f01cc74b886f028247644a992e287df01cc74b82850d7202741f0886f0282042440984c1004e07243a74243811a3a5c00982378dde20a42f793a6845b2c1c11689f0815b05048408109066203a4841408d815a0fbc05680150abe19dc27f80130a5e090c11b83f91ff21834284808d125209f43d584970fbe1b64369834f0d1228f224bc7350ee2125c5268a8313e2489c5e34497a5c200f431d924b08c221bc3e74237848602b400a867709fe004c29784c5067a0d943d580150a5e13a436c87df0fba1cd43bf84a5094e455c24b82370d121f3428b8a25153e0b4c3e14237965208dc51e44c7948229ec55d82731145131635c84c709d2131425244c7909e43940d144c58f56129c28d86891f061f7c3ee873f0efe1f3428b8111144a067c1a7809f1dc1129e5c88689094d090e05680150abe004c29784e9048644a47fc869f1f8a131c19e85bf0c6219349be87df0fba1f6c3f187710efe3c24741884715ea2be458189b70d12120c88884c520062bea423c7ad13be4a644f144c789d216fc0d18111098e19365cf84d3160d131e30a864d15ea131c4db464d868a4df43ee87e30efe3a0c3d689df13c61a243e645bf8d720642121c4eb002a14bc2528243067a4df43f18e830f5a0f7a121c4e9002a14bc27584a50486044400981a30026129427580ad0d72005429784e904fa4b841218111033e41e40c88cce848718542638b2904862bd2263c6890da61f743ed877f1cf61f342638af90c9a44020c8c8c304fa4b849258c1312c502b697e86ef002a157c27e84ff002614bc27488471b7e21a442985bf17422f4c5da86890c2a3e0c3ee877f0f9a0444056833d06ca293c5648273092e0b4c3e189f2815b1bbc2af819f03460cec7dc827d015a293c0ad81908b7f0fe42978875067a0d943d586d90b7e177a43ac29904420e4e28c839290d31bbc426c3391b7d177e3ed85190de2177a1e5c35f0cd60f2a3d5c61520d11c5638a87db0de220cc3c2cc550ef3146453d47158f56261436c45f58a322aea009c0130bea18f65c18513176d17d600a855f002632b40398e97032a18f47de82851c963ba42fa85cc8c7b00540098cad1d2e06547de91511c9517d697089848b930d148b186d8894f2cb44f18a41271a4c1411b4393948218f44f14013802a157c0098393173e2f54253832713e1129e48a852f09a62c1c42684eb0d72129a269c87517650e4e00980150abe0e4c0ca84d31616073435c8465094f3fe430683f905fa0bfc2f984a7089249aa269c2ed039a1ae433b84d304fa18c4232860d25ad134e17681cd0d7219dc269863111724b5a1c9c01307260fbe1878ff910fd0e4e00980150abe14bc1f78b910b922bd42fa920104fa0a8c100924d0a2e0e4c59445f59dd22c1451e45c98c2a0d1436c87e31d061eb44ef43ef802a14bc2af80130bea1a2430a814509d21b4c3ef87dd0fb61dc43bf8f0907de09ac3bc84830a0a13142e483f1075e18ec230871504f91de60ca8af913c642bc53d868da4522aea1f7c6150a5e1a2436987db1e121f743bf87df0ee21ae40c98195028a13a434684830a2e141426285c9075e1de477490af25c2381431d8c411b1e173423082fd26aa129c1f747798d7219dc56f860d160a286431882650bda4b5a346c52f15f23ba45828a408beb1a2430a86d30fb61f8c7848e83253217761a287ad13c5004e41b84d525fa185400a852f028a170c34486d30fb61bc43ee877f0fbe1dc427f855f0bba064c274884710a60fe42df805317922ed458485f7090613141d785f504d6480431d8461002517d67748b05149d177e7ca8bae8b7f0e8c2df45dd89aa185417685c30d121b4c3ed8f09212a4a647398bb48b872e4428c8ba089a7294497682731b21103e94d8a0e873b15145b04015802a004415bcb9f106e4b1452686ed26ca1b9c8068b6106d22f3456386f5160d069674b81a4802b005474b82b7034b01cc1424015802a1ae415b840f073a134c30683f904fa02d479181a508be0932269c4fd09fe1a3413e86730d7202d43c2439d881e13f400a82b724020e749a28e0501ca09f405a863109a617747fc44d38d72435c3469207121a40221cec2b7002a480420784fd09fe19cc35c860709a644a47fc860d118a0fe43bc869f061e03643c58b4f1f8a3074150839d050e0bf447d80ff2366483c26685ad10aa2e742e185f489a7103c27e8015056e435c26988691cd1134e20784fd056e435c34680150ce6) (ReplayFast.packedGroup 6 0xda414482df03d6293c11081ff0f12130c3bb81e1167d07ae34881d3068e3cf430e4053811e448c5b18617159224641b485790c4e014c14787c713e6122440884870bfa05140a9802d044a1e243b88b930406293a029c08f06d2189c5d08ac90d222ed435a848322462d8c1e5867700262a14979828900a608840f581ff844a051418441eb8f12130c0f58b3e80a72b24542828905be3d0c5d0869103fe293c35085b704e60d1c5e48c5b06fe19bc3b5400da5fa19dc046808f22460da435d8013001a0a3c02982a90c5e088478e926120da064c13292010f2a214c28c83e721f6108c5d783950b5a098a154d21704fa19dc87b85c30a321e9c1f3889d15760ecc2438347079238aa029c08f06d2003414786770c4e4aa48688ea3102220fc0a981931056014c20890f680a7214c28c8fc31576278c02983470f4a1f4a101c3470f49003635886770026080c2e1851907ce29ec55d866b217a0b7c14487d11dc61d0c23e800d05510ade16f91f68407023c89183690c4e434429788530a323f0c02987d10e861f4c53d8b5515760b7c0f58289165a3f0c4f18723175d07fe35692d31c82161c1018b5c811b0234070419b875a2df2046c08d17a62c245da814d011e004c84a8ac9051a1c2c19f875d0ebe1bcc112862d25b6293c10d827306fa103c16e84b9012332ac0cd408d899e024484a808d03fe0cfc2fa41ff811e4b6c009836b0d7607fc2e188530a321e9c1f38abb07660adc23e84870b8a0f243338e4721f62eba15bc7fb0cf2198c25984af056a3b3472341ff90a614647e18abb175e199c95589e2811b4254419851903fe2904139808c83ff214c28c8fc303fd024604880e0844b0f2c19641cb94823e1c55d40918cee023c531801303964b1496d852f01222e7c5838bd315062b1c6368bb2812308944428091176a2b240a6870b0ec20cb2048c0910be9072e0e5855d23460cf415b822507262c245278c3315910e4e2fc90bd0f9611dc1c98a190e562a521c9d05722862902112c7791509072e41b81cb044a0f2c1c987788797125c5d043938bf2133487b4225882e2bd20e5c22503961de2112cba116122ed45278b63029a120c1fb83ee839742f43e584cf08ee1e0c145818b0a11024619f90be811f072c1c983cb0c1a243404781cb07260f2c2138ba3150e0c8c009863d13ea2f5413a8a870c1a2b2c348828905be02445288217068e193c30c874d1796074c7e285b717a102464fa8a8706ca48e4112891b01220e543cc8bca884f023c0e58393079627d45ea8275176e054c0a88145150e0c8c306891d0d7a004c33985130c0a2e0c17f82fd0dc2109c1fc8eb717a216145e583a318ca4974214442793ea2f542fe8ba3176e120c543846d16ca0fdc30b85050f121cd43b886370b563f145e58855086e1dd452843cb811e13521c9c08f08c90cb65d08bb526222d8a048c3a30d0248f2047c1cb0726023c0488bb30a2e080459e409183960e4c04780910403183448640918396023c1c9833124c2485c13e8b0f094a0c9c659809112022c14512408f88a6023c1008a8284270fe4494420193e20cb477280d1158d023e047820114e6144c53d42018c2a141c7c187dd0e8608049148513155508064eb82131359023e30a86890726004c33e808f0fda268436983270fbe1dc438885ab0a36296a047c08f03960e4c00984c51ff20c3c100836524723c7c89981a28403185434492171146131c4d68a0f1f0617f410b834f0fbe1d1c39a85ab1f4e3f14561408f87261854344814504021fb44d08a7b0da60c9c2fe82750906173c3ed85170e5e1ebc7848a6d0c76141430684610baa0fc4047842684030e4c1008ff9098908060a281cb0726185434483cb098a183410086d30fb63c2428384830a0a0fc41fb8929139e48a455245078d1a278a262c4a52452238c54f43cb861e185490b84c71146151c5828a0e872703842e188370d12072c1e586790026185497e839306ca48bc377885304021b4c87d85df159227cc43c82dd0d5508061b282210a5e11b477483f924363c8c100924c87274bf41c98a4f1eb22c121e5c3cb08a72e7c53b89df24522ad21e5d2f303960f2c41b845310a5130e3c487870f42294c5e48fc51f8616ac2cc44538c2a0d9428386b3098a2b245428f59176a1b4c24187db0f7a3c245e48681074639fc7e2858908a6162c11284c3028a49e45b144c58c2a17e426286d30e821e12262c6150a5e11b43f688d10bc20fe477487d31e4609ac93a43cb8a0e4bcc3598853106e0f2c5648a85149e2ed44f98f1106be09bc24185fd0fb61d1c3de85ab1f8a2f221e5c7ab0e2a151c3f688f507962aea0e5c4c503962bb4269c51315f113160e5863d03960d14262807e899b485495d87b683d717ec0f541cb89a6004c0e58b0b099a2bd4344867d160e185436987df0ee20f7c7fc830f136e1c442d58a950a3749bc43c4509948228f4517814d2621134e18a84d289d30ccc8f544d389a62f54565833f108640ec4fa44d3a2a2134c2838b9f156a2e447798e7d0e15134e262860709a513162838ef30fb61f8c7848e83108d13065178f871549072e26a888509820cf40e58833063e130419e86150bf2141c48b90010fb6190c73d82f1029a1312260d0950dde13a45858acb067e1302274c6ef212a454426044c59576423c4f144c18672))) (q (q (ReplayFast.packedGroup 6 0x1bf402b877b19fe0f3421a8cf8835f42c40d78ee6839f13942cf92b2835715e40d541cb8656269209dc2cf1a8904c61ee84e2823b058c68740fb8ec6043c84091611e5103e6555834b1705032e1a281ca818b032c2b540a39ad2058c68c40358dda00d203cc10f021a420408e403581c200042ad848526ba13dc33b91330965005623184ea8003099400683df00f20cd43768213000200d400a8369066e003419186bb1b76028c6d082df046d028e1918c170d461a5c3b1813b1b72344c6a380fd097e14945b8401580f24b1400686bb25b21bac2ec85e70bc6028c00a80c481471a5c051403580f2000496283350dda003410983230d7600d41b4833701f2368416f80fb040e363c2928d3281f70c8c19b8c170cee31742d440f986460cdc35185a8806b19dc03c92c50d764b6437585d90bc6028c01a80c587aa069c09e906f0f761cec4ae856d2239028e09d92f7008701ac44940358bce00568c0832e800301e419a86ed01c203e403c83350dbe1b743768213000200d419d8fed24ee3f5434e8193089a3f0c1668015053900d607c8001044211bc33b8079066a1b7c36e855d04261a8c7eb81cf24ee3f540a981930cc209a425a8ecd0069000633b8079066a1b7c0e780fb00f20cd436f80f9060e0c8c6d88c170aba084c20286bb02ea1a8c350861b02763f5c6dc8dbd1b1e351c689838502620f6c0fd80430062064c66e8241018a1bec79386f90e521c5c7a882a7014636d40008ecd1b65073e03c83350dda0cea07cc079066a1bb40708079066a1bb40068323066e305c36f855d0d7619dc07c81cf0d3a081c8db8c5d0f761502103c29d23f2081c33d90db038d073e03c86ed066e1b7c36e86bb039e110c09f91b6839f4b5c0c98fdd226903e603c83350dda0c8c19b8c170dbe1aec07c91b720de04fc34e40f980f20cd437683370dbe03e407dc27d0d3903e603c83350dda0cdc1918d1301f603e433b8c170aba084c35d81750d461a842c38db91f8a36f41ed813b1a8e0e14032819311b20f0466e8c0f1b6a09f40e78c95232a3acc17a43858cf630f496e4335864636fc19d8f770425050e0a185008427084c132c0790dda13a476b83692061098e19f834114422842109c80b00190626139818880f3084c03c83930019084e03c800d04260f7a11bc5250a3e2aba109c079001a2244191853b01a214942868abe80f301e400641218d1e187c1324079824210bc09080790a1a2f0a03cc50d04260c8c0908a4704e64adc1c1876913da17f413986190e6a1dc403c92270c6e06f49a58bbc8427048438783230242098c286821316b627b4233861704ea17f431d87b91d0608dc1c24121866a0f2c19a8121066a1fb4208850d26c21f7c3b8861514062c14139830f266e0fbc5354411a6c21f7c3b8833504c614341b2861514b20d2c2088ee904d64cdc53582138c1a084a208c7ed0abe372219ac323066a105c7728410882f0cd419182630c2a105c29a846d08a6185421b4453956628ec43d919a886f09cc8cd8ab2882f0cd419180d10a1a2aca19ac3230a76034419a850d15790cd6191853b01a20cd49b087df0ee214ec40b8615064603442868263141a18344d582750bfa084c31d8467154510460688ab684c710441318a7915ee2e64191814d082d098e20882630a1a2e52131c4110796104419182630dfe10da131c3230c2a104414582630a6a05342e44417882e2ae221bc0d1152110be2868a80884f148c2868adc882f0cfc16f870488230ccc20883330dae1c3c29d83230a4614342318add138a1854431828b02d21722208c41107df3fe41f744118a461434535440f88ce2dd21f7c50d0a3e29c21f3c5870d590f7e292850d14fd0f2e2868a7487933f1488b8c64876f19d42de83a0872714942868bc484c7098c5ca437d81364d3404e401584fa398c00a43539abe05a4648432d865a35821a7cd6102ca3442196c16919250c261a7858285b721c44e442a987c20bec725426583a60d1c14482df0e99098e4ee8a7524522aca130c42f2599090e3158264846f0b7c560410b8c4205341fb854b0215089631483b70b72168a101c21b06821c3209dc13b21c907fe14690371e9e0b6a0e5c34f04c1042e18a83531e321722047c315253d004e1a08860801b023c006801306d21bb40cb86e4811b2aac8948a9e802700340479367039600340478013011a2ad457a86ed0ce61aac8fa831505ba042a046c00d011e07fc047800d0396080c00984830dda19cc35591f505ba0c54046854512f5080e57c86ed23ea08da0ffc6ed040507863d992648397003404781e1173e2bd45c89367011e003435b8627169a0fdc30b8ab50e160cfc3ae873f03960dac51e821b1daa43cc0e8926317350786047800d26ce023c006801303c20cf41b586ed0ce64034353852f0b5616dc0ff8483011a080e7bb83de811b0c540a6808d0ebe1bcc28283f71eee26c20ffcaf917662aec5aa8a41175e1adc30b886b04e6086c2fb875d0e7e1dc4879908703d710bc31c41e1811e00340e5c6ed1e85042e57a8b9d05ae28f2046c1cb029a090a029c4c115c900360708837011a023c8918369001a2e845da8ac916c61ad41fb8053179e0784542828f13e617f40858a4f0c5e088478e906d028a064c112826920aa1e220f0c08f22462d8c5d083b30d222ed435a84830796) (ReplayFast.packedGroup 6 0x2e42bc857b26de2fd40538c25046600441298b6080630334277803102720a9c1bc4031819a000c1ca803100fa0f62018c03105fe1bb42b142ff86f200c41c286ee8063033401885e307aa099417f85b287ab0f5406643d998e2310474b43d5a1c201142b043cd819a000c1ca85db0d3e3b5c4608852879717ac00183950bb60f2c21288528797050432b89490a0222ac491883485ff0bfc5f040cd87961c1c06683cd01ca195c3fd914702110f365c583cb0e0e033432b87fb2776451c4a943cb819a195c2ed87fb171e0f0630280e0870f14ec29f88c6819b308c27780cd0006194424c80af00fe304c13a939913ad0e162f6865f0dbe215a1bccc17180a058c5fd435d8c6221621a7c05f00b211ea023c0470d9d0cd600d805b021105ae603816b183105b6665816d18fd066602584ef066a038c0cc43358cae1fec8c384ee810f176c2f58003072a10842bb8c1518024f2c31a808718210cbe60a812f18010b3605f85790afa079c16689fc84c7098c45e4309a1b6490a182c93b12890186900806085ff065481142f583ae157a166c2cd06ba02fa175c67921c90b3e00291ba859b02fc4a68960856720ac25942a780060e5491a925d11810a763be8d8e81a7034c6d04269825e04dc6a642238446350a132cbeb182e05b45fd42379cc60182109d03508b101561e88e4b03020152108cdb1186e351a0fccda305a63612005cfe7001507de89481f6823b04746c741f78cfa3d847f841af800e00420b3cc4101c1059638f850d0a4a260a059c9d102a600b2018c13902e10006018800102ca01e49d180b302ce010c7de416582ce00040598ead00863ef463581390002059c0b286730166010c7de858703260654756855900621a9c1088ed7050a11e489a85cd0d32485a005cdd71a4233a46a98fef0016377a0b2c0b302ce010c7de8ead00620cec0b240b38002059c01888290ec604fc8a680b282cf059c01881af000107ce33986cd03db04e435541af8ce6069e35581390d95063e9e2830482cf00c40008fa301c105966df8ca502da34820a8c4ab106d04b632986590cba1214794410f86fa44a4078410d89c604061ee84ae81eb345c0b28d6681cf1c3c2324079a2664d7403c40dfa2661682069cc9302ce3582068c1f303f207b46fa4057891a0a5c07a403589ca013c41c4031800200c402b803501a22a343c780d72266034c27283d90341034e06b91330ab23aa406f40d1827244cc08080d101a60f6490480df8f76041c24684e281a344cc0d085590f7607dc8db403580ae000422181390062015c1f090b501ae110c01a800103ee1bbc33986c5015e492c06885590fb2037c31880e70bd6105493940e792520cca06fc4b1070e01fa068c6ef0ce6035c86a890f07cd015e01880350dde1ae433980d10b2e015c2ed860d18d6221c7e840d1800200d437786730d7200c409c80d1226645e4080848502de2362068c0350dde1b1401883330002168409c86730d720bfc92e879505521734068810102de122c06f858700861e2c23c8759088a4822068d25d0b9a063c9a280d11dd20e1c1848a5681a3000486680e701bd00c601a80d100620434546403181a200c401a86ef0b2e015c35c86730bb6043c63540d1806200d400086ef0d721b0c09c80af01a20f8407d87fb021f398c7e840f98e6e1eba068c001006a04e437786c30d72034407d848509ea1fec096889c81a300c47ee80d081cf047c17540d181a20bec19940d1800200d401881390dde1b0c0578441061e392c073852f0ab200042d080d1085601fa068c03501f2144c53d8bb701a22aea073c031006a1bbc3618001027202bc72593510b4210ec07c851314f60b7c55d40afa43a1e443c94031806a000401880af18d644cc5468e051d5a45e4758848526ba19dc7cf8559095e1ab41c48ff90ddd02be0008139015e000408784850cee12bc1ca800302a23f5c0fb80e682a3043c33b8001090a12bc1ca8003015e44cc271935d0ab213d401880350d5a0e2459a80e70cc61bbc20e86c5248504b615988d4821f02bc01a81f70dde19cc07d40c1993e05a46b540af800204e401884410002168403f80af006211042e680010b4201fc31980ff0d424d441bc80c11c9502be21d851f0a1a119c2ac8b46806300d40578031021b110c37780ef81de03c6086810f00424242077cff906f902be0008139006a00040fb86ef0ce61b14057913301f612149ae87fb095e138c2ac91b71d9601a409f86ad0b3e2122057c0310002168407886a101de01fe057807e81e300c43e280010b4203c421d851f0a1a15642078b4681e300c41a7924b06f2018c060c33306ca485a031cd6502ca3452018c0350062015e3778597008f183491a4031800201f401a84bb02ea04e407881f70dde0ccc339815105f63ef4870923500b201a4060804318c20acc8db8485008e063c26b8ad51bae00c4247851f0a1a2dd413a89d48063015c03181af006225bc79384f30e2e35343da8d1a808f31840008069236e101402180c10976069c26d843b00ae1ccc6eb8063035e00c44b784f3008e3782031c25f242e018c0964031806200cc68542079a9e366c6d58d8911ba339a09ac56d1b31047608e8d5e80af04d402b40bb83ce0794011806b0175015e02b8da8826710d42188cf080af04cc68d404780ae011c0208cf880af)) (q (ReplayFast.packedGroup 6 0x78c539867913ae1bdc0de858d1dda182c59242cf83c629cc33c82cf06221a9c18cc6ed24190c462d5800d259e28d45558b7f242249943d88e7b10d50b3e35d8b7f03c629cc33c8011035e0b9c26592cf07aa2dcc51a8311059e1a7c80642cf8b562dfc30c81e314e619e40088b7305ce132c55586b724222df416783f70d3e39dc5a4431196fe4b3c51a86191556078c53986b724224b4c5be838d03a60c443cd82cf0a063862188d2cf16fe16b45bd89d706261092145c5d903e5078e188829b05162e0c00081e285172dfc1888319051611145c090bd0f9611dc0c58a3523ea3f244bb852f086e2dca18cc29b063200044bb431996e6053c908831106860d6c8398b831e7e1f5418c86ed17011116376829b05da13a221bc477029e0d0c432892c886b1afc0704425946a2aac3ce819a88434b3c006441d8ab210742978421084910c60858b60885f199c3c64425883a2ecc1a2852f26fa1f8c741842488570c5c35244258bba2eca210d319068a1b643ed8e7b10ce042c4e7441d8ab62edc28c8bd7083a144c5c1441d976e000435c84190b420ad428b8ff91681106e13a89c70a1a2712204c615068a0d8e10c840880130d440048362883319dc24281cc882f121427b85a1039a138c15a9132882b0d0c6b244138dda4c52208c3830ece1d9473d8e6b0c91032e51580ca87b305d41ec87d882e705cc93d433f8652402c13a8f1a8197032c19f417f9a3a332c0bf8d06881f106420981d487ff19a43338b84867f285419f8a1e83730d140dc43e987d24a9216dc87113220b6a1fdcf052426491a1f7c31525bd0fae0a488fe87cf29141398bc087bf2da41398a3087b348b44be42cf8aea086c3e4400380060b3a175c00305d50f560018f7c879b000c7e840ad800602b21e5c0030d3509560018254878b000c22d43c18006143a1dac0031115057e001815e849b000c126439b80062122093c003024d05be001816e8733000c872439580064b5a1c2c00318b90496001812486f3000c804432f80060ed2122c00304890bfe001880e85cf000c750423b800608ea052c00301490b960018812859b000c76e42bf80064cfa153c00323f50a060018f24800b000c002426580061f1a040c0030101098e00191b684a7000c859423d800646ea10fc003236907d6001868483e3000c87141ef800611720f4c00309ad075600185f2839b000c33141c980061af433b8fa3076a4d720ccc0030d7631320c3c3db0e4902ce7f680b282db18745df4167800604fc7f4869a82a3000c35e87c71fa1050e1a4818681570274936806b0155037600182be815741e404d809d04be008c05540cf82da3372066c371047d02e61a39042814f0e441ff4087890e19c2022c12f008900c630c803080e74d2440e405187f61452022c1ef05c900c61a08ed48007033400183950cbe176c2be803107d601cc022915f00a21a8c34f82c517fe4122028c073126a01160398045019a244c8a5805109ea32b2028c04500e60334018891301ae429c202841b00a2452c026814107d6000c2bc857b26de14042488c2b0d461a7c19780dd010d01ce00180cd008a00c4039915f05820e542f585db085215dc615869f047a30c2043c399183d01ce02280cd028200c41f581390a02035c24885790af64dbc00183950cae30ac351869f21c202749608405078a07a41608c29225a01441978733073501162ed804518820f02022c031019a17ac09c84ef01ae01140b389a70dda4384256845f08d90116066803107d604e4620814300e6197c2bb857d02ce269c37681c90ac60b240004031819a000c1ca85db006204e405340318062033400183950bd6176c0438425008a244c6568e6910a501160438003072a17ac2ed8425079a15dc2bc8045001a113c2868b31166645745974045819a00c404385db22be2e2c65684fd008a178c0ac9023121a1bac1e581cc814f23043028852810f0114066803102a2050400183951182021c83c88090341021e02280a701990116066803100060e542f585ed0cbe176c61580b9001a033c2128087031e244c3e08195008a32140fa82631835021e00080cd0d4600c41e685790afa0b045c581990f820654043415180060e54072821e819f033461580cf00221bb40a840cfa1c220f205cc0cd18561a8c01885ed245a0f548af80b912261f04022856700221b7c76481f5059902e6066803107aa457c9168c2b0d460f342bc857d05822e2c3e080450ace1b7c043c1f503ce021a018c3cd019a178c32e865f0cae15e42be857b0ca200c400081f1017204e46ad84f904ca0de475e815b083644bc06781d5093902e627780310002033432f85770afa02e403e8253017200c42bc857b019a4dbc00083cd0afa194435482e7225e2e1c74a920109b902e606681f1129200c42bc857b26de178c1bc8c25017211b414086ed067107c60188001079a033400183950cbe176c2be81f102723af474f82e7209107c62778031000203342f1865f0aee15f40f8807d03260654022855f0dca094e35189670591087e460914883e300c406691690002197c2bb857d01721a8c16481c9188201ca05cc379079a000c1ca85770af215f432886a903e24874897821f170e4f2c5ec4031819a19742bc857b006202e409c84f904ca0de420d84e70786438402240b989de033401880a79292) (ReplayFast.packedGroup 6 0x14841f9415f80a22af402881018a1620ca05ac0510a4a293204fc60b074639fc0af842880a3157431682f7020217e418b8051013e4b6c375833d016a283c5248a41051a199c0a68ff6816b1494080409f84e6027a028c10105ee01441398275016a4b6c3ce818b0a3a26520c5c6b70522283c525842b0cd20a343e890410902290205ac05104d61574340818b06d602d445c89bd0f524bea0c5c05104ea09cc08085251331027e18b85f90d6e186410d8341013d014608082f7062e17e435b855d0c5a1bac19e80510c32086c04fc1d90d8218fc32180e30316027c3ae87710bae4b341f88efc83b3086c30c86b70fa61f2c39f877108ee0924966864b013e1184943405185ee040418b855d0c5a1bac19e92c507060c5c2fc87690ece1dc473d86f10d82190c1778051036217441e4418990d63dd40c441018aba18b437592c502020bdc00688e5062a0cf413983830ece39ec435808f157d0406967855d0c5a04043ff811f07ee1d5419e82f7224609f47dc81d906720c4c6c741d9933627ec4d7878103c1047e97f8f0d077e08940ec8bef023e3932080cb250aba0fdc33b835b090a040415243918092013c1c888a1069d0fde96782f71f721d5419e83f7082e1004567873113f5105e50987311335100618a8247135e2afc7338f7510cd0fde1df8ffa873f3f147e185ab0b8e2bea17bc2f7094e0dac19e91230c5a0e7c57d83f70a4a2a5c2008769083e0622200c7a513750fde89183f6873f0bdc00084a706d6448c1cf83f78a4a28721cfc52504e6165454b81d3083e0e3619c827d071a382a0f0c68f04e61f5c11a879f0b9607821c2d2030ee61db21bcc68f03a643aa17bd123099e448c584429781ca0de214ac48509c1089e086935d0c8a16820fbc645070a1382033ce7b00cd04c61a88a988077020401d410d8cfa13dc8158131021a1ae420c82b5066507062b784b6826313dc33e913d1ff212147f981312055043633e810d029e070417b82590dda04320e0ce890dbe1b2a086c6b90832229c33e86b903823fe489e85a10c8a0e14242810c8383070411385650802009414b88a7090a19f435c841711f2114426881d50d8a07da0e0c295052e15940e087f709ea00b20e0c295052e229c2b28485073e0fdc01681c10776168432284a909c5105e33e86b9082d01de056807687ef19f402e805900b60544441439f852a0a5c33e8609247a0e7c18c802c87b305d417683d782b24b9a0a1c315028e4af438e81428263191409843d58dda1b9a1afc8e907b105fe4be864502fd0d6e27b801086ab250c4c4827506aa257c398895686ab26241aa898d064e17f413a89570d1621e4914834b02ca0b744a88747066209942d587e704764aca1aac70913160d541c7894a86ab262411c827d0e12262c13a83258dda367a0e4c52f039208ca18cc05900be11ec20543118506367a178c3d7026e1c0216cc2b503990b3e22583248597094c94b41b78926334a08bc1b7022d0b1e09c86ac83ff04e474e8f1704fa083c9d5825103fd08d630f81d30b35085e6ac8e4505a6385a101c8a1110d07c60f88f5a83ff40343138c4283c7012c7d2419b83e204aa0a7c4850cfa0b9a071c3410c1e062a05cc3690002212c0064017829e2bb4906819b146a275c136832701c6005c1988a72802f2aac14d8017170648340cd8a3513ae09b410b828905be048405c8b7d0c8e2dea071c27d1b1d02e619092270e8a1c8a00bc1e312ee00040a78aed051e19e400b81e312ee066c51a862311c2003421a8b8115560cc4345835f0db62dcc3ed8f09017220ec0a282cb04ca42c423e8f0d0a0a0fdc5a440b9802e066c51a8aab06be188c34586db0fbe1cfc5be80b913ad005e0a78aed03c625dc0068001086a2e04147833116e6152c5a489d70a5e066c51a862304da0c9c0ff872d058a0b2c00b830701c6363c106908483ff066c51a826d042e2aac90881bd216208d4786872f16fa1ce405c41e383c62dfa0f5c527058e229a0f1cb730a9e066c51a8b05064e275a0cdc19b000225dc0f18b8314e62aac16f832316fe48ec9c087e283c7066c0008977029e2bb40cd8a7315560e3c5c0939116fd066e0a78aed13ae48341c78331170649845558b7f12ee1a2c87c414f829e2e0c5558b7f24761f6c73d870b16e5053e555819b12ee0d541468b7f03c629cc33c82cf029e2db40088691022607ac35582dd05b21d2473d92bc83d7066c4bb81470dda2e040cd89771556053c5b681130d222dfc00882cf06aa0a340f18a730cf2484417881ff1fee1d743ad81d10cce1dc43a58b7b05b2109448282dd16fa1ab430981ea829f0c640a741eb8b563c0c4eb414f9556066c4bb8355051a0b3c0f582f10ebe1bcc10186bb03c629cc33c82ed233a3abc0a786ab169214bc1568b73039a0fdc9c942cf8626275a101cb7f035e0c640a741eb8336051c4bb414f9556066c4bb8355051a2dfc0f18a7305da46747578b490a5e2dcc0a7843707ee0bc43e5875f0de6141432093310f1a2e020cdcaab16fe1adc908819b0b56275c10c8797062609d43ae873f0ee20b3c5c086ed23ea4d8c51a8425169218641018b7b03d643ca167c42105230c5c5bf8a35084a4dec5bd419b93ae0c445bd81e314e60b3c1488aab16fe19e43cb83131e7e1f542178b810dda47d44478a351c82066a188caab16fe)))) (q (q (q (ReplayFast.packedGroup 6 0x28c02692a90492249c4468e1505aa074c67b836b10a1016e04c805f0aba03440ca805b007e006c00c801d003e0b0c14887a280bf041c068805f06dd041e04c80d1032a0dac02d80a3007e013c02493a705ea460a068c05f044a026202fc05d00b2017c13f805b04da367a02fc0990146013411582a30abd016e04c800100be0a3c02d80a3007e013c024855f0dde0cc40c785e90be2116202fc05b00b20174142805f04da0dbc0658d9080bf016c02c805d050a028c01f804f009a01241ae855e80b7026400080a302aa0c7402d805900320124025805d00be4b74454822b04ca025c13f826d007e173411d848e813306fc04c86ed01a10266051856302aa028c18e92a90ffa026408387f08133028c0aa831d00b200fc4008011037e013c00d8019009201742c7862d0426055c36680990fde11a40af8c4502c1041e0aa80a30fea200401f804f0d0d03462b180a3807e013c024804b09ea0cd40518107000206cc06881ff03c606ec1d886a3036907fe02c804d0032012402e8097050a0f84892825f04da016402e82850032025c2e640d1820e028c024804b01a1041e27a815506aa147c3f940a3807e041c205810709ea00fc027801b0032012402581b302ba067c0ff80a3122a08a6286890283ff233c28688ca81470cf400d801902ba0cd401f80a31136053413887c48147226c00d801902ba0cd401f81ff1216220413880a30fc107fe2868513002d041e00d80190092012c0ae81070ab60682083c155020d03462ad8c68807f07641a7860d01a2016402f84790d72006c00c803f089215640ab810d066a0e6c1f0403f83b20d3c30680d1007e19cc0aa924f03c6200400386ce81a305540ff80d1063907fe01f81ff044b016c02c80490096017402f88a9033d07fe01f81d9215e00020ecc387062e24620dfc15506522012083c35501a314343fc403f80b6016402e805f007e11e40688195072222a417d81070dde01647de8934836b0cd40b8410780b2017402f8479007e03440ca805b11522334486800081a33e6401fc05b007e016402e805f08f20d3c06892c1274d034602780490dde1b7c450403f80b60164026801b00320124025805d00be1ae4083867903b2068423c834f0aba15641fc84490c1a00340ea82150d9e025c14283e1061e0aec160835308520b8408480d110de0e8c18885c10922012c02c8019012e0cb4134804908720d4c1fc8155009e013401f82d71e6e08a40df83cf1e7e143483587e312064d844854107836a016c00d81070666110a0dac1b50092012c0d081d982aa200402c801900ba025c3f2828504ea0d4a0dac059003201740da81d900020d94141809704da0a7419881fe83b306d419e815500b6016402e805f100e055440086150a5e11849be87df0ee23cc43f241b582aa0da411586df100206d43f44155844a05d47cc815505da01640ba81d90092012c02f8b530dde0efc0bb840b063211e421f860d05ad0efe02c805d05090556112817500360064024804b02aa0332124c8f10492235a112c019003605d40ab804900960764112823e83b305d4024804b03b10ede0528ebc876313d46ad83350cc23af21c3c52509450e0e027804b1bb6353c6f4843d1ec50de61c3831c865314643fc431d801a0d5218bc50d120d0c46286888085ef013c0258e61097a396a177c10d0ac50b8602c805f254e18a423c42d784da0bfc4568275102909b6406882f04da2142115c36704550a46024804b0aba067c1b58290858701240278fee852306d4420422b8aaa08ac140428d90fa21140e988ec8427013c02482130ac109c647b84671205092e36a87af0e2109261d98926846b11d472a411f823e38d2112c6df16a507fe3778d9e83b33e644be41b580b2017411c8273062106c681584b109be1a041ee418b8dda057c3728011035e07fc573415f8dda4142090c6ed20c5047e67a84331c6d04463628c6a813f15a46cc4051a6ce00de028809f006e3b4401b8111259e027c02891230242047c2bf851105862bba090cb750a3a2eca08fc037013e2c8c08892cf013e06c4316855d0ffe0fe401b912302222bfc3aa833d259e027c02886bb023e0e4409083ff161a2e145ec828d043612040af41218ffe047c1fc86750c160edc13e81d5042a06d40908afb17120c744fc412193b60ca4136818b048e056c0908a648317074c347832904da08d470585ab058d00de04f8051006e2f4a0afc61f0d1e074c8dc9041075e1cf41254111813e014489184a706d6057c3ce811116262b4c5d68b8d17ba11fc2b9866d254227fa088c09f00a2448c088809f094e0dac0af879d00a20b0c0c58a3f156e488c5d3418b813e129c1b5815f0f3a0144761847f07fe17120afc4a706d6027c028912302be29545898933125e2b4c5d68be3171a2eac18a847f03a6187c2ba828d0d6e3e1c16b82470eba1d6c17082e304e21e843df87d70b3a19b41d885b482bf129c1b5809f00a2448c088818b02be14745cf418b862e2ab45c48a37048e09b44ec415f8cd211fc2e28ec282232bbc28e8b06816b187c9ae82a502220ebc1bc409f8aba18b49618051013e2f4c028809f15a629548918b1310d611dc3b2831523ba0e0c28683e6813f448c028809f15fa448c028809f0a162c1a04fc051224618b435d80b51066057c911818b07f2142c04f8bb88317) (ReplayFast.packedGroup 6 0xaf47f5407780020f1a02fc3ed08e200fa011c60b0d020e8c2c58fc507f210a479580d7012e0fb4960802309fe4ad408284b080a7265c14240379aca00dc0b48c96806f0d5487080630063191411f401d86922b2a00cc0190472004c018801d02b2485c11c827d1abd00760098019003a1bb4018823906aa485c13e8d5f0ce64dd47e9803707aa40bc03d84d902dd00de81191ea8063007433980130dda006411c83550d76051447581490d92089c90b827d14f603ec92c8016803b038400e8bd3176a006400983550d76121420c835b050e09cc1a69289161209945648a8506464a143b2871b01422d8c2ab8115016a2f3a00ec8370032004c1aa827325121464070801d15f1006601886bf003220da018c019149a004c1aa8bd30dda3c2c1ec8b06803300c400c801306aa00dc5278a4102764dd433981491332485c13e8a2f064e357c6c7854d1fa60bec0b78d9b09b201ea01bc013006200641aa80370a9205644ce8b08806f18bc00986bb1e1608841b386ed176a03844a78677090a0d6c2d080df1592099404383cd027e01dc00f81ef0d5900c600c84cf0d7e004c1aa851901c200762428abb04ca4e4453d401980260d5400c86ed07b10066009835505da056419c83ee802700049678013149a007409d801904ca293c2428a410a22005a00ed2cf003a43dc527401da59e283c2ad86ed26ca101c4cc8a2f149608642fe87970eba0a4c5204013802600745838ac710d611dc3b283411cce27c2009c013006e1bb497e4013800200c40098a9500320994564848503622aea009c55b000200c401b8013085a4b3c00e8053136e189c1a382730f4a1da43e9837f05ba017c584852b1f2a4834581839f030900760008019003a0992029c27315f6074c376838c806f09cc96785e4806300c418a803708ee1d941a0827306fe0b7402f40379f0e023c55d4031806e00c40478bb480630c54139834104361d7439f803103a22b241d68bcf0c4e498c0484037806e086c35b86190bf20c7c029875d1e7e1dc43ea878d0c7e190c3d385d704e609840714053863e0bb400092cf0d763e1c0c881f5241a19a4029885f1575037e24280de8363144490640df84ca037a0d4c8b50ac622da0c5c3f5032a10ea0c4c6ed01a206bc34c41858d7619dc1ad8419054a3fcc2d0818507120ac4356405d860e01720c2c485052a44cc0d840a38eca028a019c03319c9059e453800080130024286801682c70fe417f4161800208ca0adc4b3094212c20aac327251904ee50c850d142d04d615483d1030a4d12092c8e90fb203dc0bf41079aca058c68a40678686028c19f87670c86019a061c615049502ce00b81db001327545ba800901862de2004c0b312ea1bb400483d715d502ce4a380b281a31bb48f540c38c2a0024575834506260d8a05cc15907dd028e1a187ac801302e4519800916ea09cc4ea827d064e363a004c0a301862de405c8a33000225d44ea8009002d030e00b80c30dda076a061cb75017217fc51940bb87d2179205cc0bb16f20e3c5bb80c314e202e44ba8aa927222dd2061c0bb16f24b2407040b981762de405c80e0817702ec4ba800124c20cc407040bb95522dd434590f913a9028e19880a281734b2400040b396ea28cc13986ed0bc9028e5bb8525002d02660de875680eb04f4092406b890a19dc7d181670b41017e376828b0315006600c80b880bb0064059405b80320c2202cc0190565013e00c815a80570064015404d8032490a025c01904f5012600c882c80830064415402d803200b201fc01900e900ce2b78ce2803f007c61f81f8803f04ec6a4401d890a0382009d2c500261bb400e827d00020da401b829b003e00cc2788a30806700dc1a38aa70a322a8a00fc993006628c4553801f16cd00ce2928a2f132614945af8aa5003f0e140e981e11c1a16c42d780bb2162079c81981e519de37e401181a91c3601ac020803303860b8c04b8721196a030c37d401d8dda00dc00f86ed006e0074009803f14620f7c22a8aa6807f1bb401b801d002613c42928b5f075a2a92009c6ed006e43441b4836b083e189c00f803f002614940c48a3080272d8c0098a2e803f007c572403f9416004c553401f8a4a2ba200ec32b062a2ba200dcd9b026a365a00cc1d900961bb402592a90092013c01f805b08ae055400d8019003a007c02687f10f46234c861886d10ee210444b881b04de0c6c123404d8146055418e804b0146013429c805f00220342026c04b2552016c051803f02aa0164026805d0fea23c4861846704fe2114146881f04de383a025c1550146012c024804f007e016c22b88f306f2028c024804f007e016c22b843d118d012e024804f007e016c22b804b11b60554024804f007e016c22b801f003a006400d87a30132028c1bc810701460124027803f00b6115c1c141078092013c01f805b08ae013434f85a723ae234a04cc1d90092013c01f805b08ae028c0aa831d06f20bdc72f8969225222ca025c05b007e013c02488a5020e24dc0518155063a026402541078146055408382290639041e2a8804b80b6028c01f8155009e0134025831d08ce034472a86a30d3e0ecc10b85a71111034602d803f009e01240258467046a06da04cc049009e00fc02d8457014605541bc88f30a72236a02fc049009e00fc02d845711ae012c0db81551002)) (q (ReplayFast.packedGroup 6 0x40ac80351d623ab403c8e6302c2366c6d5837b0ba636ea01ac0431be2010c023800102b247ac35c8233022e072409c8631034a0a9c01a4047800205648f582fb0ce6011c312808302ae03cc093404784fa063a021c6730002056401886b9268a045c12981570106010c01d827d0062000430285cd026a0c12021c1110063000435c803100fa055c33982528063043c376803100ae1ae4018810f0ce60004021832f0ac6159435180ef0bd218c422883731256138a021c10f00621a8c07790e10002010c04b80211fae3f7c4be8355087642d402384b10011015e021809c8063020404d860d0062027403480bf0ce61ae41e080ef21c2000415f80950aca158c177816307f2116407883730776015c924802c812b19cc00086b90062027403482bf21c225f41aa80810136183405f86730d7200c41e080ef0c0a10ec09c80ad02190206018809d021e1ae404080950d8a07d204ec6b9013a025c3068080817f1bb40874031821e1bb405f810f21c2000401880eb04ba18c42358117000204943ec8645040d03ae0008372806319cc2f480bf01de438400086b924920c343308123028a077c0a380fb0c8a03ac01882ef02c2081a0a3c0012496018c52b83510609051633980bf01de4384000806f04ce051c925823f0609048e2f480ef0002492405f90e10c62242408b856504ce1f6205fc0ef21c2000435c827d1cc63ccc8fc926d1f7e035415087930c1a00841fe8081041a083c091803b014a0a043158eed047e007c08b8565017e25646f740ef80020ccc0ac80ef0885043e0008197021e267c19981591b1e038c6b1410f8002061408785630ac218b40af8043013a40d40a2410f830a000408791eb03b604e476b81a5801219cc304860d1d0207620afc673034e00040c281a50ac6057c0088e97225200520d2c6b9013a025c306808103e64c4c2b14197a4da035492b860d2252487435781f3034906160c281970dc5061600081851be2072410dc0470011085e35c82968427089c0b3c51f0165030e242867d0b4205bc0b380ea8133086430a83130daa030c39785ab01323bb2051c3130a6e10dc0514189831236620fbc1591ada1b7c82f410d82c21f62075c6b903ee043407d4035a426055c075803483ff1ae433981cc83f716b41cb40c98b4a03244df8467139107e6376905283eb2a341be844283df3cd4458413d827a0e62098c80312aa0d0c09841eb80d61ae4198828f036200aa090c121060906e60dc8a0683cf0d5c90c8e7d07a5079635c860d24a6112415341db8ce61214093810c831f0c146cf4185866631f207ec89f1355023615c8eec808f124407e84910d7a19cc046806b0662229c857828f0362243402381eb060618348559213031e398c443926103b610ec90b408d8ce6124435e8001030a1bb478580d104b202347bb80fb04fa0b6c81193551f15061633984910d7a03ec0c241e38ac60d7a0c2c00109221af428f807f0a2614a41aa89e3176e2cb413a83510c1a343c0c28d1504fa095c16640478662229c0238c6a81fb002428f85130a5203f4596820114f507660ec8dd10936345a0f0c6090a4e0fea0dfc6730dda158c90981bf066204b409341bf8ce606fc330893906020544731869c837f19cc35c841903d603ea099c17505da0564376834311d641c208fc6ed037d00e608f81330071076e17d8ccf00fa0c040ca80010362027c00684192122087a0ecc499093e346a0e9c41f1099070e01f91d0837f01ac27440cd82b2438406641bb9c7a1b7c71d41b78c5e3b9a0dac67905b106c635183b6830f0d846c740f59fe600aa064c46911f900be0fd802f0192061c3f5405f81ea017c790403b8c6200ea0c4c3771b7105ce8708b5282b7191441441458d7a183444a841305f20752071c0b504ea038a0a1c3a91ff20e9a090c17324fd04260848b570a622d42084c5390a662e5202cd31d0106484c072805881eb3f141d1860b1e4210a41f690d481bf106415a85a08157037c9ae40a5849a09f2046c08d00d602947568eb122f2469c19982fb046d0296202808d246a4e8a046c40500d63d849d38119013a043c04d87c500da009420683a701e901ae03580a50cfe118a035c0a5011a4cc4198806b158e2c1c006831d173e050c1b8852f1d5d02960469331066219fc33c8f610d720294035800d06e206bc3558121055a0aec1e5815b20ce20a2035c67f266219e435c81390d4e01ac00b85130a522cb2052c08d26620cc433f86b901560dc40528699219206540db8828814b0dc408c93a3274e0ad40ca80a509f502ae33f93310cf206bc0c486ab02320aec9d1408d8cfe02ac79a926d053e02ac73193310cfe49b49d393a301ca0424248814503620c3c19881b5011a2cf45a0889f15bd02ae33f8d9f0156485c29182da815719e436385d926620cc433f80ab274e4e8c4888c76836b19fc0dd81b50d3106ee35c93310cfe06c41988dcb019602ac9d181b7856a02920dacf351b3e06ce00a8523083506c633c825883230c4c2044107820e36c20c2c2a918d5028632980a080770a9c01d40ad847602b2009c0130019052632d82ea80b7183402d41478d7a0afa09dcda11a8e0b4c6c1403f89fa13fc01f4115a30e3e8c89640ed824604a424680ed05cd038e1f5932f15f902d645d814d028e2502050c485047902462c888be811f) (ReplayFast.packedGroup 6 0x176436780bf002e002c03281590c6209f4018803d006600d404f403d802e002c0ac80cb031500c600486790bb21b3c15a80bf0d7210640188559087500ee00580090cf21ae40d540338892157a00bc00b00ca436c0ac80090cf21ae400682530596057400b860d072a00ec30680090cf21ae4129804d00661b3c3ca80df0062173201dc6b9242e00ec02b804704ea2f542188b068063002433c91af2156461c16387bb23d2482200bc02d0016002433c86b902b20034129815d0106022416590db006200cc00b86a1007a42ac8c38e63008644f46678f2d228a485c1628243032a422a021c00b006200f48558e63230e00b40ac800d0d72002433c82cb0066005c35080650d8a06d416083950d06451431581cf242e0d640ca8d90807b00b4018800b02b2003435c80090cf20b2c01980170d42094c0ae808b00ca436c635830f0d8a0e543088043007a11cc22080c5019222f404c822c807b003435c8559007607bc01e4043801a002435c8f2d059219844f0859f07c60f0c77a803b007b485c2e640338272010c6354017801601940ac800d00663f3400b80090cf21ae4129815d01060b2c86d86ad174a037463580ff0d8a0e542758ecf007a18ac31485a7077209f423980db009d00f629488e68067002433c83a507561ab4046913c8063002c0ac800d001219e435c84f7083212144f08031255a0ac41578fa11dda0f72018c00b02b2003427b8065001219e435c80df1fe644f4883402d80d60022005c00b005a2a34302860d24d900b60058e63001219e435c802d023e00c406f821f07c204e40574031801a0c7411981e2805b00b4005827d001219e435c803100d60f843628fbf01aa4874166803b00a6495c12b92ad058e018c09e855f1d1604c2018c02d00161bb40cb8ed2805b047c0058e6300120ad401282bb05823ccc13e86b900d61b1405f802d078a44b4018843b1d1644fc06c81a90076025a018c00905823bb403586c5057609f411c8f330d72158c2af817503460674216803b014a09447df843f07f20e2c0fe832d115e03040638033061646ac054402d9cc60094799827d001219e435c80e9256608f40028795090e164c21d8ef50abe4a2c01d802c804b1ae405081fe8017002433c86b9001600941a9924b057602fc018809f091e035c1e08449121e1ab2018c00b004a00c492580f706a6438401e8017230e05dc1aa831d03421074269403d80121ae406f800d063a0bbc0bf4025801600c46cf829d023a00f400486790c0a44f42ec860d013a026c42d806d004a050c07a86b909ee003418e8075019900f6005829d21c204740188d9f00121ae401e852f00960b940d8804302823fe41778149033e0cf421380e7062a1042025c00b053a1814247860d023100f608e8d9b030e010c04f4031864a002e018800b01022bf2005c00900d600c400589b921c2012c286807d07d2038c01e80090d7201fc00a8ff900f2037c4c7806280972ecc04a801300950256099835480fb00c44dc850d1ac60fa44f4807f007a359403c821313022e5429e855303ee2f0a03cc9e900121ae41b580df00f22f0a01ec343068a26044a38bc2806309d401e80951ae200c403e8d71006214344a08057082a084c28f89dd016614f409281f705dd025613a80471ae2025428680b50dda27b205ac31501f9025613a807d008d00f613a800b016a011c04a807d0012035c08c86b90782118413a8679029a0fa4318862f0c56435448789cd13da279c1d0853f068a00f40fd8898812b09d405a804702ea002c870800900d601f43768275029a209441083e902960c54004827904e609dc35c89ed068a147c0d980b31ff2037c4ee88d126c21a243f18e83070202546718571231e04dc2769038812b4d843ee877f0d12183430a800905361ae42b78467139a18c41fc81d703aa0ebc10a84c9222a1c6203ec50d00f9011e4f189b70026011a005c00900d6002c03e80950a1a26da04ac00b00fa09d4040c50d160d01f64da827515f9002e376831507c2002c004804b00fa27a44f6827904ee2a3416082bb017e020404a8d5c817f1ae41da4081865a27a430a88251042002414d80c1010244544d54081826e172c10e81ad031a03e4040409582d23232040c1370e421c9c37d82f107b64cd203ec057062a0f8413a8bc300fa39945998ff902cd01f600486b9056a01fc20c8079957a3b940f3405793c609d45d9404b862a0534286800d242e011c13a821917aa100c179810b1e7e2d843f1804b1a71011e0a6831513e227d444f89ac80871ae427b82e48017038c0048c8b0016010c1178d5d05820f82021c0e31ae21bb401881a90a1a084a018c355026626da005c0e31916358c118893500160c544db400b8dda08c4018800b0cf6038c35c875305de03741bd80d280630c5449e400b862a26d2004c0090dda002a004c673001200c400086b907c2010c19980fb05de030c0b088b6808700c40048a8c8017002401893a6801300240008159071e09f400582fb0826006419280358a1a0fa2005c0d10013002c01a800102b206fc004803118d5002600080350ce61ae42b1825302ae15940ac82fd027205bc20c812d03ca0784004919903b1002e01a86730d7200042b18253263a055c2b28159006247ac17d82fd03da04e40ed81e91d5a0cbc0d282a70892031c40c800a806b))) (q (q (ReplayFast.packedGroup 6 0x1af404b9249013600b433b804105fa016465389110f2a108c0028054802f005c00d4021802e006c1b38f1d004e00842b0402786ce01e4009802708de0054286804f08ce088478e8015003206bc35e802d01364c743298661007e02bc7318c510846000c2204027802e01e403f850d00a5008600c802d090a025a00dc09d14821464029401980423f54110922f0c5e006c00c81750d7a00540138029006a00bc21a40358192005428c8abb0692318c53d4029804e008478e852f1e1648bc00c8015005200d4023806d04ea0d2416f8e211fba06ea01ac02700423f54110862f003600640ba86bd002a025c017c35b12363c7c4918541005e103c79a4029809a14340354027804248bc05a402184fa00d46c7801706560c9c025401b802e49dc13e903f006a363c195804b064201f200cc099002a025c1ad808700ba002200bc017047209f200bc01504e6017c35e8075002e006436f807b04464c741298677012d006600b807502ea017c11c86bd2506060c7e9809323460bec1808d8f016a029c0d8801a802f01d40ba805f04721af40148039004200640ba80391e2a005c01340218042006604f801880731a540f8402980be1b7c03a817504720f9404280c31e2a3b7c3aa80190f76123a013c239002a066c094812b0d2601c403780690052009c0ef91df0072080c23c403988ae006c01c8a6f00ae0adc552408580421d5404280bd0caa01a40764021825204ac034802080eb01d4050c0cb00f31494009407580ea004c1b48073068e3642039c50d0101017e00a8049847217fa01fc367036d008e32c80a0802b00540808078802b017c55e8bb3014a1f54741801514864e244f4401580e62bf40248981017e2ecc05287d30f4201445ab8023172a00fc05982211e3a18bc05b82652546054c00a804103a207740b640b7809202da05fcabd17860d2c5e1807315fa01244c08abd00462e5434889e90cca02340488a4280e72af45d980a50f9611dc3cb89e880932ecc024805f0149012603c832b007e02cc33b8023157a1f2c7359059178605d435d819b0faa3a0c5ca853d02264b1c42e82dd04d601ca011cabd007e01e40598485009202fc4c0832b04ca29f433582df00464e043ea40bf809200fc059848504ca0002024cafd00920c7c03c4049976602943e5847715fa01e418f8049157a093c30092cf1301012657e803f01662af403c8bc3063e125429686670b422ccc0248bb8816f00044c04023807e02cc03c8f950d822ee43018022814b00fc05980791f2a14845dc802380462cca01fc52b00f1008e7e280a5007e008c0608e7f0416071c0248001242615843ec405f865601e2024c03f134601e4024851913d1012601f80790092146453e40499cfe06f407b80790cd639e43e8874305560a247dd403f9cfe07147e2820b0746182c02f8a1b096212240248f210852035c01f405f9cfe07147e2820b02060414024805e814b0e8c34084f71fe502461b28dca811f4c7c78a906c8107438405f867b061e43849e38a8c8043008405b4079814a01e203bc209011d00be06980d10d3a30646c78dbf01221a8c0c4802f027e098a017c6a11b7a000464a8c190cf601dc1228157214a020c06280cf1a8e09040c0802e8123034c6df869d0d420ba46358dbd0cf2363c64a8c19057a0ac46bc8003045e02446d940d381a20ddc66740d1a65a36c2066c32b1b7d01d61aa850d00e9032e2928354805b00b404540c98a320322016c2650059032629289e2818f056496f40c59fc24d5c7ef40c39abe36440be8cd8806b00d490b4085810a3f4c18640c182122ecc1ce8b9e810b088404240bf82f636ea004c00902c902d600481ca815300241c940a780124bf2052c0090955027600488e48137002414c40998012214a04bc00901c102560048fb8811b0024377408b80120ce2044c009152d02060048abe80ff0024522407d8012281203cc00917a501d6004898280db0024564406b80122a12032c00917ad018e0048ad680b70024584405780122d8a029c009149d013e0048b58809b002453f404b8012266a023c00913e5010e0048bba807b002419b403b84b649fa019c009083d00c669f8169191100b6004833a804b26b40048525135d005e35d825512f900560c98c668017074c004c0090016229c005821b002a0024005828f0d7210640f540158012002c1988679002a0c0c0fc401580160024198838f04fa0a3c00a9237029e2c3c76488c906d2005c041802d0dbe0484667401780160024198836921ba48dc33c80410331005600482010017047c00580090cf21ae4165800b02b20024035802521b6019400b801518d600c4362803b00664d140ca8e4b0a1a06e2019c0090cf21ae4297843b02724dbc2368253014d0056012800900d6005c005806502b21ae492e8c6b0d8a00c401d850d0a3e005405980df00664d14381846c8067005c005925d0a1a00940ac81950372392a018c025002e002c0ac827d0b9a295c1f48535268a06540658e4a804b005c0058025042e183400ac0150a1a148c21380e703222712012c00b01ca05740418c790012005c0ac817500ca436c33c86b90bb21b3c8d780bf056a0b0401880330876016c01e855f0076106401282c70d064512019c0090cf2176436782b5235e1eec8668c51004a157c236912d1d9e081a018c0090cf2) (ReplayFast.packedGroup 5 0xfa00cc6bb0c8a006c0cd4013811a0046004800b0079003600181b50041002e00180130da2023400590190021002e00986d1011a002c0018019001a4e8c00e852f003e0b7418785250a1a21cc040401f8016004c368808d003200349d1801d032a018200ed25d21910066005801a8027002c00d8013002e02a40324017800a003a009c5250006003418e80170026406400c4013801a004a00bc01d002700140ac400b800646bc005800f000a02348f7802c802300241a88dca801f022c001400b800604e400588270769002e00881af001a1494286808b0152020405d834b0121000e020800b0006001409f8ec7015a0544011802a80070104005813f1d8e01dc01082b10066005c35d81cd000603740118dbf0d42003c00f80130a4a35e46d98dbd0b02010a009c013063a02e457c401f8a1a004c18e8519018e143402d400b8082002c00b808d022a007c6d780cd15ce0c541ba80891b9628b42dd401f803e0104005808d022a0004930911321620a6c0ba808d1aa636bc2dd8d8b025e01143a88713023612ec00680cd00e5007e020800b011a04546a98daf004a16ec1688dcb06e60944573400b8082001401086790052011c356800b0c8a00240028021007e0d2400f80331b6204ec017803a803f0db4102801e8017001401086790082011c35680510016450400980330a81011e35d835b05c900a600280210cf21aec355802905c9002e0ba800b0d39010602380330081011e002808d02e1010600b80050d76008433c8443059631aa012c009008200fc031835100da150c9be87e31d0605540124041807e0024066804106a2372c80c803c8083302c01fc03f0bea00fc00a80050a1600245498067019100fe00a8005011201b400480810146009201ec17502b605cc9d3401180220232003c03f004219e401e80070c8a025c259902b1045001e01f80210cf200f400381f0807f025c01e80ab0c8a04a4411806f00d2070a003c009077a1aec0038117184d001e01f8447184e1aec32c823309be0054003816a807f1af44f788eb180d00f601e800912fa022c041403d8012001404680b0807300247c290e1065900be36f808c804300040ac803d133e0084017403587da0b3a017cc7d133e0004004802f042244cc33d81071ac605f48708cdc805f267c0008dbb0dbe0dc2014c35b0edd0086000800902f620c48998a5c8037168404b400b8042002c04680490035002e004836500420234005402180120dac13e80a1012a0014019808b1b1d00660468dca802f02346df40058132008402880090042014400b919f0c5a023c00a801106ce00640028f1c804f07040bc40058442)) (q (ReplayFast.packedGroup 1 0x20a2003c0050002099400740058016000c00480070022004c35d8005035e1b7c0108679003208fc87083e10062003415d92b3007200d4013803705a2) (ReplayFast.packedGroup 0 0x15000a001c00b80010016000c046800923de08ec41440098576))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27841 : (runProg 6 (evenMask 217) (s27841,get4 s27841 0) p27841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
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
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h46 h64 h78 h80 h86 h91 h96 h109 h112 h120 h123 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27841 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4108 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1002 68),(R (R Z5189 u86 86) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1913 117),(R (R Z6174 u16 16) u80 80),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2760 53),(R Z7511 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4340 u91 91) u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5396 u109 109),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R u57 Z2089 57),Z6725,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2980 121)⟩,⟨⟨Z470,(R (R Z4634 u109 109) u120 120),Z470,Z470⟩,⟨Z1485,(R Z5565 u109 109),Z1485,Z1485⟩,⟨(R Z2290 u112 112),(R Z7035 u64 64),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3357⟩,⟨⟨Z722,(R (R Z5032 u109 109) u120 120),Z722,Z722⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z5772 u112 112),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2576,(R (R Z7412 u16 16) u80 80),Z2576,Z2576⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4157 u86 86) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1064 117),Z5247,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1971 u110 110),(R (R Z6326 u16 16) u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2820 53),Z7643,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z301,(R Z4392 u109 109),Z301,Z301⟩,⟨Z1302,(R Z5448 u91 91),Z1302,Z1302⟩,⟨Z2164,(R (R Z6790 u16 16) u80 80),Z2164,Z2164⟩,(R u124 Z3096 124)⟩,⟨⟨Z532,Z4686,Z532,Z532⟩,⟨(R u32 Z1511 32),(R Z5664 u109 109),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u46 Z2362 46),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3489⟩,⟨⟨(R Z753 u80 80),(R (R Z5081 u86 86) u112 112),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1750,(R Z5800 u112 112),Z1750,Z1750⟩,⟨Z2649,(R (R Z7434 u16 16) u80 80),Z2649,Z2649⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4212,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1137,(R (R Z5285 u109 109) u112 112),Z1137,Z1137⟩,⟨Z2007,Z6425,Z2007,Z2007⟩,⟨(R u57 Z2917 57),Z7707,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z334,(R Z4498 u120 120),Z334,Z334⟩,⟨Z1331,(R (R Z5487 u91 91) u109 109),Z1331,Z1331⟩,⟨Z2198,Z6860,Z2198,Z2198⟩,(R Z3180 u64 64)⟩,⟨⟨(R u68 Z587 68),(R (R Z4913 u86 86) u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1555 32),(R Z5692 u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2410,(R (R Z7189 u16 16) u80 80),Z2410,Z2410⟩,Z3543⟩,⟨⟨Z885,(R Z5128 u86 86),Z885,Z885⟩,⟨Z1813,(R (R Z5833 u109 109) u120 120),Z1813,Z1813⟩,⟨(R Z2715 u120 120),(R (R Z7453 u16 16) u80 80),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4274,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1177,(R Z5332 u109 109),Z1177,Z1177⟩,⟨Z2030,Z6506,Z2030,Z2030⟩,⟨(R u121 Z2944 121),(R Z7847 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4564 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1399 32),(R Z5528 u120 120),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2238 u123 123),(R (R Z6939 u16 16) u80 80),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3257⟩,⟨⟨(R u14 Z657 14),(R Z4975 u120 120),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1572,(R (R Z5734 u112 112) u120 120),Z1572,Z1572⟩,⟨(R (R Z2449 u109 109) u112 112),(R (R Z7296 u16 16) u80 80),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3596⟩,⟨⟨Z966,(R Z5164 u86 86),Z966,Z966⟩,⟨(R u68 Z1853 68),Z5862,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),(R (R Z7474 u16 16) u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4120,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1010 68),(R Z5208 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1931,Z6242,Z1931,Z1931⟩,⟨(R u117 Z2784 117),Z7567,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4352 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1239 57),Z5407,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2119 121),(R (R Z6749 u16 16) u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z488 u78 78),(R Z4646 u109 109),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1497,(R Z5570 u112 112),Z1497,Z1497⟩,⟨(R u46 Z2350 46),Z7062,(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3385⟩,⟨⟨(R Z729 u16 16),(R (R Z5038 u112 112) u120 120),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨(R u65 Z1689 65),(R Z5779 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2599,(R (R Z7420 u16 16) u80 80),Z2599,Z2599⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4166 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1070 u86 86),Z5256,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1975 u110 110),(R (R Z6342 u16 16) u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2844 117),Z7652,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z306,Z4402,Z306,Z306⟩,⟨Z1311,(R (R Z5465 u91 91) u109 109),Z1311,Z1311⟩,⟨Z2177,Z6796,Z2177,Z2177⟩,(R u124 (R Z3100 u123 123) 124)⟩,⟨⟨(R Z544 u91 91),Z4702,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1515 32),(R Z5673 u112 112),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u46 (R u14 Z2366 14) 46),Z7092,(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,Z3498⟩,⟨⟨Z811,(R (R Z5090 u86 86) u91 91),Z811,Z811⟩,⟨Z1762,Z5806,Z1762,Z1762⟩,⟨(R Z2665 u123 123),(R (R Z7439 u16 16) u80 80),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4226 u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1153,(R Z5292 u112 112),Z1153,Z1153⟩,⟨Z2011,Z6453,Z2011,Z2011⟩,⟨(R u57 Z2922 57),(R Z7740 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4522 u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1338,(R (R Z5492 u91 91) u112 112),Z1338,Z1338⟩,⟨Z2214,(R Z6883 u64 64),Z2214,Z2214⟩,Z3206⟩,⟨⟨(R u14 Z603 14),(R Z4920 u86 86),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u32 Z1559 32),(R Z5710 u112 112),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2414,(R (R Z7193 u16 16) u80 80),Z2414,Z2414⟩,Z3574⟩,⟨⟨(R Z913 u86 86),(R (R Z5134 u86 86) u120 120),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1817,(R Z5841 u112 112),Z1817,Z1817⟩,⟨(R u53 Z2724 53),(R (R Z7458 u16 16) u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4290,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1181,Z5352,Z1181,Z1181⟩,⟨Z2044,(R Z6626 u64 64),Z2044,Z2044⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z422 65),(R Z4590 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u124 Z1436 124),Z5540,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2242,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2242,Z2242⟩,Z3261⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R Z4995 u112 112),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1595,(R Z5748 u120 120),Z1595,Z1595⟩,⟨(R u46 Z2455 46),(R (R Z7301 u16 16) u80 80),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3617⟩,⟨⟨Z970,(R (R (R Z5168 u86 86) u109 109) u120 120),Z970,Z970⟩,⟨(R u68 Z1860 68),(R Z5871 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2745 117),(R (R Z7480 u16 16) u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4130 u86 86) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),(R (R Z5218 u91 91) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u46 Z1942 46),(R (R Z6298 u16 16) u80 80),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2806,Z7576,Z2806,Z2806⟩⟩,⟨⟨(R u14 Z248 14),(R Z4366 u91 91),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u121 Z1270 121),(R Z5422 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2136,(R (R Z6781 u16 16) u80 80),Z2136,Z2136⟩,(R u57 Z3015 57)⟩,⟨⟨Z493,(R Z4654 u112 112),Z493,Z493⟩,⟨(R u32 Z1501 32),Z5576,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u46 Z2354 46),(R (R Z7071 u16 16) u80 80),(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3415⟩,⟨⟨Z745,(R Z5061 u86 86),Z745,Z745⟩,⟨(R u65 Z1703 65),(R (R Z5789 u109 109) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2610,(R (R Z7425 u16 16) u80 80),Z2610,Z2610⟩,Z3758⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4182 u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1090,Z5266,Z1090,Z1090⟩,⟨Z1982,Z6354,Z1982,Z1982⟩,⟨(R u117 Z2848 117),(R Z7666 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z322,Z4470,Z322,Z322⟩,⟨Z1317,(R Z5472 u91 91),Z1317,Z1317⟩,⟨(R Z2184 u110 110),Z6812,(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z555 4),(R Z4714 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1533,(R Z5682 u109 109),Z1533,Z1533⟩,⟨Z2402,Z7120,Z2402,Z2402⟩,Z3528⟩,⟨⟨(R u65 Z843 65),(R (R Z5101 u86 86) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,(R (R Z5818 u109 109) u112 112),Z1773,Z1773⟩,⟨Z2673,(R (R Z7444 u16 16) u80 80),Z2673,Z2673⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4240 u120 120),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1160,(R Z5297 u112 112),Z1160,Z1160⟩,⟨Z2020,Z6471,Z2020,Z2020⟩,⟨(R u121 Z2932 121),(R Z7807 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4530,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1347,(R Z5502 u91 91),Z1347,Z1347⟩,⟨Z2220,Z6910,Z2220,Z2220⟩,Z3211⟩,⟨⟨Z637,(R Z4945 u112 112),Z637,Z637⟩,⟨(R u32 Z1563 32),(R Z5721 u120 120),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2418,(R (R Z7200 u16 16) u80 80),Z2418,Z2418⟩,Z3581⟩,⟨⟨Z917,(R (R Z5144 u86 86) u120 120),Z917,Z917⟩,⟨(R u4 Z1828 4),(R Z5846 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2729 53),(R (R Z7463 u16 16) u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4310,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1190 32),(R Z5374 u109 109),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2060,Z6654,Z2060,Z2060⟩,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z430 65),(R Z4608 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1470,Z5550,Z1470,Z1470⟩,⟨(R Z2266 u60 60),Z6975,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3331⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R Z5008 u120 120),(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5759,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3641⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5174 u86 86) u112 112) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1871,Z6006,Z1871,Z1871⟩,⟨(R u117 Z2751 117),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4146 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),(R Z5228 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1962,(R (R Z6312 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u53 Z2810 53),Z7630,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z277 u86 86),Z4382,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R Z1282 u91 91),(R Z5430 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u46 Z2147 46),(R (R Z6785 u16 16) u80 80),(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u124 Z3092 124)⟩,⟨⟨Z517,(R Z4668 u112 112),Z517,Z517⟩,⟨Z1507,Z5657,Z1507,Z1507⟩,⟨(R u46 (R u14 Z2358 14) 46),(R (R Z7076 u16 16) u80 80),(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,Z3428⟩,⟨⟨Z749,(R (R Z5066 u86 86) u112 112),Z749,Z749⟩,⟨Z1734,(R Z5795 u109 109),Z1734,Z1734⟩,⟨Z2634,(R (R Z7429 u16 16) u80 80),Z2634,Z2634⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4194 u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1129,Z5275,Z1129,Z1129⟩,⟨Z1995,(R Z6398 u64 64),Z1995,Z1995⟩,⟨Z2882,(R Z7677 u64 64),Z2882,Z2882⟩⟩,⟨⟨Z329,(R Z4484 u109 109),Z329,Z329⟩,⟨Z1325,(R Z5480 u91 91),Z1325,Z1325⟩,⟨(R Z2188 u110 110),Z6826,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z574 68),Z4730,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5687 u112 112),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2406,(R Z7151 u64 64),Z2406,Z2406⟩,Z3536⟩,⟨⟨(R u65 Z854 65),(R (R Z5111 u86 86) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1799,(R (R Z5824 u109 109) u120 120),Z1799,Z1799⟩,⟨(R u124 Z2700 124),(R (R Z7448 u16 16) u80 80),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4254 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1165,(R (R Z5319 u91 91) u109 109),Z1165,Z1165⟩,⟨Z2026,Z6494,Z2026,Z2026⟩,⟨(R u121 Z2940 121),Z7824,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4546,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1364,Z5521,Z1364,Z1364⟩,⟨Z2228,(R (R Z6934 u16 16) u80 80),Z2228,Z2228⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4960 u91 91),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1568,(R Z5730 u109 109),Z1568,Z1568⟩,⟨Z2445,Z7280,Z2445,Z2445⟩,Z3591⟩,⟨⟨Z947,(R (R Z5153 u86 86) u120 120),Z947,Z947⟩,⟨(R u4 Z1837 4),(R Z5853 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2737 117),(R (R Z7469 u16 16) u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4330 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1202 32),Z5389,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R Z2081 u112 112) u120 120),Z6682,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u14 Z446 14),(R Z4626 u109 109),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1475,(R (R Z5559 u109 109) u112 112),Z1475,Z1475⟩,⟨(R u124 Z2276 124),Z7017,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3351⟩,⟨⟨Z717,(R Z5021 u109 109),Z717,Z717⟩,⟨(R u32 Z1611 32),(R Z5767 u109 109),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7401 u16 16) u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3689⟩,⟨⟨(R u4 Z987 4),(R (R Z5183 u86 86) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1900 117),Z6077,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2755 53),Z7503,(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R Z4092 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4114,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1004 68),(R Z5200 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1919 u109 109),Z6198,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2761 53),Z7514,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4342 u91 91) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5399 u112 112) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u57 Z2095 57),(R (R Z6733 u16 16) u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2981 121)⟩,⟨⟨Z476,(R (R Z4636 u109 109) u120 120),Z476,Z476⟩,⟨Z1487,(R Z5566 u112 112),Z1487,Z1487⟩,⟨Z2310,(R (R Z7038 u16 16) u80 80),Z2310,Z2310⟩,Z3359⟩,⟨⟨Z723,(R Z5034 u109 109),Z723,Z723⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z5773 u112 112),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2581,(R (R Z7413 u16 16) u80 80),Z2581,Z2581⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4158 u86 86) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1065 117),(R Z5250 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1972 u110 110),(R (R Z6330 u16 16) u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2821 53),Z7644,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z302,(R Z4394 u112 112),Z302,Z302⟩,⟨Z1305,(R (R Z5456 u91 91) u109 109),Z1305,Z1305⟩,⟨Z2166,(R (R Z6791 u16 16) u80 80),Z2166,Z2166⟩,(R u124 Z3097 124)⟩,⟨⟨(R Z540 u91 91),Z4690,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 (R u14 Z1512 14) 32),(R Z5665 u112 112),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨(R u46 (R u14 Z2363 14) 46),Z7083,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,Z3491⟩,⟨⟨(R Z754 u80 80),(R (R Z5084 u86 86) u120 120),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1755,(R Z5801 u112 112),Z1755,Z1755⟩,⟨(R Z2660 u123 123),(R (R Z7435 u16 16) u80 80),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4214,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1143,(R (R Z5288 u109 109) u120 120),Z1143,Z1143⟩,⟨Z2008,Z6442,Z2008,Z2008⟩,⟨(R u57 Z2918 57),Z7710,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4506,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1335,(R (R Z5488 u91 91) u112 112),Z1335,Z1335⟩,⟨Z2207,(R Z6862 u64 64),Z2207,Z2207⟩,Z3197⟩,⟨⟨(R u68 Z592 68),(R (R Z4914 u86 86) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1556 32),Z5693,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2411,(R (R Z7190 u16 16) u80 80),Z2411,Z2411⟩,Z3566⟩,⟨⟨Z888,(R Z5129 u86 86),Z888,Z888⟩,⟨Z1814,(R (R Z5834 u109 109) u120 120),Z1814,Z1814⟩,⟨(R u53 Z2721 53),(R (R Z7454 u16 16) u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4278,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1178,(R Z5333 u112 112),Z1178,Z1178⟩,⟨Z2032,Z6526,Z2032,Z2032⟩,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u65 Z415 65),Z4566,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1400 32),Z5531,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2239 u123 123),(R (R Z6940 u16 16) u80 80),(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R Z3258 u123 123)⟩,⟨⟨(R u14 Z658 14),Z4977,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1573,(R Z5736 u112 112),Z1573,Z1573⟩,⟨(R (R Z2450 u109 109) u112 112),(R (R Z7297 u16 16) u80 80),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3613⟩,⟨⟨(R Z967 u91 91),(R (R (R Z5165 u86 86) u109 109) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1854 68),(R Z5864 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2742 117),(R (R Z7476 u16 16) u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4122 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1012 68),(R Z5211 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u46 Z1933 46),Z6250,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u117 Z2785 117),Z7568,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4354 u91 91) u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1242 57),Z5411,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),(R (R Z6764 u16 16) u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3012 57)⟩,⟨⟨Z490,(R Z4648 u109 109),Z490,Z490⟩,⟨Z1498,(R Z5571 u112 112),Z1498,Z1498⟩,⟨(R u46 Z2351 46),(R (R Z7068 u16 16) u80 80),(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3386⟩,⟨⟨Z742,(R Z5040 u112 112),Z742,Z742⟩,⟨(R u65 Z1692 65),Z5782,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2607,Z2607⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4170 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,Z5259,Z1077,Z1077⟩,⟨(R Z1976 u110 110),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2845 117),Z7653,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z310,(R Z4406 u120 120),Z310,Z310⟩,⟨Z1313,(R (R Z5466 u91 91) u112 112),Z1313,Z1313⟩,⟨Z2178,Z6798,Z2178,Z2178⟩,(R u124 (R Z3101 u123 123) 124)⟩,⟨⟨(R Z545 u91 91),Z4706,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R Z5676 u120 120),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨(R u46 (R u14 Z2367 14) 46),Z7101,(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,Z3501⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5094 u86 86) u91 91) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,(R Z5807 u120 120),Z1763,Z1763⟩,⟨Z2666,(R (R Z7441 u16 16) u80 80),Z2666,Z2666⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4230,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1155,(R Z5293 u112 112),Z1155,Z1155⟩,⟨Z2012,Z6454,Z2012,Z2012⟩,⟨(R u57 Z2927 57),Z7779,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4524 u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1339,(R (R Z5493 u91 91) u112 112),Z1339,Z1339⟩,⟨Z2216,(R (R Z6886 u16 16) u80 80),Z2216,Z2216⟩,(R Z3207 u110 110)⟩,⟨⟨(R u14 Z605 14),(R Z4930 u112 112),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u32 Z1560 32),(R Z5717 u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2415,(R (R Z7196 u16 16) u80 80),Z2415,Z2415⟩,Z3575⟩,⟨⟨Z914,(R Z5137 u86 86),Z914,Z914⟩,⟨(R u4 Z1822 4),(R Z5842 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2725 53),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4294,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1182,(R Z5355 u109 109),Z1182,Z1182⟩,⟨Z2052,Z6630,Z2052,Z2052⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z424 65),(R Z4594 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5543 u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2243,Z6964,Z2243,Z2243⟩,(R Z3263 u123 123)⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z5003,(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨Z1599,(R Z5749 u120 120),Z1599,Z1599⟩,⟨(R u46 Z2456 46),(R (R Z7302 u16 16) u80 80),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3619⟩,⟨⟨(R u4 Z973 4),(R (R Z5170 u86 86) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1862 68),(R (R Z5970 u16 16) u80 80),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2747 117),(R (R Z7481 u16 16) u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4134 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,(R Z5220 u91 91),Z1018,Z1018⟩,⟨Z1951,(R (R Z6302 u16 16) u80 80),Z1951,Z1951⟩,⟨(R u53 Z2807 53),Z7586,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z251,(R Z4368 u91 91),Z251,Z251⟩,⟨(R u121 Z1271 121),(R (R Z5423 u91 91) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2141 46),(R (R Z6782 u16 16) u80 80),(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u124 Z3089 124)⟩,⟨⟨Z512,(R (R Z4658 u112 112) u120 120),Z512,Z512⟩,⟨(R u32 Z1502 32),(R Z5582 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u46 (R u14 Z2355 14) 46),(R (R Z7072 u16 16) u80 80),(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,Z3422⟩,⟨⟨Z746,(R Z5062 u86 86),Z746,Z746⟩,⟨Z1706,(R Z5790 u109 109),Z1706,Z1706⟩,⟨Z2611,(R (R Z7426 u16 16) u80 80),Z2611,Z2611⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4186 u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1093,(R Z5269 u109 109),Z1093,Z1093⟩,⟨Z1984,Z6358,Z1984,Z1984⟩,⟨Z2878,Z7667,Z2878,Z2878⟩⟩,⟨⟨Z323,Z4472,Z323,Z323⟩,⟨Z1319,(R (R Z5473 u91 91) u109 109),Z1319,Z1319⟩,⟨(R Z2185 u110 110),Z6819,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z560 4),(R Z4715 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R Z5683 u109 109) u120 120),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2403,Z7123,Z2403,Z2403⟩,Z3530⟩,⟨⟨(R u65 Z845 65),(R Z5103 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,(R (R (R Z5819 u109 109) u112 112) u120 120),Z1782,Z1782⟩,⟨(R Z2691 u60 60),(R (R Z7445 u16 16) u80 80),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4246,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1161,Z5302,Z1161,Z1161⟩,⟨Z2022,Z6486,Z2022,Z2022⟩,⟨(R u121 Z2933 121),(R Z7816 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4536,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1349,(R (R Z5504 u91 91) u120 120),Z1349,Z1349⟩,⟨Z2222,Z6914,Z2222,Z2222⟩,(R Z3232 u64 64)⟩,⟨⟨Z639,Z4951,Z639,Z639⟩,⟨Z1564,Z5724,Z1564,Z1564⟩,⟨Z2420,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2420,Z2420⟩,Z3585⟩,⟨⟨Z935,(R Z5148 u86 86),Z935,Z935⟩,⟨(R u4 Z1833 4),(R (R Z5848 u112 112) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2732 53),(R (R Z7465 u16 16) u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4314 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1191 32),(R Z5375 u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R Z2077 u112 112) u120 120),Z6662,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u65 Z431 65),Z4620,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1471,(R Z5551 u109 109),Z1471,Z1471⟩,⟨(R Z2267 u60 60),Z6976,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3337⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z5011,(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5761 u109 109) u112 112),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7342 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3647⟩,⟨⟨(R u4 Z982 4),(R (R Z5176 u86 86) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1874 53),Z6022,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2752 117),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4148 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1038 53),(R Z5231 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1963,(R (R Z6314 u16 16) u80 80),Z1963,Z1963⟩,⟨(R u53 Z2817 53),Z7634,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4384,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1288,(R Z5444 u91 91),Z1288,Z1288⟩,⟨(R u46 Z2149 46),(R (R Z6786 u16 16) u80 80),(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u124 Z3093 124)⟩,⟨⟨Z518,(R Z4670 u112 112),Z518,Z518⟩,⟨(R u14 Z1508 14),Z5658,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u46 Z2359 46),(R (R Z7077 u16 16) u80 80),(R u46 Z2359 46),(R u46 Z2359 46)⟩,Z3460⟩,⟨⟨Z750,(R Z5071 u86 86),Z750,Z750⟩,⟨Z1738,(R Z5796 u112 112),Z1738,Z1738⟩,⟨Z2635,(R (R Z7431 u16 16) u80 80),Z2635,Z2635⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4198,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1130,(R Z5277 u109 109),Z1130,Z1130⟩,⟨Z1998,Z6402,Z1998,Z1998⟩,⟨(R Z2883 u64 64),Z7688,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z330,(R Z4486 u112 112),Z330,Z330⟩,⟨Z1326,(R (R (R Z5481 u91 91) u109 109) u112 112),Z1326,Z1326⟩,⟨Z2189,(R Z6828 u64 64),Z2189,Z2189⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z580 68),(R Z4904 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R Z5688 u112 112),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2407,(R Z7162 u64 64),Z2407,Z2407⟩,Z3538⟩,⟨⟨Z859,(R Z5113 u86 86),Z859,Z859⟩,⟨Z1802,(R Z5826 u109 109),Z1802,Z1802⟩,⟨(R u124 Z2701 124),(R (R Z7450 u16 16) u80 80),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4258,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1172,(R (R Z5320 u91 91) u112 112),Z1172,Z1172⟩,⟨Z2027,Z6497,Z2027,Z2027⟩,⟨(R u121 Z2941 121),(R Z7831 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z384 u80 80),Z4552,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1367,Z5522,Z1367,Z1367⟩,⟨Z2230,(R (R Z6935 u16 16) u80 80),Z2230,Z2230⟩,Z3237⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4961 u91 91),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1569,(R Z5731 u109 109),Z1569,Z1569⟩,⟨Z2446,(R Z7291 u64 64),Z2446,Z2446⟩,Z3593⟩,⟨⟨Z950,(R Z5155 u86 86),Z950,Z950⟩,⟨(R u4 Z1838 4),Z5856,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2738 117),(R (R Z7471 u16 16) u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4334 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5390 u109 109) u112 112),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6708 u64 64),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u14 Z452 14),(R Z4628 u109 109),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1476,(R Z5561 u109 109),Z1476,Z1476⟩,⟨(R u124 Z2278 124),(R Z7021 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3352⟩,⟨⟨Z718,(R Z5022 u112 112),Z718,Z718⟩,⟨(R u32 Z1617 32),(R Z5768 u112 112),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7402 u16 16) u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3691⟩,⟨⟨(R u4 Z989 4),(R Z5185 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1903 117),(R (R Z6110 u16 16) u80 80),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2756 53),Z7504,(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z4094 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4116,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1006 68),Z5206,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,(R (R Z6234 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u53 Z2762 53),Z7528,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4346 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5401 u112 112),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2112 121),Z6740,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2982 121)⟩,⟨⟨Z482,(R Z4642 u109 109),Z482,Z482⟩,⟨Z1495,(R Z5567 u112 112),Z1495,Z1495⟩,⟨Z2321,Z7047,Z2321,Z2321⟩,Z3372⟩,⟨⟨Z725,(R Z5035 u109 109),Z725,Z725⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z5775 u120 120),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2582,(R (R Z7414 u16 16) u80 80),Z2582,Z2582⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4159 u86 86) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R Z5251 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,(R (R Z6338 u16 16) u80 80),Z1973,Z1973⟩,⟨(R u53 Z2822 53),Z7649,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z303,(R Z4396 u112 112),Z303,Z303⟩,⟨Z1308,(R (R Z5457 u91 91) u112 112),Z1308,Z1308⟩,⟨Z2171,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2171,Z2171⟩,(R u124 Z3098 124)⟩,⟨⟨Z541,(R Z4694 u120 120),Z541,Z541⟩,⟨(R u32 Z1513 32),Z5670,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u46 (R u14 Z2364 14) 46),Z7084,(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,Z3493⟩,⟨⟨(R Z755 u80 80),(R Z5086 u86 86),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1760,Z5802,Z1760,Z1760⟩,⟨(R Z2661 u123 123),(R (R Z7436 u16 16) u80 80),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4220,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1146,(R Z5290 u109 109),Z1146,Z1146⟩,⟨Z2009,(R Z6446 u64 64),Z2009,Z2009⟩,⟨(R u57 Z2920 57),Z7720,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4510,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1336,(R (R Z5489 u91 91) u112 112),Z1336,Z1336⟩,⟨Z2210,Z6871,Z2210,Z2210⟩,Z3199⟩,⟨⟨Z599,(R (R Z4917 u86 86) u120 120),Z599,Z599⟩,⟨(R u32 Z1557 32),(R Z5704 u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2412,(R (R Z7191 u16 16) u80 80),Z2412,Z2412⟩,Z3568⟩,⟨⟨Z899,(R (R Z5130 u86 86) u109 109),Z899,Z899⟩,⟨Z1815,(R Z5837 u109 109),Z1815,Z1815⟩,⟨(R u53 Z2722 53),(R (R Z7455 u16 16) u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4282 u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1179,(R Z5336 u120 120),Z1179,Z1179⟩,⟨Z2033,Z6562,Z2033,Z2033⟩,Z2946⟩,⟨⟨(R u65 Z418 65),(R Z4574 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1418 u60 60),(R Z5535 u112 112),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2240 u123 123),(R (R Z6941 u16 16) u80 80),(R Z2240 u123 123),(R Z2240 u123 123)⟩,(R Z3259 u123 123)⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z4978,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1593,(R Z5737 u112 112),Z1593,Z1593⟩,⟨(R (R Z2451 u109 109) u112 112),(R (R Z7298 u16 16) u80 80),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3614⟩,⟨⟨(R Z968 u91 91),(R (R Z5166 u86 86) u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1857 68),(R Z5865 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2743 117),(R (R Z7477 u16 16) u80 80),(R u117 Z2743 117),(R u117 Z2743 117)⟩,(R Z4052 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4124 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1013 68),(R (R Z5214 u91 91) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u46 Z1935 46),Z6286,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2787 117),Z7569,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z225,(R (R Z4356 u91 91) u120 120),Z225,Z225⟩,⟨(R u57 Z1248 57),(R Z5414 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),(R (R Z6779 u16 16) u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z491 u78 78),(R Z4650 u112 112),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1499,(R Z5573 u120 120),Z1499,Z1499⟩,⟨(R u46 (R u14 Z2352 14) 46),(R (R Z7069 u16 16) u80 80),(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,Z3412⟩,⟨⟨Z743,(R Z5041 u112 112),Z743,Z743⟩,⟨(R u65 Z1694 65),(R Z5784 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2608,(R (R Z7423 u16 16) u80 80),Z2608,Z2608⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4174 u86 86) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1087,(R Z5260 u109 109),Z1087,Z1087⟩,⟨Z1977,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1977,Z1977⟩,⟨(R u117 Z2846 117),Z7654,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z316,(R Z4408 u120 120),Z316,Z316⟩,⟨Z1315,(R (R Z5469 u91 91) u120 120),Z1315,Z1315⟩,⟨Z2182,Z6800,Z2182,Z2182⟩,(R u124 (R Z3102 u123 123) 124)⟩,⟨⟨(R u4 Z548 4),Z4708,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u14 Z1517 14),(R (R Z5680 u109 109) u112 112),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u46 (R u14 Z2368 14) 46),Z7112,(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,Z3503⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5095 u86 86) u91 91) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1764,(R Z5812 u120 120),Z1764,Z1764⟩,⟨Z2667,(R (R Z7442 u16 16) u80 80),Z2667,Z2667⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4234,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1157,(R (R Z5294 u112 112) u120 120),Z1157,Z1157⟩,⟨Z2013,Z6458,Z2013,Z2013⟩,⟨(R u57 Z2928 57),Z7784,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4526 u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1340,(R Z5498 u91 91),Z1340,Z1340⟩,⟨Z2217,Z6895,Z2217,Z2217⟩,(R Z3208 u110 110)⟩,⟨⟨(R u14 Z609 14),(R Z4933 u120 120),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u32 Z1561 32),(R Z5718 u112 112),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2416,(R (R Z7197 u16 16) u80 80),Z2416,Z2416⟩,Z3577⟩,⟨⟨(R Z915 u86 86),(R (R Z5140 u86 86) u109 109),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1825 4),(R (R Z5843 u112 112) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2726 53),(R (R Z7461 u16 16) u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4298 u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1184 32),(R Z5356 u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2053,Z6642,Z2053,Z2053⟩,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z427 65),Z4604,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R Z5544 u112 112),Z1447,Z1447⟩,⟨Z2247,Z6965,Z2247,Z2247⟩,(R u124 Z3291 124)⟩,⟨⟨(R u14 Z669 14),(R Z5004 u109 109),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5754 u112 112),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2459,(R (R Z7304 u16 16) u80 80),Z2459,Z2459⟩,Z3620⟩,⟨⟨(R u4 Z976 4),(R (R Z5171 u86 86) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1863 68),Z5982,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2748 117),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4136 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z5221 u91 91),Z1023,Z1023⟩,⟨Z1954,(R (R Z6306 u16 16) u80 80),Z1954,Z1954⟩,⟨(R u53 Z2808 53),Z7615,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z258,Z4374,Z258,Z258⟩,⟨(R u121 Z1279 121),(R (R Z5424 u91 91) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2143 46),(R (R Z6783 u16 16) u80 80),(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R u124 Z3090 124)⟩,⟨⟨Z514,(R (R Z4660 u112 112) u120 120),Z514,Z514⟩,⟨(R u32 (R u14 Z1503 14) 32),Z5586,(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R u46 Z2356 46),(R (R Z7073 u16 16) u80 80),(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3425⟩,⟨⟨Z747,(R Z5063 u86 86),Z747,Z747⟩,⟨Z1712,(R (R Z5792 u109 109) u120 120),Z1712,Z1712⟩,⟨Z2613,(R (R Z7427 u16 16) u80 80),Z2613,Z2613⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4188 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1098,(R Z5270 u112 112),Z1098,Z1098⟩,⟨Z1986,Z6374,Z1986,Z1986⟩,⟨(R Z2880 u64 64),Z7670,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z327,Z4474,Z327,Z327⟩,⟨Z1320,(R (R Z5474 u91 91) u112 112),Z1320,Z1320⟩,⟨Z2186,Z6820,Z2186,Z2186⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z561 4),(R Z4718 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5685 u109 109),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2404,Z7126,Z2404,Z2404⟩,Z3531⟩,⟨⟨(R u65 Z849 65),(R (R Z5107 u86 86) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,(R (R Z5821 u109 109) u112 112),Z1787,Z1787⟩,⟨(R Z2692 u60 60),(R (R Z7446 u16 16) u80 80),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4250,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1163,(R Z5308 u120 120),Z1163,Z1163⟩,⟨Z2024,(R Z6489 u64 64),Z2024,Z2024⟩,⟨(R u121 Z2934 121),Z7820,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4538 u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1358,(R (R Z5505 u91 91) u120 120),Z1358,Z1358⟩,⟨Z2224,(R (R Z6917 u16 16) u80 80),Z2224,Z2224⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z646 u78 78),(R Z4952 u91 91),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1565,(R (R Z5725 u109 109) u112 112),Z1565,Z1565⟩,⟨Z2421,(R Z7237 u64 64),Z2421,Z2421⟩,Z3586⟩,⟨⟨Z938,(R (R Z5149 u86 86) u109 109),Z938,Z938⟩,⟨(R u4 Z1834 4),(R (R Z5849 u112 112) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2735 53),(R (R Z7466 u16 16) u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4322 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1197 32),(R Z5382 u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2079 u120 120),(R Z6670 u64 64),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨Z436,(R (R Z4622 u109 109) u112 112),Z436,Z436⟩,⟨Z1473,(R Z5552 u112 112),Z1473,Z1473⟩,⟨(R Z2268 u60 60),Z6979,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3339⟩,⟨⟨Z705,(R Z5013 u109 109),Z705,Z705⟩,⟨(R u32 Z1607 32),(R (R Z5764 u109 109) u120 120),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7399 u16 16) u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3651⟩,⟨⟨(R u4 Z984 4),(R (R Z5177 u86 86) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),(R (R Z6042 u16 16) u80 80),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2753,Z7490,Z2753,Z2753⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4150 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1041 53),Z5233,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1966,(R (R Z6318 u16 16) u80 80),Z1966,Z1966⟩,⟨(R u53 Z2818 53),Z7641,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4386,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1299,(R (R Z5446 u91 91) u109 109),Z1299,Z1299⟩,⟨Z2151,(R (R Z6787 u16 16) u80 80),Z2151,Z2151⟩,(R u124 Z3094 124)⟩,⟨⟨Z523,(R Z4672 u112 112),Z523,Z523⟩,⟨Z1509,Z5662,Z1509,Z1509⟩,⟨(R u46 Z2360 46),(R (R Z7079 u16 16) u80 80),(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3462⟩,⟨⟨Z751,(R Z5072 u86 86),Z751,Z751⟩,⟨Z1743,(R Z5797 u112 112),Z1743,Z1743⟩,⟨Z2639,(R (R Z7432 u16 16) u80 80),Z2639,Z2639⟩,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4206,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1132,(R Z5278 u112 112),Z1132,Z1132⟩,⟨Z2000,Z6406,Z2000,Z2000⟩,⟨(R u57 Z2914 57),Z7694,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z332,(R Z4488 u112 112),Z332,Z332⟩,⟨Z1328,(R (R (R Z5484 u91 91) u109 109) u120 120),Z1328,Z1328⟩,⟨Z2194,Z6833,Z2194,Z2194⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z581 68),(R Z4907 u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1553,(R (R Z5689 u112 112) u120 120),Z1553,Z1553⟩,⟨Z2408,(R Z7172 u64 64),Z2408,Z2408⟩,Z3539⟩,⟨⟨Z864,(R Z5114 u86 86),Z864,Z864⟩,⟨Z1803,(R Z5827 u109 109),Z1803,Z1803⟩,⟨(R u124 Z2706 124),(R (R Z7451 u16 16) u80 80),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4266,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1173,(R Z5326 u91 91),Z1173,Z1173⟩,⟨Z2028,Z6498,Z2028,Z2028⟩,⟨(R u121 Z2942 121),Z7834,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z387,(R Z4558 u109 109),Z387,Z387⟩,⟨Z1394,(R Z5524 u109 109),Z1394,Z1394⟩,⟨Z2233,(R (R Z6936 u16 16) u80 80),Z2233,Z2233⟩,Z3245⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4965 u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1570,(R Z5732 u112 112),Z1570,Z1570⟩,⟨Z2447,(R (R Z7293 u16 16) u80 80),Z2447,Z2447⟩,Z3594⟩,⟨⟨Z956,(R (R Z5157 u86 86) u109 109),Z956,Z956⟩,⟨(R u68 Z1848 68),(R Z5858 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2739 117),(R (R Z7472 u16 16) u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4336 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R Z5393 u109 109) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2083,(R Z6710 u64 64),Z2083,Z2083⟩,(R u121 Z2978 121)⟩,⟨⟨(R u14 Z459 14),(R Z4629 u109 109),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1479,(R (R Z5562 u109 109) u120 120),Z1479,Z1479⟩,⟨(R u124 Z2282 124),(R Z7026 u64 64),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3353⟩,⟨⟨Z719,Z5028,Z719,Z719⟩,⟨(R u32 (R Z1627 u16 16) 32),(R Z5769 u112 112),(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3696⟩,⟨⟨(R u4 Z990 4),(R Z5186 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1907 117),Z6162,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2757 53),Z7506,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4118,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1008 68),Z5207,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1928,(R (R Z6236 u16 16) u80 80),Z1928,Z1928⟩,⟨(R u53 Z2763 53),Z7540,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4350 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1235,(R Z5402 u112 112),Z1235,Z1235⟩,⟨(R u121 Z2117 121),Z6742,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z487 u78 78),(R Z4644 u109 109),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1496,(R (R Z5568 u112 112) u120 120),Z1496,Z1496⟩,⟨(R u46 Z2349 46),(R (R Z7053 u16 16) u80 80),(R u46 Z2349 46),(R u46 Z2349 46)⟩,Z3382⟩,⟨⟨(R Z728 u16 16),(R Z5036 u112 112),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R u1 Z1663 1),Z5778,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,(R (R Z7418 u16 16) u80 80),Z2585,Z2585⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4162 u86 86) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),(R Z5254 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1974 u110 110),(R (R Z6340 u16 16) u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2843 117),(R Z7651 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z304,Z4398,Z304,Z304⟩,⟨Z1310,(R Z5462 u91 91),Z1310,Z1310⟩,⟨Z2176,Z6794,Z2176,Z2176⟩,(R u124 (R Z3099 u123 123) 124)⟩,⟨⟨(R Z543 u91 91),(R Z4696 u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 (R u14 Z1514 14) 32),(R Z5672 u109 109),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨(R u46 Z2365 46),Z7089,(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3495⟩,⟨⟨(R Z756 u80 80),(R Z5087 u86 86),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1761,(R Z5803 u120 120),Z1761,Z1761⟩,⟨(R Z2663 u123 123),(R (R Z7438 u16 16) u80 80),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4222 u109 109),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1151,(R Z5291 u109 109),Z1151,Z1151⟩,⟨Z2010,Z6450,Z2010,Z2010⟩,⟨(R u57 Z2921 57),Z7734,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4520,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1337,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1337,Z1337⟩,⟨Z2212,(R Z6873 u64 64),Z2212,Z2212⟩,(R Z3205 u110 110)⟩,⟨⟨(R u14 Z602 14),(R Z4919 u86 86),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u32 Z1558 32),(R Z5709 u109 109),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2413,(R (R Z7192 u16 16) u80 80),Z2413,Z2413⟩,Z3570⟩,⟨⟨(R Z911 u86 86),(R (R Z5131 u86 86) u112 112),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1816,(R (R Z5839 u112 112) u120 120),Z1816,Z1816⟩,⟨(R u53 Z2723 53),(R (R Z7456 u16 16) u80 80),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4286 u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1180,Z5339,Z1180,Z1180⟩,⟨Z2038,Z6622,Z2038,Z2038⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z421 65),Z4582,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u124 Z1435 124),(R Z5538 u120 120),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2241 u123 123),(R (R Z6943 u16 16) u80 80),(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R Z3260 u123 123)⟩,⟨⟨(R u14 Z660 14),Z4991,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1594,Z5745,Z1594,Z1594⟩,⟨(R Z2452 u112 112),(R (R Z7299 u16 16) u80 80),(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3615⟩,⟨⟨(R Z969 u91 91),(R (R Z5167 u86 86) u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1859 68),Z5868,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2744 117),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4126 u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1015 68),(R (R Z5215 u91 91) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u46 Z1939 46),(R (R Z6294 u16 16) u80 80),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R (R Z2805 u86 86) u120 120),Z7572,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨Z228,(R Z4362 u91 91),Z228,Z228⟩,⟨(R u121 Z1268 121),(R Z5419 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2131 u109 109),(R (R Z6780 u16 16) u80 80),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u57 Z3014 57)⟩,⟨⟨(R Z492 u78 78),(R Z4653 u112 112),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1500,Z5575,Z1500,Z1500⟩,⟨(R u46 Z2353 46),(R (R Z7070 u16 16) u80 80),(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3413⟩,⟨⟨Z744,Z5046,Z744,Z744⟩,⟨(R u65 Z1700 65),(R Z5785 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2609,(R (R Z7424 u16 16) u80 80),Z2609,Z2609⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4176 u86 86) u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1088,(R Z5261 u112 112),Z1088,Z1088⟩,⟨Z1981,Z6350,Z1981,Z1981⟩,⟨(R u117 Z2847 117),(R Z7659 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z321,Z4414,Z321,Z321⟩,⟨Z1316,(R Z5471 u91 91),Z1316,Z1316⟩,⟨(R Z2183 u110 110),Z6803,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u124 (R Z3103 u123 123) 124)⟩,⟨⟨(R u4 Z554 4),(R Z4713 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1518,(R Z5681 u109 109),Z1518,Z1518⟩,⟨Z2401,(R Z7117 u64 64),Z2401,Z2401⟩,Z3527⟩,⟨⟨(R u65 Z840 65),(R (R Z5100 u86 86) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R (R Z5817 u109 109) u112 112),Z1765,Z1765⟩,⟨Z2672,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2672,Z2672⟩,Z3826⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4238 u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1158,(R Z5296 u112 112),Z1158,Z1158⟩,⟨Z2016,Z6469,Z2016,Z2016⟩,⟨(R u57 Z2929 57),Z7805,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4528 u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1346,(R Z5501 u91 91),Z1346,Z1346⟩,⟨Z2219,(R (R Z6902 u16 16) u80 80),Z2219,Z2219⟩,(R Z3209 u110 110)⟩,⟨⟨Z615,Z4936,Z615,Z615⟩,⟨(R u32 Z1562 32),Z5720,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2417,(R (R Z7199 u16 16) u80 80),Z2417,Z2417⟩,Z3579⟩,⟨⟨(R Z916 u86 86),(R (R Z5141 u86 86) u112 112),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1827 4),(R Z5845 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2728 53),(R (R Z7462 u16 16) u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4306,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1186,(R Z5366 u112 112),Z1186,Z1186⟩,⟨Z2056,(R Z6650 u64 64),Z2056,Z2056⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z428 65),(R Z4606 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1469,(R Z5547 u120 120),Z1469,Z1469⟩,⟨Z2264,Z6973,Z2264,Z2264⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R Z5005 u112 112),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5757 u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u46 Z2465 46),(R (R Z7305 u16 16) u80 80),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3633⟩,⟨⟨(R u4 Z978 4),(R (R Z5172 u86 86) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1864 68),Z5986,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2749 117),(R (R Z7486 u16 16) u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4142 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1027 53),(R Z5227 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1957,(R (R Z6310 u16 16) u80 80),Z1957,Z1957⟩,⟨(R u53 Z2809 53),Z7620,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4380,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u121 Z1280 121),(R Z5429 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2145,(R (R Z6784 u16 16) u80 80),Z2145,Z2145⟩,(R u124 Z3091 124)⟩,⟨⟨Z515,(R Z4666 u112 112),Z515,Z515⟩,⟨(R u32 Z1504 32),(R Z5656 u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u46 (R u14 Z2357 14) 46),(R (R Z7074 u16 16) u80 80),(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,Z3427⟩,⟨⟨Z748,(R (R Z5065 u86 86) u109 109),Z748,Z748⟩,⟨Z1729,(R Z5794 u109 109),Z1729,Z1729⟩,⟨Z2623,(R (R Z7428 u16 16) u80 80),Z2623,Z2623⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4190,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1100,(R Z5273 u120 120),Z1100,Z1100⟩,⟨Z1990,Z6394,Z1990,Z1990⟩,⟨(R Z2881 u64 64),Z7675,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z328,(R Z4482 u109 109),Z328,Z328⟩,⟨Z1322,(R (R Z5477 u91 91) u120 120),Z1322,Z1322⟩,⟨(R Z2187 u110 110),Z6823,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z566 4),(R Z4720 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5686 u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2405,Z7146,Z2405,Z2405⟩,Z3534⟩,⟨⟨(R u65 Z851 65),(R (R Z5108 u86 86) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1797,(R (R Z5822 u109 109) u112 112),Z1797,Z1797⟩,⟨(R u124 Z2694 124),(R (R Z7447 u16 16) u80 80),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4252,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1164,(R Z5309 u120 120),Z1164,Z1164⟩,⟨Z2025,(R Z6490 u64 64),Z2025,Z2025⟩,⟨(R u121 Z2939 121),(R Z7822 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4540 u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1363,(R Z5508 u91 91),Z1363,Z1363⟩,⟨Z2226,(R (R Z6933 u16 16) u80 80),Z2226,Z2226⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4959 u91 91) u112 112),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1566,(R (R Z5728 u109 109) u120 120),Z1566,Z1566⟩,⟨Z2444,Z7275,Z2444,Z2444⟩,Z3589⟩,⟨⟨Z944,(R (R Z5150 u86 86) u112 112),Z944,Z944⟩,⟨(R u4 Z1836 4),(R Z5852 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2736 53),(R (R Z7468 u16 16) u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4328 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1200 32),(R Z5383 u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6672 u64 64),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨Z440,(R (R Z4624 u109 109) u112 112),Z440,Z440⟩,⟨Z1474,Z5558,Z1474,Z1474⟩,⟨(R u124 Z2271 124),Z7006,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3341⟩,⟨⟨Z716,(R Z5014 u112 112),Z716,Z716⟩,⟨(R u32 Z1608 32),(R Z5766 u109 109),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7400 u16 16) u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3684⟩,⟨⟨(R u4 Z986 4),(R Z5182 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),(R (R Z6044 u16 16) u80 80),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2754 53),Z7502,(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4090 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4156 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1062 117),Z5234,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1969,(R (R Z6322 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u53 Z2819 53),(R Z7642 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z281,(R Z4390 u109 109),Z281,Z281⟩,⟨Z1300,(R (R Z5447 u91 91) u112 112),Z1300,Z1300⟩,⟨(R u46 Z2154 46),(R (R Z6788 u16 16) u80 80),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u124 Z3095 124)⟩,⟨⟨Z526,(R Z4678 u120 120),Z526,Z526⟩,⟨(R u14 Z1510 14),Z5663,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u46 (R u14 Z2361 14) 46),(R (R Z7080 u16 16) u80 80),(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,Z3465⟩,⟨⟨(R Z752 u80 80),(R Z5074 u86 86),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1746,(R (R Z5798 u112 112) u120 120),Z1746,Z1746⟩,⟨Z2645,(R (R (R Z7433 u16 16) u64 64) u80 80),Z2645,Z2645⟩,Z3787⟩⟩,⟨⟨⟨Z88,Z4210,Z88,Z88⟩,⟨Z1135,(R Z5281 u120 120),Z1135,Z1135⟩,⟨Z2005,Z6414,Z2005,Z2005⟩,⟨(R u57 Z2916 57),Z7706,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z333,Z4490,Z333,Z333⟩,⟨Z1330,(R (R Z5486 u91 91) u109 109),Z1330,Z1330⟩,⟨Z2196,Z6845,Z2196,Z2196⟩,Z3158⟩,⟨⟨(R u68 Z586 68),(R Z4909 u86 86),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1554 32),(R Z5691 u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2409,(R (R Z7173 u16 16) u80 80),Z2409,Z2409⟩,Z3540⟩,⟨⟨Z882,(R Z5127 u86 86),Z882,Z882⟩,⟨Z1808,(R (R Z5828 u109 109) u120 120),Z1808,Z1808⟩,⟨(R u124 Z2707 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4270,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1176,Z5328,Z1176,Z1176⟩,⟨Z2029,Z6502,Z2029,Z2029⟩,⟨(R u121 Z2943 121),(R Z7841 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4562 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1395 32),(R Z5525 u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2236 u123 123),(R (R Z6937 u16 16) u80 80),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3247⟩,⟨⟨(R Z651 u109 109),(R Z4972 u112 112),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1571,(R Z5733 u112 112),Z1571,Z1571⟩,⟨(R (R Z2448 u109 109) u112 112),(R (R Z7295 u16 16) u80 80),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3595⟩,⟨⟨(R Z964 u91 91),(R (R Z5158 u86 86) u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1851 68),(R Z5859 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2740 117),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4338 u91 91) u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z5395 u109 109),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u57 Z2086 57),(R (R Z6716 u16 16) u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2979 121)⟩,⟨⟨Z464,(R Z4630 u109 109),Z464,Z464⟩,⟨Z1481,(R Z5564 u109 109),Z1481,Z1481⟩,⟨(R u124 Z2284 124),Z7028,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3355⟩,⟨⟨Z720,(R (R Z5029 u109 109) u112 112),Z720,Z720⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5770 u112 112) u120 120),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2560,(R (R Z7411 u16 16) u80 80),Z2560,Z2560⟩,Z3719⟩,⟨⟨(R u68 Z999 68),(R (R Z5188 u86 86) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1909 117),Z6170,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2758 53),Z7509,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4106 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27841 ok27841)
