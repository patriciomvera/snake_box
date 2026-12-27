import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s30894 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457381) (lf 6493992585651732906004) (lf 90117)) (node (lf 99517413531813) (lf 113257214492700) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023109831) (lf 102266661453876) (lf 127008023109831) (lf 127008023109831)) (node (lf 109412288176133264657432618) (lf 139646433427568) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1646761) (lf 125353251864604) (lf 7010555469509138186272) (lf 1646761)) (node (lf 3288703013) (lf 1026919681690992692) (lf 3288703013) (lf 3288703013)) (node (lf 100949364644899552838074382) (lf 138550948364346) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007267) (lf 1022425977399590938) (lf 2007267) (lf 2007267))) (node (node (lf 7674638256168252850316) (lf 17046741118) (lf 1153025970560024632) (lf 7674638256168252850316)) (node (lf 12148170899) (lf 6641611587432091074604) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 954865381624414266) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544902529086) (lf 1022435876628267088) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1269787) (lf 810742494416699420) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 94566053789740) (lf 4228341807) (lf 4228341807)) (node (lf 811075) (lf 1135020364117262414) (lf 811075) (lf 811075)) (node (lf 3309863) (lf 1153049057351761932) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204359) (lf 3482023) (lf 5903651740395191353366) (lf 1204359)) (node (lf 127005338427555) (lf 1144031961552699420) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047159881) (lf 9297996781644673400884) (lf 7047159881) (lf 7047159881)) (node (lf 7584194605) (lf 124803965763596) (lf 7584194605) (lf 7584194605))) (node (node (lf 1155085) (lf 10604290168) (lf 7674728328156437577760) (lf 1155085)) (node (lf 26941189316623) (lf 17046945918) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418129) (lf 139651802185806) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121131093) (lf 1044959918857977888) (lf 8121131093) (lf 8121131093))) (node (node (lf 7748434236364146507923) (lf 113257751363591) (lf 8560226106682844512324) (lf 7748434236364146507923)) (node (lf 828761849185206420) (lf 810742498443296812) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1108004270018969750) (lf 8486529196882861523002) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3416479) (lf 6493920523659648335884) (lf 3416479) (lf 3416479))) (node (node (lf 1946378253) (lf 1135002771930857500) (lf 1946378253) (lf 1946378253)) (node (lf 4228259873) (lf 116559910174766) (lf 4228259873) (lf 4228259873)) (node (lf 9003074085041039229092) (lf 1144030862041104468) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195205) (lf 7969714093854136991758) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1351813) (lf 3391869) (lf 891795195900248086) (lf 1351813)) (node (lf 7046897705) (lf 8053981212) (lf 7046897705) (lf 7046897705)) (node (lf 5302214667) (lf 8412670159695316156468) (lf 5302214667) (lf 5302214667)) (node (lf 7584210991) (lf 140752723230734) (lf 7584210991) (lf 7584210991))) (node (node (lf 9961593105863934074886) (lf 837765192095219719) (lf 1153022670817132582) (lf 9961593105863934074886)) (node (lf 131404458746023) (lf 112160790151244) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430134467) (lf 16912449626) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 1022418282294476848) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 117656804851798) (lf 140753058463838) (lf 1237015)) (node (lf 12416516248) (lf 7527109346167288709164) (lf 12416516248) (lf 12416516248)) (node (lf 977398781112287384) (lf 9298122895628379537484) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3260687) (lf 7674539165976971395084) (lf 3260687) (lf 3260687))) (node (node (lf 855771900802187414) (lf 14362001436) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 46734143692867) (lf 7896125293534955274286) (lf 46734143692867) (lf 46734143692867)) (node (lf 9076843046387410583718) (lf 117655797973078) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178833) (lf 1153029266276384782) (lf 3178833) (lf 3178833)))) (node (node (node (lf 335897) (lf 95666571690012) (lf 1153018271965249562) (lf 335897)) (node (lf 3154468875) (lf 94568604172332) (lf 3154468875) (lf 3154468875)) (node (lf 12249124497688531337228) (lf 1035926878395613236) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129454063665) (lf 1022405086409916438) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214731789) (lf 12483338298) (lf 8560172052492199690288) (lf 2214731789)) (node (lf 7583703081) (lf 117658348290134) (lf 7583703081) (lf 7583703081)) (node (lf 16443449557) (lf 139654889193596) (lf 16443449557) (lf 16443449557)) (node (lf 113643491687329514818043960) (lf 1022424880303865918) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2214797333) (lf 1144040757645852679) (lf 2214797333) (lf 2214797333)) (node (lf 483357) (lf 927836087278747692) (lf 483357) (lf 483357)) (node (lf 1576312102422495310) (lf 1144026463994839116) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3277083) (lf 6789194529629104635916) (lf 3277083) (lf 3277083))) (node (node (lf 11208532131) (lf 102262634922012) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 8486466139891008454702) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642281) (lf 139646433362010) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293529) (lf 7674539170375017906196) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 286727) (lf 3424615) (lf 7010591491709087449108) (lf 286727)) (node (lf 6641602578041397330052) (lf 1026937269984591900) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489772093574) (lf 12080332852) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941675) (lf 1022399588180606988) (lf 1941675) (lf 1941675))) (node (node (lf 1812045835) (lf 8053293063) (lf 8560081971703559094304) (lf 1812045835)) (node (lf 97318390292621) (lf 1144013272002838580) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405532684431) (lf 13690945612) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023651) (lf 1044959918455324698) (lf 2023651) (lf 2023651))) (node (node (lf 3422724115) (lf 1026922978548154426) (lf 1153040264211398712) (lf 3422724115)) (node (lf 1482805) (lf 7822203208151649861676) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 9371900854828492554298) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304358953151) (lf 124809066037336) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10404224881745549475850) (lf 927836086473162780) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 105015911243935) (lf 1035922479812231212) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859779) (lf 1135020364117442638) (lf 1859779) (lf 1859779)) (node (lf 3457327) (lf 1153002877996924942) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597579) (lf 3424627) (lf 7305631311597431685142) (lf 1597579)) (node (lf 1035923583082487942) (lf 8053800988) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638012103) (lf 918833286070501428) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 1022399588314824718) (lf 8389500973) (lf 8389500973))) (node (node (lf 81000834017446539126980612) (lf 139648580960263) (lf 1153035864554209312) (lf 81000834017446539126980612)) (node (lf 91277957880799342247591950) (lf 963872585442574394) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14027448525) (lf 14228062292) (lf 14027448525) (lf 14027448525)) (node (lf 7852564565) (lf 1022424878559035428) (lf 7852564565) (lf 7852564565))) (node (node (lf 46732801187861) (lf 116557158940756) (lf 936857580453101638) (lf 46732801187861)) (node (lf 1098977826827436180) (lf 102266124582956) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426882073) (lf 9371972912422530613306) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178761) (lf 7674512144379207122956) (lf 3178761) (lf 3178761))) (node (node (lf 1946329101) (lf 954862082686615580) (lf 1946329101) (lf 1946329101)) (node (lf 3825606689) (lf 11677859886) (lf 3825606689) (lf 3825606689)) (node (lf 57731273252903) (lf 9371972926716181774420) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342661) (lf 6494001589552452780046) (lf 3342661) (lf 3342661)))) (node (node (node (lf 319495) (lf 3539325) (lf 140747555454998) (lf 319495)) (node (lf 15637749927) (lf 139646433427484) (lf 15637749927) (lf 15637749927)) (node (lf 13758980235) (lf 8412679166894570913844) (lf 13758980235) (lf 13758980235)) (node (lf 8523735119) (lf 1022405086275698708) (lf 8523735119) (lf 8523735119))) (node (node (lf 113810124955787) (lf 95666437832750) (lf 7010591507102250238000) (lf 113810124955787)) (node (lf 8781442908838841073806) (lf 1035941174596911182) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972369477) (lf 15301804132) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114783975) (lf 1044959919931719728) (lf 17114783975) (lf 17114783975))) (node (node (lf 118207768879251) (lf 9060614234) (lf 118207768879251) (lf 118207768879251)) (node (lf 32439015923739) (lf 9297996777246626889772) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696389844702937114) (lf 8486529206778466173004) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227925) (lf 1153006176397639692) (lf 3227925) (lf 3227925))) (node (node (lf 1318945) (lf 917532) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 9298077843139431333934) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755045) (lf 1026938370301657174) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342673) (lf 972855591146553358) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1253511) (lf 102263507337244) (lf 8560172040397571784730) (lf 1253511)) (node (lf 11611234467) (lf 927837191353778222) (lf 11611234467) (lf 11611234467)) (node (lf 14027432133) (lf 1135006070466347060) (lf 14027432133) (lf 14027432133)) (node (lf 13577312605488242360368) (lf 1022425977131155478) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5436088337) (lf 13825531982) (lf 1153030368069730352) (lf 5436088337)) (node (lf 97318524526737) (lf 139648580960346) (lf 97318524526737) (lf 97318524526737)) (node (lf 134704738771093) (lf 918836586081779770) (lf 134704738771093) (lf 134704738771093)) (node (lf 1007707) (lf 140754334236734) (lf 1007707) (lf 1007707))) (node (node (lf 5972959257) (lf 102265185058844) (lf 5972959257) (lf 5972959257)) (node (lf 3959791645) (lf 9371873825534146887724) (lf 3959791645) (lf 3959791645)) (node (lf 1777825) (lf 954876378217087054) (lf 1777825) (lf 1777825)) (node (lf 3277089) (lf 1153018271025725452) (lf 3277089) (lf 3277089))) (node (node (lf 12013854883) (lf 963882476215304220) (lf 12013854883) (lf 12013854883)) (node (lf 56630687899719) (lf 95665028546606) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108541542568) (lf 9298194966416557129828) (lf 128108541542568) (lf 128108541542568)) (node (lf 3440987) (lf 1153006176934510612) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548875) (lf 3359083) (lf 8560172037099036901396) (lf 548875)) (node (lf 1368103) (lf 1135023662652096540) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 12080578612) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 1022408384273760268) (lf 1859787) (lf 1859787))) (node (node (lf 10403029131) (lf 112160790339660) (lf 7969822190140798730272) (lf 10403029131)) (node (lf 1062946280693907620) (lf 14228373588) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1071971074416656526) (lf 138552156323916) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2056403) (lf 1022413883174158368) (lf 2056403) (lf 2056403))) (node (node (lf 10403094675) (lf 927853678659469319) (lf 1153030369009254462) (lf 10403094675)) (node (lf 3825639445) (lf 783720901215895596) (lf 3825639445) (lf 3825639445)) (node (lf 119311441649815) (lf 963872582892437562) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153061709118619838) (lf 17181728862) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 102265185853586) (lf 94565516541980) (lf 102265185853586) (lf 102265185853586)) (node (lf 105015844126878) (lf 1135001672419835948) (lf 105015844126878) (lf 105015844126878)) (node (lf 107598678076773038304280644) (lf 8412679184486756958292) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309875) (lf 1153003977508569102) (lf 3309875) (lf 3309875)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 7010555464011580047382) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 125351842578460) (lf 3288670247) (lf 3288670247)) (node (lf 14564335817) (lf 7896134304032744914996) (lf 14564335817) (lf 14564335817)) (node (lf 15906676909) (lf 1022408384407977998) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552868493) (lf 927836090298646572) (lf 6789194542823244169252) (lf 112711552868493)) (node (lf 97318524510351) (lf 102265185501242) (lf 97318524510351) (lf 97318524510351)) (node (lf 941365585509941392) (lf 126458199326806) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16980549845) (lf 140752723410980) (lf 16980549845) (lf 16980549845))) (node (node (lf 83418980840616371656237060) (lf 1144030862645379156) (lf 140750776680518) (lf 83418980840616371656237060)) (node (lf 66524279119913) (lf 117659287601196) (lf 66524279119913) (lf 66524279119913)) (node (lf 103972048106303450790821912) (lf 1144016568390189114) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3293449) (lf 1153002877862707212) (lf 3293449) (lf 3293449))) (node (node (lf 88521357582479) (lf 98963563118620) (lf 88521357582479) (lf 88521357582479)) (node (lf 13356277955) (lf 7527109347266800336942) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 9371981933915436531796) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342663) (lf 6789194530728616263694) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1368199) (lf 3441023) (lf 6789122479731647971354) (lf 1368199)) (node (lf 12416589993) (lf 11544018988) (lf 12416589993) (lf 12416589993)) (node (lf 1679437) (lf 98964100300852) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 1022418280415428628) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600770206283894702214) (lf 95666572230702) (lf 8560118009296671146032) (lf 7600770206283894702214)) (node (lf 1450033) (lf 1026937273877037140) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486623812) (lf 15436021862) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 66528440295513) (lf 1022425979412856888) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 7895918115861830975622) (lf 125353251962980) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 102816351084699) (lf 7896125292435443646508) (lf 102816351084699) (lf 102816351084699)) (node (lf 2072789) (lf 1035940071998275660) (lf 2072789) (lf 2072789)) (node (lf 3211543) (lf 7010483400919983849484) (lf 3211543) (lf 3211543))) (node (node (lf 88521290481808) (lf 918836583665713180) (lf 88521290481808) (lf 88521290481808)) (node (lf 97926681115943860034904068) (lf 927837188266770478) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 62129454243881) (lf 9298194958719975735382) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473749) (lf 5903633724897170210836) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1253509) (lf 113254932381701) (lf 1153040262198132762) (lf 1253509)) (node (lf 12550791339) (lf 95668115734574) (lf 12550791339) (lf 12550791339)) (node (lf 8707800064226900869260) (lf 113262180548666) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974947) (lf 1044959918186889238) (lf 974947) (lf 974947))) (node (node (lf 11879456911) (lf 1106010) (lf 972874282844225584) (lf 11879456911)) (node (lf 97318457409680) (lf 1135032461027147876) (lf 97318457409680) (lf 97318457409680)) (node (lf 134704470204565) (lf 7822347331036307374138) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056379) (lf 124807723860036) (lf 2056379) (lf 2056379))) (node (node (lf 12416393367) (lf 117658348077084) (lf 12416393367) (lf 12416393367)) (node (lf 1024053) (lf 954857687056285740) (lf 1024053) (lf 1024053)) (node (lf 17248755921) (lf 963883575995449422) (lf 17248755921) (lf 17248755921)) (node (lf 3195173) (lf 1153022669072302092) (lf 3195173) (lf 3195173))) (node (node (lf 88253503491431971867082756) (lf 112158239719452) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 9298185929530488422446) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108407095464) (lf 1135032458745413732) (lf 128108407095464) (lf 128108407095464)) (node (lf 3244383) (lf 6789122476433113088020) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 1153035863748902932) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 1035945568885194780) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973286981) (lf 7822257255745224917044) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 1022424876948422668) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 117658348077061) (lf 7674701306558673305632) (lf 13624270987)) (node (lf 1062946280693858444) (lf 15436333158) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62127843434573) (lf 125358150811726) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224480056518695862450) (lf 1022425977802244128) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013723795) (lf 954876376337989637) (lf 1153049060707205182) (lf 12013723795)) (node (lf 101716973625493) (lf 6862999537914772619308) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270019068102) (lf 102262098313274) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17249059068) (lf 7969633027961332547596) (lf 17249059068) (lf 17249059068))) (node (node (lf 18143888236557) (lf 11677319196) (lf 18143888236557) (lf 18143888236557)) (node (lf 516145) (lf 810743598491795502) (lf 516145) (lf 516145)) (node (lf 128108474179749) (lf 9371909876321398472788) (lf 128108474179749) (lf 128108474179749)) (node (lf 3350935) (lf 6493974567954688507918) (lf 3350935) (lf 3350935)))) (node (node (node (lf 303109) (lf 3506553) (lf 1153022669743390742) (lf 303109)) (node (lf 3825541157) (lf 126451354222620) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 9298086853637220974644) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1022431474152505358) (lf 1957999) (lf 1957999))) (node (node (lf 918828891648401540) (lf 94566926385196) (lf 6789194543922755797030) (lf 918828891648401540)) (node (lf 105015240155279) (lf 927853684028194892) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107619411) (lf 139652339056726) (lf 6107619411) (lf 6107619411)) (node (lf 16443416757) (lf 1022425978204897318) (lf 16443416757) (lf 16443416757))) (node (node (lf 810731505810817156) (lf 1035945571099918422) (lf 1153040265822011472) (lf 810731505810817156)) (node (lf 101716906541208) (lf 11543642156) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564384969) (lf 954875277229064268) (lf 14564384969) (lf 14564384969)) (node (lf 3260685) (lf 5903651734897633214476) (lf 3260685) (lf 3260685))) (node (node (lf 105014032031895) (lf 12482723868) (lf 105014032031895) (lf 105014032031895)) (node (lf 14161600707) (lf 837765194242801710) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 1135023662652391508) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490125) (lf 1153018271159943182) (lf 3490125) (lf 3490125)))) (node (node (node (lf 598023) (lf 8926216199) (lf 720660609083113498) (lf 598023)) (node (lf 3154485291) (lf 954857689606422572) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531386436) (lf 1026919678603984948) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040714415) (lf 1022435872601735188) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973581) (lf 1026919680013271092) (lf 855780692532379696) (lf 1140973581)) (node (lf 7583703087) (lf 1144030864188883028) (lf 7583703087) (lf 7583703087)) (node (lf 119311307530389) (lf 16912449648) (lf 119311307530389) (lf 119311307530389)) (node (lf 66527500640313) (lf 972878682836893752) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1677910037) (lf 1144039658604183652) (lf 1677910037) (lf 1677910037)) (node (lf 1126002723126591642) (lf 9298077842039919706156) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 52232909938767) (lf 112158240014412) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326231) (lf 8560009903114404757516) (lf 3326231) (lf 3326231))) (node (node (lf 3422855203) (lf 102260621656092) (lf 3422855203) (lf 3422855203)) (node (lf 125907840344261) (lf 9298113871936450363438) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454227529) (lf 1144031961552978006) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178841) (lf 6125012668180596998164) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1384593) (lf 117653515763717) (lf 7969732118148251156512) (lf 1384593)) (node (lf 1417261) (lf 927840489888661556) (lf 1417261) (lf 1417261)) (node (lf 52232238784527) (lf 125356808634426) (lf 52232238784527) (lf 52232238784527)) (node (lf 679987) (lf 1022408385213284378) (lf 679987) (lf 679987))) (node (node (lf 14026940557) (lf 1106032) (lf 1153049059767681072) (lf 14026940557)) (node (lf 3959857203) (lf 139648580960368) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 927843785873408058) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249050861) (lf 1022435875957178438) (lf 17249050861) (lf 17249050861))) (node (node (lf 14563877013) (lf 10604118044) (lf 14563877013) (lf 14563877013)) (node (lf 3557138461) (lf 963864886311043116) (lf 3557138461) (lf 3557138461)) (node (lf 140751985574048) (lf 963883578008715342) (lf 140751985574048) (lf 140751985574048)) (node (lf 3326245) (lf 8560172032700990390284) (lf 3326245) (lf 3326245))) (node (node (lf 99517145063587) (lf 963883575726948380) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023060679) (lf 95665565597742) (lf 127008023060679) (lf 127008023060679)) (node (lf 909387) (lf 1144040757645934694) (lf 909387) (lf 909387)) (node (lf 3514795) (lf 7969714097152671875092) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3506533) (lf 6789194534027151147028) (lf 548869)) (node (lf 125905692598437) (lf 113257751363612) (lf 125905692598437) (lf 125905692598437)) (node (lf 7896134315035445444742) (lf 112162266251316) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958125) (lf 127558583541864) (lf 1958125) (lf 1958125))) (node (node (lf 7379454317793767374980) (lf 125353386082332) (lf 7674638256163890004000) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 98966650617908) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405666967751) (lf 139650460008506) (lf 131405666967751) (lf 131405666967751)) (node (lf 2007251) (lf 1022431474957811738) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 17046683655) (lf 1153029269094957112) (lf 1204243)) (node (lf 12550824099) (lf 95669054717996) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 8412670162993851039802) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884496544902398014) (lf 124808529166416) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 50029725442067) (lf 11543085084) (lf 50029725442067) (lf 50029725442067)) (node (lf 8523341883) (lf 1135001672419590188) (lf 8523341883) (lf 8523341883)) (node (lf 811043) (lf 1026933972255146062) (lf 811043) (lf 811043)) (node (lf 3162411) (lf 5903624714399380570126) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597575) (lf 3506545) (lf 7305604289999667413014) (lf 1597575)) (node (lf 783718705347707014) (lf 125351037190172) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13490512069) (lf 9371783757939645825076) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 1044959917515800588) (lf 8389501029) (lf 8389501029))) (node (node (lf 42334217805837) (lf 10604306552) (lf 8560172043696106668064) (lf 42334217805837)) (node (lf 34637904994319) (lf 918836589168787514) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396576851988690042896) (lf 14227816532) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121131061) (lf 140752723378208) (lf 8121131061) (lf 8121131061))) (node (node (lf 1220629) (lf 1135020364855738446) (lf 8560262135479863541828) (lf 1220629)) (node (lf 1098979476296319140) (lf 810742498980167724) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1108003719927611542) (lf 1026922977138868282) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3514795) (lf 6789068428839538032652) (lf 3514795) (lf 3514795))) (node (node (lf 18143888187405) (lf 12080021532) (lf 18143888187405) (lf 18143888187405)) (node (lf 466993) (lf 117659421818926) (lf 466993) (lf 466993)) (node (lf 9003056068993060733092) (lf 8486529211176512684116) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227973) (lf 8560009904213916385294) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1613957) (lf 3416479) (lf 936831192174034966) (lf 1613957)) (node (lf 11342766245) (lf 138546787516444) (lf 11342766245) (lf 11342766245)) (node (lf 6107521091) (lf 954862085102796852) (lf 6107521091) (lf 6107521091)) (node (lf 8523735143) (lf 140754333843470) (lf 8523735143) (lf 8523735143))) (node (node (lf 9961593105863866925062) (lf 918829990421299246) (lf 1153025969352065062) (lf 9961593105863866925062)) (node (lf 131404458745999) (lf 112160790216780) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134419) (lf 17046683738) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 1022424879364341808) (lf 8523800679) (lf 8523800679))) (node (node (lf 1252013892092182534) (lf 1144031961552699399) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 101716906541208) (lf 7822257251347178405932) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232909840411) (lf 112158239834188) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 7969687071156861091852) (lf 3326223) (lf 3326223))) (node (node (lf 855771900802187406) (lf 737308) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 55530505150531) (lf 8412634127599762243630) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870067985174806694) (lf 1135024762163773526) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211601) (lf 7969885230639977381902) (lf 3211601) (lf 3211601)))) (node (node (node (lf 598041) (lf 98959536390151) (lf 1153022670011826202) (lf 598041)) (node (lf 3959775243) (lf 1135001674701570092) (lf 3959775243) (lf 3959775243)) (node (lf 13758980293) (lf 9298194940028278063156) (lf 13758980293) (lf 13758980293)) (node (lf 13577312605488510992464) (lf 1022408384944848918) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288473613) (lf 12482723847) (lf 1153029268558086192) (lf 3288473613)) (node (lf 7583703057) (lf 117658348355670) (lf 7583703057) (lf 7583703057)) (node (lf 14564368533) (lf 7822338323837052616762) (lf 14564368533) (lf 14564368533)) (node (lf 13872496542763149099064) (lf 1022431477373730878) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 3825410069) (lf 139646433427463) (lf 3825410069) (lf 3825410069)) (node (lf 1024059) (lf 927836088755142700) (lf 1024059) (lf 1024059)) (node (lf 1576329145188270158) (lf 7896161339924160348238) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3178785) (lf 7231916387398939181068) (lf 3178785) (lf 3178785))) (node (node (lf 11476967587) (lf 1135009369000722460) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 963865985285799982) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807751456828358694338600) (lf 138546787582042) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342681) (lf 7969687075554907602964) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548871) (lf 3457383) (lf 7969822183543728963604) (lf 548871)) (node (lf 8412490009117514285188) (lf 1035944469373550620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489704943750) (lf 125356405981236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958115) (lf 1022401787203895308) (lf 1958115) (lf 1958115))) (node (node (lf 1812062219) (lf 95668115193861) (lf 1153018272367902752) (lf 1812062219)) (node (lf 97318390243469) (lf 12483543098) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071971074416656582) (lf 125358016593996) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2023635) (lf 140752723329050) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 102263507779642) (lf 140749837156408) (lf 1812127763)) (node (lf 31339638579237) (lf 7895990184446622285868) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748167) (lf 963872580879171642) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304358887615) (lf 1044959922616074328) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 102815008776339) (lf 954857684640038940) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200551866543) (lf 9298194935630231552044) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859747) (lf 1135020364117508174) (lf 1859747) (lf 1859747)) (node (lf 3309873) (lf 6124994650483552600078) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335443) (lf 3473779) (lf 8560009908611962896406) (lf 1335443)) (node (lf 1035923583015338118) (lf 138546787336220) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399365) (lf 8412634130898297126964) (lf 14027399365) (lf 14027399365)) (node (lf 7315497005) (lf 1022401787338113038) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017453136398098436) (lf 139648581034110) (lf 140748226543648) (lf 81000834017453136398098436)) (node (lf 91277957943850287122169870) (lf 102265185321018) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448521) (lf 138552693194836) (lf 14027448521) (lf 14027448521)) (node (lf 7852564533) (lf 1022431475628900388) (lf 7852564533) (lf 7852564533))) (node (node (lf 83417800140907063963435012) (lf 116557159006292) (lf 8560226107782356140102) (lf 83417800140907063963435012)) (node (lf 1098979476296204436) (lf 112161729380396) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526426865737) (lf 1135009369001164858) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211529) (lf 7969660049559096819724) (lf 3211529) (lf 3211529))) (node (node (lf 88521357615255) (lf 98962086723612) (lf 88521357615255) (lf 88521357615255)) (node (lf 1441185969377509408) (lf 11677925422) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 108203214782563847118798918) (lf 1035944470044786772) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162439) (lf 7305658328797149446158) (lf 3162439) (lf 3162439)))) (node (node (node (lf 581639) (lf 3359103) (lf 1153049058022850582) (lf 581639)) (node (lf 11879653541) (lf 1144052852273938460) (lf 11879653541) (lf 11879653541)) (node (lf 13893198019) (lf 963869283820683316) (lf 13893198019) (lf 13893198019)) (node (lf 8523735087) (lf 1022407285298987028) (lf 8523735087) (lf 8523735087))) (node (node (lf 113811198697611) (lf 1026916381478387758) (lf 7674674293757002055728) (lf 113811198697611)) (node (lf 8781505959783715651726) (lf 113260301779022) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48933972369429) (lf 138553766936676) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114783959) (lf 140752723509296) (lf 17114783959) (lf 17114783959))) (node (node (lf 118208171548823) (lf 8926462042) (lf 118208171548823) (lf 118208171548823)) (node (lf 94905178124557991190806554) (lf 9371783753541599313964) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696388194831515674) (lf 1026932872743518284) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3277077) (lf 6125039685380314759180) (lf 3277077) (lf 3277077))) (node (node (lf 1297054836503805968) (lf 983068) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 97926090784102505085681668) (lf 7896134300734210031662) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273498697) (lf 1026938370838528086) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375445) (lf 1153040261392826382) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1384583) (lf 102258473926663) (lf 1153029267081691162) (lf 1384583)) (node (lf 12550774955) (lf 963865988372807726) (lf 12550774955) (lf 12550774955)) (node (lf 14027432077) (lf 1144013269855305780) (lf 14027432077) (lf 14027432077)) (node (lf 13577312604388730732592) (lf 1022431474689376278) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5436219409) (lf 14228168788) (lf 936845485825196080) (lf 5436219409)) (node (lf 797232803100295312) (lf 1035953269224816740) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16443416773) (lf 918836586618650682) (lf 16443416773) (lf 16443416773)) (node (lf 1007675) (lf 1022425980218163268) (lf 1007675) (lf 1007675))) (node (node (lf 5973155865) (lf 112160789856284) (lf 5973155865) (lf 5973155865)) (node (lf 8389091357) (lf 7896161321232462676012) (lf 8389091357) (lf 8389091357)) (node (lf 2105553) (lf 954876378753957966) (lf 2105553) (lf 2105553)) (node (lf 3326241) (lf 7231952416195958210572) (lf 3326241) (lf 3326241))) (node (node (lf 8338730055520019054755) (lf 112156226453532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687948871) (lf 8486529190285791756334) (lf 56630687948871) (lf 56630687948871)) (node (lf 1049465172316979368) (lf 9371981942711529554020) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3473755) (lf 6051252713483388846100) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 286739) (lf 3391851) (lf 1153029266679037972) (lf 286739)) (node (lf 56628003282983) (lf 1144030862041055260) (lf 56628003282983) (lf 56628003282983)) (node (lf 5973286983) (lf 138550545711156) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 1022413881831981068) (lf 1859755) (lf 1859755))) (node (node (lf 11476770955) (lf 113260301967438) (lf 828750298675085344) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 14362591318) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071971074416623758) (lf 139651667968076) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1859795) (lf 1022418281220735008) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 1026932874152804428) (lf 1153035866567475262) (lf 12013707411)) (node (lf 31339638464533) (lf 9297942734051098345516) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 9298122885732774887482) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153061709118554302) (lf 140753059471464) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 102265185853578) (lf 94566053412892) (lf 102265185853578) (lf 102265185853578)) (node (lf 139650796044462) (lf 1144008871808794668) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076773038304280612) (lf 8486466160781729382484) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178809) (lf 1153006176531857422) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1089541) (lf 3424633) (lf 1153018271696814102) (lf 1089541)) (node (lf 3825541159) (lf 125352379449372) (lf 3825541159) (lf 3825541159)) (node (lf 15638077641) (lf 927840485325258804) (lf 15638077641) (lf 15638077641)) (node (lf 16980484301) (lf 1022413881966198798) (lf 16980484301) (lf 16980484301))) (node (node (lf 774698310208405636) (lf 954857684640038919) (lf 1153018272636338212) (lf 774698310208405636)) (node (lf 105015240155303) (lf 102265185566778) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 14362214486) (lf 1728595) (lf 1728595)) (node (lf 16980549813) (lf 1022413883576811558) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516071190675) (lf 117656670388310) (lf 1153049061244076102) (lf 99516071190675)) (node (lf 8120639529) (lf 11543461932) (lf 8120639529) (lf 8120639529)) (node (lf 12691900403601495359512) (lf 9372080998813587701818) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3326217) (lf 5682272791614206427148) (lf 3326217) (lf 3326217))) (node (node (lf 105014166282391) (lf 98964099989532) (lf 105014166282391) (lf 105014166282391)) (node (lf 13624713411) (lf 7600896323561772761134) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288199) (lf 116556286525524) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375437) (lf 7674638246268285353998) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1630343) (lf 3473791) (lf 7010483408616565243930) (lf 1630343)) (node (lf 15637815465) (lf 837764099294576684) (lf 15637815465) (lf 15637815465)) (node (lf 44535388921869) (lf 1135006070466101300) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911023) (lf 1022424877485293588) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842263877932630150) (lf 95666438078510) (lf 1153022671488221232) (lf 7600842263877932630150)) (node (lf 3288719405) (lf 116558836662356) (lf 3288719405) (lf 3288719405)) (node (lf 12544308436063486623764) (lf 138553901154406) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 66528440295481) (lf 1022431476971077688) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 963853893275631750) (lf 125352379449349) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1126004372998078634) (lf 918828888023990316) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2072781) (lf 1035940072535146572) (lf 2072781) (lf 2072781)) (node (lf 3227927) (lf 7674566187574735667212) (lf 3227927) (lf 3227927))) (node (node (lf 1335331) (lf 927843783054671900) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 9298086850338686091310) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755017) (lf 117655798153302) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490133) (lf 6789077440436839301140) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1384581) (lf 113254932381703) (lf 140747823890458) (lf 1384581)) (node (lf 11745452171) (lf 95668115800110) (lf 11745452171) (lf 11745452171)) (node (lf 1695823) (lf 116560715481146) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 140752723296278) (lf 974931) (lf 974931))) (node (node (lf 14026940559) (lf 15301910628) (lf 1153040263674527792) (lf 14026940559)) (node (lf 97318457376912) (lf 126454441377894) (lf 97318457376912) (lf 97318457376912)) (node (lf 9002984002601856041108) (lf 7896134307331279798330) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2072701) (lf 1044959921273897028) (lf 2072701) (lf 2072701))) (node (node (lf 14563877015) (lf 10603937820) (lf 14563877015) (lf 14563877015)) (node (lf 368669) (lf 9371900847131911159852) (lf 368669) (lf 368669)) (node (lf 14564335777) (lf 8412679181188222074958) (lf 14564335777) (lf 14564335777)) (node (lf 3227941) (lf 1153025967607234572) (lf 3227941) (lf 3227941))) (node (node (lf 88255274378863047984037892) (lf 1135019264605519900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768226848774) (lf 1035923579323858990) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909421) (lf 1144039658134372452) (lf 909421) (lf 909421)) (node (lf 3277151) (lf 7010483405318030360596) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 1153040261795479572) (lf 1138821)) (node (lf 10847144907794660253702) (lf 117655261069340) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7047028805) (lf 837768492777685044) (lf 7047028805) (lf 7047028805)) (node (lf 7584194661) (lf 1022425976460066828) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476885643) (lf 117658348478550) (lf 7969849211738563002400) (lf 11476885643)) (node (lf 1433647) (lf 1294448) (lf 1433647) (lf 1433647)) (node (lf 62127843434569) (lf 13825343566) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007157) (lf 1022431475360464928) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 954876376337989639) (lf 7674737355146901635140) (lf 14161207443)) (node (lf 134702591025317) (lf 7527082324569524437036) (lf 134702591025317) (lf 134702591025317)) (node (lf 972895731106496662) (lf 102262635184186) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3162371) (lf 5682263784414951669772) (lf 3162371) (lf 3162371))) (node (node (lf 2214830107) (lf 927837185984806940) (lf 2214830107) (lf 2214830107)) (node (lf 516129) (lf 102266258800686) (lf 516129) (lf 516129)) (node (lf 130307497435301) (lf 116555749474388) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375425) (lf 6789122473134578204686) (lf 3375425) (lf 3375425)))) (node (node (node (lf 565253) (lf 3187075) (lf 1153025968278323222) (lf 565253)) (node (lf 7046766629) (lf 126451891093532) (lf 7046766629) (lf 7046766629)) (node (lf 5302231115) (lf 9371873829932193398836) (lf 5302231115) (lf 5302231115)) (node (lf 7584211047) (lf 1022435872199081998) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171471) (lf 94567060602924) (lf 8560081975002093977638) (lf 1171471)) (node (lf 131404458762415) (lf 963882481047224396) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430150867) (lf 15301640282) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 1022431475763118118) (lf 2023543) (lf 2023543))) (node (node (lf 954846693886673028) (lf 117656804786262) (lf 140751447769168) (lf 954846693886673028)) (node (lf 12416614568) (lf 11543707692) (lf 12416614568) (lf 12416614568)) (node (lf 14564384921) (lf 9371900864724097204300) (lf 14564384921) (lf 14564384921)) (node (lf 3162383) (lf 6125012663782550487052) (lf 3162383) (lf 3162383))) (node (node (lf 105014032031887) (lf 13690830876) (lf 105014032031887) (lf 105014032031887)) (node (lf 14161633475) (lf 8486340039101441851438) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 1144030862041350228) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440975) (lf 8560117990604973473806) (lf 3440975) (lf 3440975)))) (node (node (node (lf 204817) (lf 8926461959) (lf 8560009910810986151962) (lf 204817)) (node (lf 3959791659) (lf 963864888861179948) (lf 3959791659) (lf 3959791659)) (node (lf 100344827885064449117683724) (lf 1026919679140855860) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856913489) (lf 124804502634516) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214731791) (lf 1026919677798285319) (lf 1153025970023153712) (lf 2214731791)) (node (lf 62125695688721) (lf 117658348109910) (lf 62125695688721) (lf 62125695688721)) (node (lf 14295916741) (lf 17046683760) (lf 14295916741) (lf 14295916741)) (node (lf 13872496543863466164312) (lf 1044959920468590648) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214797335) (lf 1144039658738401380) (lf 2214797335) (lf 2214797335)) (node (lf 9224227823600260169882) (lf 9371864818334892130348) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451415) (lf 1135019264605814860) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 1153009474932572172) (lf 3162395) (lf 3162395))) (node (node (lf 3422871587) (lf 1026922976333217820) (lf 3422871587) (lf 3422871587)) (node (lf 125908377247941) (lf 9371900848231422787630) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454227497) (lf 126451354222682) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211609) (lf 6493947549655459119124) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1646737) (lf 117656804573212) (lf 6789149504627947126816) (lf 1646737)) (node (lf 26941055131685) (lf 954862087652933684) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232104501263) (lf 126456320278586) (lf 52232104501263) (lf 52232104501263)) (node (lf 111830139851395718072385586) (lf 1022413882771505178) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879587985) (lf 1089656) (lf 7674701319752812838968) (lf 11879587985)) (node (lf 11289668610479358230546) (lf 138549069316216) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 52232775720983) (lf 9298086856935755857978) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153060609606975724) (lf 124807858077766) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12416458905) (lf 10604183580) (lf 12416458905) (lf 12416458905)) (node (lf 8389042221) (lf 9298122878036193493036) (lf 8389042221) (lf 8389042221)) (node (lf 1859683) (lf 9298122896727891165262) (lf 1859683) (lf 1859683)) (node (lf 3162407) (lf 1153035863212032012) (lf 3162407) (lf 3162407))) (node (node (lf 99517413499043) (lf 113255738097692) (lf 99517413499043) (lf 99517413499043)) (node (lf 118211393151171) (lf 1135002771931398190) (lf 118211393151171) (lf 118211393151171)) (node (lf 909355) (lf 1135033558257041510) (lf 909355) (lf 909355)) (node (lf 3375461) (lf 720657310548230164) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 90119) (lf 3359079) (lf 7010555462912068419604) (lf 90119)) (node (lf 125906229469349) (lf 1135020364117164060) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486430125394151096454) (lf 113261777895476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941731) (lf 1022395190134030348) (lf 1941731) (lf 1941731))) (node (node (lf 1138699) (lf 8926396444) (lf 7969786161343779700768) (lf 1138699)) (node (lf 3288702989) (lf 98966650683444) (lf 3288702989) (lf 3288702989)) (node (lf 114912858267791) (lf 116561923440716) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007219) (lf 1022435873004388378) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 927843783054671879) (lf 1153030368606601272) (lf 1543675923)) (node (lf 12550824083) (lf 7527055302971760164908) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 954865383100809274) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544365527102) (lf 1044959922079203408) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 50029725442059) (lf 837764092583575580) (lf 50029725442059) (lf 50029725442059)) (node (lf 8523341871) (lf 1144008871808548908) (lf 8523341871) (lf 8523341871)) (node (lf 1876195) (lf 1035941171509903438) (lf 1876195) (lf 1876195)) (node (lf 3244331) (lf 7969660050658608447502) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204363) (lf 3359091) (lf 1153006177068728342) (lf 1204363)) (node (lf 8486285992611741450374) (lf 126450683035676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399367) (lf 7600977391653600460852) (lf 14027399367) (lf 14027399367)) (node (lf 7315693645) (lf 140752723214348) (lf 7315693645) (lf 7315693645))) (node (node (lf 80999653353768227677749252) (lf 138549069406332) (lf 1153029267484344352) (lf 80999653353768227677749252)) (node (lf 34637770711055) (lf 927843788423544890) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396716465226540187664) (lf 125358553464916) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8389566565) (lf 1022408385884373028) (lf 8389566565) (lf 8389566565))) (node (node (lf 46731190509587) (lf 1144027563506122759) (lf 1153049061109858372) (lf 46731190509587)) (node (lf 1098979476296319124) (lf 9297969755648862617644) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1777753) (lf 1026922977675739194) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 7010429357724455305228) (lf 3547567) (lf 3547567))) (node (node (lf 2214830101) (lf 837768490630152220) (lf 2214830101) (lf 2214830101)) (node (lf 466977) (lf 11677679662) (lf 466977) (lf 466977)) (node (lf 9003074083391570215076) (lf 1026937270790029396) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260741) (lf 1153009475066789902) (lf 3260741) (lf 3260741)))) (node (node (node (lf 122887) (lf 3441021) (lf 1153035863883120662) (lf 122887)) (node (lf 11879653543) (lf 139646433361948) (lf 11879653543) (lf 11879653543)) (node (lf 13893214411) (lf 9298113875234985246772) (lf 13893214411) (lf 13893214411)) (node (lf 7449927759) (lf 1022399588717477908) (lf 7449927759) (lf 7449927759))) (node (node (lf 113810124972175) (lf 954858787440328750) (lf 1153035864956862502) (lf 113810124972175)) (node (lf 7010555477762724118670) (lf 963883580558852174) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 963886882651390098) (lf 126459138850916) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8523800663) (lf 1022425978875985968) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777027746147745798) (lf 125353251864666) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1531963) (lf 837764096207568940) (lf 1531963) (lf 1531963)) (node (lf 12765696389844703002698) (lf 1135019264605634636) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178773) (lf 693631314737446924) (lf 3178773) (lf 3178773))) (node (node (lf 855771900802154638) (lf 15301640220) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 55531042021443) (lf 918829989012013102) (lf 55531042021443) (lf 55531042021443)) (node (lf 1908841) (lf 1144031961552732246) (lf 1908841) (lf 1908841)) (node (lf 3244369) (lf 1153030365788028942) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760605869320014184452) (lf 1089564) (lf 1153025968546758682) (lf 79791760605869320014184452)) (node (lf 90067113590792198824411146) (lf 1144008873956327468) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 98964100481076) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510992432) (lf 1022418280549646358) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5435957261) (lf 13691297868) (lf 891809489551409200) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 125354929586266) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 134704738771141) (lf 7896125300132025040954) (lf 134704738771141) (lf 134704738771141)) (node (lf 1024123) (lf 1044959920871243838) (lf 1024123) (lf 1024123))) (node (node (lf 5972893717) (lf 98966650126364) (lf 5972893717) (lf 5972893717)) (node (lf 3959857197) (lf 927836089292013612) (lf 3959857197) (lf 3959857197)) (node (lf 1777873) (lf 954876376740692046) (lf 1777873) (lf 1777873)) (node (lf 3211553) (lf 7674638245168773726220) (lf 3211553) (lf 3211553))) (node (node (lf 12013838499) (lf 1144016568389681180) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167501956) (lf 963865985822670894) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108608659625) (lf 139646433427546) (lf 128108608659625) (lf 128108608659625)) (node (lf 3359067) (lf 693635712783958036) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 155659) (lf 3506535) (lf 1153022669609173012) (lf 155659)) (node (lf 8412526037914533249156) (lf 116555749425180) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 126455917625396) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 1022405085738827788) (lf 1958091) (lf 1958091))) (node (node (lf 2885902347) (lf 1294469) (lf 7010591498306157215776) (lf 2885902347)) (node (lf 130304007577741) (lf 13691502668) (lf 130304007577741) (lf 130304007577741)) (node (lf 936862535504150670) (lf 13691125836) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2023603) (lf 1022407286104293408) (lf 2023603) (lf 2023603))) (node (node (lf 3422773267) (lf 1135009369605242938) (lf 1153049060304551992) (lf 3422773267)) (node (lf 3557187605) (lf 783720899202629676) (lf 3557187605) (lf 3557187605)) (node (lf 119311441748119) (lf 8412679170193105797178) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153061709118619886) (lf 140752723837016) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 102815008776331) (lf 963864884028997660) (lf 102815008776331) (lf 102815008776331)) (node (lf 140200551866527) (lf 1135001672419770412) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876069) (lf 1144027563506466894) (lf 1876069) (lf 1876069)) (node (lf 3162419) (lf 7305586271203111387150) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1597587) (lf 3252619) (lf 7305658333195195957270) (lf 1597587)) (node (lf 1384489) (lf 139646433181724) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 918833288083767348) (lf 14564270277) (lf 14564270277)) (node (lf 16980484325) (lf 1022405085873045518) (lf 16980484325) (lf 16980484325))) (node (node (lf 95117487743115) (lf 783720902222528556) (lf 1153049058693939232) (lf 95117487743115)) (node (lf 91277957943850287122137102) (lf 1026922980225876026) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448465) (lf 139652204838996) (lf 14027448465) (lf 14027448465)) (node (lf 7852433461) (lf 124805576376356) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980732527781374738436) (lf 116556286296071) (lf 1153035867104346182) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 113261241024556) (lf 1515577) (lf 1515577)) (node (lf 66526426865689) (lf 1144016568390123578) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227913) (lf 666609716973174796) (lf 3227913) (lf 3227913))) (node (node (lf 88521357615247) (lf 1026919677798285340) (lf 88521357615247) (lf 88521357615247)) (node (lf 1597507) (lf 138550143057966) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 1035944470581657684) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227975) (lf 7969741115451901263886) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1171591) (lf 3383707) (lf 6125039693076896153626) (lf 1171591)) (node (lf 12416524453) (lf 783720903766032428) (lf 12416524453) (lf 12416524453)) (node (lf 13893197963) (lf 9371909858729212428340) (lf 13893197963) (lf 13893197963)) (node (lf 7449731119) (lf 1022408384810631188) (lf 7449731119) (lf 7449731119))) (node (node (lf 113811198828687) (lf 95665028186117) (lf 7969822198936891752496) (lf 113811198828687)) (node (lf 8781505959783715618958) (lf 113260301844558) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972254741) (lf 139653278580836) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 140754334122032) (lf 16577781975) (lf 16577781975))) (node (node (lf 118208171532435) (lf 8053800967) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015911276699) (lf 7600977387255553949740) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825607806998102042) (lf 1026932873280389196) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326229) (lf 6493974566855176880140) (lf 3326229) (lf 3326229))) (node (node (lf 10805829785) (lf 16912449564) (lf 10805829785) (lf 10805829785)) (node (lf 97926681079912863791333380) (lf 927837186790375470) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642343) (lf 1035945569556414550) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391829) (lf 140747018584078) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1646727) (lf 112159112134684) (lf 891797394923503642) (lf 1646727)) (node (lf 11611234443) (lf 95668115554350) (lf 11611234443) (lf 11611234443)) (node (lf 13758931085) (lf 9372080995515052818484) (lf 13758931085) (lf 13758931085)) (node (lf 974965) (lf 1022435872735952918) (lf 974965) (lf 974965))) (node (node (lf 9731956877) (lf 14362386518) (lf 8560226095687728234544) (lf 9731956877)) (node (lf 97318457409704) (lf 125354929684580) (lf 97318457409704) (lf 97318457409704)) (node (lf 14295802005) (lf 9298077849736501100602) (lf 14295802005) (lf 14295802005)) (node (lf 2072827) (lf 1022431477776384068) (lf 2072827) (lf 2072827))) (node (node (lf 10268893333) (lf 113260301500444) (lf 10268893333) (lf 10268893333)) (node (lf 434221) (lf 954857685043019820) (lf 434221) (lf 434221)) (node (lf 1712289) (lf 9298113889528636407886) (lf 1712289) (lf 1712289)) (node (lf 3457315) (lf 7674674273965792755724) (lf 3457315) (lf 3457315))) (node (node (lf 1351717) (lf 1035940071326973980) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 1026916380069101614) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1049465172316979368) (lf 1135032458745348196) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3490139) (lf 6125039689778361270292) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548883) (lf 3457387) (lf 891794096388620308) (lf 548883)) (node (lf 10846892702916925472774) (lf 117653784674332) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047028807) (lf 139650057355316) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 1022418279878557708) (lf 1663147) (lf 1663147))) (node (node (lf 13624254603) (lf 116558836834388) (lf 8560118000500578123808) (lf 13624254603)) (node (lf 1062946280693907596) (lf 1294426) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1071970524325265550) (lf 116562057658446) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1859763) (lf 1022421579755667488) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 112159112429644) (lf 1153040264614051902) (lf 14161191059)) (node (lf 3557072917) (lf 9371729710346070769708) (lf 3557072917) (lf 3557072917)) (node (lf 118211661586583) (lf 9371909862027747311674) (lf 118211661586583) (lf 118211661586583)) (node (lf 1148555360443678910) (lf 5903597691702104670220) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 102264984453258) (lf 1135001672419213340) (lf 102264984453258) (lf 102264984453258)) (node (lf 139650796044446) (lf 98967723868206) (lf 139650796044446) (lf 139650796044446)) (node (lf 107598678076771388835266596) (lf 963886876006727764) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277113) (lf 6051252710184853962766) (lf 3277113) (lf 3277113)))) (node (node (node (lf 106501) (lf 3449251) (lf 7674674279463350894614) (lf 106501)) (node (lf 7046766631) (lf 1135032458745249820) (lf 7046766631) (lf 7046766631)) (node (lf 15638143177) (lf 927840486801653812) (lf 15638143177) (lf 15638143177)) (node (lf 16980484269) (lf 1022424877082640398) (lf 16980484269) (lf 16980484269))) (node (node (lf 918813498284261508) (lf 963864887317676076) (lf 1153022670682914852) (lf 918813498284261508)) (node (lf 97318524477583) (lf 1135009371282964538) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 14362280022) (lf 5839167571) (lf 5839167571)) (node (lf 16443547861) (lf 1022418281623388198) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136283283) (lf 1026938369496236039) (lf 972891875030270032) (lf 117110136283283)) (node (lf 8120639513) (lf 125355869110316) (lf 8120639513) (lf 8120639513)) (node (lf 12691900403601361141784) (lf 927853679464792140) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3195149) (lf 5903633720499123699724) (lf 3195149) (lf 3195149))) (node (node (lf 105014166282383) (lf 1135006070465789980) (lf 105014166282383) (lf 105014166282383)) (node (lf 14161584323) (lf 7822257252446690033710) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288167) (lf 1135023662652325972) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391821) (lf 792711606051405838) (lf 3391821) (lf 3391821)))) (node (node (node (lf 204807) (lf 3506559) (lf 7674566195271317061658) (lf 204807)) (node (lf 15637881001) (lf 918828892587393068) (lf 15637881001) (lf 15637881001)) (node (lf 44535388872717) (lf 1144013269855060020) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718415) (lf 1022425976996937748) (lf 17114718415) (lf 17114718415))) (node (node (lf 7600842271574581174406) (lf 12080685108) (lf 7674701315354766327856) (lf 7600842271574581174406)) (node (lf 62125695688749) (lf 116558836727892) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308434414017740820) (lf 139653412798566) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 66528440164409) (lf 972878681226281016) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 963857191877664902) (lf 125353252028516) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1126004372998078618) (lf 8486421102795223040044) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980287693) (lf 9298194953222417596492) (lf 16980287693) (lf 16980287693)) (node (lf 3277079) (lf 7969714092754625363980) (lf 3277079) (lf 3277079))) (node (node (lf 2617548835) (lf 954865381221548060) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 7896161322331974303790) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500754985) (lf 1135024762163953750) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424599) (lf 7305586274501646270484) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646725) (lf 113258757996572) (lf 1153049058291286042) (lf 1646725)) (node (lf 12550758563) (lf 1135002774213197870) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784583) (lf 117660227125306) (lf 52232238784583) (lf 52232238784583)) (node (lf 974899) (lf 1022405086678351898) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 15436128358) (lf 1044931877553291312) (lf 10805715085)) (node (lf 97318323159184) (lf 10604183664) (lf 97318323159184) (lf 97318323159184)) (node (lf 1761367) (lf 927843783860142138) (lf 1761367) (lf 1761367)) (node (lf 1711436586065756268) (lf 140752723673156) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10805780629) (lf 125354929586204) (lf 10805780629) (lf 10805780629)) (node (lf 1024045) (lf 963864884297777196) (lf 1024045) (lf 1024045)) (node (lf 17248755873) (lf 8486466157483194499150) (lf 17248755873) (lf 17248755873)) (node (lf 3260709) (lf 7674728317161321299980) (lf 3260709) (lf 3260709))) (node (node (lf 88255274414891845003001860) (lf 1144026463994478620) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 113812943986883) (lf 1035923579860729902) (lf 113812943986883) (lf 113812943986883)) (node (lf 893003) (lf 126451891175526) (lf 893003) (lf 893003)) (node (lf 3318163) (lf 7231844334202947633172) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 140747421237268) (lf 1204357)) (node (lf 96218610196643) (lf 117655797940252) (lf 96218610196643) (lf 96218610196643)) (node (lf 5973352521) (lf 8486340042399976734772) (lf 5973352521) (lf 5973352521)) (node (lf 8389533805) (lf 1022431474018287628) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624369291) (lf 10604306522) (lf 855771896439357472) (lf 13624369291)) (node (lf 26941189349415) (lf 1294456) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843434513) (lf 13825409102) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389599349) (lf 1022435873407041568) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013756563) (lf 963883579015348302) (lf 8560181070686570725444) (lf 12013756563)) (node (lf 134702591025301) (lf 7600869300864496861228) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108004270019068054) (lf 1135009369000984634) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3195139) (lf 5903624713299868942348) (lf 3195139) (lf 3195139))) (node (node (lf 15944730714125) (lf 963865983540641820) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228325425) (lf 112161863598126) (lf 4228325425) (lf 4228325425)) (node (lf 134705543946405) (lf 116556286345300) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522881) (lf 7231844330904412749838) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1155205) (lf 3219847) (lf 1153029266813255702) (lf 1155205)) (node (lf 3825606697) (lf 1135033558256893980) (lf 3825606697) (lf 3825606697)) (node (lf 6107537483) (lf 7896161325630509187124) (lf 6107537483) (lf 6107537483)) (node (lf 8523751535) (lf 124804099981326) (lf 8523751535) (lf 8523751535))) (node (node (lf 9961448974183116652550) (lf 94566926450732) (lf 1153018272770555942) (lf 9961448974183116652550)) (node (lf 131403519221903) (lf 1026932875830526028) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916739) (lf 917594) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 1044959919260631078) (lf 8523817079) (lf 8523817079))) (node (node (lf 954862087049461892) (lf 117655797940229) (lf 1153049061915164752) (lf 954862087049461892)) (node (lf 12416614552) (lf 138550008840236) (lf 12416614552) (lf 12416614552)) (node (lf 14564368585) (lf 963882476483821644) (lf 14564368585) (lf 14564368585)) (node (lf 3211535) (lf 6493947545257412608012) (lf 3211535) (lf 3211535))) (node (node (lf 105014031999119) (lf 13825064988) (lf 105014031999119) (lf 105014031999119)) (node (lf 8338874188302428700867) (lf 837765195719196718) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 9372081013107238862932) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457359) (lf 1153022669206519822) (lf 3457359) (lf 3457359)))) (node (node (node (lf 335889) (lf 10604306460) (lf 1153009475872096282) (lf 335889)) (node (lf 3154468899) (lf 94568603926572) (lf 3154468899) (lf 3154468899)) (node (lf 12249124497688531386380) (lf 9371972909123995729972) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129856913457) (lf 1044959918052671508) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288473615) (lf 98964972896308) (lf 7674728336952530599984) (lf 3288473615)) (node (lf 3288702993) (lf 1026938373388664918) (lf 3288702993) (lf 3288702993)) (node (lf 14295916693) (lf 16912449656) (lf 14295916693) (lf 14295916693)) (node (lf 13872496543863466164280) (lf 140749837197368) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3825410071) (lf 126451891093509) (lf 3825410071) (lf 3825410071)) (node (lf 483381) (lf 7822347323339725979692) (lf 483381) (lf 483381)) (node (lf 69825364451407) (lf 1144026463994773580) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195163) (lf 1153011673955860492) (lf 3195163) (lf 3195163))) (node (node (lf 3422904355) (lf 1035930175722176540) (lf 3422904355) (lf 3422904355)) (node (lf 7822338331541218279556) (lf 963865983809404974) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500738601) (lf 1135033558256894042) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227993) (lf 6789095454835348815892) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1384601) (lf 6040027141) (lf 8560036935707285307424) (lf 1384601)) (node (lf 3020251173) (lf 963869286907691060) (lf 3020251173) (lf 3020251173)) (node (lf 100949364644900102929465414) (lf 12483166266) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023669) (lf 1022418280818081818) (lf 2023669) (lf 2023669))) (node (node (lf 14027071633) (lf 983047) (lf 7969849224932702535736) (lf 14027071633)) (node (lf 12550840499) (lf 139648580960376) (lf 12550840499) (lf 12550840499)) (node (lf 65426915254343) (lf 9371873833230728282170) (lf 65426915254343) (lf 65426915254343)) (node (lf 2089087) (lf 1044959921408114758) (lf 2089087) (lf 2089087))) (node (node (lf 14563942553) (lf 138549069316124) (lf 14563942553) (lf 14563942553)) (node (lf 8388976669) (lf 9371909854331165917228) (lf 8388976669) (lf 8388976669)) (node (lf 827491) (lf 113257214591054) (lf 827491) (lf 827491)) (node (lf 3227943) (lf 1153040261258608652) (lf 3227943) (lf 3227943))) (node (node (lf 125905692565667) (lf 1026933971449659420) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486173379) (lf 1144009971320356910) (lf 127007486173379) (lf 127007486173379)) (node (lf 811083) (lf 1144040757646000230) (lf 811083) (lf 811083)) (node (lf 3391845) (lf 8560009907512451268628) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 155655) (lf 3408231) (lf 1153018271562596372) (lf 155655)) (node (lf 125906229502117) (lf 1144027563506122780) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 116560312827956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 1022398488668962828) (lf 1941707) (lf 1941707))) (node (node (lf 1006739467) (lf 8926461980) (lf 792721501656055840) (lf 1006739467)) (node (lf 3020201997) (lf 1135006072748081204) (lf 3020201997) (lf 3020201997)) (node (lf 113813078204559) (lf 117661435084876) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056439) (lf 124804905287706) (lf 2056439) (lf 2056439))) (node (node (lf 1812111379) (lf 1026922976333217797) (lf 1153035866164822072) (lf 1812111379)) (node (lf 837768498751226002) (lf 7600842279266732589100) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 103367511405016791359471638) (lf 954865383637680186) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 115457101795695841518534718) (lf 140752723771472) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 50031738724379) (lf 918828887084204060) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705583) (lf 1026915280557473836) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892579) (lf 9298194954321929224270) (lf 1892579) (lf 1892579)) (node (lf 3359023) (lf 666610816484802574) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335435) (lf 3391859) (lf 6789122477532624715798) (lf 1335435)) (node (lf 1035920284480454790) (lf 7516930076) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270279) (lf 7896125296833490157620) (lf 14564270279) (lf 14564270279)) (node (lf 8389501005) (lf 1022398488803180558) (lf 8389501005) (lf 8389501005))) (node (node (lf 81000833945388945089052676) (lf 139648581017726) (lf 8560226086891635212320) (lf 81000833945388945089052676)) (node (lf 91277957943850287122169894) (lf 954865386187817018) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396716465226405969936) (lf 14227996756) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8389566549) (lf 1022418281489170468) (lf 8389566549) (lf 8389566549))) (node (node (lf 46731190542357) (lf 1026937269984591879) (lf 7969930297422576746566) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 9371756731943835041836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882133) (lf 9298185936127558189114) (lf 66526426882133) (lf 66526426882133)) (node (lf 3383707) (lf 7231790286609372577804) (lf 3383707) (lf 3383707))) (node (node (lf 2214830093) (lf 918833285130780700) (lf 2214830093) (lf 2214830093)) (node (lf 401441) (lf 126455514972206) (lf 401441) (lf 401441)) (node (lf 1892455) (lf 1026937271326900308) (lf 1892455) (lf 1892455)) (node (lf 3293509) (lf 1153011674090078222) (lf 3293509) (lf 3293509)))) (node (node (node (lf 188423) (lf 3473789) (lf 1153040261929697302) (lf 188423)) (node (lf 12416524455) (lf 138546787581980) (lf 12416524455) (lf 12416524455)) (node (lf 13758980291) (lf 9371900851529957670964) (lf 13758980291) (lf 13758980291)) (node (lf 7449927727) (lf 1022401787740766228) (lf 7449927727) (lf 7449927727))) (node (node (lf 113811198713999) (lf 963865986695086126) (lf 140748629196838) (lf 113811198713999)) (node (lf 8781505959783715651750) (lf 1026933975342153806) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 15301738596) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 1022431476434206768) (lf 7986798679) (lf 7986798679))) (node (node (lf 1252047977019793414) (lf 8926396506) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 4228341787) (lf 837764096744439852) (lf 4228341787) (lf 4228341787)) (node (lf 12765696389844703002650) (lf 1144026463994593356) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195157) (lf 8559982881516640485388) (lf 3195157) (lf 3195157))) (node (node (lf 855771350710796430) (lf 15435874332) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 55531042054213) (lf 918829989548884014) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454243941) (lf 8486529212276024311894) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260753) (lf 1153035863346249742) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1187975) (lf 1105948) (lf 7674728324857902694426) (lf 1187975)) (node (lf 11745468587) (lf 11678236718) (lf 11745468587) (lf 11745468587)) (node (lf 13758980237) (lf 1144013269855240244) (lf 13758980237) (lf 13758980237)) (node (lf 13577312605488510795824) (lf 1022424877619511318) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288604689) (lf 13825515598) (lf 8560181059691454447664) (lf 3288604689)) (node (lf 97318524526761) (lf 10604183642) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311307415701) (lf 8412634134196832010298) (lf 119311307415701) (lf 119311307415701)) (node (lf 1040507) (lf 140752723623998) (lf 1040507) (lf 1040507))) (node (node (lf 3825475609) (lf 1294364) (lf 3825475609) (lf 3825475609)) (node (lf 3959857181) (lf 9298086849239174463532) (lf 3959857181) (lf 3959857181)) (node (lf 2105561) (lf 8412670173988967317582) (lf 2105561) (lf 2105561)) (node (lf 3244321) (lf 8560081960708442816524) (lf 3244321) (lf 3244321))) (node (node (lf 11476983971) (lf 927853678659469340) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 9298122879135705120814) (lf 1630279) (lf 1630279)) (node (lf 128108541542600) (lf 1035953266137808996) (lf 128108541542600) (lf 128108541542600)) (node (lf 3391835) (lf 8559982885914686996500) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286731) (lf 3260777) (lf 1153025968144105492) (lf 286731)) (node (lf 8412526040113556504708) (lf 116556286296092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528773) (lf 12080513076) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 1022407284762116108) (lf 1958059) (lf 1958059))) (node (node (lf 9597722763) (lf 1294471) (lf 7674674284960909033504) (lf 9597722763)) (node (lf 792728653582860428) (lf 13825720398) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8781587041621250719886) (lf 13691191372) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056419) (lf 1022408385615937568) (lf 2056419) (lf 2056419))) (node (node (lf 10134659219) (lf 927853678659469317) (lf 1153029269497610302) (lf 10134659219)) (node (lf 3825639461) (lf 783720900679024684) (lf 3825639461) (lf 3825639461)) (node (lf 135804250415303) (lf 963872582355566650) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445881521099734106302) (lf 127558583386206) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 86871821664394) (lf 94564040146972) (lf 86871821664394) (lf 86871821664394)) (node (lf 140200551768223) (lf 1144008871808729132) (lf 140200551768223) (lf 140200551768223)) (node (lf 57731139018789) (lf 963886874530332756) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277107) (lf 675618015739559950) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1597603) (lf 3375481) (lf 6789194535126662774806) (lf 1597603)) (node (lf 2751782949) (lf 1035953265466703900) (lf 2751782949) (lf 2751782949)) (node (lf 15638012101) (lf 9371864822732938641460) (lf 15638012101) (lf 15638012101)) (node (lf 15906676941) (lf 1022407284896333838) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552835723) (lf 11543814188) (lf 8560036937906308562980) (lf 112711552835723)) (node (lf 105015240155307) (lf 1035930179480633402) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027432137) (lf 14362034262) (lf 14027432137) (lf 14027432137)) (node (lf 16980549861) (lf 1044959919126413348) (lf 16980549861) (lf 16980549861))) (node (node (lf 83418980840614172431630340) (lf 1144030862511161428) (lf 972886377472131142) (lf 83418980840614172431630340)) (node (lf 8120639541) (lf 116559775957036) (lf 8120639541) (lf 8120639541)) (node (lf 12691760790363645214744) (lf 1135009369001230394) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260681) (lf 8559955859918876213260) (lf 3260681) (lf 3260681))) (node (node (lf 105014166282395) (lf 1035926877187244060) (lf 105014166282395) (lf 105014166282395)) (node (lf 4765294659) (lf 139649654702126) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 9298194957620464107604) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260743) (lf 1153012773601722382) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1237127) (lf 3408255) (lf 6493974574551758274586) (lf 1237127)) (node (lf 15637749925) (lf 810742501530304556) (lf 15637749925) (lf 15637749925)) (node (lf 927853687049044106) (lf 98963563429940) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114718439) (lf 1022413882368851988) (lf 17114718439) (lf 17114718439))) (node (node (lf 6420178585566483398790) (lf 95666438012974) (lf 828759094768107568) (lf 6420178585566483398790)) (node (lf 8781505959233624260750) (lf 1135020366399242318) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610133) (lf 15435956326) (lf 64327403610133) (lf 64327403610133)) (node (lf 139654554501334) (lf 1022424879901212728) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 711652314142883974) (lf 1035953267547095140) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015911211163) (lf 7822338316140471222316) (lf 105015911211163) (lf 105015911211163)) (node (lf 1745101) (lf 9298185946023162839116) (lf 1745101) (lf 1745101)) (node (lf 3162391) (lf 6789122472035066576908) (lf 3162391) (lf 3162391))) (node (node (lf 10805829777) (lf 17046683676) (lf 10805829777) (lf 10805829777)) (node (lf 97926681115941660810297348) (lf 8486430111093989425198) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243913) (lf 1035945570093285462) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424597) (lf 1153049057485979662) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1187973) (lf 112159246352412) (lf 1153035864151556122) (lf 1187973)) (node (lf 11745452195) (lf 1035923582410866734) (lf 11745452195) (lf 11745452195)) (node (lf 15906480269) (lf 112162668904506) (lf 15906480269) (lf 15906480269)) (node (lf 958547) (lf 124804636852246) (lf 958547) (lf 958547))) (node (node (lf 10805715087) (lf 1089626) (lf 1153035865627951152) (lf 10805715087)) (node (lf 797232803100295312) (lf 125354929750116) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16443416725) (lf 9371864826031473524794) (lf 16443416725) (lf 16443416725)) (node (lf 2089211) (lf 1022435875822960708) (lf 2089211) (lf 2089211))) (node (node (lf 10805780631) (lf 116558836432924) (lf 10805780631) (lf 10805780631)) (node (lf 434205) (lf 954857686519414828) (lf 434205) (lf 434205)) (node (lf 2105505) (lf 9371900865823608832078) (lf 2105505) (lf 2105505)) (node (lf 3178789) (lf 7969822179145682452492) (lf 3178789) (lf 3178789))) (node (node (lf 55528357437477) (lf 112157702848540) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217785703672605851654) (lf 1026916380605972526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541313192) (lf 1144039658134306916) (lf 128108541313192) (lf 128108541313192)) (node (lf 3162463) (lf 6493974571253223391252) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548899) (lf 3285391) (lf 936830092662407188) (lf 548899)) (node (lf 88859811084653856798556166) (lf 1026938369496236060) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416069) (lf 7527109350565335220276) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023323630321834) (lf 1022421578413490188) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403045515) (lf 116558836850772) (lf 1153022670414479392) (lf 10403045515)) (node (lf 1062944631225090188) (lf 15302115428) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 13825163342) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 1022424878290599968) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 112159112495180) (lf 140750239809598) (lf 10403111059)) (node (lf 101716973740181) (lf 98967589650476) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 1026922976333479994) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249067261) (lf 7674485122781442850828) (lf 17249067261) (lf 17249067261))) (node (node (lf 18143888236565) (lf 1144008871808172060) (lf 18143888236565) (lf 18143888236565)) (node (lf 516153) (lf 810743597954924590) (lf 516153) (lf 516153)) (node (lf 134705812644037) (lf 963886876543598676) (lf 134705812644037) (lf 134705812644037)) (node (lf 3359035) (lf 6125039686479826386958) (lf 3359035) (lf 3359035)))) (node (node (node (lf 172037) (lf 3473785) (lf 8560117995003019984918) (lf 172037)) (node (lf 3288670245) (lf 1144039658134208540) (lf 3288670245) (lf 3288670245)) (node (lf 8560262142083443769540) (lf 927840487338524724) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906480301) (lf 1022425976594284558) (lf 15906480301) (lf 15906480301))) (node (node (lf 918828891447050372) (lf 1026915281966759980) (lf 1153025969217847332) (lf 918828891447050372)) (node (lf 131403519221927) (lf 1144016570537721914) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107603027) (lf 138552827412566) (lf 6107603027) (lf 6107603027)) (node (lf 16443547829) (lf 1022424878693253158) (lf 16443547829) (lf 16443547829))) (node (node (lf 117110136316053) (lf 1026938371845161046) (lf 8560262142076933308496) (lf 117110136316053)) (node (lf 11511308765289616048152) (lf 126455380754476) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14564384981) (lf 9298086866831360507980) (lf 14564384981) (lf 14564384981)) (node (lf 3244301) (lf 1153003977374351372) (lf 3244301) (lf 3244301))) (node (node (lf 87421577519247) (lf 1144013269854748700) (lf 87421577519247) (lf 87421577519247)) (node (lf 13624729795) (lf 7896044228741662457902) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 1144030862041284692) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457357) (lf 8560081961807954444302) (lf 3457357) (lf 3457357)))) (node (node (node (lf 335879) (lf 3539327) (lf 7969714100451206758426) (lf 335879)) (node (lf 1400875) (lf 927836091842150444) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 8486529193584326639668) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718383) (lf 1022431474555158548) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187857) (lf 954862082686615559) (lf 7969849220534656024624) (lf 1187857)) (node (lf 62125695688745) (lf 1135023664934125652) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311307530437) (lf 983152) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528306077785) (lf 1022435875017654328) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1253401) (lf 125352379449351) (lf 1253401) (lf 1253401)) (node (lf 1126004372998013082) (lf 918828889500385324) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16913170636) (lf 9371981929517390020684) (lf 16913170636) (lf 16913170636)) (node (lf 3293463) (lf 720652912501719052) (lf 3293463) (lf 3293463))) (node (node (lf 2885984291) (lf 963872580610506780) (lf 2885984291) (lf 2885984291)) (node (lf 117111747322053) (lf 954858786031042606) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642341) (lf 1135024762164019286) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490135) (lf 5903651739295679725588) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1253521) (lf 116557292929052) (lf 6789140497428692369440) (lf 1253521)) (node (lf 12550758539) (lf 12080889908) (lf 12550758539) (lf 12550758539)) (node (lf 44535523106831) (lf 12482986042) (lf 44535523106831) (lf 44535523106831)) (node (lf 811091) (lf 1022407285701640218) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 1089648) (lf 140749300285488) (lf 11879456909)) (node (lf 1466419) (lf 138549069316208) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 927843785336537146) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249050869) (lf 1022431477910601798) (lf 17249050869) (lf 17249050869))) (node (node (lf 12416393365) (lf 126454441230364) (lf 12416393365) (lf 12416393365)) (node (lf 1024029) (lf 963864885774172204) (lf 1024029) (lf 1024029)) (node (lf 17248690337) (lf 963883577471844430) (lf 17248690337) (lf 17248690337)) (node (lf 3309861) (lf 7969876222341210996748) (lf 3309861) (lf 3309861))) (node (node (lf 88255274414894044227608580) (lf 954876376337989660) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 118211393167559) (lf 9298194936729743179822) (lf 118211393167559) (lf 118211393167559)) (node (lf 909411) (lf 1135033558256975974) (lf 909411) (lf 909411)) (node (lf 3342687) (lf 7674566191972782178324) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 1153049057888632852) (lf 1138823)) (node (lf 127005338443943) (lf 1135024762163740700) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047094345) (lf 837768494790950964) (lf 7047094345) (lf 7047094345)) (node (lf 7584194637) (lf 1022435872064864268) (lf 7584194637) (lf 7584194637))) (node (node (lf 7453250302387237781643) (lf 126454441500774) (lf 1153025968949411872) (lf 7453250302387237781643)) (node (lf 34637904994343) (lf 16912728188) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843418185) (lf 138552290541646) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121131109) (lf 124805307940896) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161240211) (lf 1026933971449659397) (lf 7969930296323065118788) (lf 14161240211)) (node (lf 134702322458773) (lf 810742496966901804) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076770979996205891734) (lf 1144016568389943354) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227907) (lf 6124985642184786214924) (lf 3227907) (lf 3227907))) (node (node (lf 1946378261) (lf 95665028186140) (lf 1946378261) (lf 1946378261)) (node (lf 4228325409) (lf 113261375242286) (lf 4228325409) (lf 4228325409)) (node (lf 9003074085041039229124) (lf 1135023662652145748) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178821) (lf 7674566188674247294990) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1220741) (lf 3375485) (lf 7674737329858134196246) (lf 1220741)) (node (lf 7046832169) (lf 1144040757645852700) (lf 7046832169) (lf 7046832169)) (node (lf 6107553867) (lf 954862083089530932) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 1044959917650018318) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961593089371192508422) (lf 11678031918) (lf 8560118003799113007142) (lf 9961593089371192508422)) (node (lf 105015105904783) (lf 1035940075085283404) (lf 105015105904783) (lf 105015105904783)) (node (lf 14295916691) (lf 983130) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 140752723427366) (lf 8121147495) (lf 8121147495))) (node (node (lf 954862087250813060) (lf 117656670634070) (lf 140751984640088) (lf 954862087250813060)) (node (lf 101716906541208) (lf 139649520484396) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564368537) (lf 963882478497087564) (lf 14564368537) (lf 14564368537)) (node (lf 3244303) (lf 7010456379322219577356) (lf 3244303) (lf 3244303))) (node (node (lf 720663361889681550) (lf 14227767324) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1613893) (lf 9297996778346138517550) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 117655261102166) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490127) (lf 1153025967741452302) (lf 3490127) (lf 3490127)))) (node (node (node (lf 598033) (lf 95666437472284) (lf 6789194537325686030362) (lf 598033)) (node (lf 3959808043) (lf 94568604106796) (lf 3959808043) (lf 3959808043)) (node (lf 12249124496039062568972) (lf 1035926877858742324) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129722695761) (lf 140752723279892) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5435957263) (lf 98964099989511) (lf 7969876242132420296752) (lf 5435957263)) (node (lf 7583703085) (lf 1035945572643422294) (lf 7583703085) (lf 7583703085)) (node (lf 14564368581) (lf 17046683768) (lf 14564368581) (lf 14564368581)) (node (lf 13872496543863466033208) (lf 140752723574840) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5972893719) (lf 126451891093511) (lf 5972893719) (lf 5972893719)) (node (lf 483373) (lf 7896134299634698403884) (lf 483373) (lf 483373)) (node (lf 69825364418639) (lf 1135019264605880396) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244315) (lf 6789149493632830849036) (lf 3244315) (lf 3244315))) (node (node (lf 87650737709102135901454371) (lf 102262098051100) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8412634141899923931268) (lf 8412679163596036030510) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642313) (lf 138546787516506) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277145) (lf 7010456383720266088468) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1646745) (lf 6040027143) (lf 6789194540624220913696) (lf 1646745)) (node (lf 24741897609229) (lf 98966650437684) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364581849158054887438) (lf 12483231802) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056437) (lf 1022424877887946778) (lf 2056437) (lf 2056437))) (node (node (lf 14027202705) (lf 16912523388) (lf 8560145035292481929272) (lf 14027202705)) (node (lf 12148170915) (lf 1144052854421438588) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 7896161328929044070458) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902529118) (lf 140752723689542) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14564139161) (lf 139648580960284) (lf 14564139161) (lf 14564139161)) (node (lf 1564735) (lf 94565516918828) (lf 1564735) (lf 1564735)) (node (lf 843875) (lf 113257751461966) (lf 843875) (lf 843875)) (node (lf 3260711) (lf 140746884366348) (lf 3260711) (lf 3260711))) (node (node (lf 125906229436579) (lf 1035941170838618140) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023044291) (lf 1135002771931463726) (lf 127008023044291) (lf 127008023044291)) (node (lf 614443) (lf 138546787582064) (lf 614443) (lf 614443)) (node (lf 3424613) (lf 1153009475469443092) (lf 3424613) (lf 3424613)))))))
set_option maxRecDepth 524288 in
private def p30894 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fe01f813e8b4316142d045a38b0a168a2e0c5870b8116fe2c385be8b7b161c2de45bb8b0e16ea104c04104110836020820c841f010410743df80860f7a1eec04307b90f8e02183e287c3010c1f043e580860f921a9c6f106a50d56378835486af1bc41ab43598de20d622d2c5850b491bee37686faa3cb1b9492d4f5d80a24792140c28505023d7238dc71b003149b687c90f30db2434a589d26d05b20b7c589526d97f60b4c5c6526b97fe0b646ff5269880e16241dc8698a4cf1a640909260a4cb184c13b82750d32498e26084c3006149863098611013e473292fc3b70809497602680510591496e37486eb1a394966029851aa1873efc15090c2a4af41840cc8f68a4ab40340cb9062a4a712ec2795251889a032404f501782fe0ce280ac44509213e1e80b8f8708ee4052927c01f0042063a926d1430ff5492e21f9146a09b067473a4feda09e3fbc0ce8f4c9e9741347a5819d1fd949267ff8f5b033a4172923c4b90ab6151a3dec8210f7949162ad86fe8a17142c34c5233835a45e23c3c84d0f0d20061178ebc8157019491980aa8e77208440040bf808a20ec39d80bea487011405f52418c8616aa396c82d0e5a01923b5c7c903961e643b5523f894a484e9098064a433019490c81f0a47b1ffc41a8844844b0acc112523b8a22071291cc7d90e9f20ec3a7523790161faa413c843104e19ea91ac1cb244b48943a94747907a1d1a919d21f0e5548c608281448e6b05cc0a74115822a1cd2592c36f06e62c92917c6ab105320d4414867aa45b1cfc3eec82d0fb948ae3b1922990761cea913c7dd244b20b43b3522387063202910c7c3243f20f439a521d81f6020a90dc06503e648663b8872aa42f14d4397c0650e5e1f7a909d2130e5948563ee9213905a1f124adc04d059d1dce416877292b325644ad8082a38303cc041419382fe020a0c8c193004a0642282c15d02d61412408d1470d4e17d437a470f8dde1b24327870e8fab20d43ea46018c02198c8e088108f7f1fe43df480b9042202a908c6f10df61a141a945af8afe16ba907c6c30c861bfa906c3eb0b55482e2e38664a41309441a1520781460f2422f5205885e020a3adc83b0eb5480e3978064a403093c2f751ff897214123f2c5370fc947f6378838b0e2547ee2db85eca3f318f437f4815902a1802420c6cb0e191c863908840a3ef126433351bd8dd210f431391bca3eb09c417651f384e2185a425c6f104e20e2c32b87150d1a0d6a3f3c0cd09211f9625d851c8e4f1bc4138838b0cae0d4c34687148e0b21343f2466f8dce1c12290c6e51096213c3938721107e1f9c2a485470bea19bc37a44bd897a12fc01842f18de20e3438a42ed85e201e4176451b8a421a2c28d51f1889a112c01851ef8dce1bd48ce87018dce1b0c3218700a3db094c2f651eb8b0e194420086cd0b8547a622291bea3cf092412185a0a3cb161c2c582248fdb1c9c40886008e471c8c3f651e38c4e1e762ae86e723c61bd441f87270fca212c3ce51e38aba10fc32486e70cda19bc37f915b0a89478642187e6a3bf11242238030a3bb1bfc8add15b0fcd476e016818ea3b31a641ddc09d0776047c01851d78c6a0a428eac2b305e5474e16f8664a3a3171c2d651cf901221428e6c5890b1600c28e5c6c50abe1bfa3dbc8210f6d472631084990876028c22e51c78cca471642088431035470e8a18818a383213440c51bf8c6e461a8dec84f0e421f9c4258727107e1bd43378544a37718f48dcc6e70e0146de16f8666a36b427c80781a31ee546ce066827107120b2a8d8c271059546be2c28631230d46768ce884a901320d440451ad84be0a9a8d5c25905aa0a9a19ec33d0c0116be1f585aea35303dc17951a78c021fac41088148dff1b9c37f51a5892e198a8d1c54508ba1ece3d987e4a343212c3d9c84d0f65467e3f2919d909a20fa3c4c8210f11466e02882230ca6459a397c8170e5d46661d884048657010412181e104190c8619086850655465e02882450566088a8cac747022b20f43b24113822a044c34c519385fa0d4a241c425090612c28c8c68d0d2e14628c7c03f02ee020a8c6c5b7085245ea8c5c1e10415462602983b7088a100a853c24504860a42850d0a12146105c85350a1883e106c85051878de209ac30b51858ca2111430b517784ce45da8bdc05122f5460e0288247010546060888138a2ff0e4432b8394a2fb04440bb8138a2f7089c0178406a2f305ec0e851778ca60b228bac0530852020a8b9d0ad0cc242a28b8c5870dde1b2434c516f82220c6409c516d816602d431b8290a2d703d40e85169886617ba059c03d01651dc641e8770a2cf090c02881e1044d45960288245045100060088005000201941f687290f5720ec3d5516384d60a5c1488359012203dc05a51618dda18b435786faa2bf043c09e515d8cb212523cbc84d0f2d456e390884ea2b30fec018515785fa0ca23e5c7e5096e0f2439387cb09a145560e082b9037d167e2c2859ea2a71d4c416873e8f3b1b9c324843f0dfe19cc2a247258e4a1e728a8c207229f16141ed85a4a29b10bc2f745f38dce1f943f387270e4220fc42786f50be61bfa8a5c73b10761f02409c601109e0cf6421881286770cf403e833aa2931a8c19786dea28f1ba425b8544a28b1e6c8a1c84d109517a603b807d05e9179e2f380810bd1) (ReplayFast.packedGroup 6 0x4d3e048818ea69b025c0c7534b8d660bf437d860906b14c76312931ca6930d845a2c37316894d1e03b82f287730ee42625345887a117a9a1c6bd0e054d0617b8358a67f0844156533d822e054299dc60f06b54ce631a86faa66f1ae434c533580ee04ea999c0a308bd4cc61968324a65f07b42c9532d8ca21b3420085baa65710d42f853298d661bea993c6bf10514c961338294a647099c165532184ce185a98fc65707161c5298ec3c90b294c6e1038328a51b1adc94653198dea46743815317a4ca0d6298ac71125df1c4c34692eea59712a4222865125954c4e31793118d6e167a987c5fd0a894c360478030a617192c5f953098a4e1342983c16d029d4c1610385a0a6071b342de530185fa0d52290c5210e054bfe13b8356a5fb17142de51518d6a454297dc7cf0dbd4be634e86a71b654bde3c1883ea5eb1a7493b52f38c2a0a526cac4b9096e3652978c17302a94bbe3078352a5db01ec1ef51d98e161c248ec9186a5d7467c2a452e982f60d02973c2fd06494b960b7814ea56f12d495b52e3840e4b8631885a4a5bf17d437a52dd84d60d4a96dc2fd0d314b6639188550e0517ce35e85f2a5af1c8437a52d58c461a9437a52d384d6464a968c27504ee12f2967c0930165204625b8810a59b125c965c40109150ed61da83dca58b1b24327870c8be71a742f985450bea17e437a919d0dfd204635388110be6151442792c4a5931eb43e252c58bf21bfa8f3c5bb0b82180c32991e7258a088a963c5c50a4a1b6a962c1e10b414b0e1d88402a5831edc3e8516f8d3e12e4293916ea57f1fa42a252bd8492088a95dd1e10a894ae61e587a900c94ade2938502a56b1a7c2c852b3902e1b6c958c7f7105d0f6631783d90b3d4abe13882cea50f18b4943516f879245ba956c097019d4aae3908830a55309341a052a7822e4a960b8814ea54712b42bc52a1a28e00b4202529f84aa17aa94ec69f0b921b7294dc2550bdd4a663e787e8a52f1cac3c08214a52b140c3ea87e8a52705dc09c529184e20d4a947c5c9109b1894426516fa2de20aa946c20706454a2e42791e1105520468f0872110214a260a2874f0e3d4a1e357859ea50b025c06852838952111424552818cae210293fc6570e2549f62c8927b89a249e63e98802a4ef189c37a43db8c5e1ad41ed859ea4eb1a74939c627246249c68cf86f4a4df1ef43f552478c661bea920c655108148c625c920d887a15128d5c55507c1468e21f8544a2df13448b6c7c90fd1458e08b814ea28f146c28c84c3029d21361e485909087094c2f7483d8caa1c323ddc7bb0faa140a41dc0f101a91236306848c906b0ec420348338e361c7a416c5270db520ae21e9146815700d405548258dd2468a410c6f122c520463728810903f00f48b648178d8e483240ac0472461203e2bf9240844b014411248058dce491a19cc17106711ffe32091aa8ffb05dc8b745918afa1642095c037025516ae2bf85aa83e700e40f941f5807207d20f8c03903e10f3601d83cc879700ec1e543cf80760f3a054c0350151029601a80a4814f00d40534145808e05120a3c047028d050e0238142825f00dc09740bd808a02f2061c0450185030602280c0842f012410b42198092086210ac049042904c601b813087a300ec1e841f7807207da10dc049043504b601b812c87df012c1f743f180960fc21f6c04b07d90fce02583f28e071b9c38145ad8afe16b23dac8430f691f3642187cc8ff3210c3fe4783909a1e0a3fbc84d10091e9640b87a48eff205c3bf4775902e1dd239cc8170e711fd640b880e8e83205c3a047c7902e1f1a3d7c8170f5d006641680188f4720b43d1477d905a1df23a9c82d0ea51d2641687488f5b20b43d647d78ff21f5a3e9c7f90fa51ee63fc87b88fdf208440a41df9042077a3f1c821103d1f3e41a88328f9320d43e747b1906a1ffa3ccc7990fed1ea63cc87a88f431e643f147918f321f223c7c7990f611cce3fa87328f171fd43c547818fea1e023bbc7f50eed1c7641e871c8f1b20f43d0475d907a1d723b6c83b0ed9099641d82648e3720ec38d478590761fba3bdc83b0ef519ee415867a8f07209433d42fb8f1e0bea3b6c78d05f51cce3c882fa84cb1e0c13247318f0a09920efc76d03bd019639980648e571cc403247298e56019238fc72900c9006638f80188e3b1c7400c525f87921894354845f01420a5c0f68594a3a318ec2bf91d086971bac1a546f58dca1bd2383c6e70e0d152637485488a9b1ba42a645458dd215122a3c6e90a8d152e374854a8b2715f42c945958afa165292dc05324bd1cd60278734a3fb195c8fe48418dde21028cdc2432335479e2c291e6a333014c8cc51d784d6475a8d9c6592365472e32491caa3271bc48c9518b8486462a8bec03f22f94636124918ca30300fc8c0516984aa45a2111c0510445089e028822684570144115440780a6101a205c0530815101602984048807014c201440980a61022388c6ef0e211c4e37787128e1b1bbc38647158dde1c52114c0510451082e020820a86b71bc41ad40b7807a02da05ac03d016907ae2c581ea877b16241de413d807e04f209dc03f027504e601f813881a7013406945c38b0e170a8afc03f22bd0546027815082a7013c0a94155809e055206ac04d01a9033e02680ce81a3013406840b9807a02e20a7c04f029d)) (q (ReplayFast.packedGroup 6 0x24b61d883e0924f012c7e2831b0a223f2c27a80491f5e02041fc8429084a108c8b382271f9e3f047d3802b0b1e0f3c2668f8927ca15e21e7c00b00aa016429783cf0f4a1f7a18dc0491f5e012c7e2918d1f9e517c7e5831b00fe020421181531f82043c7c484cd125a1b641a08fbc8637517c7e5804b1f8a01247d7918d1f9e0c6c0a9816f02da05c47c48fbd0db224b42668fc107620f74234857886370ee4016810f1f12167435b83e11f82133449689270db2163c7de831b1f4d16761dc80491f5e0cfc7de86d9125a237c26683131f823e9c2ce83e0a8bf012c7e28173243b109c2a048db8626163c46d43b980923ebc0258fc51c8639041dc81730a22109c42dc153005a046c2dc84068a2f01247d7804b1f8a390c7208517044e00ac0f485a38a2a054a28bcfcb00923ebc0258fc5009e390c72085b70b723f3c08d86d902a6216c1fc808287730ee47d2816f1f9601247d7804b1f8a013c7218e410b4616dc2dc8fcf0236054c0a783f903663efc28b92e91f7a0e7436c8fb910b648722d1c0491f5e012c7e28e431c82168c016802b0232089c28a8081080d168e0b780491f5e012c7e28e431c82054c0a78515036607a47df82270a2f09141238fb9073a3ef21dcc0491f5e012c7e28e431c82517428a85a30b72046c1dc86988a2b145428b8698a8bb01247d7945d03d2517c9bc8fbca8bf0ea41cf8fb9232e3efaa2ec245048e3ee41d48fbc926b1d943a3812a8b473f2c0248faf00963f1441a8fc122ce46347d385a31f9e163c49389350a4e255aa2dc07f00fa45eaa2cc247044d515e087816d02a551563ee852ea8a705b40b88f8906263ef2a28c1e10411513e07b80b28b83091412985c0a89b1a34342859f0762479aa25c30304ea0d4aa24c17502714af62e192bd0b75511e2d2824f0b3d51160bc9180a80b1a7ca02544381de4ab2a20c04f009a071a97dd2fb10a1200e1e48802a87f161c3669336a87b11b4279533789764cdaa1dc4b92875205e2bf8816a8771bd48cf91a2a873195417854378fc6474a955c6f525561b6a39ac39b21b1088e200932d285e148c2e18735049200ac111521b8476486aa1ad08321320e7484752b38c7e15fc2e692b2a8671fdc41f5431908e1f8c331542f88021b3428c52458d8a4912a16c631052950ae2eb86daa30b161c8c2514f8d6a453aa14c5c70c76474aa13c6db256216aaa12c6550915508e018942187fa122aa0fc30102260ca2a0ec6dd28371f3c40e51d38c42474aa0cc1cd0a7615e233dc7ef0cf5505e9b791b8a547073c9515415876a0f741d88518a8271cec3f548038b2211643dcc7b91005208e3dc8822a82305c412a8340a81f18f435e85d727fa46e28a8c63722a15036a008852a8170bf48ab832302ee04eaa04c68d06b11fe63fc881aa7274e4c42854078bae164ca01d4030db950162eb8590a8071fe4418532f8e764cbaa00c7e30cc94ffe9268592a60b18c498253fda386198a0a4c02b004a05249bb53fb82264f929fcc31303e14fde0a9811b8236046434c53f5811e03b405980b52746033c9f9c4450cb24f2a00ac015001a11dc92183ed0f1f1e3c3a153f18ca60b1a9f7c0ef035a07429f6d3df0e3d4fae2668105025d4fa623784670c2d1dae074876b09454f9e181827506b14f960ba813aa7c71ddc3d353e18c62168219fc171048e0cfa9efc74f02854f7601a80e50e3d4f6e015802703294f660d1812ca7af041c0cb812ca7ab1adc2d247598f1e1d62249c4cd075e0f2a246c48d09251e2e327871485cb1cac3c582e4a7a70e141c08c82a437012401c81d52436085c3bd876f0e3e17640f9534780fa4d1a9e8c143002608529e7c4290811405632a9014a79b195c1c78712a79718dc99053c98f521d3290dc0390b9e171c90d53c78ef608529e2c4350bdd4f0e0bf8340817f022c05f51c78c3a471a419c4150e59098604082f284bb107c33082a7055a097413080df10654f06303861505214efe11c8039008e057490153bd84aa4caa272c4ff0289135e26b84e50d314eee3a4873ea773047434c41e583ca08329dbc24304454ed6095800d01494ece2888152a763044409d53af820e067409653ad812202d29d5c1d504314ea60439243014e4e9e90f873ca6a704ac9a98144a74b138c09d53a3811e03b40685159a4c64ddc28c814d22b14e86125820ca38f471c37a5351a3e24d429cfc24d04154e760ad938b2737042c39f93998ea60512902c04324094e5e20e80e9247d4e561c980cd07291f3626887cd10614e4e3e786dc8be7156c2f944c5898a1a62355c6a90d561a7c62153918f0620ba9c7d23d0b214e3606e80db21054e2e0459242a71303a406f8f98a1bf107420b90dea70f13344d45385883a3c129c1c17706514e0627d8f02a6ff01fc0408340a6e701e49b9537d80f201dc1a1537b897212d46d0537982e20d026ddd37918d61ab46dd53798d421a8c6235377a4c614728e7c6c30e02473c40753758d1a1a5c28e537380ee0d029b8c07f068120d62118834a6df1f3c428536d83aa07c29b5c28b04154da672e83151d5d4d9e1ae836d06de26121ecc59f07b220d29afc26b26be4ce29b2c179027d4d8e1358356a6c3319c1bc8b8ea6bf1a141ac535d860a0d629adc37706e226c29acc0f501714d5e0b78154a6ab03bc06a53538e8e1d429a8c6510c2d) (ReplayFast.packedGroup 6 0x23c9c1c46b01694da619d93830681486611d82351d49391601d80391d51372e20f841b1dd937260ea92189b8f06940cd8e46819718d434086fb0ade032a6c2c0e101d238721a1c7472769032e31a861301963614148829704a20d0c0bb834090bf13b423683e286871a542c285890d020ca46e6834302fe05c442f846d07bd217e34486930a3e161442f93691caa39747228e531cb2392c27f858f1b8e372c2e68dc8a6d31a0434a832926d128e62668a391b2d4da6349868109e606943ed8ef31e164da49c3485f8d261a0427986890a3e1a541948e491d323a34730885f1d3a13fc18a8c3c9b0b18d434086fb0ad6163418c8309049a09e46c2828b28ca518c07494670fb63974711816107363b949bc8e71020a04ac3a58739014a021c71f80f105720bcaa32cea11c9238340d487da9b0b163418c824d0196161c2c582271c9e36140d287db28c9361630586110916161c7508e9b1d323a3c74f8e910cc23612a37c01f00ce02d2727c60b0c22122c7278e5a819718d434086fb0c2615ac065946f28e70a44a38c3190b1951be31a86810df615ac065946d82ee51ae1288340a8c339bc09d53b38092011471850a7811e034a065c5870b12032c9bf84049f4f429c11340cb8c6a1a0437d860b0c22184c34a827928c209442a98567092203c417980cb0572033405a835303223e9c7508e0d1cea06843ed4fa7a76605a47d394698fb6519e0d281a71c0d3e9e72e8e231d1206947d354618c6a184ca3082948feb19843fa4eb39d663b241188ebc9d6708fc11a8eb2a8cb0e9c76454639e0a395c0d287daa8c3182c308849128bf03b40478553016951763aa81449c9f161c72e8e571c9e39343308e551b0b11d42d48d84a8b73a5c0cb8e7ea8a71f6c78953b39e16396474281970fb5373603f93b29b8f16142c38dc71b9e175c6e6540f8c36503a3edc5850b0e1f6a9d9c08106854c160b792c9836607426ceca0f1b3a061c683527d82ea04fa8fdc5850b0e36cc6d6cda70b8e36b28c6c15f09f63f3e0a292390a5d016627c805892c7044409e47db8fb6258c7e0c5cd0bae28ba632c5c718c904de0b681369f4f038404480a5022b04540e54f8988221ca22c6c5850b161632737c0250169390e2c78e969b63056c0a24da98096011c7344d9387523b0a51cc5850b0e364c2e48d9094633c4c78686d91dbd258e2c28587129b28e42e48a30924f16142c385e692430cbc61548df8bfe152a46dc5850b16093c10648d78c4a0f2493e48619dea1334786485f9d2e133474e485b8b0a162426f83e08feb0a84172446990be2184041442b88d210ac1ef44bf807e12fa3edc5850b0e1d365198a410b8e28ea397c177027d178e2c28587141a282c2e38a088b7316142c389b1135e171c4d645b78b0a161c6d48db70b8e36c22d1cedb07523b222c6c24d0419145e7498e8d06263922278cefb1e1213fc73744d78376125225fc111012247321dcc4e326c90cfe31e86bd23710c6e35b930480ab011c02a8f9082371cbc2974059883a11d41f692c90945015e3d787de80ab390472180491f5e012c7e283b90b720c6c08d80550b2e3f2a02ac4d70b1a01540248faf067e3ef47208e4300963f141dc85b90636046c2db8fcf0b4e016402b86d90bc61fd43ef84bf0a2e054a26bc05500923ebc19f8fbd1c82390c0258fc5077216e418d811b0b6e3f3c1958fa709ae3f2c36c88df28a60c4c09c8f8889af01247d78e411c86012c7e283b90b720c6c08d85968637012c7e280491f5e0ee42db8fcf0b72015418d8e431c821a1435a833f06563ef47d384f11f96135c2748fc111b63e222cec6310b3d0ee60248faf00963f147218e410772089c01581e90b3a1454a2d81528b3b012c7e280491f5e0ee4113802b0b2e3f2c8b38fa700aa0c6c35a833f1f7a13c47e784290bd913c635a918d0db23f0446f84f106263e222cbc17327650ee60248faf22ce3e9c0258fc5010201f41dc8fcb0a22101c298c02d02a50ee60248faf048e3ef41248fcf00fa015436c88df06263e2409bc10f0271015618d80491f5e012c7e28e431c821ae402a85110a2a3f2c0f48137044e092412383b91f9d04de0258fc500aa01247d785111f963f342db8401258a3f3c09b82471f7a1b6449089630aba253209bc04b1f8a01247d785b71f9e015409b85111f960d041dccfbd0db223f209bce411c86012c7e2831b0d72015428a816f28ba3e9202ac0491f5e012c7e28055077205c40b9945b1f7a3f2c2db86d91f9d015618d8309098e001c02a83b9026e145c7c487db0e8e04ba1dcc3b906361ae40248faf00963f147218e4110b5145e18d84c700aa01640b985351f9512fe18d84c700963f1402a805909ea14442988fca87730ee40258fc5084e108c03f831b0d7213cc25d84bf02a50ee603f831b0d72012c7e28e431c82043c1dc8fbd062e168a1dcc31b00963f14213808100fe01ec35c8516863b05cc288921c86370ee40258fc5063614447e58927063a3e243a68fc1076224b435b85970b3a3f3a3a6c31d1f12012c7e2831b0a223f2c27a80491f5e13343a688d7079e16341958fa706260cfc7de474d899a13d4003805500b20c24097831f8e9a1e84297431d924e012c7e2831b0a223f2c1dc80491f5e457c18f831d0d6e3e9c7de892d1f8246347e7824923f5463636c858f12ad))) (q (q (ReplayFast.packedGroup 6 0x1392a63c0df298d520e1179482a7b305849ec53a981b24ea2249c41309254fae0af93eaa7f308e49fc529d8d7e4a720efc58303bd55f607b957ca9d705b4a7554d7885a535aac2c6cb263d4db6117936ca80b186ca0254978c0a525a40bc645102d4dae125936aa71b037c9c6538981d64e2240ac1591029203e361880e844b091411247fd807e1ff2a61c08f2985560e0ba93b080ab011402a492d884624b2853c0ed214d216e216885a8f171b243c552e38d6e4b8a961c4232585466e0f0919aa333108c8cc518b8082462aac0c659019a0b3a409c57f10261c02aadc3012ab50c7e0b2831eaaff15742a4419384a2064aabec24b05160bd2abdc4332ab155d620e80eb0e3d4f8e07c80b887a3106c2c780b50166114413c83d127c655d2abcc4310a81015e27c957900ae14baabcc4f908ea0fb2abbc04702be1cb2988c2092622082aabac2350b1e07540f9557388f20302ab8c607092155be1289347068155b623c84a2aad713e4299552782d6549aab4c03b0f461cb400583caaa7f03dca9f514b81b2021c23c94cf2296128aab3c60f0c2a1252ab2c0f908d64eb2ab1c2bf0c2d5586301860f0521557e07980d28137027404d8616aabb0274227555b85fe00c2aacc2530be1555e07f84b0a76f07849db52db8de24b6aaaac2ff060247c2aa9c43b08b1554616c8664aa9f1094202554d8dde195c38686890c2d552e0ba81d0859b48a43a79243001a050a162c2cd0c1e0b12aa4c6550cae193c5e75547908e551639d859487c316242c283e0aa8703bc942554181ea54fe04880b2a5671b1c29392b2a25f09b404f4fc99f9244d423b912eaa7b450c8e554ed882e0ebc23a94ecaa77480c3ef8532a313123441a95032312194424854d387ba540c1d9848aa773100ca698406823f047c9dc5539810e54e28a7c5e70c5e453aa9cc0d9014d54de00b81f2aa6b0ebca7d553388ea53eaa98c07d00f20742a97c1d5042954b601d8417240554ae2138082aa53022ca665523806a03a40ad9522822b045405355278db214d2a92d5170255548e02393ecaa43480ca8dc76903954e0e07c93828533546c095428f851e182414c551f8eca072aa8ec4f50289546e9ef8744aa331d641f854b9832e52e2a8bc309067554560d693f4aa2700940594935926a072aa88c19d29fd543e21783e0aa1b10a4203550b84121674106550981ea541e23680b4aa0b03d405a55038762108c1ee550181ca115405354ff8112029aa7ec6cb091153ee20883eca46b056c91a8144a9f3036422a847927514cf60d5933ca9ef021ca7ac0d9248553ce08b8152a9e3023ca78476b882e11540d189eb0ed615644f454f181da02d2a77c1b7298953b628083eca9d7043c0de8150a9d3093c8ba48ab89461f143e087a324520f2c0089242914f22ac4538082a9cf195438954e5882e128aa71c091103d538608893a49067012c41954df803a008404154dd8036007c04154db822604eaa6cc41108ea128a1a1d21f0685535e23684df07b953562f48267268d534e32885bca7af05849eb54d18126025430b54cf88f2490aa28c2a50179090e1219450a99b11dc9215477806e51daa65c03702ca1074a3b54c983624fd2956c1bb2559531e0438455015153160b9933ca98703b405944d7807a03d404144898caa1c52243c65509ae1c4a15ec4870912185a158c2b1057a185aa60c107062604aaa5fc2830151489e0e592270a5d52f60ea80490e521cac3b8878103e20b4c10a54bb805e0832a5cc15b021648d40a1431f863e04b2a5bc02901a54e960bc93a4a96b08bc0ea81f4a967095412685a0a96301dc03d854080071ebc901800307d952be0e59195025952b601d8419240552ae04580bc9e3706940cd8f1aa9531acc357820ca94f069c0cd8e0aa94b0a4414b80f70169528e27f8e70a943094419c549f812e47329cec0db2739525e3099496a93b0b3c179549b87062a2a725ce4b1d4e0c54728549981b638e2a4bc29727420a52a4ac6611d35524e2719478a92339240b28e9ca91f17346d1548d82b204140a154858fc61faa8fdc587290a47ec1e48d592917171c6a954858bae17246a883c91b5548662c2858718ae316c2e68c589b97372c77984171e09200690c88011d5d520e18a936ca8f705a40b08e58a8ef480c3a5812c8197032ca3b8ec12906184c31a947b290a0a5c1258294a90b51ec03c948ca8f751ec033948d00ce008400f86350c261a5414a924f032a0d4c1c482f2a8f718d44939477019651eca4580f72909522ea45948d8aa64eb2a45c0cb124e51dca42d485074a52260d38e14a90f010401e8296a90b0e94a42547b8c261a542c2858b0d020a5414884bf28f5520ea3b9483124e032ca438dc70d2a16142c48681034e066c7058e890516217c1918e771cfe0ee4187858f1d0a1b6462d5487833639f2a41c9270196520ca42c7db1db5520e1d29476a90302240524ec1874a0e9c76053a18b0a162c9d05477a8ee18d434085670df551fe07580dd1c7151f62a8855307c546ae8d583dea8f70c94106547982da043c09d5477819618d434086fb0ade161c2c285e71d423a4c74e86d90b0e16142f38ea128eb332466894658b8e335a632c38f0e2931866328c609c970c441878e4aa8c73a4c1d18e908197032c9b8c5870b0a09549b885eca76b0ebc02c538781e6) (ReplayFast.packedGroup 6 0x170603d85bf80fe07422dac6c10a4e1b7a2d8c7d3162a2e3a1a8c5bf19bd008e1bf802306a21c5c54f941b25a61c9c76c435180460d441bf826b06ae0d4c9698aa1031a338431a8553294a079403c824b016a0a521a8c02319c20dfc26395b1067616c457c8afd0b7e16d41bf83510b624a441388357060a1a543788653031e027437c86168b630dfc1a8929104e20d5c18284c72b62512c0c685b11f6e0bdc19d84c71b760dfc2df89010bea32e42e085b58bce1f342da4fb798ce2e3c1bc8a448b6b15bc2da47cd8bae19a22e0c6530d2e1a3419d84c71b763edc86685bb0f9a170499550cd80a60ffc0184fb78ca60b2c92e81b700620ffc29145f58ace17d21a8c2ed098e0dfcad88cdf067616fc1a88cdb19be179c66a85cd073243421a8c4c706fe56c466f833b15422404a258fb7031606342b3856f06a2090c93186cd00620ffc28c4fb7898e0dfcad88cdf06762a84480944b06ae0d54a20913504ee159c2b7830500620ffc1a84ed986fe1e2c6698cdd19b21afc2e6863b0d424a6441b87e319962eb430d920a9dab188412c85cd2b6537ae8c582c7059e092cadf4c6b8fee20625fecfb708f6439a5c9c5e9107303ec0e847d385be0b4c5fe435185da1f4c2938351073a0e7c84247d3989a0db45be47cd8b7e0bdc8c885f5197119a62e68dea8beb131c9bd86c10a4e1b7c76c8ed5272116c66358b9306f229221a8d0cd07424242011c37f098e17d4357862d0e2e572ca2585530ace15bc2b5802304d64b4ca43835306ae36ec19d8305031a5294121803106a216c41da919119be16fc3348527189a0dbc5104669873642422dac39b212916c6135948706ae06341a983052896090c018818125a6131c6dd8653289a46bc2e28439076e464466f85bf0b621b0465c45b18dba20c48f08cc3098b12dc2a5435185ee131c66f8cdb06a233541da857f0d7e17348c88cb90a4e1b6c41895c319850d4634b868d289a16641a885b1076e46ba1a8d2bd0c1a0ef2121c04f009a0712011c37f289618b435784c700460bf48c995a906aa183c30a82770316502c020820506fe131c66f8cdb048633541a883b5aa06167c214944686a3173431d86bf0d42131c24586690b6a207465c87cf0a361b74a3c93308487090c19294790276071403480772846034a121c34100d201dc0b88031038a5084069402386fe512c31686af098e36ecadc83bf2a06008c94891911972131466f402386fe512cadc84c72b8a0f7401680232a060ed412184c72a060efc6dd837f19be336c1a884c51972505428d91910d7606dc1a9956719aa18ec2e68669103a1f3c36e85bf865e3052262c4c726f61b0429384d10fa620e41cb86de86a30f7401680292a060d5c1aa81c30382183c8c8815329a601dc069424386fe512cadc83bf098e36ec2c286f119be44d41a883530d32183c35d86cd048632e42df937b0a4e1f321a8d5b900861bc4346835123224d442625135a8960d5c1aa860f0d1a4af2878c0ff05e9376689a866121e113162c286f1098e32e49bd86c10a4e3764017802b060613126ecd5b9077e4b0c8f387cd8b8a1f3436d4669a3a619a45ad849916d136366f28d8d0ab23762334d1d30cd22c5616c8b148b6b18ec2e6852725661b6cade8b688487090c2da85a0ab971c5c55055c9860656341ad495b80a2256aae3c3dd288f511c2f7859eab8b56e4040842f041216822fac37f153e571413592d306a60d5c346818106fe1c64a1c878b0e4e334c2fa8cd8ab8b2a7ca0dc37f0e321e2c3938b1319b2337466986a128361afc64f95c72b8a2cf2ae3c37f19ba1e2c66992b32326183c38a86cb196d571631d85cd2b7a4a62ae1c6e9096e209a94cc6dd18730cbc60945f58c7617d46098cdd19821ab419785cd0d7e12dc21f92988beb30e46c08bd31b161ab425b82d9065e173435f86dd106e20c43f191e10cca17d42a552998a964a6436e541b86fe53f4a1c86bb0c76337459e8cb70d42173431085270cca506c36d55c1859e56fe07882f4a5671a8495955bda836474aaddc0cd038556e62d2944704111f9e32c87e6ab6f09c41c4835aa577491425c855b2576213aadac091016d56ce8e987ed10314cbe2eb869f0c36503419f82d110a64cbc148539f85fa4e7aad8c6b328960bf49698355273f56c40889157273e0c92ad8c2fd2816082c03e824d02760c92ad7c6ed0c6a185c04e818eab5b42dc1438f72ab5731cc1c18cacab5309c48c955a785b25032062c0c5091956960878150ab47175caa855a18d7a32a2acfc6230d4a164aaa8c6412aa156760208073007e01c41a08320a5d710f497592d4ab374da4191559983f607aaacbd40d0d7a0e8cac95595ab1a4f9aac9c5d72b234e4c19f540d8c7a186c19f85d72819563e6828a0d030e366a905c2d924155636013802b031d5076a0e8664ab17009c13494a4a42318d41359210ab134dbc19f548f8bae523a9a8c58726a14c5e378931690271b9c40954af82c252ba001c04b0005526ea4d8aa0a72f05a49cb52658de24992934c05324d1209621e8824ab0f01dc9d8556d883a55b2ab5c4132ad5554630e9550a46b042c91a55238216548a00ac0df002905260388148a60f043c98353c584aa4f121ecc62f07b1549e2109526a983058ca60552981be54a2a5fc0e3297d533606f94cca99f037ca6744e582be)) (q (ReplayFast.packedGroup 6 0x198423f80452956022c39f873d0e5a1d7429684d3020e049c0c449dd806e00ec26a49d39776111463847c380461a9c30e86f5108a1f3c2da84b7107e211c40587e3055241e442487250e0a1e24aa882d90c8217142ef86670f86492c1bb89d313ba4cb44eb47c385f611e463d879f8c9e1b243c585bd06fe4cfa17dc4512be203a41d5837f06ee1e2c4ee42a988a21a9c30e86f5107e1c1442287c9108e1f8c25b854b0a8e17fc21c85f90bfa110c21f95f305521b0436986d5238e198c26882e3082e57c2154c4b708a21a9c30e86f5107e1c142a585ff0bf217f4221843f0212151c02c8439108a1f3c3ea87c9108e1f8c154882d238e198c8c386da8553114425b85d70bbe1b645dd84d109a60f343cf87ab0e9e0fbca46850682130cbc353861d0dea21143e488470fc61e2441f86e52b46554416c85df0db21b4c33384d109a61e0c1e681090f1a1e9417d87c303b6128c06f82a8abe71a9c22880590c3a1bd442287cf108e1f8c2da86d11776471c33186e3230f0b8c29595f0977717142eb8bba8da31a9c30e86f5108a1f3c2da80590f92211c3f18789107e1b94ad1955105b2177c2f086670ac6461c3f887830f461b441e684d0a30f57c42b180df0fe20aa43be81db04311e9e01191870f4d55261788a66a30f0604804837106ee268a83cc6e50afe18ec2e686bf0b5a57d4aa8878303b60cbc199810d042a1dfc17d47a7abde18dc13c845100461a9c30e86f5107e1c1442287c9108e1f8c25b854b0a8e10e42fc85fd088610fcafb832f066601648c395a32aa20b642ef86d90cce134424b83bf079a11c43d3878d0ace15bc3bb87c303ee128c07490852afa41e28c3d5492bf257cc8c340598c3a1bd442287cf108e1f8c40585cd0d7e16ac8e386630db60b8c02c55f78c6e1144353861d0dea212439288450f9e1f2442387e3107e1b942da95f52bee1aec98f95f92b4655442ef86d109a20f34af2879eabf355248c38587174d57deafa85b504d6114436f86dd0f0614ac2e285d705ee2eec16c86672bee03a4af855f787560dfc1a955f58b9a1afc36e55f18946158c3c287c09777552437795f117764f2c2c385851a412eee5d98bb7265a2eeaaf8d5492be246fcaf9c689263d57c6aa491bf235e161c5f555efabd6008aaf6c2d9160557ae26386f30aad57a62e6955096ab126458e4273969a2d449968b5484df09cc1378030abcf1264aa954138d52187ca09884c8cb70f24354857d087a187c39d87b70fde213432d84588f731ee49a255e58f0a158aaf1c6450fd920b6350882c8b6b1a842da5309896a4c22af0c63f2ba1577e1e49404abbb02440ca55db830e3802aecc0250275575e0d781d0a1470f24851482d8d8220b2aeac11f0329574e03f807d0be1574624c86628ff318fc2eb861b07921264a0287f90cc555162f4946a8047008caa28361139d573e10390d700525292011d5450046320aae2c96328f2070297ec19d09a91ffe32087890fc61ffc97e91d2aa8b008caa2559986ba0d844da5545ab32551297ec21125f94c6e17f931aab331c5c1b089ccaac7193c36485bcaa8b1c5c64054b38a4e134a9eac4b7087e152a39ac43d0e694c6e13495988f9b1114ab187cca193010401e828e8b434f5486485a0a3ef0d841af8994a1af4b8c18d90c9885e0f726a7c61f0c36353a5c7c6b726352bde1e494148e6b469c700444f84a20baa011c0230e6a2e3a1d9c3b3089d29d657b82d914e941460bb93b0950f0dbc54347358e6a0e3438b8a9ea063067c828500984d60bf41ac47358e6a4b4c38b84c726c6258c19d8a63201227340948c12a00b10fc2a64c678c7e47da61cc5cd0cc9298e61c8cdc8e6b1c5c39a872716251cd638b8c670e691f3625484908e6b1c9caa28717098e0bb43e68a63074a4324a25818b0e6a0cec8c986090c1e0bc433e86cb273e52cca058341063205fc0b8900521ae40c40d295af89f6287aaa2d545071a1c5c531ca6312f94de603c937894c70dcc531554586ae0d54307925f8d1a1c526f6cdff1bda17246fb525d8bae37ea633c38d153d2e3e5c78c670e31165635483c90b2a380625b95ca9ac34d1c41c4c6784d618d4a438d611c021a842a98d5d1bc212dc21e8c6705fa0d64410818103da081c2a58def0fd60f24312954498cf29141b78c669bcb1cec3db925e9ac3032c31a826b0de250dc17e92d30d660d642a98181284207b410382012b9e497476c95af0222047c19286bb065a0d0403b93ad052a0aec8c38ccd0872186ca038de51ac212dc2a583c90b29501e30d9406ab5f032c31a818f2b5e024415d8294a4bb09ac17e83592842080426395c527624972ae7c6a10d5237caae6c1a5034e3cbaae5c43d0a95571603b9347275a0a52aded4d1016956c61d58f23834a069c7915225834a072c9128814962b2c548645437939e0dbc60a5423839648aca675421a94a024414b541b84a60bcaa0ac61b0bae5014a09c7f90cc91656a098594a72311143f3537ba86e1faa998c4c70aad4a6607b80b8a4bb0d0419251e78d52186c2eb84b7079210f42c894130a951f4e3e9837306de2c9a8edc6410cc944d60ff8030a1cf56e4ae283dca11b00a48ed4fb787660f7276cc3892b512e3e5c789ce9b77413c0d08f4c971f0dcc59f4b15874e42323e9c9b706da265a3e6c56f210117d603287910945) (q (ReplayFast.packedGroup 6 0x9825d9c4cd22052e5e1c68710966f1b2c178426f84de185a598c44508e10a66082815905312c0e1c7848894e3026caea49d383523ce24dbc86b133124d65c385c91711241631a80cb2641238e16c91da918310b41f2486b8d961e7a424c62d0b491f0e16c86410ccd1ea602180410b49168689a85a08f4f1b2c28c47a38d420f2493d95de8f3f195c6324785865e30023c1c4b529651dfe0cb89348eb715fc322843f0fdd1cce2bf93268b3f149c416859f09a11cc61b88377136d1c76a6880b68dab20fc3828e01096e21143e488470f6e1b52295c52b0a5a548236ad2fd26891b4e210953a824f049ca9d46d18c5e11c21e6c58f079919c61e495528cd71bcc38c459f8b8a0efc2cf465d883e128a2ffc4a9272117f6138838906ad17ee17e95b68bef06049ea4023871256ea00bc0230de6005c38c45df82c6134a156c049008a0ab22c1c64d0fdd005e0118363002d160623a85aa8a8f061c9ea45078db61324a0243c180a2014c2e14335842a0bee3bf875483b7076c9e3957485c718ec61c4017802e31f400b802305c60bea199ca5f05a629c217dc37506ee264217bcb9705a62c82171c01700460b8c969935a85c7005c12e42e1887a117212ec38d1535005e011801704ba31fa154c6b725b5099691084a284bb32fc12e837516750976353861d0dea20fc38288470fc612dcaf5825d06e24b4c608425d86e20e2c1c68a730e1655441bb89b3201206043ed854b087246fa0efc63b0b9a1afc2d6418598de12646384017802e008c08ac377138502361bb898280b34b5c4184019811203840cc8114802f006400b802306ea2ca200cc0172bde114401186a70c3a1bd441f88450f9e211c3f1880b096e0064046805920f206044258ba70c9e1b24aa440598d4e187437a883f0e0a12dc2a585470bf2110c02c837516062cdc364931e811b0cd4199832f0d4e12dc30e86f5108a1f244ee8451107e1c1442387e30f121b94ad1955105b219042e285df0b9a1b64369866709a2134c1df808d0a96041c12e8c0d26263312084c62f0b3d023632084b70bfe17f4221843f0211006601186a70c3a1bd442287cf0b6a00641ba8b312b0a2c0a00cc29b05da008c228801905b2187435386f5108e1f8c32086672aa21714ad188450f9e57d441f87050f1212dc0c281df234611e404641df892e177c01186a70c3a1bd442287cf0b6a20fc38287c9096e128c3e287490f4657c42a290cf08860cec2b3856f079a0c246ec908709aa14b40cb81dd820e04aa0c2c0df011b1e7c1ba8b3680331904353861d0dea20fc38284b70a96151c2ff85fd088610fc3684017abde008c3d3808d05520b84199832f065a1a9c25b861d0dea20fc423880b0fc621143e7907904f21f2439d86ef0dca31ec471864f0032005c33285f706ee26940c286d50f060bdc086928d18f2567c33581d90eda1dba0c2c6a709a2134c1df812325c60c840f6959f18f1005e35384b70c3a1bd441f884710161f8c42287cf20f2238c19a8333065e1f244ee84510faa1b942eb85df0db21b4c26884d3020e061463d864f0d9217142dd83e70bbe175c228861d0dca077433385f70c7e1e0c4e9850702861d5c3a887330f1a005c1e641dd98f6193c36485c50b760f9c24e89d30a0e0ddc14c418580ca1cac3d482fb079900662c3833506660cbc35384b70c3a1bd441f884710161f8c42287cf20f209e422887050f920b8c132882d0032492c2a284390bf24f2c3318bb7259a2eca00cc6a70c3a1bd442287cf105a12dc3e489dd108e1f8c0ee852b0db613442698675082e0f1c1e086630bf618fc00c87f10ac5006608387490ee61df409581f7043606140ef801883bb150c353861d0dea21143e7882d096e1f244ee88470e7620fc372871f00ca480c396872b0e521e143d4874b0eee197436a95e50c7e19ac0ee85810b060f3426a81070256061438e41dd8f061fb408681dd0ed919ae372857d2b3e1e0c0ec81f08cbb150c353861d0dea21143e7882d0f92211c39d883f096e1b9436d84d109a619c4083812b030a158c31f87ed0e62005c0eb959f0799099635384b713ba187437285d70bbe1b6432e871f00ca13443d483cd0b02004400b844304ca1fb2170c33506660cbc35384b70c3a1bd441f884710161f8c42287cf20f21f244ee87890dca568caa882d90c8217142ef86d90da6199c269810705c2097636485c50c9e16f410886410f161e7c1bf804501be097439582fb8b02005c399878285c3348418d8c1c811b008c35384b70c3a1bd441f884710161f8c42287cf055241e43e489dd08a21c142da87c310d61b7437186710a5614b4046924b0a8a17e48e3866305c20b8c25187c511c61cb2046c27900461a9c25b861d0dea21143e489dd10921c9442387e3107e1b942a18c7b0b0e0bec31f91c70cc61fb4170808d11c655d43ad826500260ddc0c442fb8c3a1bbc46082fb0cd5230646082e105c6579438f48c1920a4fcc460486b8d4e187437a88450f9e16d425b883f108e202c3f190790e0a21ac92589d290d717842ef85c50d4e187437a88450f9e16d425b883f108e202c3f190790f92277442487250f7a150c4e98c7b0c7e193c364878b0b760dfc1f38bbb0cce0eac24e837106ee24d4269852d03961d9c435872c926b041c0b08934a30f46540e54bbb8c7e17842ef89dd05c6) (ReplayFast.packedGroup 6 0x36e46ff861b0c7a0d2c6eb86c50ab649148ee88531abe1e243f185431bf619443378bff24d60e1447187ff0b8a2e442de91e9042246b4697466f8d6617fc57d45439b5a186c35986810cfe482ca148bff27e62e421a5cdad0d6609fc6ff861b0bee1ae46dc86fd0e3229cc1a585431abe4b2c6fd86c315f617fc5ff88e323864b322a1c4b71b5a1adc35c869b0d0619f41e488d70a4a50bc28c85e7125a44921a5c5c50b8e4cb46fd427f8bee36b4184869b0c46150c96a8675069619bc13f8c8e8cdf35641e486d514810d2e1a58a73259617dc6d692d5107e450c3378af51bea17fc36192cd17f119be6d692d52596211c3f186810cfe19bc1c28bab0bfe4fcc579942914c119be6d692cb0c461a6c8f78cd0869717dc2a186751b5a4b5441f879722861c1442387e3096e188c539857d06121a6c340867d1ba619bc31e8ae30bfe2f941c2920b0696373c68886510ffe47a45bc46758d8a41e2337cdd304fe34fa2a1c6b919510d2e1c3942b237219bc33a8543069529ce2fb8dad14e61acc66e4a738c461e7464e45f795fa17dca7d8acd0d722b5433e865b802e20f22fbd4fb15ce53ec35c8ad50cb62bf42fb8a73238b195c33e8779802e1c322fbc6b915aa36b4311965725aa096412f883f14c22acc38285f72011196ea7d86b315f513468e2927684ff21143e488470f6e1cec25b86230dca0f2432d931d109a4d1426a84d103ae176c2ec827f02ca07c43bc853295fb2bf4a7dccdf0d7253ec00b8ca8acaf1b942be8583108e4b52a7dc6b30cfa2e5c963d2c719b916062c08662a58f0d8c63f519f8d361a0c9634647802e4b12221c429049e17c2111c6510445084e700919f2c45016632386bf0afe12dc372861d0b9a4e4c95586f5238e016402482130a5a211c422829d10161f8c2c187ef0f921f3c2d5866308862774a7d9574aa7b0fec2914dad9b5a1adc1bb89c4a8671acc35c8556a5571afc30e85cd25554e4e30e81df28661bd26d9c6490aba1bfa6d6c6b30d6e332a417d53d105d36ae35e93932aa135ae6d28db30b9236aa6b4d48f1b59359e6b48d6b0bae359ab2ac6fd002d37c62e685c71be1594e2138406aca30b6463352718c4e19cc33692712419593e07d82f4a38b47143e1564d887a4aeab25c32f0d461b72412c62b01462092b24c2df18cd49ce2ac9272a2bb03343f3915d0956101ab23c72125a9591621f86492575590e35e86feac8310041da40598d42187402c882c9b9308bc6e453d18ea61df49e8563f810e02f2b1ec0492405064e2168043009a03c40c9563ba1e6401c26690e2ac7305d48c0563787424402b1ac74b025d1ee642683c90f7158ce1b78a4aac6302dcada827706b158be012962d80ee04e202bc41300ad58ae25c8559234558a6acf923d25a9589e21e87ee8dcf16143734c398dd230e21e6c41b0799572613a95c8a3ef0d8c8fb55a7870a569aab6c0df2ad955ce06f9572802b104400a414980d20522154c58505514c76354931cac4b1b2c38856238d4e49da482c6ed12092136354884c9a9f18746a75621a2ea020c026848ca7db01249f651d98de24762a5ec0392979587e03c85f0ac3b17246f7561b86f22972b0ccb532c1230a28bfc70d22fe1c42b0ac07f2c29079e0f3822a98b317342e48c5888bf4b0422f4dc5896e12d46e247a98c5a1ea2b0bc0cd22b9585603b84b0ac270efc2e29286a6a704149a94c678c3e319ab08c36106c6292ab07c3b107bd583635a859cac1718f43314b598c3e2d627e7c15f1f9d127624e847ca8571bac325825f0fdd1de63d08778a5171a7ca1548298dda20a2383d28b0e0d582631a9328ac0f1964991560587ce203ab01c4bb0a6e146c28e867d0d9a58068cc84f2abff173440b55fd897614dca175333887a18ac9994c358c9230d2afdcfff0336069c7f493ad1e6157e613382c8abef1b3432985bc87f31b341fc8518abe706847ad55758cca198caba86da955f2a949968aaea85b09aca1655f18d9a1472af7c5cd101d167e350859e8b431adc2d045078f9e1a842be85069053196448245078a0e20a28ced19d25a91e0e3508782abd7187437a55e584a2463aa05c2fd06520444a0552f78afa4bdc96a55e387f60ef28dfc55d237d53ee3d594fa91bf05c40a9464d84be19321a5c8df0695141e35085d70a0d57564b1813d060a0d52ad2d1930c124ca2947c6a1251d56162e685aaaaa31af48fc55498c9652ce402915b248952ae31e92448137026c0ca51358dd21bfc4289135109d45b61bf833e8dcf161c2f38f128b3f12d42cf454581225412185c59306161b72269c4d322da151233dc6e70afe190c33d53cb81760b3a326c64d08761fb22c1c43f0b054e4606681c4a6b7183c14a52dfa14e070a963d32d258e50ba262d1e10e424b7c262533fa4e2492a993c61b0fdd4c860518f68a6271b2c34c530fa2a6490a2d0c7a90b414bf6020803f06514b5e0b695a4a57b1004366865125794b361c28f38a4f7190c40952218d9a4c5a8eed1dd105547ce19f924d2bbd45be2ad916ea3b7094497451bf8e06456c8cac55d249544d641491e1261d41e62ad88109e73192c8dc4dd9907e450c19f40a9810e03640544d218a3a146c260840498cb429c0df4c398afe10fcaf1426f8a3a146c348869309861304029826e983b1bbc32b91f297770b648e3426180f6))))) (q (q (q (ReplayFast.packedGroup 6 0x4c7a02cc0590d72084c65641d98c7e2bca086c6eb0c99016602c82130d662bfc6d692d515fa09fc46b876d179221143e7882d021a07641098a410c7e084c65041d9842632e2086c27f108e1f8c5e48dad0c460434332866301d61cecacf823703b219cc34d8591078e00e442287cf107e1f243728059042615f4184844111521cac3bb84c90fda10fc1e244c9846e09ec0eb81f0821b09fc0ec8673179221143e787c9108e1f8c39d82131b5a1a6c22089030c46199433180eb2b3e08dc2c883c7007204342fa44418a5a177c37143c58426330a0ecc8d70eda36b43118bc90d36211c39d8591078a0f1cacf803904fe21143e7882d0fc620fc08686e500b2084c2be83090db61b7429684c90bba4bdc0ec8af915f6471c33180eb124a1104251871b0f8a250c3964925ab3e07642ee8039000e1cac3bb91d303e11c6e25189250f8a4b2c4b0872c88831b6c29686e51152198c07580392aea1cac38d8777088207c413d87ec924b128c492921295f301641098af895f72f2446b827f108a1f3c3b6882d04262bf431f8ca1197229069658cd491af016410988d70c762be246bc69b1b5a09fc42287cf1792211c39d86230d7e164436d852d078e1f8c08680590426235c3318af891af09fc35f8bc9108e202c2d688450f9e1a6c6d6873b253a1774acf82130612235c07591c719b5235e02480390e5a52f43e291c7094d1db66d6862317921a6c423873b0b220f1cacf88450f9e1f8c405810d042609fc1848d5d11ae355c35f863b23a21b6c3328663045e14b407594bc8a0f188c9c792d4821b2bec42640598426336c6448dad179a36b46448a411b5a322496a869b1b5a2f2464486230f62164c13f940500762f745ec86e5042615f4423883f0e0a325428386dd03b217745ee8dad04fe32245ec86230dca2f24109857d06121a6c4818c931986043465092cb0bfe335402c8bae821b1b6c29687e30c7e10fc9ea95750fde04341a4876c992b20fc38288470fc61b9433986bf19aa324c9658ca1198618fc21f86650fde152c13d8181167e40244e7818719052f761098bdd19713226359821319c12f7610986b319c236b413f8bc9105a2f36b238830979309fc6d685d715fb084c66d4ad78d824ada539c1ad2a85235e1098c930d723214962882b8426005a2fcc6bd0bf1203e41587008ff717244074387a34a1f9a109c27f042636b4359869b153e2fe454d4213870e0d8c10945f9ab124a2a1c3c5f90d66235c2ad8387196d1fde2e49426870f09fc2fc88d70aba084c6d686b30d36327c3fb8c910bfe2eb41c3959719b11fde2fc855d0d66327c53984b71b5a2f343fb8cd284271fec10988d78d6633023fdc21315ae17e4359855d0ab61fec46b8bdd19122bf45e44c898bf2156c2ae86b70d661a0c64485ff193d32261c482711a6e35046aa91b32b024cb4a17824526552f7610985f90aba1acc64f8bdd14e6235c10984b71b5a1acc5e68cd297bb084c2fc855b177f1acc65b48d795ae084c3fd85f90ab61acc46b8ed917cd235e2fc855d14e612dc3598c9f0fee1acc64885ff17591fde6d6827f0b9229cc34d86830cfa1fda3fdc27f14e617e42ad855d096e36b4359869b0d0619f45df8cfb1a2617fc6768bcd18f617243fbd28f11ae1fec29287f72c0a14625e6c69b0d064cb4a1785c50a4a235a342cbdd0abe2f32109c27f15ae29cc2fc8dad0d361a145fc8c890aba325464b95b70302084c64685ff1935325e13f8dad0d362fe45d44c9584fe36b434d8bf918f9322634d8dad04fe32f45fcc6230bae4b5431e86bd108e211441f87e30f9e450c33286dd073a0cfa5ecd5df15f748f4b114ad784fe1af46d68ad719112bce2eb95d095af46749664a73a86609fc2fc8dad0d661ae45398d9f0aba35b456b85ff15e62f62539ca730d722bec1b18af517f20dfc1c28bb525a60dd45844bf99b5a09fc35e919d23712bee35c85f90bfe328c2ae8c948bf309fc5fc8dad0bf24674aa845f98bf21ae465345dd8bba08e4acf45f984fe1af45fc8d2f0dfe192c32488110bf22bec64b85ff174934be6d6919d17f32f4c13f85f915f636b4359868319122eb46978cd317f22b9c66c4bf98d7a149c2ff8cb71982327c6d9884f23c22fe2697cbd304fe1af46d686b30d361a0c33e85c9241e214c428880b0f9e203c36d882d07ce149428c8cb6991309fc3598dad2b4e33625fcc525285e327c9258cc097a71acc35c8caa9757456c6d9482ba49a4a3a2fcc5f90d661ae4655827f0bf21af46d686b319223304415916f23ba1fa465b86430c921f3c669919f193d17e613f8afb0d7a36b435c8685175617e45e98c8525d646f40c092cd2b6e2e825e9c5f90d72328a2fccbab04fe1af44088c8904fe1af4408869b1b5a188cb119319108e20fc1bf87b722864b4c37f85f91666481c4e14bab9b5a09fc1b186230d7a1ae434d8bab102231da5d5c6bd0dfa56ac98c4afb95f61ffa57ecbd317ce4b2c5fb4afb84fe29cc35e881115292bd631e864b17ad2bcead38db495cf1af4aa8936f251529ce35c8a909483211496a47ff8d662a7a3cbc36313c11b560c893ad04d60a5233fc0f72759096612c833c8cdf0b44165458384be160a2fbc4b70792135213fc27f197d150e2e38af288c3128423080e30ccd0d2e2f3914084ff17dc6d686b30d721a0433e8a7304fe) (ReplayFast.packedGroup 6 0x11ecaa78eea843300d43b9821919b63b3a10cc7530d121a5434785870d0208cc10c872d028e103427a83e924d23baa66fc1031cfe041c0858e531cce00fc027926099b71ff48be8ea906120a1c9b64cd5982a040c05085870b1601441138669233e01cc7678ec324c206bc1d48e96982b182c3098c1505970b3c8cf82ca982b38d47708731010e036460a873f0efa004c2c3858b04563adc66a8e670216041473f8e53042a08cc1178ecf0ffa3aa266ace351dc21cc408180a1009e335473f9261020e00fc7294cd5809e3b84344860b0e2a09f445f915107062e6a398c5870b160a6c1528730982b161c2c580bd28a20a6c398c22b1d6d19ae06d80e71c650dee2e4946484fb34cc335858504fa1a542c5868106f6338406586b706461cc21bdc5c50b0e33542c28ccd0d4a58a40f6837b05a2336c31d91c68cd7161c66a8585199a19ac2e48cde8cd719ac67080cb04fa3b6c34a86810e620e8c878832286f709f430986950c0a1a041488323167e0dec60a4d338b0a161c2f38d32a33f161c2c58ced848a089a636c03f0b16162404b811100611f4e2c3858b0492089a1f7c6950b0a162c34083ef06460c949b58cec8e631cc406587d28e631cc4b198c6ca33b3a4c0d29489097e3942878cc971d9109f69b88d330e3209f46fcc5850b1251f26f7cdef1d3134ce7898d330b0a161c66b961d1bf13abe7578421083e3c02757d3851e1510ae2c285890855380e78285a91d7537be74785a91d4116de2db8f128c47188c352954725a936f620d84211ddd2f6675494b51d6d19a62c3858b28b116de75f85a91dfd09f613e824d0b1a0c6434986810b6e4f0c27945b78cd209f4126858d063216dc5ec93c310c119a62c5858504fa093410580cb26e21c64789457b84a243c213eccdb1a6619a400b827d0af60dcc1bb8dbd16e515ee2a887190cd109f63349371002e284c7578e0319b61c642c28a370c36161c51f863b0af6032c2aa899713ea28b413e843d2b65373e6e78ea08cd34dc42c28f131dea3ac42c786691bdd45460c5818d239936f60658dbc9cdf153c7375131886a41326ffcdff20f3068c0cc8e4697a709545e9504d84a61ae264bc5850b16325a760c5850b0e09547605005a87a0f7a760c42f0bd921864308e5e9d4b383474882831d19390e746830f1d2537fe8268e489bfb0efc2794dfb8b0e162428884069beb3a942c78eb689cf139c69f4df382de07426e9c54f07bd373e7218e8c8b5b1b1c2d64db5819212426d6cef71dd6115470d4d9f9d623b7c1898e5e9abb1a2434986950d1e1a040d981af24cd356631d86a5238d34ce2c38d329aaf091417a4d3f885a0f82699c6690bae171c6fe46698b0a161c3348df29a5f19847654d139b3235bc2ac8da099db043c9304cb99d82518a64bc24b0415325675094951d21322608b949e97bb14442454bd9802e16da5e9c4330d71113e07d844e886310c48e04bcd8c3a1e725e4c6032ae12efe7128e5f03463a8a5ddc42f29a517ce25c85f29743189c34e85cd286249da57fcfc708f644b257ec69d25552bee89d913108ee3f3257cc6492c852bce32786c90781293621f92ba9483109c218848a8c531a7430e863d0d7a18a41cb8399283918a634e861d0c7a1af419f959110a60e8ca0042598c5209624b0c04129d1100e21385970a2200b420141fd8c6207f4ac54943809e014c291492588f24ea2481c317287d235e029952a915308449e548138c86096c315881290570cec88047ff887e58ac93784808fef12e48d147ed897240123b6c425080d16be36385ae8e37113406484948dc715f499346b98b0e16142f642e18c4e0b8235bc24f04151ace181827506b519ce02c8329064a093497445af8c8a16ba32dc43f2afd193609e896326b9177e80482fd171e4a348a890508bbb024401845bda5b215222a3c1c1012e0712296d61113ca0ddc69943ef80b2010401f8326878b016497e434ba3160d262e184430b7909fe16f8a4c846f140c8ff83ef0eb2050a109cd8903be361a02ccdad04fe08dc1a4834b00b2084c00b92c5179a0f121a5c67d0d6609fc1098059046e196c1a48dad0d6e005c66c85d706963304220c559193d0f163608527105a4a2c2e48cce869301641e28349046e084c13f8dad0d3619f429685dd0a8e188c00b8779248218e422085d7238d151e2ee83c500b214b41a48237042609fc6d686b319b2186c2eb86410cca005c40d92411902327c8f08cc10a8e27322eec3490d66177416c8cd88bbb14b41e28059069208dc1098dad0c46005c16c9241088331f464d8441197914b62968dad25aa211c3f18059069208dc109827f0cfa005cad18b97153514b602c867d0a5a2e5c3ff45918d7e334a1e2ccb31b5a09fc5df83490c820f121a4c52d069232cc02c9281175114b6415823686930d2411b805904261acc00b8cb725022eb21a4c059046e0d241098017195e4a045d24349846e084c00b8dad046e4b5441f8705108a12dc372827f0c36016434d867d107a14b43cf8b97258a2e7c5d38b9b27aa30e41a487328a5b08dc02c8213238a299a264c0491b91110612f9656846f08dc35c8c7306c62f4a1a5d2c506950f1e36083eb0c8a1fda11bc3c7046e1ae41bb8a0c878f1ae43598db5046f1acc35c8cab046e09fc3208dad078b175c34d8bba846f1ae45d080590cfa)) (q (ReplayFast.packedGroup 6 0x3b8411282b905da3adc13c936c8533002474b80fb1cfe086406d877e801303447678009042a467c75b4009889e3aa407d8e7f020e03447678163043204ac3a587391d86002470c828305310026004815188d64f8a004cec3089e3aa407d8e7f020e03447678163043204ac3a587750e8e05442c3827903ee4db49fc8eb7001226bc2b887d31de515c60688ecf02c600dc2e587930e51113e0688ecf02462f6466a42998112038c052421981a20c4476740fb81a23b3c10c830906263aa446d80fa8433034409186950d02086419389a28433113c74b95651c3215ec0688ecf02c615c471a8299035e3b8439882188533113c74b85eb0532399a2f5c0fd1be515c606880411d9e058c0268c890ae115ee0688ecf01c603647618e35042a06b475b82b5288515c67788e6705ba4d4a227c0d1074a3b3a0a8c5850b0e08b41208ef3086617aa07dc7db1de503460688ec319b6113a068c0fb01a20544295c56d1d2d05463be80fb0346559470c40d18efa15c43a381230d2a16142c5868101a2386401e809126d63aa419483151a663a5c0b0812b020604148e6804f1ccd034607d8571243e03440a88e35010e15ec05241518a561df42b88747009a025c0a88e9702c204ac0818105239a399c5e9c071036e053a0a8c17b035a20e2068c52b01f603fc3be85710e8e1a24349805b01c203640958e971c6a040c082817b035a025c73380d102a215cc24285188a5703ec07f877d0a56038406c8e97246638d2295c3090b1a3aa407d8bd31de608ec2b8921f1f1202940068ef10a5648222bbc2b9255914ae2bb85710e8e00dc0ab817f02e205ec0968eef1b7a399c74b82dd0a5654ea7c4c0fb0af709e42bd4d3382f648223beccdb0ef915de024857699b715b407d477d9cfe041c2b887471d2e516c0b095248aef19a475b40fb81f63b0c19c844f874e3a5a19cc56f1de90bae07a822f82f6575a07dc5710ee219a475b8bdd0aee487c01b82eb1c6a0ce470c80870efa3a5c07d8cdb1a66029413c8c97089e3aa414d822f199e06cc2b4963f1cce3bbcabb873e9a6705ec0ce95d71cfd336e3be8e9701f60bac12886690c16184ca4e477d85d638d419c8e19010e15c43b886691d6e2f740248577243e00dc0b0877d03463aa411795208673162c2c2936b1d5209443348eb70ae21dc43a381230d2a1a041948315290609e4a2780911cfe041c0cf812b02b20ce473342eb8ae21dc43348eb717ba1d1c0268f891d52336c74b816105d600f404791cd02060c540d2812a85d719a475b85710ee22f747c4857719b63a5c0b08747243e18443028e1908e2068c175827901960294006933102590bae754822f01e20944175829b1a653e2602682510ae2487c2c2858b00821634105936b061209e470c81a9068652040ac8e7f1912399a66dc5710ee219a475b8bdd0aee3aa41178ccf006e06b40d88e7f1cce041c0ac93ec999f05ec41c4bdd9dda16142c580eb01be03947618e351c324dac6678ea904f2520a2bbc40d0aed15c633485711cce1d4440a82dd1de115de2c2858722d115c62bb85711d8515de2bb8ee102e23adc02480370c16184c2c3858905a208c48d282c9037a05540a78025235a2f7403d80c701de03cc2028e971dda3bac0b08f8897bb05c42bb8ee10c26182c16891a5059206f40aa814f004a46b475b8231009200dc2c2858717ba3a5c0b08cda97bb05c42bb8ee10c26182c16891a5059206f40a7802501a205548d68eb70462012401b868917ba3bbc8a38165090a1ca420e8eec97bb182c308857317b946b634480d701d6039c0688eed1d2e12142b99146a34b15dc77091a501ae038c07380dd1c323a5c71a808f0366033a8d2ceb704624de42bb8ee11d6e012401b85850b0e469466dc729081a336c94f8ef2a34b05c40b092c91d2d45a694f8dca8aef05c475b8577053e51ac761457786fe182c30985711d860b1c2bb8eed175216142c3866121e3179c77945779dea3adc2b88ec30462012401b858722d23bcc66d90f10e52039c2bb50f182c215de2bb8e968ae305c4a3542dd89ea161c2c484fb0a023bbcb298eea8437012411a8728843338d410c963f277604aa10ac215124e3bcc77a86d90435085610a8ef30b0a161ca3a421581f6085414d941a842b3bd410a816702d63a5c10dc5751ddd08564938ef305ba15c411980490b0a162c6998c9726d64e8413c80cb1c320c2401a87290e3e480c90f877b0f2a085410d8337001e17240528e4586ee332a699c0491d5239140ea92968ae316142c3840d1dea47b47798dcb0ae236f266fc5c91de5336e2068dbd082a30566fd8eea97b31a54340832527410b761198c151d5207543c98ec3278e0b723c9c0e701d62f6216ec76f05ba1e4c60a8ea900b608cc1d28e9719b638d406c8e1919be513c012833706120c4ca248e5299b71dbc60a8ea919b6337e13c830f26d9336e66d83971dc1336e15c82ec85bb0b7460acc1519ab0e8c7614c158b0a162c9b58e19074a03945ecce971dea15dc77642dd84220cbc7548bd926da09e416e8ec3182a3bb40728e19199e037c71a4ccf811e513a60ac5850b0e55ec77985c90bae333a3becc9704f2069c05242199c6a036405080450026305466f81b9035e399c7788e97020a056c72983e90e7e1df410c8cd51d6d0fa604385870b12533ca7a8eed08e6) (ReplayFast.packedGroup 6 0x318490c476d8846374c49641ef924e514a07dc0fb03de001c311858708e646642c285e70fb61ce678284771df9188e21580068b6f05649a945078b6e24e20f7c0fb03de141a2f6c60b0c221242283c007085602ec003860b0c22161c31186110c1602ec2478585000e141c21785870bda02ec305861304a609247628eb905920a844cd45078176182c3088739091e3bf42c285870a0d07be07d80bb000e182c30885850b0e0f9c0f789270856123c782850793fe1db44fe41ef87ce03ec05d860b0c22125c24781ef000e16142c489fd0efa171421791ab0a0e28123bec58713fe16144fe876d1d4107be30883e70c1602ec24b848f01f6001c0f780f50d12182c349885b08da02e40658a050ade146438689fb13f209f42f98a0283df001c07d861107ce182c05d8497091e07bc42d86890d2614641f48792842b13b4ac141ef800e0f9c308860b0176125c2478875008649843ca877d0d121a4c10a810301be011442d81ef0a323c244fd89f90ab625b413e8d5d0e2907be003885b098e26242c289fd07ce1a24349858b0a3227e427c8e5b299608b40f7820b1d591df634486930b0a16241f18d3f13ee114428c89f90efa149c501479587ce1a2434984e7021e147c3c9c44f13f11df69d48e1e842b1844305848f0429135625a84d4842b032c502858513fa184c3028215052d1db62e48a0289e303d4aa540fb800e03ec2788e750eda177205fc4a3017e1f023b6c5850b12217c398c19f1c91177673a81a11c1913c607d80bb000e182c30885dd10b610ac3b6848f0efa1cc42769479089e004c27847719e2634bc7834731800e02ec3b687310efa1844215860b091e1dc4003842b10b61e540ce8e1f1c3a1e4c7104795800e10ac42d8e571cb639643c9c4770d491df63b6885b0d121a4c28c47719c36067472a476d88561ce630586110b0e188a398c00708563a0c05d8e8108ee3a0430880070856182c247885b1d0a1a2434985191d0e1a9627c84f08c4712448cc45dd81f617722f5d1531029177600385850b12217c2b78e8b033e397a07dc0fb0176001c30586110b0e10ac24891990bba004e0098f0308ee3bea2eec00710b6161c8cc86930d1214641f4844f09e1141e352850689e3001c6fc85dc889f113c27845dd86ee35ea227c44f09f213ec734444f9df2140473643e982de4cf207dc0fb000e392416e81a91c190b762c28589012211b497695068393013c08b85ca828f1a4c2c285890d0210bc802950e81f7001c068c11109da0f8403f813a802711e423d8ef680134e9c05240078012001c72985850b0e03ec73f94e11dde004c21090f08027004c2278eec8027001c72980fb1cfe538477782191c6a044406884971dea3bc400981471cce013ca3c84bf098e3864297922d07d1051e0038e53043238d477884790c16125c30884911dde044400981c90d121a4c2c285870b12050428e840b158a35cc48e8d751dd607140a384bf2ad60dfc2978e19002e203c8a541478fb21d3c0a340fb81a2001c72985dd1dde0b74a3c854f01f6113e2b58ef481f7013c0038e53007e043c8e6808528f2131c7788eed002603ec074852f0fb21f749148767299e072c71a8199089d0b767788e6705ba3bd42b58eed01d2066c91a40d1800e034472945dd8ace3bd22bdc6890d26013c029851e867301349864337821e473215ad5d901650a661a389b885070c2409b4219809a31b210ac1ed0c4507d62c385890ed903460ad81691cce524c77740139de2001c729803f0c1618442c3858909ea0b7427c8e671dd6013c96b840b1b6a4732003c0d11d9e001c66a400986723a5a003c0d11d9e161c2c58007042a33b475b40078012001c0d28e96801303447678123047a08e47618bd91d51001e0048eed01a23b3c0b180071cce041410c812b0e96004c3ba857a802704140238eed01a23b3c0b180370b0e16243a2874b0e9e480c20684111dd65474203400780123bb40688ecf02c6048c01b86950b0e1a0407d82990f2a1d2c15a80071c6a0114394877105063aa419383130256004c0fa89af066e249c66f45cb8b16162401e85dc8507002477682b5006e03ec0688ecf02c6001c71a80450e52487c14c874b009e048c30586130b0a162c2c4804117b23b0c14183090256040c0068107006239fc0488e19014a09e435b918b1de63adc16486610542267a141c0d102462f6476180451d9e058c01b85850b160cac46d820f1d6e3bcc13c87f4800f0a643a5804f01a23b3c0b180071d5201046448e7f020e0c44095400785321d2c2e58ec300123bb415a80fb009e03447678163006e0c4ca60812b1cfe001c0098c890e5200f43b88e19050607c22e5c04f01a23b3c0b1812317b23aa418994c1025639fc0818bd319110ad60688ecf01ae03ac06f80e501d23b0c71a8e191d2e085404781b11d6e0ad4067429980123bb43ba82990af703ac06f8bdd1d8638d475b8571848a14ae15a8f5c853300dc0048eed01f6034476781630532480a227d4f11c310a660248eb701a23b3c2c2829906563aa418988628533048c34a85870d02459c19340fb881a10742088c151ddd002606881230d2a1a04004832717b23b0c76783a90a5500260688ecf00123a5c6c980091d2e03ec73f810701a23b3c0b1821902561d2c3ba812317b23aa422782991c69113e2c3858b073e))) (q (q (ReplayFast.packedGroup 6 0x11dca94873f0e861f7439687910a5e14d401c891f094a13f436b940687c314ac07d8169000e10ac3b68e57006e046a10dc007085603ec21794f11b090006003842b01f6145c003842b1d5e02ac0688283000214ac07d8169065a086c3ec86230f421ca4032921f0f221e041f08e551d0213b482843e188561fd4276947102ee0f844a993b100f6020425384771cee38ac3308e7b05ea15c417982791cf20a6c90d47f59cae11d472d47a18a5603ec0b4832d0c4601943c887a08fb3001c21585850b12217c2368e571caa11dca788e268437001c2158eaf01560344141852b01f605a42c28589006e1ca4032921f0e8e1e4400187a108da0f8c263811b242e1db425385cd04351e86003842b1c3a386ca6c8e20800702ac07d80070346029c00693d90256131c1848dcd07c1000629580fb02d20cb4003842b008616142c48003098e0f841f1806d00fe11b46c286230e52019490f879109463bdc70e878112a63a0c0d180a72a72000471c84ff191239aa3c0c19929fd188e01b8039006a1e04703452b8cd2188a001c0fb02d2001c21580030a561db425187c50f221f7429a81690c1618442c2858709161e842a7948f1232246c9cb47a1921e2444032476d800e10ac77b84f91e05168e0cb893c8a57001c21580fb0a2f035c2178d85011e541a001c1690a5e1f643d5800301d2039c2178ef71d8e0fcc2b88e02800714bc3ef877d00063bda141c76d000d034607d8169000e10ac2c285870b123c1407480d12332108c41a892d08e60f7c27a84c708a21df2068c0fb000e10ac78280e902d23abc77e804b0506388c01a80d12a410a0e77e804b01f6001c2158f0501d205a475785850b12217c2368e5d07c600dc26382828157001c2158eaf01f616142c485170b4602ac2958f0b1e0a388c074885f08da39741f183df006e131c2118efd00960a0e08d872905061d1c0e493d71d1114ae00385a3015603ec28b842b1d5e16142c48889098e13b42958ed71da6385472880e908da00dc1ef84231da2012c08d872909fe1d1c73293d7039239f2295c0070856222427687f50b4602ac07d85171d5e14ac3d0493d820e51da3d0c00709da131c21580fb0f4203a4217854f29e238723fac5850b0e00dc72c86d90fe914ae00385a3015616142c380450a561b644ab837b12bd14ae70f852b1c751e8607d80070e5201943a387a12a4e396470f93d705ba3a12444c0070b4602ac07d851708563abc2c2858907c624b42368e1f1c3a385436c80e9111251e4a3448899c36012c70f86890d26147c70484ff127a54ea2d1c6130b0a18142c3858b045a168c120823b046a3a9c75a8fa70415168e11685870b163b6c11982271d7902ae07d80e1006a145c003842b1d5e161c2c5895d1e163b6c06880ab098e13b44448e5d073e168c1978ee5026208943a5963d1d7902ae07d80e1000e16142c483e107c624b403d808108a23bf402580ab0b4609e417a40d181f6001c0d181991cba0344744495d81f6069c3ed49539cae4ec47414889898e222490b476d8b0a16243b648db8db2090490b47f592ba0dec4a947819c1e51c470a4337809e0cda3bec41d09464854297477380d61ae2395c0e701c2384a352c16902b639b2311c04b00923ae228bc16909cf059c76b442f81d252621ebc60b0c22122c85342839e16528c77e421b8b0a161c6a88d530bae35220c9c58724321df41bd85d718bd051e0858fce81f7188c2b780fb000e38b40c9842f209a3b04215800701f638b410d8193085e1ae47498e9b1c92058c124824f1d1e3a3428b814710b63a720a3c0491d2203ac72480370a4a10740a386a51b91086e2c48585032613b4a87419388563a8410d8e8d047600e402680430b0e162c74d841f0326139c74e83d71d221fd4075872b0ee655dc730810f239a023c75294591d1e0a0c9b6472b843239d439b85850b1213b442f83e31c1a114404494be87af064c74d85850b120f5c072885f1c190f5e10d857101e2064c0268e8f00923a8474d841f1d1a08ec01c83d70e561e047478ea104761614276892d1bde4eaa1ebc4e71d3a05ac0af8e931cc209448c788db07ae51e246dc5850b1213b41f141939d423a6c20f8e490a563834072898911b6058c0b28e9303263a7246dc21b1d1a15c474780491d4208ec01c80430b0a1624394921f0e8e266c73a951111b64eba4cdc5711d1e01342c58589012e32240188e6102064fb24c4c52b1d42086c30985850c0a161c64a8ea505262e1c1bd8b8891b7131c22883e290c73a342b88e8f0206392430986950d0239849ef832906a61d143b78315290604ac1b48c008feb3a4c75086d90fe9086e750821b1d2609042158e9b083e16142c5858910b63a740b586d90fea2f649b58c9709da0864706827907c624b473a80e508a23a640d0804b01551fd664a8cd684373a842158e9b0b0a162c126858d28e2082c1848e4910b63a740b2821b0a5711b4a78421b806e09e420f86130c0a383414a80e503520d0c10d852b1d1d1f4e12a918e8d4b16142c582790d6e3a92311c00703de188c42d86890c16184434985850fa624b435247d38c16001c34486110d2616142c4854f07be108c352c51909163bfc7838f0d1e2211d435247c18b0a16242178dd32a1d1e566978f128f27162c2c4804d011e00c43498695036206b4090477d8b0e) (ReplayFast.packedGroup 6 0x75409c81f326d60c8a02ec05b0256184c34a805d05d60244088805f86a6065202ec05b02561a2430586110d26161c2c4805d03aa4f940a193a509221474205844f00be07d406f8f0083eb38ec2ba8e4083e751fc71980df1d8d017e263805f028d050e71580df1d05017602d80d702560094309947123b6207a02dc12b0156035c00086890d26184c34a85850b16017402d8e7502863a6c06f80eb1c5a3a44026808f0ae207549b58e8f02423a341ac81f707723a740fa82510e5e463c26383d11d4207cc2148e951d32147c1a384ff18e907d67218c0106d6268a0a1c05b050602ac0958001077e16142c581d51c5a0374748936b0436373c0df8a9680b702ac095805b2aca3a6a02dc12b0156016c06b85850b1607d202ec12b0156016c06b85850b1601740a18e9b03eb037c0758e2d1d22075410c936b0aee218a0a1c12b2aca017609580ab00b6017406b8001077e16142c58e75021607d414c81d51c5a0374748936b04363a346e7833501960bb417a829b048a3a3c0a182fb2a5d0cd62c281bf15e10a660fa8283825600949c141f5815639d409580d700021a4c30986950b0a162c74d80df01d638b4748808f0ae20754a61936b1d1e04840658e8d06b207dc0fa84c707a23a840f98e95068e32020fbc6950d020c8c099946a83eb1cbc7218c1283ab00f42c58589067104ae0ea812b0aca03940558e9b0aea3c1a095c6890d261474055812b0ada15ac751412b83ea075406c80e5015600041df860b0c2218142388e9b1cd63bdc71c8f0109fe07dc781848b025507de3098695036a06b41ad8e8318ea27040c38cae8257017c06b812b250a3a0a0fac1d501c60364072805f00020efc34486110d261a5434786050b0e162434081f52a1a102c93484711cd638e47638f011e0a3c0c27d81f702563a0c10c84f31472395a0fbc6110b0e16248ae826083ab02ac706856f1c4904ae27d80010b0a042c7e78add07922aea055c05f0002038406d80ab02563614702821b0ae2388c70883431c360ebc2d481d51c1207dc705810b05060fc43ac8db085070d0c70d85011c4107de00083431c360ebc10c8e071c421404a8c881483ab038409580ab1b0a086c71180db1c0a15c470883431c3616a40fb804d191207520fbc0010b0a161c02081f7129d075609580e10156036c70285711c22361410d8e230686386c2d4804d00021a2434986130d2a16142c38e0b03aa00fc0b6835918f60d1c70b81bd29d61464218824b15d607de2c78e0e83ab038409580ab01b638146c280d71c16381c0cb85711c22086c71186130d2a1a041ac81d5004a07dc70b81bd254a2f641918e4b12c907de2c3834718f625a42d480c9066a386a0eac5711c22086c711804d0b0e0a0c70b834710d231ec4b491cd0b5205340fa8e1a825702ac07480d703ee10bc026808f0ae23aec095829903aa0a0c1cd8ee28533162c2c2936b1d5612fc72b948304f254fa0eac0e903ee02ac000858b0b0a4dac75581d50b1e3c14217804d007a023c8e680d70d26184c34a8e8306b204840cd81f305323b8a0f9c253007a1a2434985870b120ae41eb950d22ea05e428e412b81d207dc2c580ab0b0a4dac755842f009a00f404791cd0206016c3b787750e9604ac9ef8e6a825700f409541d581d2162c055858526d607dc755842f0ae23aec026803d011e4734081805b03aa1dbc3ba874b03e639ac095c1c9066e371c72b8315025507ce02d93de83ab075402e81f304f2513a0fbc0db270e07dc71b80010156086c71f858b0b0a4dac717858f0b0e467c71885a9198907de344869303ea07dc2b2851c83ef036c05593870002086c71f858b0b0a4dac717858f03ea109423584f500b6017c02e83bf0d261a046fd8e3b07be131c279852f02da043c09c87e127c60c243bb827903ed0f7e71d8e3f00020f7c26694791c4d0f7e2c285871ad236921a1c485066b161c2c4954e850706f415c80ce843710cc82640fb875e0fb2068c335028502ae07380e90cd61cac9c38ec6800f041ca5740038822480a000c00710b6001c3e080010156086c00140618b0a162c759936b1001000e0008003046a034405580fb00c219a4055406180c2017411685850b16393470888010b1a082c184827903460d0a001c0d10002018402e822d015603ec2c2858b1cba000c2c6820b061209e40d282831c460d0e1a1951e85bb03c42bb42838156000410dc0030b0a162c9b586691d65034600080ab28e2000e3348800800302ac003842b1d5e03ec2c2858900023c0400184ed10be05dc70f93b11d0a548ca3c8e6c800700041418ef9015614ac07d800708563c040748f0b1d5e16142c4947b1cb200dc41987290e6e1d1c06884c707c6114423680031c3d03460008e5901f651ec05582830a56001c2158f0101d23abc2d18e8501a20b7470f40d1800203ec003842b28f6396478080e9050600dc7858ef910661d9c0d181ca800302ac003842b1d5e0a0c29580d101f605a419685850b12000422883e3098e13b410d83df0c46046c1f08e5509f2396a1f0c52b02d2131c196862302361f6c0d18e1b09f238821efc00708563abc05582830b121614000845107c6131c276821b07c20f7c03d852b01a203ec0b4832d0c16184416e94f1016a123c04284fd006e168c3968e811c561cfca6644fd82d2161472a8e471c4e)) (q (ReplayFast.packedGroup 6 0x6c25e47fb803647323fac01b23051f6600d91748f9b006c4104031803600c2041c01b01051f06377931289a352a437d42998c4e1342001c04b000508ee11d8298899315643ff42598dca096201cc039099119c6312867083b3186c0ec43c78d3e0f1a3bcc6fd0ef1160e374858285df126417747b98d424c22323c6fd0c8d17de35485f68f5318943dc47a18d3a4e4a262c6a70989165631285948cdb1a7c33640fb881e03ea037c42700dd1e5626095e28f030364b1f477580b24b9a3b7c05925b50c8e02c832286530164194432580b20c923b6c1ad28851dae0b0876a8e6f19643e6473580b24e7a33dc6c30cf51cbe37487348e5718c4ae742238d9a088a24ec63f09391c6e02c940a8daf1a7cacb466d8d7a564a335d1fb0001188e02c941e8083187caf3401183564c1a002c4552ad21cdc053800500220102306c28b2a7d000e07480028b5311541e243ed82b2041428083ed28b914ae1bb852a8b1f554492694048aef410423b9042864f016419344ef80b213bc8af4535811e54120f9c5012469050e0bc814303e514ae1b8837513010fb63a087af248600441f645238b1e133462043ad88a20eb41ee451fa7c602d414694d089fb1bc417e943e88d301ec03c85ee87e3033432c8389255d088600d86590d9a10042e196170e3608848f89263029a148a1e6c55f15b50f160708780868f105c20f911c8673157c57342ef887618fc23e42db81fa552a16bc029005a0652143c287213e0e7484b4287875258da0f1c1b9254d01d60af814480e718d4147829503c60832038cf9b20f60a8483f406f8a22165c0168406808300ec22a84172571006e00d804111c1006e1b1801a80830f14020401b803623fa021c61508e1010600d88ff06e2235201fc4b90a9500f67b48287216500ce0d181971e79006e19c803f006601cc038806f00ea25644408553122617c44a889550036232c01e804105de22dc16b82d50146253c2e68f668083006c379806f008201cc17991d706c20f3201fc339003601c4037807300ea0b6c46984690be200fc2a988c2807f006c46788c9007e1544462403f8bae186c01f804323ce1ee41e4819d20210b6e16d83f1110e335c2a8892b00e6006c03782ef117a0b541a38553122d0d1e01e8043068d0fc600d806f00e60bcc1f882d905a60b6c45c42d785ae4b121f8c2d7067215442a984fd00e601d42f883f112520f2448a44fd85ae010c87143f18bae43e216bc0330e2e005c2a8892e806700cc16b959d09f90b5e019801b00de01cc17983f10082475c45c836d2b3a2372019c8fb003601bc03982f307e20ce416b80330082569c29583cd23ae22dc1b6851e8a570b5c47d95a707e20ce41ae851fab3a236228bc61b070a192c90591c30e0113f648588dd06ce2212247c19d20c10fc601988fe866b01648ab42db803601bc03982f3219100ce01988e106d62192019c03305b60dd445742db803601bc01e804100e618dc13582f3052500ce16b838511ee00cc47288fb1bb2588a019c03311d50b5e00d88be806700cc2a7837710d900ce47b803305ae1a6caf542d7806623dc31e82d72c9a57ac34e894a85af123c93b869d127d00ce47b883f228600cc34d866d091e46ec1c288f70c7a006c463964d119100ce27e86b50a2e21143e788470fc6131c47b861d0c7a006c01988c91296216419a83f10d7a13d433286630db61b7416b82db093e05ac08d451791ee18f4b2691e309fa1ad4341867d108e202c476853711ce57f428c83e711f623cc3fd88f489fb20fc8a188f70c7a123c27e4335907e450c47b863d066913f627e8335866a24ca27ec8f70c7a593447644e98c7a199226cc2d123650cd692288ee80370cd41ba88af11ee099ca43801b066a23ec34e863117f223ca19ac4d911fe0cd445744d986da567446a448f807e010c25d853709e510ce31e964c8863011c944442f9f02449422a913c878b0bf41e243f1928e175c4a2401b80360fc4480442b8afa48ba1f8c88d007e010c9e6879f0cfa1a2c2b384f287c33fe47aa819d20ad0f7e18a907687af0d8cacc43d18d4e187499f43478792028c7b1401b8036240200ec0cd2ace560200dc34707a2007400d819487a30f441eb93cd11290f5e1eb93cd11410f5e03880752502150401f803d11da149c838901b1efa067443243d1802e23aa1e6c909067224321a3c8eb12020e2c00b927e8687021c06c80092c7d0ce635787a8866b099c31a948685f7014402686150c1a0b3a175c89b0abe224a14cc58f2a6e0f32141c4232c1d09be0c583052b6d03ce0798425090a52dc20241f3a6ca0164a6d414389b213a434c412b85124b3a02ec6251005016e055805b1cc215bc739405b80b615b402d812b01ae01740a1817b03e600f43c9917883e751ac0f9414380ba016c00083bf0d261a040a1856909e5050e02d812b02864d640fbc0cb0aad050e02e805b025600041df86890c161a4c34a85850b161a040a1936b064e154c2b4856f0a3a1c3413e81f59c96218461f8c3d188617cc622414380ba016c095803d01ae07cc04787932746033c344860b0c2218142c385890ad209bc24585bf080d017602d812b0d2a1a0402e814324fa0c8c095805b00ba1a2434985850b0e162c9b585690ade14742f38a3119ae32d43ca93811e01050e06b8e6f02ea1a542c2858b0d02) (q (ReplayFast.packedGroup 6 0xf1e4bb897512e225b41e3897a9b9b4dcc1904dc98c0e4bca6dec60326b51e5e3cb8a469b6b0e340e24d499ffa06a47ac4bdd8bae17346a440f197ba03c23a6cffd1eb2067482d44279f821d32204c4270811369e0ce8f529b27315c6084d8587520e8487d4d75a9e607125aacb551abb0e741d4909c96ab43641cf908696230b7c5884b1b96aa2c6a62cc6b527c12c0616f82d91601315e62c85d718ad12f601884bd0779354e20d8415223535461d2839b21f52ff65fe90f487bf0f7c7f5830f1fe134fe0b994f296b318743108b589a6737c492e8de899b7012c02480451f55331612595c105d931b621a920092d300dc01d80351e4d039e0738d32881f44ac2079120915b012c45640f192d23f440ae8ff081ab0e841d490fe819f08b4114823e813303c448a82e7019e03540148099080e509224fcc6d19b5018e62184170936127c61a8063198931b60ad8167205e198481b4c3598da3d8a073c0e7186934ce61a80eb01c63d4a697c5c70bae334234cc34d0d313186246842718c133b66e78ea51669337e04b84908a87150c57785cd15d5150e2eb854299b7056c0b3903499ab03a4023815b2a5a546a3d2c0ed011e1e949d14c5f808e317a64ac3a519293316834866120cd32561d390ca84ff0b6413f4abd992a126455e48498bde179c1278848995f420c1d1908e98c31954248848d0896101a1a3c0e903961d9c3b4872d00060d1a55fc04718c12af65618abf157a0f1c55d4c95959e0dc453c4bd381ce2f4a158c2b105d92b6e56d8bd299130e948014bdd82c22f7256dc0eb15b50786a85802f03c24ee2636cf790cc23dd2621cc43082e107c8704c61809601248164c5f809201147c54c5b80a2091404143df86220f7a622c16302ca44224c0c0e501b23f1a3acd0a113021d64394496982c605840ac90268eb325a43ac4915809a24522d4d0611ed216a48714c43a1da106c86e4411882244f420a912c8823107c2089132987f1d3ca464c3d9f7254a48744c35986a03840748f64986b3d340729082982b305461a80e501be3c5261acf5301b23e7a60ac0e101d2036c78b4bf9a1960e7c86a4bdd82ce056c7e94bd3a71a4e247d94bcf849609441934b0d85be0b645864b1185b22c42583c2df05b22c1a5c4c2d916092e1e1d383a3212d2bc688383a921512b6e06e8f9e947317bc579808293bb014c2118082933f042c8c648ad808a3e32004c00929ed04c60b0918702611e963cf80d28e970b7c59a45a385be0b6445643cb874e42b2005c16127ae168c3a5800b0f4a0f2a4cdce751d263924309832506b20c440cf89a512aa032c1eb478f8c0a184423840fb88ee54a43c780fa93133d540d09056930301240228f96847f26044c4823f046242fa4c4c981217208d486849818466090411e90ba92d308d4120907a8eb341f4119909489cb13fc272875907e5257e97f803092bb22041da495b834e3c6a4acc6510de20d4c431868d0781255e24c892e92ab4d9c4d2835f1301254e0cf81a11e390036150800c92a306640cb8f3087db11ec1f6491f88f6247a140cafb08f211d47e24005882e001201ec2810079253e87783a3220d123e2478f689297252c4a781ed128e081c4e489c513960cfc34f85d70c364ffa4a7c9cf12961c5cb04494b92960d7c4c1494b85fa26e21e9c3d30061251e17e89b90d1a259c4a5894687030e044cc44298bce10a48cc944692970e043cf8998928f0e0c4e749458d8a270249fc31722f924f625c92952c5524ce16f8b08925f214c496c61f0fc61edc22c96130cc524ae13389298b0a18c430b491f81b20fb248dc42104821b64a9d43c588da4eb2132c169244d018e0708019078a018c132491987922cd2412c4991049089e7ef905303463cfa0f4c1e9044d221e0628886922f06740cc8ff2922b03c404149138c7a30d2488c0510492020a487d01d032e42aa3e5c6a90f963802486c6410c7e18ec5e7490b8352069c7fd4909895a12ac04149018c0e180c0268053092923fe35486ad18b923ee2ad855d13f1237646e8f5103523fca46ec1a511b923de346835291eb4184837866120e923ce7e387811ef523be304860312b523b6a6e94df03291cce17f820a89ef1b0440487cf0e6616ac27b86da91d706947ad48e7860a062c1aa46dd8d3e1ec43e785930dba07b4196832291cb3d7c0d3907a91c33db40d3908e91bb3fcc0d38f2491b306a47a748d7849e095419348d58c5646da469c6ab18b61ab46d348cf8c8618f498548cb84a2093414740d182be14cc91c8074801f0b7c1698bc4801b08c49e8873f017a003400780d091930e3498a48c783824e540df48c584960c8a461c6e92c4d111e22383bc917f02dc05c8025266922f601a803b1ef23dac36c8f76915f189c45748b981f212c2450c4990531117e01a803b087a187c22f88a0916f07340e78082915f00d401d9344914312dc4ee45df8c6209ac80482070bbe50823ddc229045602040178404866f1b1c1f586450ab210fc25c87bb08f9006e00d8336912b006c644488d803645423c9c01b0f25222600d88d6910f006cb10488580364882440c01b219921b600d955490d3006caad486580364b42431c01b26a1217e00d915890b7006c98b485980364dda419c01b24c5208600d91d89007006c93243bb80360eea400c01b23e11ffe00d91de897b) (ReplayFast.packedGroup 6 0x25b4721802b2a2e1dfa015c56701320a2400390a7258a10240b9856902a600ac1158cdb08c6159456d802d29ae25b415c8e4288c702640b98567000e15a41408153004a36142b292c50822393215cc23f006e05841a34289a79a4bc2140d27f25e234fc96f4099800e159c140809908de119c231875881330a0404c8567258a0ae414443d9886a210a144c00701320a042b285670a7a4b1420480f7017202d41468289012a55344e9852507b1118e93f82af2a991046737846901690a0604c80070ace4b143778281107a1a249fa8e728503001c2b280992746159c96284090a4a0a042a983368503001c2b280992746159c96284090a4a0a049d694b107b3154419bc1310ed50a06003856501320a042b392c5066e02e405a802929ae0f6472689751c3a44f21ecce1118da179c27092e0866f159414080990ace4b1429284691c9a0cda1e3ce4721150a0600380f502fa02640e8413185022bfc57d40998ace4f3404c83c70eb204c21e3c17f01320d042a78e0e8263159c098410981be03ac7dc4099800e53c42b48099000e39dc0df4099800e53c426f85650ad2159c9e68007258a06fc63093ad081201e406b80f708d24dcc456822912da390c078823f006e06941a34063a75a06fa003c0070a7e4bc2003c53f0ace4b140038e6f0a4a15a4031883b1c1e52c44e9856505ea47f493f82af013218dc0c8917f2a9a19f42318109078d018e2b4853f0ace4b140038e6f1076383c20885651c8638844b7883d0caa1114941867d1482594c8bd883507b24f0c846823f084e2bc447a904b00c6548a41dc54f000d14fe2b393cd000e14fc3acc54f13a514fe2b48567000e153c70793c3170d10462b28e5e800f001c9788567258a001c48f84110573539c2b2809998c20ae41768261268e0262208c6ef0822159c9628e11123e383ca5882f513a6195c93f82af23fa001c8bf867d0a7e15a42928191129d0f1e4a983c68a7f384c2ce44118ace001c48f84110a7b396493f883a882315a40038411032238da208c5650ad2159c962891f0a7a210c2a8853f09be25a420480070a4a47f48b2946b05da09e4b06894f08220d34740875888234b149698abd0821253e6ff8336923f15942b48567258a25942b380070ad2397c4b3476b959e2b3457e8ac881c7038c07290ee890f247c38840078ace4f340038e0f13a64f0c098c569170d001e2a885650ace001c27084df11924f349628131086a210c63685e7278a0c84147944705ae180c30396530e26121c0dd894e826315942b484df0ace4f34962813105da58343b58d4906ee34ca098c5650ace15a426380e71c8625b472f8b872a2e04c2003c5690ace4b1470c856912a6137c2638567279a4b142b2800705da58343b5400781ce390c4b6800711e9386621a884312cb4f145c3494f807a253c58d89651c313a0619292a9065139ce2b28c609cbf39cc721476b8bce109c892913d215a3e0480f876b2281254692489511cbe3fa273fc38d172e247e389868d2675104620890451ef64064896913b123e3f1a73ec61d0c3e27ca4b2c281160d1d66078875912ca39ee0d381a51e611d6660a8f5b0eb2487c85490a5298e3e920b3c16102ce40326d3d3f7037d257e6d38fe112be41526d3cda712be06647944da79b4e3fda73cc251202d39dea5893ac9ce738840d1896c9aa7068c7b4440f831a0c0c0184347868e54846a9840e9cdf10d470885ef049e453a729d1f7130a0dd44f1416382b2058c81c403380663fb2726ce4311ea39340cb8e529cd3422c1cf90d29c333864801830f2001399e31b82949cbf068c7a44e5ba09640cc330904497a7198488c4adb97a62b6a58cd36706e62c6206ed0ef218a441c8228fc7001b03740064e59857220ea5c3cb8721160e948694e219ed23e043308f7a9bff49242a18dff1c423fa272ac68d024125b6803901f0cc2406219bc96d1c3a25cc4b8833712ed394e8038661203d2bc657890ee9ca33ffc1d4900c9c9b23d472181972031391e803819720c1390e8b9908a87a707ac1e94cdf831e200466f4e3792a6259a71ace35034a069c7904e359e9a06a47f74e33a98619542489015089a02da4b7c97712e225bc4b692b312f500360ae800c9b0b06e4a6240438c12010a5fcd4351b0a2fe2718c2fd2c6138be46b85ee96930d841bb8373169138ae2a381950381095612a93c29a9357346a44e099bfe38847f340339c1200cc0cc8f209c43068c7a34e1d92da12644b5495f832e068c7a047338e660c9225ec52b132a0db44da43d38ffe0f4c25e48e7a896239c4af47338e660c82165c6130595266e34a8dc71335384e70989289c374f042484e19862a0c448584e179e9a0e8c7a74def874a3d82658c5871d3e3a647308def0a0232c270ac179276122b602388ac9aa70d1c6a995209c2710b47db4e0f8102383a61ac03b006a30d2708c4350bde383e03e85409c17005c4b749d384c24d1c2a047398e7238fa4adcff703523d4a4a9c95b12a6274c7eb4e0980663f6a703c36106ee2ad2702c1a5034e3ca2701c37113c537fe0cb81991e5d32be6ff8e0d20f2381c0cb8e0a99130e9c644496592fa0dc44b24c95992a32ba6a8cd51211e0e5c84c4dfb848a07a26fcc6050c260a5a6f8cf53034241526ecc3a5074e43426e9c55924e9373e3028613052925d64bb85cd12f5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x156c25c884f23c248342c1855319d6305c5d8852708c63ce49b791488b070dbc60c4505a722160cadd44b58d8a156c4fd44158c7a1c1a1d7c963275a203219cd4b12545076623e836103b231f438b92c518f6154419c83af18e231d436383eb0ab224f42938c7e875f33fc6788d0704c7098caff4339a58a31ec67a8d0b1a364acc68042378aba4654391885515f107661b08c7d03b20d8423e823719fa34c468a8d09096a347c2ac91a30fd21f243e787b9077e149c360882d251617149438d28846f0d840ec8339046e33cc67f8d110aba1fb48ca42378972156c264863d248a213c8f091a30c7a491442791e110a21f3c3ea87c90972156c6788cf90d42149c2da8ad7105a20143dc91350a0a10541d785cd030608da19cc36108fa07643fb8d0b19ea18cc8e588510f921f3c6808d1b0a4e0ce46308d168fef11f41b081d919ea31d431e91cb10a61cec637843b1a02346caef8d531a2d07661b081d919ee34b468786490d8a157c37f884f23c21fdc68c41d988fa0d846388c770aaa10fc31f8ce51a6233bc68a84992c561fac3f1892d03b234a2672c43f0c7e157426486ff10a64aec3f1843f0c7e3394688849903b224b46864d139a2636846cc8b731a7612e441244d5879213543384d75a56257d26a9c4991259353635e8cb498cb005c6db4c618d5e167a383c6c50ab61c1a5dbc0171955274e2b794e691d71d641299562901b23acafd47d7a8f225423dfc5cd17ed19e66998dec80df123403781be8cbf515c9fb868b09e517462ad8cb68b07045c0ca4509870a2e6a281c63d248a31da264c6bd0d8a344224ec49d259a2eda24ec6c5248a274a24dc63b0b9a077c2d5821107ce0072167c3eb0afe12e48d184c918ca1fac05d825710163184167447d86ee10ae1b08c8082830facaff8807101a47843df87d70a9a12042848181017605040e34263900e4784b1540bd87d61914363857f0972156421f842b0fd61fa43de880b0faa120423e849d102e140c284865f09361744abb85830cf21cfc13180bc8fdb456caa8442b8ab21fb2185c7cf0d46186c2eb830b085534fe21f857f1da9336e2ac843f0a9a48dcaff4caf83be0a7c1714c6dac92208c8e44c65887e469cb1540bf81be02fa5c7d2e309da2e3a3f6c1870fd9318610885ae98b30334b034bdd84de04e25e9c6cf24d12ee671a839911b923ae0d488ea959f32240cb8ace9743495c8454afb819a2bea10fc21f27e12bee32c82b92645245ea3c9154844f089c48b8f51032e3c92157c2af0725243e487907288132bec204439987420e625cec90b1eae06947964b499aea070a432c69710c92c5635886fa89bf137c86d478192da1e047104b0b89f613e48144aff8d021a4c6fe80008f1f00041df878e959b0cbc54e486590ca0d6a101c283040627721cbcacd21360e5c8484afb874e0e948674af1874e0e6c86d4adb874e37ba567c3a7074a417a566c39b074a43f2004c08700112b260828fce957f48ac9c54abd87ca0f8c04094ba81f303e49d64a2180f6587a4fdc63d23b9274e9668bb8934f18f4a5944d5a58213524bacb491ca51026204908692df09a4018439992de0e641cb907e92df2c541d1908092cb530c05b93e3012a12424a7d01d1efe068c855494ba0e63dfc0ce901c924324847fd8f57033a4162490c9211fca066479649218346065c7a242c99242353210ec21d0591247e1978c0490bb008400f818f195e217247ac04d00a61232269c4b709a523ce1c696248cf7096c33d48ad80020efc6e58ea11e0a388c74495231ce12086410900c912b0fec01844498892034a157c2af0576185a151d0c3053e0a8c7d745eba03223cc2f59044907b403c7b9819d20c9123e24790069077022c3ad482183463dc23cacd53200d1e060ce88f4888b1114a12477fa47612323bcc0db03951dae34e91c6800b0394002475b81d2508a207c18b081d1d6612291d48cf31ba43ad43cd8aba0f3229fc6cb0ef10b2e30582ca8a7b013444a444b88961e5211bc679046d0d361a688208a27154c25844618c3e11821f7c04f07dd138631d8ba089bf2f4c889449f810621a446b446f838a090c08b803088d30a6c1c94287850e39a486d44678a260712054c8150ea21d5490f874101520b543c04463870a2e72208c9d106ba269a204c3a321250d1e1a388fb13f6157c50a4347944228b42ac8a0685032f7414043379b1a0cdc2ae855b1af10cde6bf855f1b810c868dd91c309d1080e1018c5885cf0b6416f8b0a85730ba4173808285130c844a5832481331134897402b8c36188459a4007813219542b3800702f200ac2a08a410c0e20f433e86fb013200ac00381790caa487494185568503522c6a640998ace001c01581792af24b1404c82810a7a52c470784090a4a0bd419b9609027d0a069e689d28133159c9628409000e05e4292802b2af20a0404c93b10ad2154ca3c828927460cda144d3cd18c90a0601594b1000e05e4a308099800e05e40158541085a55e42b392c51c22383c2048e21186a15a472180e729c223d40cc896f1c864b149e6822928ae2afc1a0849f047e0d1a015c4e3000f159c9628099000e539c97881bd1ce5001e2b38099051205cc0038153004a00ac07b8759016900ae2b3800701324b140b98153004a10442b38007013215a414085650512429c56d8d8511ea) (ReplayFast.packedGroup 6 0x1cb438f873f0ef6030410b8fa88177063417e864b070a4b34429873b0f120ab436380bb03760aac12b91928d8f055c034807d00fe07b4239848d231204cc86f81ff0be208fc3638cd7117a48fa363cc350bea0dcc59a95a7263a2dc219cc3390d8d113620487fd17390ff68c9944b0c1e1854099848a84ef0b1c17682fd00b2154cb1886f127ce0d641aa85510df215ac2b7860f0c26185413b837f11ea122c4a99503024604cca6d86cf0b664a1c1fe84159b76066c0d38f3c87fb0ff416f82d9161a0b9c582841516110ff666b83af07fa2f5c5f68be322de11321fed2cd05a6214459a8b6f16fe1f242fb413380b201f40bb8133064600c410583fd076907e676c83f50b620bb417e85532c620784ad2934b265215448b081bb0e3606bc39a8901179207e471a84ad0956463c5c343f580b2154c17e86f104d618d4969933920121f340dd818b031a15ac0fd88f5091a00c443183f517a50316240847d018a0b2219cc2d905a60ce45bf46c7889a156c2a646c5970a0de462a43af801e2d5a19cd54905a62dda037c9650ca201ba062c0c524224d7c2a98551035e0ce41d746af99860dbc6178c470b2a3172355c1c1026e254a2a6c2e717c511365868be8875706c424840c5818a0b261b78373162d084e1b7837316462c8436b8b3483c3005c2a8837316e5031622680c5071246cc1f88dfb2521031622685530aa209ac36786350a9a0314a78856f0d5e078410982c906fe13249b142c9919e0b24b268bc717864cbc5e242c997c22f945e08bd5101e2f7a0f0c56f0dd209ac2a8864d067618d42e882c7119e0e14966884f10ae1c941d581e10ab612e4b268409059203dc2be86ab275a4d0441341e183c232ca357c5510c6a1abc1da856b091907861c28cb5265e0cbc62440c58aa218d414b829504964d1c13082f3122a210c25680c523121bdc0f0454d84d61544326833b0616330c16388cf04e246e442b8725174a0eae13586350b5653c42b7854d05a203dc1d593ad033606947ee454da3ae459c038444d8c6a09ac06586f10ca2185c226826f07120beca258862889b18d413586f1230a032c3288617089a529421c833b0aa21bdc2b5856f0c9a23d42a685d1058e1ee4a7880b52afa123403c80770812540c5a4855b06fe1f5494386c50d8d1f5603b86f1144216cc0fe93f71002062c0df46c5a50e542c362818127cd1ee613582c70c6a1bc48c280cb0ca2185c22694a508720a544a98b9d04964d1c1308181031653cc2ad891510c607140fe837f0d8a1b1e5f18be5265e2f7a362d2cd109e47842a584b71b2a365cad38d908ba3005c656454d84d619349db833b0616121c16382710a9a215c39285ab29e255f45d2807180e2069464445ab852a0b44ad8454da59a46ec5f44487802e3682037d35929864f8cada806f0af1120623e8141071a1104969837706e62cf2220c37706de304a0a0c47d02820f6c1bb87190902110458982ed21ee33842e88cc089031c6496985df20120dfc1c481af0902125c2548ce1058e121c5fd8bff281e2fc2243c64b259a214c3f184871baa377cb268d5a890f353c3e144818af24024a7083350eea08049e14441871203348d983f10bd20914b278b4887b70ddc1e98719196e0cec531910b0ab633021e9c37719c10c2e3638c08858f1b146a64271870a2e92109c01717b5050623e87b9071a1e2c1bb814125a6084c9e684870e26060431c82711b8635ec6eb8dd11baa2dec5f386e91a7d09c666c8cdd19a6110425c8cdb193d084e65b838d25a6084c1b98b8c84270e343c592d307b6110425c86c105fa1bf4669863b0902195c138826f109606040c6830b0b9a18ec4918b67002e474c6b6881d103620248f082130b56572c10883e71a6e0b1c66283d2890317341c6878b08820bb45898c9f0ab20fac87a93cf21c911066ee8d811bbe2e0c31d85cd2bfe31ac8e943db8dfa378c6eb8cd71b162e4400b84b90ab220946dc854f1abd05061bb87b908fa0e343c581410faa32dc66c84b91096060413886570f16334c31d8c9f061710fc2ac84810fd615320a0c3770282330465b833b14c61104885414186ee1ee423e838d0f161f5465b8cdd19b21b0425c838d0f161bf44868017193e10fc2ac8141087e1ba45fb8c631b5e0b6495f87b10f9e0c2cb258de90b8a0f6c6aa8c67290a48323eacde31bba36046e18c531bbe1b042e695ff2562592a2c0c63f0b9a16023dcc37719c20ddc65b87b906ee591464f465b9756196a3dcc37719811e160d2901c8b5f4b4c17690da89030fac3de880b090222a42d74707a3962be46e046c7865e32fa322c5590dd2191416745b5802e34ea2c1c0171add140e69a80a316c11326a78849da75a01dc5a4447d88fa07641b084630caa154c24e8965093a1c5c9e682ed0aa631f46378b2905be4c8224ec7170aa2582463a833b18fa001c6398c7f0a4e1e14884446386c231d41b08c8308fa07641b084630aa62d1463b855b0972140c42791e1241a31ba072c0e50be9118e63a849d2c12160c231836f1845118e26484628b070dbc60d449d98ee127464184c9905210e495d863d18f9127623180170aa23422231c4c90ab615442318bbd1a0a192c8ee855319d1118e31a84b90ab61544264863d093a214442787c90f9e4784906846300b2154c6718ceb1762167cad38ce688c7)) (q (ReplayFast.packedGroup 6 0x15bc27a8953173a1b144b480f10316063444682af06fe0e240dd834f182a0ac4226829704c2092c9db8c5f05ee1b341da85e7041a3524017841f0596101439681f908e61fc42b0923f096e35a217bc297276e317c60a833b01e202ec28d8b9d00a6147442c84b3098207f40fcd50312d20a5c2218d49083e0cec9db82cb0e5a1fc40f680d50e32254c0c086ed017613d435781f908e610042fa8561247e572c6b487230b2a215419f8cc883f30cecaae86170c7207e4a9d85330dc20dbc23c84408597090411a88e483f30cec0fc86bd0b5645148dc42b185da38d41b782f6855f146c02988dd038a512c0188859076e1a3496e82b1073238d20c2c0d50e3215ac2b385510ade1c1c05d82af2a06146c09b89530d8a06e40db818511b90abe06a87190dee1be4376856b0aa215bc38380bb055e053409b89530d8a06e40db93db11ba0c1c16580cb0a2a061624695ab002e0e0c0c28c7c85974f6c39295b90596026c32983ba855f035438c86f70df2159c2a8856f0e0e02ec28d84c90d56035438c80cb0176146c3768953055e1b341da83bb8bce35241b786c6855f4f6c28d80530a3a1dec53883bb0a8e0abc6de46ab92c6052409f813d0d5606fc366807f005a4e54202470781aa1c1a3d2cfb10cc23eea370cf190dc23e823cdc417083e448a025c79b009601147e1479b8e5a17d43e28fc929b21e2623c8fc28eb34edc8cd91b088431064210912083d755f43ac81ea8ef74f6c42c814d03291c961c982ed11ba38d428485b0888f062c121944b08de20cc44084468e0f154c38c4517981e2e54605851718191b860d18f848daf005c62346cf86de0d84600452b8a562c92363cd93181d1b16702895a8d8323647f846b59fba066c7f846ad833e3fba34dcdf10336069c7a0468581961132284c3830a1117f62fe819b034a3f822fed055033e3fda2d3c12903a503061b780c081ab1c5c05d80d506de1b2ca1c80c08b3b17342eb8bea89b312ecb0087a681ab03541b786fd002e301a06ac717017612ec29b87a70d961f9409b836f0ade21ac2a784d903721e2c38a91990c7213cc34d86b50bce0cec2ce80d5123e298c6078b951142300a06acc0f1a9e315c2d380d52129169ea0e876b0b21167661b8cd7173231a44508c2c89b30dbc26c838d0181017e048805e8a67424480581a31edd140e20e811a89b315bc05d86cb03861e944a94149827e04f49b2814889ab107429942f796020bda269d44b27b513261b08b1889030cec82e90970616061c600444d84d618d46de8dc90c2d110648f8c36825703dc09593e887b719f45cb43379cfe11f210bd00d20c606747b840bb8176110423e87171191074e1978ca882672c3465e40c58e8253da060c36106ee308205dc3db0176154c2a88463018a03048b0813308c6031405d80c106de15442a9891303a6085c19b8c4b186231b46134337a576593421f8c24842f085c19b440796ea028c69e43fd8d82205c95886e087eb11f4240838d0e2e539a19cc4d917fd09de87b90c722163f340069048842f085c13b4337963e2e045b08b6d16ea1ab435e8527065e157c97d870682671b140998c3b06f22da210bc55d0c92591410b4277969a2d945ae8b1d16be10f435185270252156c269421796f22d445b586bd23b9074e0e9821704ee0cdc1fa8c6d1a8630a419c8d3c87eb335c6278dbf06731af4293882f229109de6f08c6d1a8d085e5c2833904ed074e5b08d7d1aca35c46bf821705be149c1dc81d321e50ce63248b7f16a62dd421d895723950cde6cd8d8f1a7247248d091ca84ef2dfc58f8b53166a2db45ba84990d5a04a426a421798662d846be85031aca04a416f900725323cc2099d3611a26371409982170ab22094649421786f23132099c8ff164e2df45ad8b350252126426a40bb88fa120405d813304ee03042a9856b0ade0cdcada82ad0676085c1b7837316362382099c47d090202ec0608132866f154c2a8856f2b6a258c5ce42778ade03042fe82ed067604cc204833b055a085c13b82d920fe066c82f4133802e154c2a88132855b0ab42ae855b1aed0ab66be855f1b7d0aae05b962f0171085e0fc833683a70bb42f48bdc826731946898582818309ac31a85510c9a03048b0921126be154c1c481af0302508410b813281f34eb407c94b10af104ce0f686ae81830cec2b780c10712154c2b58d5106de04ca060c1d30ade09ac06085510c9a18d42a99421042e13245ce88dd070a09da10bd3b706760dfc0dd82170516102419b81f900e209de342855b0aba2f2a10bc2c706760a545ce82d1066e07e4ad8879b06de450c48991b883f3247c2ae830a83a709ac06082c706761544326863501961bc49b185fd06b20dfc2a986f70ad615bc3468953214e369c03f807d00ee4d1c05a95bd23ae325420480290c72079419b83dd2372167442885c50f9e592c099cc03181e126460240c18aa2174205dc48108fa031417e85531db20fd4b1882ed017656949a593290aa206ec0d78bc90e3612b45c387fd101902ee23e8481018a0fd40fc8ed904ee154423e84810ade06340c082c71db20bb417e85532c621c6c9db844d067238d4a2b90511c2a4ec437c856b192a01a407380bb018206ec1fe40c182ae01a403e807f08e6317c24691890266437c01781d303fe101c2f885a7047e030461a88cc8183) (ReplayFast.packedGroup 6 0x69c7a44065a12e418c0cc8f7080bf085c157894a808704ac02f812b018202ec00688f3026e010c23880f700ca06040c681b9036e4eb4ab283c50af21dfc223854680cb010c006812b026e11c407b80c10c2e16ac05d86f11336243c1ac80650d1a1a5c2b2846b0a3e120c28c412b8256010c05d80c10ad217f413591f4825702ec00684850086030437888f30b5611c4abe80f70c2e14ac28b828d025612cc1578659235201ac1cc818b031a0f14225840f006207ac96e4399a7ce0eec1ac868d073112ce3c290aa890b010c00680bb096614dc2bc851b084a153caab8485037e07148c09347071203022a3c2e50b5514ce8069109220e440c62284cd0212140a224c4cd0a050e5e1a8830b045246fc0e9426981ba09dc08482af20c640e42c18fbc808714cc021805f835606cc2a34043818214cc0e780bb0ad215b428d805f089206bcb1c81ad031a062ca258397110209a4b0191990d1a155c0218352889302ec29980c10ad21124135852a80bf185c22481af11ee017a30bc26b259d033ea7880ce8bfb11240d7818d28960d4c34682688893146c02984488bdf10740a345979042425a032c14d009e23cc2bc85370b2e0abc2468557037a023c23686b300c916ae84b81a520190e660df808f0731160e085847927161cfc3a98075102a44241dc900c8aab495484b454781824d8c2954533801a2e1a291d56508e103162b180c50fe512ce4b184b28a2f1b9c6cf81928a17003405d84b312a203dc2a995fb0a0b06940cf905c896704dc8aa80f3826e04fc20d936502925064079851a88e339ec7ad81a91ffd0f860cd8fe88347068c1f042a59c121d32079c6cd01e50a8e15190db217a0a947dc40fba1d23ee487180fb20c111367ea819720450aae155855508991126a048448825703dc095446f8a120d42232c465034e066c79944659e6a0684810412b825656f2226c13f027a01dca8943b388ca0eca224c51d069e1a5c42d444188aa1df2218cf230d810b961a882e505950afe34386cd24b6101430b8029005a0afcb1680d2884314249e98bae883f1ad40d29030883704dc4b181be841308247a543ff9622335a1efc41d133d0ef608584308777130c1828120876f5104473835707f6559a1ccc031106654f21cbc8f5112a1232134c51b00a62162056c3fb01920af413480ac80bf06bc0d5805f0a390d3e33e86830a390c1e06f821d88f24e2a04cc51b07f60fdc02981c701320e4c056865904ce0ae410e42f78d6602b20e9c1d3180d0a4e13380d705250b9635e86c319a10b2e18583510cb608a2157c2af06150276282809d1051017e34b84c300bd0aee31a86332b690ac6287850a855f08a42ae83508453247c64e4213829a5772107c6d90da506160c28421226e106c88f40d5a0fe3e6484280d5008a54ea0d1c1a31e5606647f141a38346065c7a1420984123c7c0cc8fd88413068c0cb8f3a83fb1ab482741e18fba1cb42978049008a3eb20c2c41d0f35035e991919b0589035684286d92111009e1158229004e01e406940cfaac2386a056c83310be39540184065889600c2017cb31089211c2006c0d501761c1c0c294f10ade1c642b386f90dee1544006814d005e01940dc8091275a065403c80f728964b748eb846f041a46441ff83b480cb035438c802f001a04dc05d814b029a154437b86f90ad6159c38381850ade53c42fe81c300ca53c40e183890d9d01c607b82bb2b79019638c839327ce09ac1ac919100ca540c2d29287076a2584056888080cb0e4c135835923220dfc0328401059601c4067849906de30b49978c2a819f0dbc607407186de3012032c5d106de145a017c00d026e035438c85510dee1be438381850ade53c4ada80b7038600a401390e7017201e405b802704120dfc94c833b159e0f7c10986d6801b035438c85510dee1be42b5856701761c1c0c2856f29e213d40df81c50a3606044b193ad2b6a0dfca81807b00f2035c9be80f703c20e248eb93b700ca1b341da85ef041a00bc2028473019e317c0788409192a0abc006820f0ba1019605d81850e0e51bc06a856729e215bc0df81c50e321be437b85510a3656d40f08389275a03dc8eb93b703da09e49be80d700f201ec048856b10b207f42f8823f18be06fc4b180f10176146ca8181c506fe060406a84f508123254157800d083e0ac420082cb00ca11e42ae830b1f6201c43d282e480cb107c03287991ace17d42b0859519310b2e2c18c65093216d2158c4f51a421744239820e801b3764815908920fa42540068fa2855f00dc01d8c891fe9083e20f8065247e17d43cc8d690ac23804391885503cb0cfc3808cd083c351bc9d6807903c20e4c9ed86cd04ce0ed4106942083c302443bd41858e0e035405d856f0e3215442b3856b0dda1be437b818503c2013c0a6813712a61b140dc81b7031a2234a258833041e113413592dd294a4644125895d03c9083e4a9944b031a11bc05d833b041e540c8c8929105da2ee2107d44b11ba2e7419d844b2b72083c15788810bce35241cb82b108f20e6c1ef8f951f06148c7ce42b1993634bc64c42afa3220ef40fcc61506a5078605d818501aa1c6437b86f90ace1544383851b2a0607e44b195d50c9a4f9c1bf826b2b72035438c821303c107e638380d50e3215442b380bb0a36540c029818506761bdc37c86ed0ad6))) (q (q (ReplayFast.packedGroup 6 0x162c2c485ed081636a40fe945900c2393c394804b0e8e0b2a1f0c6130b1a0f82224d3711971106e34a85850b16106c9b58329124e11247258a31032626cc237cea1034a3972224c2510d2a16142c5936b0d024da220dcaff00020efc2c285870bce1dc420d8861088f16142c38d6a8837161c2c285e707963b221f0d37d103d0df634486930d2a161c2c482ab0242075428e85ed037e102c1be43cf9e0a3c3ca678e3e8237000401d83bf023601241f083ce881f1a4c344851d057e0d44000803b0b0e1624a7881f70bda06fc263840b1b52113c08d8ac5002638ea1e6c78f079910362c285870bce1dc45188cd687c337d475e43cd95fe155a11ac3cd048208d475a43cd9db608cc75e43c58b0a161c4d689af136a16e46ac89b0872f00042c28396877b0d1c788400b899a002a1ddcecb074e3a8a1dbca3506c6276a1d4c001077e18142c5824d26210e6630986950c0a0ca4148895481d702ac74d80eb1d210e5e4418877079221ba1bec44f12e100e675880391d7d0afe35282be85870b0c2738e9c86a3000420b84191e010ccea3d94908617161c50585e3239d0bdea388cb885cb093c19142af855e3a72165c4cd025d0b0e0b581691d2507de0fb88be8583004c1e68e3c83c34ecc000803b0156078408d873f1e123c04a678e3a857f3a740af8e60856f01240238e62855f069c70f41fd800239ac77b8f0103fa395a155cdc70e6239d2149d4a70bb909fe0108069027509de9b9877484d32b6c70b422986d20df455a42178336069c7a3421380da1dca106c5b30bcd07f69f593c9092507ae13f833283a709041198239215d058e079841e8293003407940ff9b7a0a3c6e491af041903ce5668a7681bb2a7435e8aa08193519c70681a91c9102ee28283e11ffd02b684f900f032e419204dc1fd033606947ed40999312069c0cd8f4280e7200c1ad406f91ce063401840658d7a505c36f4063a9e2018a02fd16100e5003619d800c80874d7c99c921103720d3a006c043001a02ec27a809900ca154493e805f030206ac0d781ad2a825894056806f0ada15a404d40ad8ada02b2037c2af06a20e6416586bd1821017e03280bb001a010c2a8927d0132017c920806f042e15b42b488f501ba20f407981b10192033428d846f07f60bda079c0990176017c06e83b709910376006804300ca02ec02f856d0ad206cc0da809b869e2f2437d405f8176003402180650aa249f404d805f0d9621ac96288412c4a180c0d981b501b9026e0328043013201be2a9935880cb0034021809900ca15444b184710aa656d2032c00d0086026404d806512a2155448782af0aa601ba032c0bb001a010c04c855101360aac20d814901e6571403286bb019a0dfc1cb40ada216403481c8fbd1ee2441c40a8479010e037c987409b801a02ec47984c88133010c00680bb0132154404d927d01fe02b40d68473039a1544908962509ea154c2b685690a8a23d424683f72a062bec0b1910b22023ef47b88509018902b6021800d013203fc04d855124fa02eca2081cd0c6a1544908962501961bb427a85530ada15a405681b100aa12341fb9503116e2bec1168163201a3ef48819107221200dc0b280df0891058e0e9846f201e4454266910e815b51040e380ad0a3503fe00680430132484407f82d7013606b402a81ab0c6a154493e80bb2c4a13d42a9856d0ad21514aae81eb069e146c482829b0526194ca818405085217ac15b821312d2103488690c1221640347de8f71220608d40b1847901be11542fa40ff8136073c00680430c6a154493e80bb0132589402f855301961bb4ade80ff036248442b681eb0ca6084c806819f20c5084e18582af05ca061c1cc8c0083d707ac88591011f7a441c2848479194107ae157846f222d03fe00680430aa2026c93e80bb0132589402f945f038d026e05d800d008618d42a880992422589406586ed2b8a07ac1098229029a577404d91b50cb203fa114c043001a084c2a980990aa2571405d92112c4a07149c894f101fe46d2109c00d0086026490885512b8a07ac05d96250452084ca2f81c48453253c157859683d7070ca2f895081ff11bc2d54099801a010c07f81af26be06d40d980cb0c6a1bb405d81cd0aa2073c09f81eb24820e4c39b86592b7a15a42b6851b013223d41fb808283d7010c31a800d0aa203fc0e6813f017606d40d781b303d61b2c43592c501bb154427a85690aa615b428d834f1a42540c3dd8429081a098413b823f01ba00dc01d901281bb037408480550a6608a423c8f911f2605741de41eb808600342a880ff039a04fc0e780bb036a06bc0d984f500be4d7c1c980cb0c6a1bb42a9856d00e256f4160826881ff010c31a800d01fe154c9af81eb0cfe2e1a07fc043001a15441bf80bb01fe49049ca8393083616ac0218635001a154441484390cb202ec92080cb0dda0c2c1a881d3058612dc0c0809b0a960084391822110aa1c0463d835d181903fe021800d0aa202ec15f86cb029216ac00680430aa202ec15f886b258a1b2c0a4822905860b5c0dd8b8704c2101409880ff0a250b0e021800d0a160f1c72883a90b4e120215fc0430c6a00342a880cb01760e4c1dd82af0b5604dc9b2813f0836052428d807f05860afa1ddc00d22160e948554399a216169c80e41eb88e22c544b1412b825657cc82e412b8336) (ReplayFast.packedGroup 6 0x104c272400593e20f245194001800a15a400280010ade15ec109805300a2013c2c3800a800b0004033801f000a1544065855304fe02cc0648396800b0004109805300a2013c34486930b0e250c00285650ad6002e2278506800b182c000804d0c22014c24a86930d12250c109804f0b0a161c0028567089e250449b8939123a172439c40058c160004026861100a612543498689128601a4010806d0e1a15e42a093a50a9e3904a37801310ba050443a4001800a012c10d856b0aca002c2b686050d021bec00085850b0e162c7518f0d1e2602ac20c816902da011433c9471044a0dc41ba8038809700142b5856d0775002e002856515fe15ac0054005800216142c380050ace015c3c7805b09c6012c8988f131e0e3894335845503f9016e02b80050ace15a45df81ee80af182c00285670ad2184434a85850b16015c27194e126ca016c9b580f70646579429c8a4100c2021202dc5670ad216142c385e70ee201844e44057800a159c34a85850b16015c9b583290a2e001402b85850b164dac34a83291cf1015e002804b8ace15a41dd400b80020efc430800b0dcd01161cd8ee6801716142c38d69088d00163028681000a002c2b786fa80170014065855100020efc34a85850c0a161c2c5800b0af21c5c2f3827d008a51e402593b112c6414403e93110645012e02d85870b0a179c14987db1e163a847878e711d1213ec91a40458b0e16142f3800101921f6c7858ea11e0a39747118f0f01560e6c2668455276a0c2a00dcbcf2b7d002e2a980cb0aa200041df86950c0a162c0fb95b5253202e403d80790d724c44b1882ab07310016002800b00960114008801b0c22184c04f81b1260d012e00580050ade1a24349851d008a05d402582190bda015c2c485870d261a2428e85ed0816113c305870d04fa184c34a858512ea0d4c446837f10720b042068d791ae635dc196866c80af182c344870d1b9e02bc41c404b800a15bc00580450f1e184c34a83590aae25d434981750d1214742c585891b9e525c09a80310c161a243868613107205049288084808b0f34005c0050ade002c0b781c9008a006c09b804b011e064c02b40af82820212022c6130d2a002c0e48359000a15bc57f855712ea18440b7860b0d121c3405787fb22d60eac0a680450109002e00280f50c1615bc344870d04fa1a4c30986950a3a002c2a284bf0a9e03ac1a981910f2605042f6808481d700041df8695045e0c942068bd903e9002e00286930d121474305856f0e1a184434a868f0b0e1624340800b0096015c2788141010a4574245826124d1021630586890e1a0ef2025c17501ea012c9ac40578c261814a39840c808b05340a0400b8d261a2428e860b0e1a09f41a880010d2a161c2c4812103aa17b4205844f0016004c1608e3b1c52389c0a08105099a0c7a005caff00020efc4308d62800b0d44005805701d60014107853d182a0114107853d0036021409b86950b0a162c08782c306461adc080410f821e083a022c53d28f2131c09b810f0d2a16142c583230d6e0112087c6130d2a078c1a98974800b006c0429479098e0d442c285871bf2179ca3882c3000a14f460a804502031f6c08040458586000401d82af233a0e947168ea1008a236a002cdf928e2161c2c28dcf0bce51e4263801b0c22184c149809f0ae208d43ed80011e0a001471141019d423c14787875b1c7d015e005878f00020efc34486930b0a161c2c482bf0a3a03ac087820f043217b4205844f020227a44fc8a171b5a004c1e183c91c7638e402b8e3c820316242c386930d121474075800b021e083c10c85ed0816113c15f805b06a21a5415789270202325c0bb919d0646467c0e98963098e046a0bbcc970d2a1a041289368820316242c386930d12147410c85ed081600041df8437089e0afc65c82190202162c2c48111006202141a88001077e1614a38817720a2463c67687f5098e08b40f0420f8c261a541ac8974821f1a4c344851d057e016c1a880010076184c2c286050b0e162c2c48df90bce51c47d382b7046a1c7c39692290ece043c0888219006217b4042840b089e32c40e583cf055e083c8ce410f8b0e16142f386130c0a162c7d382350526043a0fec2811a9505b676f83a51d45043e3ed88ac81d70f34005c00b097e03aca3c801b02da04dc2a7808f021e064ea3583ee821f006c04785ed1972043c34486930c2618142c3858928e20a4405c807b080a146446f40eb801612fc1a8800100761a2434986130d2a1a3c2c286050b0e162c340805b057e147407581930bce4daca3683231f4e0adc11a871f081e1d3c2a7813f027a01fc0819269089e32c46d88e6d1cca083c7384193801612fc07586130c0a0bdc14840eb8d261a2428e86950c260d642c38589298617b40df840b089e296c114897080c33a8c0cd8e8a8097153c15a400b8c261a542c2858b15fe012c0e482ab06b2155c228800b26d60ca4a508e4b07ae2692005c1c9055632e407581c906a20004334941100c21f6c7858ea11cba002c744404b8d2a16142c3858b00960b442f3936b065207f4725819308de0f120fec6950b0a162c9b583290675012e65c837d08361124199869501220f8419483a90c16172c57f86890e321c542ab84510162012c95681bb0e4e0642025c3090d261a2428e810300b60d44000803b0b0e)) (q (ReplayFast.packedGroup 6 0x214c3f18135029e0e2408d414f9922336430f87c30f7e582a09acd5f19ae187c3e183390ccd0326669870101920dfc08dc3f123664b4c6ab4119807e42ac37f884f23c204640c08199201205447bf41198a9210f4648410f86ee2a7a057d54f0a35009e0a780270a9e04d437e80af023615e2057c135029e009c2a7810f0dfa02bc2bc410f826a1bf40a780270a9e04640e9838d0af21e2c08780170d3a27dc5068a0b0c3a032c31f86bf0b9a211c42291c710161f8c3e782d10b022d54afa41d38dfa153c70585788233000437e8655088a47a42bc8e33021e382c1c68b370bfe1e2c4cc8835166218643178119108e1f8c00b8a0d291e238a0dec07d1021064e50d8bcd13f105deaf58a4482c71874af58847107e202c3f19143067e32bc4e3414f826a1bf4013854f06ee2edc2bc40738d8636cc64f404180b20bf4039403f8c7a190c6fb40278aae04d4013803f077e136c0a789cd139603ac3d383e70d3a1bd442387b7101627240ea81f7008226ea0a7c027029e086c4e6414f807e131c09a802712ce27341c6878b077e053c0b18a0119ae286c4f78dd3144d058e4e5869d2bd6211c41f87b70fc61c140b18879042627a20b1c163008258ac4f5416393ce21c443981db13fd053e1c6878b106a50e4a12868d03f1047e1c2899882331bd406592f881d7187431389ee812b07f44f98a2b143e291c4f1855b09720e0c906915b268500e601c89c880af25140428057109e47e2049c79d02ee2802042ca2719ae290c2f98a1a80fb1af44e540578e4247840e992f503c101160f1897e804f155c00081350dde00fc27684db09d6015c0068579004e1b2c3d387c1010a1f941d88283037a1c2c0dc886912a6011404994d11252166c6e680b8804f000400684db09da11f41fa876f05fa0e34364822901d64b4c03e81c310960a944af8227004e006c1048033053e19845d4407d801a11f41c684ed03164b4c19a877500de134c126820a80af00fc27584db09da04d402b86cb0af21f940428001023e1c2c3e081190f4e0a0c1d886ef029e01f403b80950722058c4a980b9008a24aa0b1c00107221c2c3e086ef285e254c0f494f1017201c4afc4095860600c44a98095235e02e208fc11f032102163c594fd09b1015e703803f026a131c27684db09d615e454f800100ae058c0c9876f0109064e346835482c70004384876f0676058a02bc3bf0302015c08f878b152a064c66b8acb15c2374c56041938c3a064c547855915c62aec44c82348327083c0c9411f80021bbc384869880af0004377865500ae0c1408f91710e1220d40fc9424846b012456f4233801a0cec079841f2b6a10c2105c3d5041508c6b188952845f435c1f1422991ae453210cc13d027e00b403f83dc841f10f431385490fd61edc485934483fb272c4e18363041d078e4b8855b12e5078610c89ea83a727c45149231143903269668bac80df512c0374057ab1a337a01fc03f13920ddc66c403f83c62734000813503c2078c2ab800d00b200fc25d86cb0f4e494c3e087e507ce0bfc18b81bd19ba32444358c9f001a074c24c8cd30f1632548cb805705da0bcc064956283a7187c2e681d510122074af08c9e807f003423e83f5071a0bf496981d3030200fc6a28d8118da2e0a01fc3f5001a11f41c692d303fa2d643c5803f1a8234dc1318d54807f08a432b803f171631b46c3403f887a18ec2e6803f0c8a31b45bd403f9af62d9c9bd803e8453334c1768b130b9a327c24c8bf921da4dfc94d41fd9abe362c6368b9083c707842ab8377026a078c25d86cb10d61e9c1f389cb0d3a57ac423880b03aa07f410d422586c627420fec38d287226643c589ff114227b20f1c1e310fe28a44f5887d142a1a74af588470fc6076c51286c90c9e0bc40fe41e39396078c10dc3631371078e34e95eb108a1f3c42387e3101618741c6878b03c627a44f68afd03aa0b8cafa84f91ab9078e1c6878b0d3a57ac41f8705108e1edc263843d115e084c939803f0302212c43281c11332515c0f184f313fe19f4244421993ea17cc4f4421380922862107c9d70be627920faca4903ea156c50e420386c631ea0e9c38d06a906f632a848910da06f424840498d3a57ac42287cf108e1f8c30e8afd0f42138417195f5009208c425081d283c32a6c0f0896683fb0d8c4ec41dbabd2076a0fbc9bd285e271a0fac9f1007229220f0c55703c22a7a0f7cd7503a9078e32087e31016187c2bf85cd0b5a0b8c14e88c283c3078454a41db8d3a57ac42287cf108e1f8c30e86e50c76173457e87a109c20b8cafa84f70a5208cc0ed41e1953a15e438c81e10d961f94983925300b2078a0f0ca8d03c2078c0c38181151640241b98a5083c70dc453b41e1887a1a74af5883f0e0a00fc54941d58d7e04820e9c16b0a05072642a833e83272b0c55d8ab90d3a50ea0bbc79d0072279a0b6ca2b13e6593450f416987062aaa09ac7190af1048631d95848237005c508410f802e283a080ca4b13ea228450340eba9e212740e14071800201c2065d5eb0d4e1a7450740c9a5c62882059d0091c6101c694c828d00e102be00b89d506c62842055c5090ba1027e31e8649140102161bb8a8680c3005c509405b802e2b6202bc07911d50146101950280130364004404b89922552022c095076500e68de927123f1004ea2589588017) (q (ReplayFast.packedGroup 6 0x8c434d860f0c2a0dfc20e841501ce51e41ff8527046e1af409484a50f8a1d4c0b1884f23c238040c1807508c9058e1aa837f1e721c042a6888517e504a61ff91f30e962c1c1738115ac82122a075c00d1db201640c0818b031a1c6c70081ed0e46165442a80eb022a08dc35e92cd0252081c969916d17d904a670087eb0f6e16540068ed902522fb45f18bd1161e168422583bf266504a6700872310aa003476c82fd0c7a187c19f837f06a6512c12b872f0afe2e7c5d192bd174d0456006871b022a081c6644115801a3b641768e3107fe38d4828826901462cea075ce010fd21f3c3e484b52a92335c2cf8bec80c7016c00680131db20bf421e80590dd2154c2a880950df2018c80480b306b20d54176823104ae0dfc20a94790b622bd407595a1022a46e428d888510a60ed404f927b0fde15f46d14063801a3b64376812925a606e4080868500c604f6ac3827682034d1cab7810082530dcc597411586e62daa075caf525750256b049329269602541769051170d016e02d80dc81c3307cb048b4681bb259c1b08a8a813f187c3128da480b7004c02d89670e2e154c1b9809714a1016e009809f12ce016c0c885530aa2038437b86f90ad62a5408a83610c7a2a8c5538ab3096a08dc3508aa9154a03741f3964108022ab463d8af7074607ba06ec6ed01b903860708aab06be2974b04835d14fd03862a8805b01c203ac08ac361156103ae0c880bb0aa62a8c559843d0af2125ca4d863d23e60cfc4978aac8197187c06540e1954e0d7c1ae8a592c1229ea05dc383030e082202dc97f0aa2016c05d40dd8a361234983811912a502ee55b836914ca0d9cb048a88813f259c009809f0aa62a32049d5950125027e00985530aa22a8405d856b152a1be437b809f01ba03841b78a8281c32b4c80485df0e36060457681ed0b29037621e826b0c7a4aec07080eb022a1a8411b812901ba37948f3812b0fa206742fb40dd95022b74563832f01ba0f9c20081ef15d504ae2eb87a8825303841b78a7d14f2590406e411586de2a12075c36f14f5038613592d32012177c38d837f030207b40708e010b2a1c8c0e48aee81c32b549978ad081bb09ac376848d2322046496e835905ba1a1204fc09f06e6297a04fc43d2b2a18f495d80dd1522027c2ae80e105be08cc4b1864d117e04fca6a841481c329845278a5714b604a40708b350bee49e4aef40e1ab2a56e48739641043242348c8823081bb10f431e92bb01ba038404f855d06e603aa080d3b10ee903ae7188a5714b6146c1fb9503080259042a18849166a1cd410b90a281c30dcc52c40dd85fa4c1c3ba92a7046102ee05d80128197028c46a882308b902ee2a985512b2a025c0498579008a258c02b409f8c7a03748ee4097ab2a18d4135935f2842134403c824b0da9024e8b08092812b02ec15d847081271cd49a54057825602ec9f193832c12009409e40458a4602ea013cb812c123142009c0270026011402b856b279a4b1404980950f2e26644e689c9121a00fc1014095804e15ac00992c5008a015c049847d0d96589404a854f095e11ac69081b90fad02562b5805708fa589436580930aae12ec3f287a70372109445c812a81274f3424b84a924820fd43cb8999139a1a7411282991391021604b955e80af15ac9e6838d11e639fca73818d2abe36d45a48171268e0a1a022c10f004e15ac00992c5092e25f44bb897912f618ec27080450a9e25aa022c61d0b9a50c4065403f85b217343b540398346248427d84f9089a2c2a009c0390026330201cc013022900762ef8a22802700fc0098a4b004e00742a784a91422281411b8a46803b009c521863d008a13d42b584970aae27cc73e84c7087a0074502855d148e554442987b72aa600e422e401d948618f424b95fd147a291c36185cd0cc6207440c8809228657bc0ef91bb259a0f9c108897d06fe00744d04045943e05b4b2284a9140900e6855913f01c210641324013807e009c009854f0952273c01c81bd0aba26f201cca0d179a27da009c013007e009c24b855701d612ec01c879d008a279c5008a0309c207da022c55701d612ac25695fd0436259c4e5869d0dea20fc8a189c90d3a07940b1837f041e266201cc4bb092e27d4522843d0072281c31f820b14921b3434e8519020205dc1ba83e7108e1edc3de82e1068611fa01cc4972bfa082a009c03f004e004c2ab84a9068e00e404f8213149a064a01cca13148a0f445034013807e009c24b854f139e00e40228057012a02140fa855b0c52078434e84e106ea175c14c8a19131a285c4ce826b0c620e241378012808b03ac0494039808a00e44b5421393ee19d44fc420f87e246cc9c8814b18b5024e1a38092841727d45228a4909c228fa01fc027007e11ac25483770ad63384105855d193d082e85581a71efd00fe1bb803f085508261ca90648003000415841fd8002197a0fcc0010e3907a60009514828700040a141e3800230720edc00127e5074e000876e83330004a6441518002536a0a7c001057904d6000851482370004311411980024fd2089c00127f50326000834c80e70004089403f8002155c1bb80270ad61bc41e9810f001a050417e933709fa1aec0648497007e04642ae8d371b1636246c3861f00e617349fe40c98002155c0a0800d05fa1bc499b86bb09fa125c256803f0192) (ReplayFast.packedGroup 6 0x40687b9583098e15b48778115082e04047dc810908f222aa08ac45108aa15147b44101822206b49a640f9820a4efc1899634805303d4014917880f70444048954125a60652014c02902f601ec9d8854f0a8901ee2b690ef0ad243cc20e90f7001a0c6418b9061133e40cc0d881b328f20d5486d855112ea11f4ab0962500f500a60bd80f5200e03e4830810721ee15b42b481d121de43cc0068165083a0c24014812f133e1d14819922903623ee4084821c8053131cb1d950708da00a411780b881f33b340f48fb901ea43dcab290ef08f2042404895090a8a114480391790ad206ac879963b20660594075c4fb0ef9039e2bb8f8e81ab05ac48d40d3801a15bc2b4851b08fa0cdc9a58140819f14dc00740cba482001c00740b78b9a171c69240b38aa6025a057c04f24b102ae3d98670813f1c5c9e6409d85be2caa04ac2df16a60254b228b4c812b0b7c4c382d9160a0b441b08b4123662952042c1af201101fe2be85d70c0101ee991842080e3001c4e440638e2e273a030c3f50281016e02d837b17e6175c5fa405b97de16745f6405784da25ba022c0592b3500ce1c18c7680270be433d400f8026016c00780230aa2154c4e187170af24b149e686ed001a0164b0488c927c611f4365962524820bb4b0a804502a204cc0194023801e270c007802306c231da021c35f1665008e02d800d001e004c2a985510dda3b6404a86f90ad6018c71882ed01ce008c27a81331c6a105402190512762063404e871b04d201fc03b815701a6574c1f293b7006a08fc62181a701a9010e23984f5001a38c476c82ed01ce38d420a947920a24ec404e871b0a361024134807f02ae1cd4ae983e5276e158401a8275047e310c3f8814f18be1cb2011cca305da121c13882c7197a2c348dd8e35082a214409190510f9209a420387831a86028c5c0400f80b6004c00780230e2e4f344cc8579258a154c2a8804300ae49044dc825f139626f44e489bb138e187c61c82d910320b8a02bc9c109721c5c4df89cb0a4e27244dd87a322c22712021d3cd071a23cc73f94e703160214b0a81531b69008e011800f00b6004c02185530aa2272403e863d137e26ec02b89c123ba15744de80610ad626e41af898300f60d74463814b28f2268c144834128d6080406788ca80c3187c21e863d00fa15e424b8061130658244dc83832376214c3db892d06ba11641e489ac80c30d7c4dc40578ab618f403e91dc8087003c4e74023801e016c00985530aa2010c37b86f90ad601844dd807100ae26fc4e489cb046e09ac21e807d0c7a008c6f289bd138a590404f405780ae26fa04fc51b232212340db835880e301c404dc9a306da260a02bc057139101c617e80631db226644dd864b00fa1ba421e8071257627041c292cd10a6213c8f089bf1c0246540c08359110a095c30786150fde49ec2be89ff022a28ba021c00f00b6004c2a98551008626ea038c61f0c562642021c43d139e01f4038863500864844135935f01f20dfc1c4857928420a540c085bd268e092c48488fa80e326fc4e4807d087a18f430f8579092e008c3db87e3125a116446a8918804747742ae87eb10a6380496681811332008c4de4057896a2702007c05b0026154c2a886ed001a016400787172c1215e496293e3119211f43659625248258540a88951008b0b5c0dc80ae801f016c00680130aa61544022800f00ae018e37690091db20404342813d2759015e1b08c6e801f004c2a98045001e2cac1b48c6e801f011402d800d0026154c2a88e311db2015c03186f90b6a0bb40388415001e2e241d74071801a3b640c080710e36026c6478237013a1cd4269837f0372146c1f38443191a0cfc429880b2bde0dcc139409d8e3606340c580590b42081426082a90d9a0ed428d814b28f20d043ba409b990e01c64d395491789018e02d800d00263b642a8809480af0dcc5a7404580ae016c0318013008a0034b04863508c613d42a985510dda005c04e80eb0726099c04f94f100e206fc148814b28f208041a0809b0746107a04fc63512a6245c992409d887a060416b8e0121ae1fac3918855013a335c35e92cd1752099c6f28cc6813b380439188550fd21f243f587e30f6e1cec31e809d0d520f24aef87cb109a17dc2ec85db08be118447e8126813b332404f8c7880f70604700872310aa46ec1bf809d0155011602b805b00c6004c2a98551008a1be42b58017001a1bb405980eb072601ec4a980cb28f2335c463823706e62d8a03dc059117e07e405c80b70ca601ec03c93730052571c39940cb92a61a6ca3c8499118e455420a82df165902ce0c08e010e4621541b98b3916762ca404fc383067d01162a98551008a15e202bc05b00c6003400985530aa2015c37c80b30196099c3958cad2b56027cac781871b3a4cbc681409f813e32b46548ca70c7a04a2065c0cb072603ae0e081c328f253c44a940cb801a060416b90d7013e032c57a80eb194e04a635e843d0dd256ac8dc8853109e4784ae586770fde095c9978ca481d70d8468340cb86c23422059c55118e60d7c597409985b224ca02bc0130aa2016c031800d2c1215e424b8057194e10f431e80cb165d015e5b983691a110116022805720a24ec42f48b8680c7016c00680590026154c2a882fd1db2018c04a86f90ad6005c075900901660d641aa809905da))))) (q (q (q (ReplayFast.packedGroup 6 0x14fc04794fd0d9632ac03087e4811f14dc65540618366003a01fc071014e1874372865500c231ec01f838f160621ac35d83f5011e278201fc07100c2029c01f837713c100fe5cd8c7b0c7600fa030c071014e1bf436492c50f3e005c4dc80612bfa4cb45da8d070b8a190416c876a814f01c4640408f8936202440e80cd011e0b8c12b866e811f15fc31d85cd0936201c404833d103a10e41c34071871a01c44e9808e80e3195459b83f500e1023e1c68243001d0226542800d136501ce22a80e4806708f4120866480530bb40014025ab2a18d49699009249e032200cc3a30005002e0198cc28013036c55f87788007000c819800921e615a4a49908b200e069400c800921e615a484580032066524c80381610aca43bc07490f703961d8c3b487ab0f8e002c29b85390a2243a423a95352a6653641d690e2801700640058970803300248798003206605cc27a81550017002487985690aca43bc00190332926401c0058fb929de0f1c84580e902c2072c3b487c721ee006404780ed004a11cc1a393cd214d00660019033001243cc2b4856521de524c803800b1f7253bc1e3908b01d2418408394af098e05840e58765243e05cc7b485a9003210b4228853107b90096a78950708a25394871400ba11643dc001903302e6002ca799060802711f40a095a50019002e0b08197107500260019033009e1494007856d21ee002427a84f921d2515c001903307d24184877841d21ee05bc2928ecd200e00dc0b2810700163da407a819900aa3ee4084847927161cfc3a4872d045a03444ee963b0259002e01b800320660fa483090f721de05bc071819d0016073c0d880551f7211e49c594f90e7e438c396822d13b9002e0019357206500260019033009e1494007816f001206ac8b140098052000c819804f0a4a003c2b680251ed20024983800b03623ee2004d0611ed243bc20e90f7000640cc0b78525200e0594083831f098e133cb1d84cb00123ee407781b103a10026083808908f2249400494f7018a114422984570e7e1cf4a8187ad0e921d7487481dd0312004c1f94025a0c200a40019033009e1494007856d21de107487b8ecd033201547dc810908f2022c05f92430e7e1d0c3a487dd0f221e6425285630c3e18f40129007006e059439684d50a5e077435086bd0bc20cc4a0e4025800640cc0278525001e15b4877841d1d9a06647dc906121ee11e405f84512a0a0094014816f09de4c1c09b9479036613b486d80fb128e04d40a94029800640cc0278525001e15b4877841d21ee3b3403981991f72042423c80a720c2022c05f924308a21cfca8287dd004a03449f284c7005214bc0b590d281a3067c80340a7822e02440d5818e80e7000c819804f0a4a003c0b7807303624c1c8b1848e80e7000c819804f0a4a003c7b48fb90016123c00ac11703564b92005c0032066013c292800f21ee15b48778479083a51e400884ed20c2438c22a80be8007002c845800321de159400a800f003e4e0c0d38f68802b002c00190ef0aca43cc87b84fb001e02bc43d400380e643cc20e80031f720344005800f00a609fc87484c709fe00547e7407380063ee4068800b21165384271817921ee418423c939d09ea140490e90e880070344005908b01d23b3402680a729860464a7880ed001e0ee423694e102f2402487190f720c2000c23e8cd503e608b444490e88007002c05380d129e211b4871803b009a003c1dc80591d9a4e94039810302f203b4845815b09ea14e4287814529be43a43aa822d0005029e02680d100163da405380eb1741029e02680d10016422c074849702b6072c3b2921f0202540405390e308a213b4a8190e921ee15e40f994e120c10406005808920c203aea70800e81a3002c84580e902b6401c0688795039630fc3b140d1a00e002c84580e901a243cca5c800b21ee422c766906101d613d428090e902020464a7881bb0a9e436c1cf90d302fe4872080c00b21ee422c074815b1f7211e408081cb059a1d8a080c00b034a422a075c00b211603a40ad922481a3002c24b85250af1002e2b690ef01d64184085856921ee43cc27d841d1f9e01d426387510eaa487c3ae87410016401cb1d80d11ed25424236808f2a0630f2068c10b01c602240ce948103120d942db400b8ad243cc87b84fb01d6418408580750eaa1d042b690ef083a3f3c263817504fe04047b480e3001603bc10e8fb8801710740af804709f601d43a793dd045a1d543e380d1020a115487189dd240a43a487c84750baa002a082c22d29b2129c87485e10fb243e2080c56921e603ac830810b21ee13ec2b690ef083a3f3c2638ecd02ea04fc02c811327ca009403a87550f5e1d443c687570eee034407a95052a120ad422890e325c609e4a7690e9041a43e4936823b063242ca075c10101d6438c2b690ef0ad2085487b90f3200e13ec20e8ac88203131cac1900701d6438c2b690ef0ad243dc87984fb083a04047dc810907da205487487552a061f1c228956c820343dcac1900721de3b3407781ad03d21db45398f690cb211cc071810108a216fca694101883a13ec082815909464e643e240eb877e040407585692c7503ae080900702b215b487781151d9a048c09381e91ed2038c2b490f701d643ca093c56d21de048c08a84171f720424455412388e629cc7dc847921ed) (ReplayFast.packedGroup 6 0x278c4f0810f0d3a22844cc4033937a042c031805d0e2e45844e287f90e2e154401989d500fe04f499c405d80c626f421d810b0e2e45842a88a33141e1aa402e80bf1475018e4de810b00c602aa097c06f132502ae5248551016a28a45079161232a02ac5194063937a042c03180230aa202d489d9161025e15743fc8a2280c7018c8b08551026904f635887f9137d01fe375843b0c7e187c3fc807f04b6262a09aca370ff2284a098c5650ada003a097cca30aba284a096c06f1315008e2b280228253263c0378a2c821712644de406f9396188416f86bd00de0d7c190838502522662037c5d7025a0d7c05a916113b604b42e685d70b8a09e41b680b50216259c1c4826f1db24a4403789ad135e18b4a26412d86ea2732094c9b90c420b7c35e832106fe56a431082df0d7a13a440e87cf2c96268a093d33907b602ca073c6c901cd008e2b68022822f272c19789a2806700cc65340eb8066045c506403381d600cc09389bf001a154c38b8096824f03ac0198127016a4844059800d0712266450995a7141d049e05a80eb00664584059800d141103ae067803281cb02d400140338066031459a83731411038e05a934a806700cc0718b7306e6284a071c71723fa1c5c07540998e2e56941c68092806718f430d8ca319521af434f85d700665054a0e84e9103a206c40c87b10f9e450c2c9928b295610640b5852f0fc21ddc04c82390c7a186c2be86e901c60cbc21e833d03ae07c407289a881330bf436e403399521a7c16880e301320b7c019855d14b246cc5ae40338866175c30d857d0c7a5544573858f1b56214c20c816b0e761f8c461852f0b26198c27480330fbe128413d88b32959048e0068a8306f2297a08bc00d15a5045635086a30d3e3102076c0ed24fa003a087c0b5021d044e07a9178821f4f34545410b85be00a2080c00d152d03ee2eb964a81db15449b2405b85b2016a02ec5c700b90286050829681d7026401440e78f3e259a072c00d06da29ea071c553190903461c692d2819f02d4b0440cba5a620aa064c61d0d3a57fc1f5880903de20741d182e2804b01649699609071a0092063c401018d03168b080b58ade159c00740af85b2000a00bc017019d025600b80ca80af005c02b4023802e008a007c017001d01be00b806e8083005c0204083802e22da036c01715f501ae00b82b880d3005c24f4067802e0882029c0170fa5013e00b84d6809b005c3ff4031802e00c201cc0170105007e00b8a9d00422a7c01c8a91009a001c54985270e2e191c065913f15324d5c2e69047105a140400f8836809b00e40628a90807300842a88a9e80431bcc0878966803f202c0ea40178042005c38b8100802f005c43380af1136003402680530072123401086ed00ce007c03581d91db2154c17980b50d0a0dcc45a401780421bb4026805300721234057886700ce007c0358017112600340ec8ed90aa60bcc05a83730d0a22c200bc03900a6013409880690042013c2a88016809f472c42791e1009e58ac4a4404fa396214c3de804d00a6013c01c855f01ce219c00680210dda12340578067003e01ac0ec80d11f92154c76c84ff016a0bcc1778685012a0322034c04d00a600e424680af00d2019c035806d114e0bac010803900a6013445180d11f92149c2a8889681a30084057806900da15442a04021809a014c01c848d015e219c034806700d601b447c80210282224c45288a7179a2272010c867015e01340298039091a01a4033806b00da2bcc0688021113624e400681d9020a03b451c80e525a60bcc07d8bfc81a301340298039091a23a2010c8f9015e001c57988670072014c010801f009a034444f83eb01c644a424c88910a9e09fc0c78f87033e41b2071c03900a6013407184fb01d5034643380af009a014c01c848d00ce01ac00681d9020a03b496982f301f603242ac88f0815f014c027851b015e0344449803900a601342b3813081a300e447a40af815e03442ba810180a600e4026848d026223a2068c04d009e06fc068827f00d2019c035806d068223b44338775001900e608b81011136042c43380530042007c027856d270615942a8818f04fe00e2080c10b0202219c006847d0ad65692085c10b114a0ddc433410b820215b412141018226493c08a811310ce019c0368101021612c42a98141022f1594057410b90ce003402c8053009e24042b585650df6042a08ac11300d2019caeb41138ada013402781bf111d042e28d81408213050c1924105871a0762080c06900ce008400f804d009e01ac036818f1b6a23b207dc5a311760b4c46840ed87160bec47781e281d71e2489340e98ba6173c66b40e5927617344a040e380a60134027903f08f23e32064c053009a03248724017802e24c2068c537015d031e996843523d609243668651078257f4941853b265624244438083091612345dd8607018e088c9db86830b4903267da847721d5027e169899080c30b644cc403f80c2027c01f4061807e1c5c32a8713071a0184047c00d011d018601f806101924904b0483f505da260c16f800281931c5c01f4061807e15446538061018b595492040bf8e2e4b12053c7172481023e4dc835d134501c61b18377137101861fa89c8807f00fc66c8071007e31f401f836b139100fe01f836300c20fd44e640618caa14fc04780af0caa)) (q (ReplayFast.packedGroup 6 0x175c8f98af7073a017a040c13508fa0b7c001964f0102091412983e52bee31ec1bd842f18dd02ce02180a1001e028c0679348814702d4ad281af01c5007e05080c5003d028603c80cf00c2010c01185530142181c3f380fb01de2642050c0b52651024e8f9812e80f3010c05a80230aa6033c03c8061148a03ec0668bc9265101e604980790aa2033c01380c501422d2c6848d291a5a028c0958d308143010c05a85510aa6033cad280e31c620e240d7800f05da16c470a8e348127154c067837316b501e60678369167d010e05a8551019e047c021807912cd010e4b38027016a154408f81910aa6033c06280bb14a62ab45588aa3154e0b7c31e84b518da504c55485c50b8e2aba013c0b3008602840628ae9197a02d42a8811f02d2328c2a9830901262cd401391f32c31024e05a8551023e05a416f80031726003c29280930bf22b92059c0a1008629fcb0d89668143010c05a80b32c12028405a80432c1202cc36740fb803a048a063c12d1419010e6618043018e00344e140c7816a033c2a995a501c638c41c4818b035e003c03082ed02664e9471a40a1814226aa021c0430c92190c31e8023144e376c6be80c708f9010e07d80cf008631da07dcc7707060314006813f0d7a46e442887cf1356288c07d8a26827f0034514413d85aa0da45cd4135973602be17680ae80c30bb403080e4824727d4037898681430d744ec404581420112090c4fd0d9a0d2c38d4005800a283a049c9672c1229842a8809306d22aca013c309004d047e059809282130bfc98d81fb0646091c0224101801a045a076c55101d902e6006847d020a062c071814080f32adc1b48a64803f39142a9801e804b00944e28e45019e0dcc59a40258202271200fcc8b1992331c00f8ccd152e01e4722401f9916331c54b801f001a32646368b3506c20ddc63c8025199501e665d8551016a2714652800d00f2033c3918b3510aa0da419f8c7906fe569203cc4b72b96576c0c08c79152e4d2c0064053810201e446b803900a60b92050c251118900f619d8059248e58248b0832d2a8a4dcc05c803d06fe028201ed60900b21bec04f86090c0645846f5803c81431bf405089c881fb05ec19d92e928d60bf4a9882472b6e0e249f782c481df01bc4e440c1823e273a050c9cf139619b44e24073a01e0c5485b405fa8064ad2027c00d134500d600688390b8254c40e8804f01fa15bc01a807300be45845108109024501ce00685c12a62013c41c80c0806b15bc00681d101fa03bc2e09531009e028441c9639026e04fc02a8003024204d47c88f372072411401a823d0ad213b48249047207a11e420e816b00e504d62638149220e15a488583df221104860799062818314ac02d80c0822b0a8c53340a1801a0282084c96d0352388207fd44b01fd035e02d80f504d61bc49b192d325ba02440f494e3060a035c3ac818f001a26642b782a280b7016c08481150e320062084c12104d60424346835906a6016c08a8135035e1c6484b83a7000504d609081350eea016c08a8dc91b7a50b438c8003170e442caa582db01de288424891071f7a443423c8661159504d6147942d04d60424346835906a604d412785f12656003c0d785c0826b04f402d826b022a1c6400181090d1a0d640908dbd285a0a3c1d181350e32000c1d1910b170e050c1958015207215a44d1812922120dc498195ae827b016c13581150e320484084868d06b258e45c341098242016c14781151b7a50b40a2810906560d242f387190285042609e81212012074c17e86f10211051609e81211b7a50b414786f1028a0d24195900905fa074c084c109001e1374ac14145a85a045409483770cf104f6a16828f1b7a04843ba832b0692179c02d81150e32000c0a183a3025204d67b881a9201904a6213894d19ad048646592e90269016e6de942d02420e3409487090d9204f402d88cb25d1016e393805a8287000c1d1910c80b72a6c2f380030746016c886413d825236f40908709170e04d646593c3001d04a66de80b50e19048692f92dc818f1004063848d0a3602ac007411b813a31bc1c1940d1915027e176800300c32664030809e81f3057407c405fac12017a064c683019104161fa8104803f00fc00f41158de21a12088c11511a5043e880830f216d04365cd836b1759042e88091150db24462073d065033e403a06ccf730352403a068d22319c1032634584bb02a102ae07781b11be502869be81d08113036423c844080f70444b1c934f035e01ea03fc525001d013602686d0807b00f44c140638d961f9202ec6cd0a81015e5e782f4806701ac13386371cce0a440588201007100764de803300ae27344e791e3145218a41b8812906c6175c4d5801d13b1015e4b3810b137a00cc02b805d1332273430f857f2ca22064086881b12ce10ec31f825906e213844f0899301a2022202ec10b137a00cc02b861f0cae1e7c435838f0d7627041f5806300ba291a031c61f0b9a048463595e080bb18fc37280c914521564167405780ae017451d8a3d0d3a259c5129273053226dc50c405d8d92193c178896680af017402b899901ce271a02bc05706c628f202bc6ef0d92193c3c5837f05b2097c375843b0c7e187c633881b10321ed419e87870afa0a9c1db83d712ea084431892e3040e170c1df83b10236116c02b80a080bb) (q (ReplayFast.packedGroup 6 0x19c16c8c591735020e30b919280fb0064578909f02f600d44d1801915e2427c0bd803506ba0db44dc80d700f9006600c910080b70b7402d40438086001a03ec031012501ee049807b00a101c604992d300a1014e003853700c500c61b8807106ee268c1ba805300423b644cc80311326265c34e86bd259a213c39095eb132100c61bb837100e2268c0108ed91332402496985df03020dfc042807d259a213c39092d51446020c1bb837100e2268c0108ed91332021403e92cd109e1c8496a9009031a04240c5803125a606e40c085df0aba55242628a09142e27f429b83fb0a3502161bb8053139d020e3818521109e591c511405380e20ddc02980b5172e259a028c21b0119008e05a8094800f02d493f80b52c4a008c3888051000e11f44e440239536001e05a9625000e008c37780830e22003c33e8051039a11f44e089b913960e0488b911509f213ec2939111207626fc96181fc810702d4b128007001e02d40119625000e020c3878d61010a57241158114810b358405a800312ce008cb12870f05b22e6c5358a6f14da222c05e8a6881074d54007407b919603fa031c043001d014e365805100a6003c003825c80a701441c6838b016a35844b3800306ee02da028c0b525dd012605a88c8804702d4a73401d810a4b4a000c1310a9e02d4062800d2832012c29b84bb00b2073c0118015260a4c0400980bb000219cc27980e72322108c00e805080030034062854f009602d40e78023260a00549808013021202ec063814d018612ec29b8131283213b4971800100920ddc013806d017e4462024c4bb0a6e0fe436680830a32220413680490a1201ac10f40499dd2240c08540018bce0fe4aac891122ee0a8c00040238186153c062804b039e12ec29b8131016a506400684c70a364dd43f295f10092008c02987d88093031428d84f5001a06bc031900908d20122031c0630019008e2a780c50096003429b93750ce6030c05a81c700f6008c031c0131db20ddc0144023816a4b4c0118063018d030e05a854f018a012c29b800d036a14d40d881ad0a364dd43f283550ce6031c0098b8f00460834031c3770632009c085404980c60f9c00681c706fe033c024847300a24b8c1068185018611e489c899f2089030e7c881471f95018e89f913b209217bc8394049819e012489c90451f8e057c045939b018501260248f9107be3f2a024c0df060e1d0c3c887990ac615840c38c7b239e1714074837b0cba0c6c25289071a4a012403140cf9f2641c4812906f2ae6057c20e80ce80a3277414191990bca0142067d4550e7d00a605980288003000408640c780024b1a062c001028102fe0008d328177000429640b98002164205bc00114e902ce0008b12814f00048f240a380023202050c001198102760008cfa8133000454f40978002291a049c0011329023600089cc8103000468e40798002292a03bc001175901be0008c9e80db000466c4067800234aa031c0011a4d01860008caa80bf00042ab404f8002268c1eb84bd26c6380a025c001002e155a022cfbf01be444a021c0430ad202d496292410d9617040228d2100ee4a8497240458b824c1469040438ad21b2c37781b3071a0734031834f26ea0544339808e807f000466e403d809e29da015c001011a2cf2013c00101a1008e022828e803f0004669401d80da1422009c00112e9001632780b5108100060008553000a02d40099281014e0184b048127134600741ae89de803b007420840138026007c01f8000802702d48b08012803f00144b34013800202fc2a88553000a02d4009812912ce4f3403096091396044408089bd1382271c29383fc8027283400e8c84800b0014009801f01ba02d4b048001279a0bb4001813d2bd9007e05a80132c120dcc59c4013800a004c000800d016a4ce433e917e8027012c002c0b50002049c8fe82ed01ca154400080b5024e026400691fd03d500062a98023000200ac0098551003e009c06280b500be045c4d18111007a0c5485a8abd2206001435e804280bf000419d403d807a4032021cedd061a0c54ae190b510622af45d986de8057000405a800d06e60dbc0158097149d00ae00086ce8047154400080eb0d9e268c1ae89d4803f0004a1b401381da000606780c5003e0004050802b05da004c05a800319ae15a402c86fb170e180c9de934906e60f2c07181211269004e0508001016a007c2b480790086008c2a980cf08fa004c05c932901c638c40dd93a517920ab45ce402b8142000400f852500f2010c2a88553019e009c0628ed908fa329c6468cd7046e10f40158b351b06348c03383831026379a015c7cb030e31f2000c0790086033c040800100c201bc76c8984800302d400f85690aa2154c067800101c638c470a84708003024c0408079019e031401580b5003e15a402180230aa2154c18486ed026a11f429c800100060b7c59a805f1685000646080592532556421780b718f6194c36685bb2bee0c7400082b3060238aa049c08100f2033c06280b50086154c04e800305da3b6408d8cea8103154c067808106c2048a040c0790706007c2928551019e009c062835f166a17e40408093018d02060c387cb16e1007e050836100f202cc06780c50056007c02180a1016a003c051855326b2008c2a8830901022d0c5a0805f81c20f24354863d0d7a) (ReplayFast.packedGroup 5 0x23c010804900120224006833b00b602ac01a80c1019a01d202dc021009202240068009067601ec02d8079018202d48804079811e008402480090112003419d939100eb0d1c05a8065801e14e429d806b050d016e047802100920224006800904d606b41ad8035018203341a3856926e900d60448019810e00260108089001204dc19d807b011e0d140068019006a06bc0ba8139020602d48318fbd2072022c0c4875f0ec21d4c3a08307220e15cc88484fb00e900d600c8089001204dc0df9445001d00660448009036a0ee4007400986fe022403d809313460084024838900e600240da804500f2190404686a300fe0192004c0210126023c00c8089067601ec1a2805b037e025c04a808f01120cec03d80b5001e425c01a81670011025e044833b00f6025a02dc1b3012a016c04bc0b51f79025605a906280b702d4045900d2072041c0c4875f0ec21d4c3a08815060e13ec88385732211006600c81bb00b50066044833b004206bc0dc80f1071201cc049808913460cec03d8279016a425c8068fbd062a036c3bc90b50eca4edc90f90c10542000c14580191ee1024e044800d0041023e05a8089067601ec885408d86e2025a03cc37100f1016e378811900b5022605a8089003a0234667883902ea1dd2044c045011209ac8c9900900420e240c5956f0eea4e94007408d808a02261359193000602241c4802081130b640394087816a01ec065408583820082041c08f0041020604080b5015e01ca040c0210712004a015c35f005501f6098910680f704040794073806201da038c0b511920086010809880c7018c003406d8592026a033c6910191013e08280c4808b00c4036403588e611ec2019104803352040529063010e0b747de401180220064028804f006a403c022809b13460c44065404585a20112027d301009d00d6008805100320b4401a9101074a427cb1c8045ab5216ba01ac0350022014401887fd127e56b496e8092806b0044028801901ee185c041835706a6268c306830500e64a4c08740118032004407b8035213e066c0d283a520ca403c88090510a9e4eb201ac01100323ba401a817d02ea05ec0b79115201e039c880903b0a8a07a4306846b08da011485b9113221e107426680f8806b00c4008801901ee00d40418361014500467b980d9034e068484f906502ea560c008821529c24fbc263903b221e44547df856d222e057c88984fb01110066018800300322bc484f817b00ce01c401a80d906320a3c00995a9016501c600180671ee60a1400c803100e201ea033c07d15e2427c07a8019000600c400381130106014400980bb06c2445c040855d013a)))) (q (q (ReplayFast.packedGroup 4 0x5c01192c5006a001463d8afd0145006e00680210106020423e800f0a72012c098941900660e4a006c021003a003c0388131001a031417e8009000214e40258081005e074c28681c52986006c00f825511ae17c419381ff09861664026402f801a020429c853b0262017423394c3003638bc00f401d80e204c4010800d039e007406282fd0102015c01e85fb00820d5c36686090c2e079c0008781007e017c114802e807b01c401080c509ea003417e81cf003a015c04081cd0ad204c400a81ad2a82146c000805f08a200f497480fd048e0a8c039403d80060c9c4b08e21007a396c4b680a91f7900fe00485fb00e60bb4151403d808a000c1ce84de803f397c0224019808a014400480b5000e0204ad4809e800f020c004806c800b01c4002801900410016010886b000a243401f803500e2029c05a800700c602042928363003e02e403b835d05b2173412f803d0006018403783d90d4210fc18d86db004a1b8c41b403f86c6028201ac031007d0066003804f00a10046042856f002100260448021001a012400480c10031002601a808f00420124044800d00120cec03d86f104f20a6c13780b51f7a0d0c7b8805b00ca581c0ed82e92759019614d800d068e13d403281cd0272403400a9039102a1d543a0957300f9016e0049362806b) (ReplayFast.packedGroup 3 0x34bc83a401587261084008400980064c1ca3c945700a60002003c0070011003637780530d960542004c0310145001e0188007001200a476c8020800b0ddc0504003801a000c010847d000a06cc041856926ea19ca002c00d004211f40018043000a0ddc0134005800615a488a813122261074807803702ca0034010847d0086073ca0c84f50002017c00284cd024a443c236883d1ee600540d689810a3640ec02a89dd045a4a22002c37700c1000e006802108fa003c2928005003614e402581312832004c00b842100d6000c14383a104aa390a00bc083026202b48da82d72bba0244058811d007201a45e784de800b)) (q (ReplayFast.packedGroup 2 0xc041805902625064006800127620054002818700be17fc0098637204a011c0698569027600b427a800b2332101421481b526fe41c48378f9320c641ac83a80df00760352005c003000e0d14010813108fa5064004808300b20034000851b00be4ec400a85ff002646649718637085200440058025030e) (q (ReplayFast.packedGroup 1 0x20c010847d00b25064006800127620014007804b0a7200ac0198014800b000c0038345004211f409894190012019c2b495f10012001c1a2802108fa) (ReplayFast.packedGroup 0 0x6402280b50012000c0988007068a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30894 : (runProg 6 (evenMask 217) (s30894,get4 s30894 0) p30894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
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
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h30 h32 h46 h64 h78 h91 h96 h109 h110 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30894 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3780,Z7083,(R u1 Z4 1)⟩,⟨Z901,(R (R Z4855 u78 78) u120 120),Z901,Z901⟩,⟨Z1808,(R (R Z5313 u27 27) u91 91),Z1808,Z1808⟩,⟨(R u53 Z2736 53),(R (R Z5870 u120 120) u124 124),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4026 u78 78),Z7425,(R u68 Z173 68)⟩,⟨(R u30 Z1087 30),(R Z4946 u15 15),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2003,(R (R Z5429 u27 27) u91 91),Z2003,Z2003⟩,⟨(R u121 Z2932 121),Z6266,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z384,(R (R Z4366 u27 27) u91 91),(R Z7704 u64 64),Z384⟩,⟨(R u121 Z1271 121),Z5057,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,(R Z5543 u109 109),Z2207,Z2207⟩,⟨(R Z3233 u64 64),Z6654,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z599,(R Z4752 u78 78),Z599,Z599⟩,⟨(R u32 Z1555 32),(R (R Z5169 u109 109) u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5730 u109 109),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3505,(R Z6883 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3830,Z7173,(R u65 Z25 65)⟩,⟨Z956,(R Z4875 u78 78),Z956,Z956⟩,⟨(R u4 Z1838 4),Z5338,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2757 53),(R Z6018 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z228,(R (R Z4110 u15 15) u124 124),Z7462,Z228⟩,⟨Z1135,(R (R (R Z4965 u15 15) u27 27) u91 91),Z1135,Z1135⟩,⟨Z2046,(R (R Z5463 u27 27) u91 91),Z2046,Z2046⟩,⟨(R u57 Z2949 57),Z6342,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z436,(R Z4543 u124 124),Z7806,Z436⟩,⟨(R Z1335 u94 94),(R Z5084 u120 120),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2240 u111 111),Z5572,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3331,Z6736,Z3331,Z3331⟩⟩,⟨⟨(R u30 Z660 30),(R Z4782 u78 78),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u32 Z1614 32),(R (R Z5212 u27 27) u91 91),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2608,(R Z5767 u109 109),Z2608,Z2608⟩,⟨Z3633,Z6941,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3874,(R Z7275 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),(R (R (R Z4898 u78 78) u120 120) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1887 53),Z5376,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2810 53),(R Z6098 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z306 u15 15),Z4199,(R Z7587 u64 64),(R Z306 u15 15)⟩,⟨Z1173,(R (R Z4998 u15 15) u120 120),Z1173,Z1173⟩,⟨(R u121 Z2123 121),(R (R (R Z5486 u27 27) u91 91) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3002 57),Z6450,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z493,(R Z4612 u124 124),(R (R Z7852 u64 64) u111 111),Z493⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5103,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2292 u124 124),Z5678,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3386,Z6773,Z3386,Z3386⟩⟩,⟨⟨(R Z754 u111 111),(R (R (R Z4804 u27 27) u78 78) u91 91),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1714,Z5249,Z1714,Z1714⟩,⟨Z2663,(R (R Z5793 u109 109) u124 124),Z2663,Z2663⟩,⟨Z3689,(R Z7015 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3984 u78 78),(R Z7342 u64 64),(R u4 Z155 4)⟩,⟨(R u53 Z1039 53),(R (R Z4918 u15 15) u124 124),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z1950 u46 46),(R Z5409 u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2878,Z6174,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4314 u27 27) u91 91),Z7665,(R u4 Z345 4)⟩,⟨(R u32 Z1200 32),(R (R Z5025 u15 15) u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u110 Z2174 110),(R (R Z5508 u27 27) u91 91),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨Z3076,Z6570,Z3076,Z3076⟩⟩,⟨⟨(R u4 Z557 4),Z4707,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 (R u30 Z1503 30) 32),(R Z5140 u109 109),(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z5706 u124 124),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3446,Z6818,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4823 u78 78) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,Z5280,Z1762,Z1762⟩,⟨Z2684,(R (R Z5834 u109 109) u120 120),Z2684,Z2684⟩,⟨Z3730,Z7062,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3787,Z7119,(R u1 Z10 1)⟩,⟨Z911,(R Z4862 u78 78),Z911,Z911⟩,⟨Z1816,(R (R (R Z5319 u27 27) u91 91) u109 109),Z1816,Z1816⟩,⟨(R u117 Z2741 117),Z5962,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4039 u78 78) u124 124),Z7432,(R u1 Z180 1)⟩,⟨Z1105,(R Z4951 u15 15),Z1105,Z1105⟩,⟨Z2022,(R (R (R Z5446 u27 27) u91 91) u109 109),Z2022,Z2022⟩,⟨(R u121 Z2936 121),Z6286,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4398,(R Z7726 u64 64),(R u1 Z395 1)⟩,⟨Z1288,Z5063,Z1288,Z1288⟩,⟨Z2215,Z5550,Z2215,Z2215⟩,⟨Z3244,(R Z6678 u111 111),Z3244,Z3244⟩⟩,⟨⟨(R Z620 u15 15),(R Z4757 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1593,(R Z5183 u120 120),Z1593,Z1593⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5748 u120 120),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3540,(R Z6900 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,Z7195,(R u65 Z30 65)⟩,⟨(R Z968 u91 91),(R (R (R Z4880 u78 78) u109 109) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1854 68),(R Z5355 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2762 53),Z6034,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z251,(R Z4119 u15 15),(R Z7478 u64 64),Z251⟩,⟨Z1152,(R Z4970 u15 15),Z1152,Z1152⟩,⟨(R u112 Z2058 112),(R (R (R Z5470 u27 27) u91 91) u124 124),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2954 57),Z6370,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z459,(R Z4574 u120 120),(R Z7820 u111 111),Z459⟩,⟨(R Z1339 u94 94),(R (R Z5088 u27 27) u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2252,Z5576,Z2252,Z2252⟩,⟨Z3351,Z6742,Z3351,Z3351⟩⟩,⟨⟨(R u30 Z669 30),(R Z4789 u78 78),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u32 Z1623 32),(R (R (R Z5218 u27 27) u91 91) u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2623,Z5778,Z2623,Z2623⟩,⟨Z3641,Z6959,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3879,(R (R Z7291 u64 64) u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z4902 u78 78) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),Z5384,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2820 53),Z6110,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z322,(R Z4222 u109 109),Z7634,Z322⟩,⟨Z1178,(R Z5007 u15 15),Z1178,Z1178⟩,⟨Z2138,(R (R (R Z5496 u27 27) u91 91) u124 124),Z2138,Z2138⟩,⟨(R u121 Z3036 121),Z6486,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z523,(R (R Z4636 u109 109) u120 120),Z523,Z523⟩,⟨Z1464,Z5113,Z1464,Z1464⟩,⟨(R Z2319 u46 46),Z5693,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3415,(R Z6778 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z758,(R (R (R (R Z4809 u27 27) u78 78) u91 91) u120 120),Z758,Z758⟩,⟨Z1729,Z5256,Z1729,Z1729⟩,⟨Z2668,(R Z5803 u120 120),Z2668,Z2668⟩,⟨Z3696,(R Z7028 u111 111),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3994 u78 78),Z7375,(R u68 Z161 68)⟩,⟨(R u117 Z1056 117),(R Z4926 u15 15),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u110 Z1961 110),(R Z5415 u124 124),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R Z2884 u64 64),Z6206,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4328 u27 27) u91 91),(R Z7672 u64 64),(R u4 Z352 4)⟩,⟨Z1211,(R (R Z5035 u15 15) u109 109),Z1211,Z1211⟩,⟨Z2178,(R Z5528 u120 120),Z2178,Z2178⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6600 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4737 u15 15) u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u30 Z1508 30),Z5147,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u112 (R u110 Z2493 110) 112),(R Z5713 u120 120),(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨Z3472,(R Z6828 u64 64),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z851 65),(R Z4840 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1773,(R (R Z5288 u109 109) u120 120),Z1773,Z1773⟩,⟨(R (R Z2714 u120 120) u124 124),Z5855,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3737,(R Z7067 u64 64),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,Z7150,(R u1 Z14 1)⟩,⟨Z917,(R Z4866 u78 78),Z917,Z917⟩,⟨(R u4 Z1825 4),(R (R (R Z5324 u27 27) u91 91) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),Z5978,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4076 u15 15),Z7439,(R u65 Z206 65)⟩,⟨(R Z1124 u94 94),(R (R (R Z4956 u15 15) u27 27) u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2027 u111 111),(R (R Z5452 u27 27) u91 91),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2940 121),Z6302,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4471,(R Z7781 u64 64),(R u65 Z418 65)⟩,⟨(R u30 Z1300 30),(R Z5070 u124 124),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2224,(R Z5556 u124 124),Z2224,Z2224⟩,⟨(R Z3260 u111 111),(R (R Z6706 u64 64) u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4764 u78 78) u120 120),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5190 u124 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2581,Z5755,Z2581,Z2581⟩,⟨Z3560,(R Z6916 u64 64),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,Z7229,(R u65 Z34 65)⟩,⟨(R u4 Z976 4),(R (R Z4890 u78 78) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1862 68),Z5364,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2786 117),Z6050,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z270,Z4148,Z7501,Z270⟩,⟨Z1158,(R (R Z4975 u15 15) u120 120),Z1158,Z1158⟩,⟨(R Z2079 u120 120),(R (R Z5476 u27 27) u91 91),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2978 121),(R Z6398 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z466,Z4588,(R (R Z7831 u64 64) u111 111),Z466⟩,⟨Z1409,(R (R Z5093 u27 27) u91 91),Z1409,Z1409⟩,⟨Z2266,(R Z5585 u124 124),Z2266,Z2266⟩,⟨Z3357,(R Z6747 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z736,(R (R Z4795 u78 78) u120 120),Z736,Z736⟩,⟨(R u65 Z1689 65),Z5223,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,Z5782,Z2645,Z2645⟩,⟨Z3651,Z6971,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3883,Z7296,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),(R (R (R Z4906 u15 15) u27 27) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1924,(R (R Z5394 u109 109) u124 124),Z1924,Z1924⟩,⟨(R u117 Z2844 117),Z6126,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z329,(R Z4240 u120 120),Z7641,Z329⟩,⟨Z1182,(R Z5015 u15 15),Z1182,Z1182⟩,⟨(R Z2157 u46 46),(R (R (R Z5500 u27 27) u91 91) u124 124),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3060,Z6506,Z3060,Z3060⟩⟩,⟨⟨Z541,(R Z4678 u120 120),Z541,Z541⟩,⟨Z1490,Z5129,Z1490,Z1490⟩,⟨(R u112 (R u110 Z2386 110) 112),(R Z5698 u120 120),(R u112 (R u110 Z2386 110) 112),(R u112 (R u110 Z2386 110) 112)⟩,⟨Z3424,Z6784,Z3424,Z3424⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4814 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1738,(R Z5264 u120 120),Z1738,Z1738⟩,⟨Z2673,Z5809,Z2673,Z2673⟩,⟨Z3712,Z7038,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4005 u78 78),(R Z7391 u64 64),(R u68 Z165 68)⟩,⟨(R u117 Z1064 117),(R (R Z4933 u15 15) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1973,(R (R Z5420 u27 27) u91 91),Z1973,Z1973⟩,⟨(R u57 Z2920 57),Z6226,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4340 u27 27) u91 91) u109 109),(R Z7679 u111 111),(R u68 Z366 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5045 u15 15),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2182,Z5532,Z2182,Z2182⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6618 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4742 u15 15) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z5154 u124 124),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u112 Z2497 112),(R Z5717 u109 109),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3489,(R Z6838 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z885,(R (R Z4846 u78 78) u124 124),Z885,Z885⟩,⟨Z1789,Z5301,Z1789,Z1789⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z5860 u124 124),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3753,Z7071,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R Z7162 u64 64),(R u1 Z18 1)⟩,⟨(R Z941 u27 27),(R Z4871 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1833 4),Z5330,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,Z5998,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z214 65),(R Z4085 u15 15),Z7455,(R u65 Z214 65)⟩,⟨(R Z1128 u94 94),(R (R (R Z4961 u15 15) u27 27) u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2033,(R (R Z5458 u27 27) u91 91),Z2033,Z2033⟩,⟨(R u121 Z2945 121),Z6322,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4513,(R Z7796 u64 64),(R u65 Z427 65)⟩,⟨Z1328,Z5074,Z1328,Z1328⟩,⟨(R Z2236 u111 111),(R (R Z5562 u109 109) u120 120),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z6726,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z654,(R (R (R Z4769 u27 27) u78 78) u91 91),Z654,Z654⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5205 u124 124),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2602,Z5760,Z2602,Z2602⟩,⟨Z3613,Z6934,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3863,(R Z7247 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4894 u78 78) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,Z5371,Z1871,Z1871⟩,⟨Z2806,Z6078,Z2806,Z2806⟩⟩,⟨⟨(R Z280 u78 78),(R Z4174 u120 120),Z7567,(R Z280 u78 78)⟩,⟨Z1163,(R Z4991 u15 15),Z1163,Z1163⟩,⟨(R u57 Z2095 57),(R (R Z5480 u27 27) u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2982 121),Z6422,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4604,(R Z7836 u64 64),(R Z487 u78 78)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5098 u27 27) u91 91) u120 120),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 Z2273 112),(R Z5664 u109 109),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3376,Z6764,Z3376,Z3376⟩⟩,⟨⟨Z743,(R (R (R Z4799 u27 27) u78 78) u91 91),Z743,Z743⟩,⟨(R u65 Z1700 65),(R Z5227 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,(R Z5786 u124 124),Z2659,Z2659⟩,⟨Z3677,(R Z6981 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z3943 u109 109),(R Z7304 u111 111),(R u4 Z147 4)⟩,⟨(R u53 Z1027 53),(R Z4911 u15 15),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1945 u46 46),(R Z5404 u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2848 117),Z6150,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4290,(R Z7657 u111 111),(R u4 Z335 4)⟩,⟨(R u32 Z1191 32),(R Z5020 u15 15),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2166,(R (R (R Z5504 u27 27) u91 91) u120 120),Z2166,Z2166⟩,⟨Z3072,Z6515,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z548 4),Z4690,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1498 u94 94),Z5136,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2412,(R (R Z5702 u120 120) u124 124),Z2412,Z2412⟩,⟨Z3430,Z6791,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4818 u78 78) u109 109),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1750,Z5275,Z1750,Z1750⟩,⟨Z2678,(R Z5815 u124 124),Z2678,Z2678⟩,⟨Z3725,Z7055,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4013 u78 78),Z7406,(R u68 Z169 68)⟩,⟨Z1076,(R Z4941 u15 15),Z1076,Z1076⟩,⟨Z1986,(R (R Z5425 u27 27) u91 91),Z1986,Z1986⟩,⟨(R u57 Z2928 57),Z6242,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4356 u27 27) u91 91) u120 120),(R Z7687 u64 64),(R u68 Z373 68)⟩,⟨(R u57 Z1242 57),(R (R Z5053 u15 15) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,(R Z5539 u124 124),Z2194,Z2194⟩,⟨(R u110 Z3198 110),Z6634,(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4747 u15 15) u78 78) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u30 Z1517 30),(R Z5162 u124 124),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z5722 u124 124),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3496,Z6861,Z3496,Z3496⟩⟩,⟨⟨Z892,(R Z4850 u78 78),Z892,Z892⟩,⟨Z1799,(R (R Z5307 u120 120) u124 124),Z1799,Z1799⟩,⟨(R u53 Z2728 53),(R Z5865 u120 120),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3763,Z7077,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3782,Z7107,(R u1 Z7 1)⟩,⟨Z903,(R (R Z4856 u78 78) u124 124),Z903,Z903⟩,⟨Z1813,(R (R Z5315 u27 27) u91 91),Z1813,Z1813⟩,⟨(R u117 Z2737 117),Z5947,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4028 u78 78),Z7428,(R u68 Z174 68)⟩,⟨Z1088,(R (R Z4948 u15 15) u120 120),Z1088,Z1088⟩,⟨Z2009,(R (R Z5430 u27 27) u91 91),Z2009,Z2009⟩,⟨(R u121 Z2933 121),Z6270,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z387,(R (R Z4367 u27 27) u91 91),(R Z7711 u64 64),Z387⟩,⟨(R u121 Z1279 121),(R (R Z5058 u27 27) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,Z5545,Z2210,Z2210⟩,⟨(R Z3234 u64 64),(R Z6662 u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z606,(R (R (R Z4753 u27 27) u78 78) u91 91),Z606,Z606⟩,⟨(R u32 Z1557 32),(R Z5170 u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5739 u120 120),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3517,Z6886,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3831,Z7181,(R u65 Z27 65)⟩,⟨(R Z964 u91 91),(R (R Z4877 u78 78) u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1848 68),Z5339,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2758 53),Z6022,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z248,(R (R Z4112 u15 15) u124 124),Z7466,Z248⟩,⟨Z1137,(R Z4967 u15 15),Z1137,Z1137⟩,⟨(R Z2052 u48 48),(R (R (R Z5465 u27 27) u91 91) u109 109),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2950 57),(R Z6346 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z440,Z4548,Z7810,Z440⟩,⟨(R Z1336 u94 94),(R Z5085 u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2241 u111 111),(R Z5573 u120 120),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3337,Z6737,Z3337,Z3337⟩⟩,⟨⟨Z663,(R (R (R Z4784 u27 27) u78 78) u91 91),Z663,Z663⟩,⟨(R u32 (R u30 Z1617 30) 32),(R (R Z5213 u27 27) u91 91),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2610,Z5774,Z2610,Z2610⟩,⟨Z3635,Z6944,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3875,(R Z7280 u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z4899 u78 78) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1888 53),(R Z5379 u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2817 53),(R Z6100 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z307 u15 15),Z4206,(R Z7604 u64 64),(R Z307 u15 15)⟩,⟨Z1175,(R (R Z4999 u15 15) u124 124),Z1175,Z1175⟩,⟨(R u121 Z2125 121),(R (R (R Z5487 u27 27) u91 91) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3010 57),Z6462,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4619,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5105,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2310,(R (R Z5684 u109 109) u124 124),Z2310,Z2310⟩,⟨Z3390,Z6774,Z3390,Z3390⟩⟩,⟨⟨(R Z755 u111 111),(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1718,Z5252,Z1718,Z1718⟩,⟨Z2665,(R Z5794 u109 109),Z2665,Z2665⟩,⟨Z3690,Z7017,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z3987 u78 78),(R Z7352 u64 64),(R u4 Z156 4)⟩,⟨(R u53 Z1043 53),(R Z4919 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u110 Z1955 110),Z5410,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R Z2880 u64 64),Z6182,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4315 u27 27) u91 91),(R Z7666 u64 64),(R u4 Z346 4)⟩,⟨(R u32 Z1202 32),(R (R Z5026 u15 15) u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u110 Z2175 110),Z5522,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R Z3078 u64 64),Z6578,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4727 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5144 u120 120),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R (R Z2426 u15 15) u48 48),Z5708,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3469,Z6821,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z843 65),(R Z4824 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,(R Z5281 u120 120),Z1763,Z1763⟩,⟨Z2690,(R (R Z5835 u109 109) u124 124),Z2690,Z2690⟩,⟨Z3732,Z7063,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3789,Z7123,(R u1 Z11 1)⟩,⟨Z913,(R Z4863 u78 78),Z913,Z913⟩,⟨Z1817,(R (R Z5321 u27 27) u91 91),Z1817,Z1817⟩,⟨(R u117 Z2742 117),Z5966,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4053 u15 15),(R Z7433 u64 64),(R u1 Z186 1)⟩,⟨Z1114,(R (R (R Z4952 u15 15) u27 27) u91 91),Z1114,Z1114⟩,⟨(R Z2024 u111 111),(R (R Z5448 u27 27) u91 91),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2937 121),(R Z6290 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4406 u120 120),(R (R Z7731 u64 64) u111 111),(R u1 Z398 1)⟩,⟨Z1290,Z5064,Z1290,Z1290⟩,⟨Z2217,(R Z5551 u109 109),Z2217,Z2217⟩,⟨Z3246,Z6682,Z3246,Z3246⟩⟩,⟨⟨Z637,(R Z4758 u78 78),Z637,Z637⟩,⟨Z1594,Z5185,Z1594,Z1594⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5750 u124 124),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3550,Z6904,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3839,Z7200,(R u65 Z31 65)⟩,⟨(R Z969 u91 91),(R (R Z4881 u78 78) u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1857 68),Z5357,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2763 53),Z6038,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z254,(R Z4120 u15 15),(R (R Z7487 u64 64) u111 111),Z254⟩,⟨Z1153,(R (R Z4971 u15 15) u109 109),Z1153,Z1153⟩,⟨(R u112 Z2061 112),(R (R Z5471 u27 27) u91 91),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2955 57),Z6378,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z461,(R Z4578 u124 124),Z7821,Z461⟩,⟨(R Z1340 u94 94),(R (R Z5090 u27 27) u91 91),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2256,(R Z5582 u120 120),Z2256,Z2256⟩,⟨Z3352,Z6743,Z3352,Z3352⟩⟩,⟨⟨Z732,(R (R Z4791 u78 78) u109 109),Z732,Z732⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R (R Z5219 u27 27) u91 91) u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2634,(R Z5779 u120 120),Z2634,Z2634⟩,⟨Z3642,Z6964,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3880,(R Z7292 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4903 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),(R Z5386 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2821 53),Z6114,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z323,Z4230,Z7637,Z323⟩,⟨Z1179,(R (R Z5008 u15 15) u120 120),Z1179,Z1179⟩,⟨Z2140,(R (R Z5497 u27 27) u91 91),Z2140,Z2140⟩,⟨(R u121 Z3037 121),(R Z6490 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z526,(R (R Z4638 u109 109) u124 124),Z526,Z526⟩,⟨Z1473,Z5114,Z1473,Z1473⟩,⟨(R Z2320 u46 46),(R Z5694 u120 120),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3417,Z6780,Z3417,Z3417⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨Z1734,Z5259,Z1734,Z1734⟩,⟨Z2669,(R Z5804 u124 124),Z2669,Z2669⟩,⟨Z3707,(R Z7030 u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3995 u78 78),(R Z7376 u64 64),(R u68 Z162 68)⟩,⟨(R u117 Z1058 117),(R Z4928 u15 15),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u110 Z1965 110),(R Z5416 u124 124),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R Z2885 u64 64),Z6210,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4330 u27 27) u91 91),(R Z7675 u111 111),(R u4 Z353 4)⟩,⟨(R Z1229 u96 96),(R Z5042 u15 15),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u110 Z2179 110),(R Z5529 u124 124),(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6602,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4739 u15 15) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u30 Z1510 30),Z5148,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u112 (R u110 Z2494 110) 112),(R Z5714 u124 124),(R u112 (R u110 Z2494 110) 112),(R u112 (R u110 Z2494 110) 112)⟩,⟨Z3475,Z6831,Z3475,Z3475⟩⟩,⟨⟨Z859,(R (R Z4841 u78 78) u109 109),Z859,Z859⟩,⟨Z1782,Z5298,Z1782,Z1782⟩,⟨(R Z2715 u120 120),Z5856,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3738,Z7068,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3803,(R Z7151 u64 64),(R u1 Z15 1)⟩,⟨Z924,(R Z4867 u78 78),Z924,Z924⟩,⟨(R u4 Z1827 4),(R (R Z5325 u27 27) u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),Z5982,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4080 u15 15),(R Z7441 u111 111),(R u65 Z207 65)⟩,⟨Z1125,(R (R (R Z4957 u15 15) u27 27) u91 91),Z1125,Z1125⟩,⟨(R Z2028 u111 111),(R (R Z5453 u27 27) u91 91),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2942 121),Z6306,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4490,(R Z7786 u64 64),(R u65 Z421 65)⟩,⟨Z1302,Z5071,Z1302,Z1302⟩,⟨Z2225,Z5557,Z2225,Z2225⟩,⟨(R Z3261 u111 111),(R Z6710 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4765 u78 78) u124 124),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5191 u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2582,Z5756,Z2582,Z2582⟩,⟨Z3581,(R Z6931 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z35,Z3860,(R Z7237 u64 64),Z35⟩,⟨(R u4 Z978 4),(R (R Z4891 u78 78) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1863 68),(R Z5365 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2787 117),Z6054,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4151,(R Z7511 u64 64),(R Z275 u78 78)⟩,⟨Z1160,(R (R Z4976 u15 15) u124 124),Z1160,Z1160⟩,⟨Z2083,(R (R (R Z5477 u27 27) u91 91) u120 120),Z2083,Z2083⟩,⟨(R u121 Z2979 121),Z6402,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z469,(R Z4590 u109 109),(R Z7832 u64 64),Z469⟩,⟨(R u32 Z1412 32),(R (R (R Z5094 u27 27) u91 91) u109 109),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2267 u48 48),Z5586,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3359,Z6748,Z3359,Z3359⟩⟩,⟨⟨Z737,(R (R Z4796 u78 78) u124 124),Z737,Z737⟩,⟨(R u65 Z1692 65),Z5224,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2647,(R (R Z5783 u120 120) u124 124),Z2647,Z2647⟩,⟨Z3671,Z6976,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3884,Z7298,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4907 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1928,(R Z5395 u109 109),Z1928,Z1928⟩,⟨(R u117 Z2845 117),Z6138,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z330,(R Z4242 u124 124),(R Z7642 u64 64),Z330⟩,⟨(R u32 Z1184 32),(R (R Z5017 u15 15) u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2159 u46 46),(R (R Z5501 u27 27) u91 91),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3061,Z6510,Z3061,Z3061⟩⟩,⟨⟨(R Z543 u91 91),(R Z4681 u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1495 u94 94),(R Z5130 u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u112 (R u110 Z2388 110) 112),(R Z5699 u124 124),(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,⟨Z3425,Z6787,Z3425,Z3425⟩⟩,⟨⟨Z811,(R Z4815 u78 78),Z811,Z811⟩,⟨Z1743,Z5266,Z1743,Z1743⟩,⟨Z2674,(R (R Z5811 u120 120) u124 124),Z2674,Z2674⟩,⟨Z3713,Z7042,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4007 u78 78),(R (R Z7396 u64 64) u111 111),(R u68 Z166 68)⟩,⟨(R u117 Z1065 117),(R (R Z4934 u15 15) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1977,(R (R Z5421 u27 27) u91 91),Z1977,Z1977⟩,⟨(R u57 Z2921 57),(R Z6230 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4346 u27 27) u91 91),(R Z7681 u64 64),(R u68 Z367 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5048 u15 15) u124 124),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2186,Z5533,Z2186,Z2186⟩,⟨Z3158,Z6622,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4743 u15 15) u78 78) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u30 Z1514 30) 32),Z5156,(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨(R u112 Z2498 112),Z5719,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3491,(R Z6855 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z887,(R Z4847 u78 78),Z887,Z887⟩,⟨Z1790,(R Z5303 u120 120),Z1790,Z1790⟩,⟨(R u53 Z2721 53),(R Z5861 u124 124),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3754,Z7073,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R Z7166 u64 64),(R u65 Z20 65)⟩,⟨(R Z942 u27 27),(R (R Z4872 u78 78) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1834 4),(R Z5332 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2754 53),Z6002,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4088 u15 15),Z7456,(R u65 Z218 65)⟩,⟨Z1129,(R (R (R (R Z4962 u15 15) u27 27) u91 91) u120 120),Z1129,Z1129⟩,⟨Z2036,(R (R (R Z5460 u27 27) u91 91) u120 120),Z2036,Z2036⟩,⟨Z2946,Z6326,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z428 65),Z4515,Z7797,(R u65 Z428 65)⟩,⟨Z1329,Z5076,Z1329,Z1329⟩,⟨(R Z2237 u111 111),(R (R Z5563 u109 109) u124 124),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3317,Z6732,Z3317,Z3317⟩⟩,⟨⟨(R u30 Z655 30),(R Z4773 u78 78),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R (R Z5208 u27 27) u91 91),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2605,(R (R Z5764 u109 109) u120 120),Z2605,Z2605⟩,⟨Z3614,Z6935,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3866,(R Z7264 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z4895 u78 78) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1874 53),Z5372,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2807 53),Z6082,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z281,(R Z4176 u120 120),Z7576,Z281⟩,⟨Z1164,(R Z4993 u15 15),Z1164,Z1164⟩,⟨(R u121 Z2112 121),(R (R (R Z5482 u27 27) u91 91) u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2999,Z6426,Z2999,Z2999⟩⟩,⟨⟨(R Z488 u78 78),(R Z4608 u120 120),(R (R Z7841 u64 64) u111 111),(R Z488 u78 78)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z5099 u27 27) u91 91) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2275 112),Z5671,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3382,Z6766,Z3382,Z3382⟩⟩,⟨⟨Z745,(R (R (R Z4801 u27 27) u78 78) u91 91),Z745,Z745⟩,⟨(R u65 Z1703 65),Z5230,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,(R Z5787 u124 124),Z2660,Z2660⟩,⟨Z3683,Z6990,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3963 u124 124),Z7305,(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),(R Z4912 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1947,(R Z5405 u124 124),Z1947,Z1947⟩,⟨Z2865,(R Z6158 u111 111),Z2865,Z2865⟩⟩,⟨⟨(R u4 Z339 4),Z4291,(R Z7659 u64 64),(R u4 Z339 4)⟩,⟨Z1192,(R (R Z5021 u15 15) u109 109),Z1192,Z1192⟩,⟨(R u110 Z2167 110),(R (R (R Z5505 u27 27) u91 91) u120 120),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R Z3073 u64 64),Z6526,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4692,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1499,Z5137,Z1499,Z1499⟩,⟨Z2413,(R Z5703 u120 120),Z2413,Z2413⟩,⟨Z3441,(R Z6792 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z825 1),(R Z4820 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1755,Z5276,Z1755,Z1755⟩,⟨Z2679,(R (R Z5828 u109 109) u120 120),Z2679,Z2679⟩,⟨Z3726,Z7056,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4016 u78 78),Z7412,(R u68 Z170 68)⟩,⟨Z1077,(R Z4942 u15 15),Z1077,Z1077⟩,⟨Z1995,(R (R Z5426 u27 27) u91 91),Z1995,Z1995⟩,⟨(R u57 Z2929 57),Z6246,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4358 u27 27) u91 91) u124 124),Z7699,(R u68 Z377 68)⟩,⟨(R Z1256 u27 27),(R (R Z5054 u15 15) u124 124),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2196,Z5540,Z2196,Z2196⟩,⟨(R Z3206 u94 94),(R Z6642 u111 111),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4748 u15 15) u78 78) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u30 Z1518 30),Z5163,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2507,Z5723,Z2507,Z2507⟩,⟨Z3498,(R Z6873 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z895,(R (R Z4851 u78 78) u109 109),Z895,Z895⟩,⟨Z1802,(R Z5308 u120 120),Z1802,Z1802⟩,⟨(R u53 Z2729 53),(R Z5866 u124 124),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3775,(R Z7079 u111 111),Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3784,Z7109,(R u1 Z8 1)⟩,⟨Z905,(R Z4857 u78 78),Z905,Z905⟩,⟨Z1814,(R (R Z5316 u27 27) u91 91),Z1814,Z1814⟩,⟨(R u117 Z2738 117),Z5954,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z175,(R (R Z4034 u78 78) u120 120),Z7429,Z175⟩,⟨(R u30 Z1090 30),(R (R Z4949 u15 15) u124 124),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2010,(R (R Z5444 u27 27) u91 91),Z2010,Z2010⟩,⟨(R u121 Z2934 121),Z6274,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4379,(R Z7717 u64 64),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z5061,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,(R Z5547 u120 120),Z2212,Z2212⟩,⟨(R Z3235 u64 64),Z6666,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z608,(R Z4754 u78 78),Z608,Z608⟩,⟨(R u32 Z1562 32),(R Z5171 u109 109),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5743 u120 120),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3521,Z6896,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,(R Z7187 u64 64),(R u65 Z28 65)⟩,⟨Z966,(R (R Z4878 u78 78) u109 109),Z966,Z966⟩,⟨(R u68 Z1851 68),Z5352,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2759 53),(R Z6026 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z249,(R Z4116 u15 15),(R Z7467 u64 64),Z249⟩,⟨Z1146,(R Z4968 u15 15),Z1146,Z1146⟩,⟨(R Z2055 u48 48),(R (R Z5467 u27 27) u91 91),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2951 57),Z6350,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z447,Z4551,(R Z7817 u64 64),Z447⟩,⟨(R Z1337 u94 94),Z5086,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2242,(R Z5574 u124 124),Z2242,Z2242⟩,⟨Z3339,Z6739,Z3339,Z3339⟩⟩,⟨⟨(R u30 Z664 30),(R Z4785 u78 78),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R (R (R Z5214 u27 27) u91 91) u109 109),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2611,(R Z5775 u120 120),Z2611,Z2611⟩,⟨Z3637,(R Z6945 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3876,(R Z7282 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4900 u78 78) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1900 117),Z5380,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2818 53),Z6102,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z316,Z4214,(R Z7622 u64 64),Z316⟩,⟨Z1176,(R Z5003 u15 15),Z1176,Z1176⟩,⟨(R Z2131 u109 109),(R (R Z5494 u27 27) u91 91),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3011 57),Z6466,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4626 u109 109),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1447,(R Z5111 u120 120),Z1447,Z1447⟩,⟨(R Z2316 u46 46),(R Z5685 u109 109),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3412,(R Z6776 u111 111),Z3412,Z3412⟩⟩,⟨⟨(R Z756 u111 111),(R (R (R Z4807 u27 27) u78 78) u91 91),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1720,(R Z5254 u120 120),Z1720,Z1720⟩,⟨Z2666,(R Z5795 u109 109),Z2666,Z2666⟩,⟨Z3691,(R Z7021 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z3990 u27 27) u78 78) u91 91),(R Z7369 u64 64),(R u4 Z158 4)⟩,⟨Z1044,(R Z4920 u15 15),Z1044,Z1044⟩,⟨Z1957,(R (R Z5412 u120 120) u124 124),Z1957,Z1957⟩,⟨(R Z2881 u64 64),Z6190,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4322 u27 27) u91 91),(R Z7670 u111 111),(R u4 Z347 4)⟩,⟨Z1205,(R (R Z5030 u15 15) u109 109),Z1205,Z1205⟩,⟨Z2176,Z5523,Z2176,Z2176⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6594,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4735 u15 15) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u30 Z1505 30),(R Z5145 u124 124),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u112 (R u110 Z2491 110) 112),(R Z5709 u109 109),(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,⟨Z3470,Z6823,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z845 65),(R Z4825 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1764,(R Z5282 u124 124),Z1764,Z1764⟩,⟨Z2696,(R (R Z5836 u109 109) u124 124),Z2696,Z2696⟩,⟨Z3733,(R Z7065 u111 111),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3791,(R Z7127 u64 64),(R u1 Z12 1)⟩,⟨Z914,(R (R Z4864 u78 78) u120 120),Z914,Z914⟩,⟨Z1818,(R (R Z5322 u27 27) u91 91),Z1818,Z1818⟩,⟨(R u117 Z2744 117),Z5970,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z192 1),(R (R (R Z4062 u15 15) u27 27) u91 91),Z7435,(R u1 Z192 1)⟩,⟨Z1118,(R (R (R Z4954 u15 15) u27 27) u91 91),Z1118,Z1118⟩,⟨(R Z2025 u111 111),(R (R (R Z5450 u27 27) u91 91) u120 120),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2938 121),Z6294,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4414,(R Z7732 u64 64),(R u1 Z404 1)⟩,⟨(R u30 Z1294 30),(R Z5065 u109 109),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2219,Z5553,Z2219,Z2219⟩,⟨(R Z3258 u111 111),(R Z6686 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z639,(R Z4759 u78 78),Z639,Z639⟩,⟨Z1595,(R Z5188 u120 120),Z1595,Z1595⟩,⟨Z2560,(R Z5751 u124 124),Z2560,Z2560⟩,⟨Z3553,Z6910,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,Z7220,(R u65 Z32 65)⟩,⟨Z970,(R (R Z4882 u78 78) u109 109),Z970,Z970⟩,⟨(R u68 Z1859 68),(R Z5360 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2784 117),Z6042,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z257,Z4124,(R Z7488 u64 64),Z257⟩,⟨Z1154,(R Z4973 u15 15),Z1154,Z1154⟩,⟨(R u112 Z2065 112),(R (R Z5472 u27 27) u91 91),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2956 57),(R Z6390 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z462,(R Z4579 u124 124),(R Z7822 u64 64),Z462⟩,⟨Z1394,(R (R Z5091 u27 27) u91 91),Z1394,Z1394⟩,⟨Z2258,(R Z5583 u120 120),Z2258,Z2258⟩,⟨Z3353,(R Z6745 u111 111),Z3353,Z3353⟩⟩,⟨⟨Z733,(R Z4793 u78 78),Z733,Z733⟩,⟨Z1659,(R (R Z5220 u27 27) u91 91),Z1659,Z1659⟩,⟨Z2635,(R Z5780 u124 124),Z2635,Z2635⟩,⟨Z3645,Z6966,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3881,Z7294,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4904 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),Z5389,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2822 53),Z6118,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z327,(R Z4237 u120 120),Z7638,Z327⟩,⟨Z1180,(R (R Z5009 u15 15) u124 124),Z1180,Z1180⟩,⟨Z2151,(R (R Z5498 u27 27) u91 91),Z2151,Z2151⟩,⟨(R u121 Z3039 121),(R Z6492 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z532,(R (R Z4639 u109 109) u124 124),Z532,Z532⟩,⟨Z1485,Z5127,Z1485,Z1485⟩,⟨Z2321,(R Z5695 u124 124),Z2321,Z2321⟩,⟨Z3420,Z6781,Z3420,Z3420⟩⟩,⟨⟨(R u112 Z791 112),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1735,(R Z5260 u109 109),Z1735,Z1735⟩,⟨Z2671,(R Z5807 u120 120),Z2671,Z2671⟩,⟨Z3708,(R (R Z7035 u64 64) u111 111),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4002 u78 78),(R Z7380 u111 111),(R u68 Z163 68)⟩,⟨(R u117 Z1059 117),(R (R Z4929 u15 15) u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u110 Z1968 110),Z5417,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z2914 57),Z6214,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4334 u27 27) u91 91),Z7676,(R u68 Z361 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5043 u15 15) u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u110 Z2180 110),Z5530,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6606,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4740 u15 15) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5149 u109 109),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u112 (R u110 Z2495 110) 112),Z5715,(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,⟨Z3483,Z6833,Z3483,Z3483⟩⟩,⟨⟨Z864,(R Z4844 u78 78),Z864,Z864⟩,⟨Z1787,(R Z5299 u120 120),Z1787,Z1787⟩,⟨(R Z2716 u124 124),(R Z5858 u120 120),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3739,Z7069,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,(R Z7155 u111 111),(R u1 Z16 1)⟩,⟨(R Z938 u27 27),(R (R Z4868 u78 78) u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1828 4),(R (R Z5326 u27 27) u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),Z5986,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4082 u15 15),Z7442,(R u65 Z208 65)⟩,⟨(R Z1126 u94 94),(R (R (R (R Z4958 u15 15) u27 27) u91 91) u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2029 u111 111),(R (R Z5454 u27 27) u91 91),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2943 121),Z6314,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4498 u120 120),(R Z7790 u64 64),(R u65 Z422 65)⟩,⟨(R u30 Z1305 30),Z5072,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2230,Z5558,Z2230,Z2230⟩,⟨(R Z3263 u111 111),Z6716,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4766 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5193 u27 27) u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2585,(R Z5757 u120 120),Z2585,Z2585⟩,⟨Z3585,Z6932,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3861,Z7242,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),(R Z4892 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1864 68),(R Z5369 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2788 117),Z6070,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4156,(R Z7521 u64 64),(R Z276 u78 78)⟩,⟨Z1161,(R Z4977 u15 15),Z1161,Z1161⟩,⟨(R u57 Z2086 57),(R (R (R Z5478 u27 27) u91 91) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2980 121),Z6406,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z476,Z4599,(R Z7834 u111 111),Z476⟩,⟨(R u32 Z1413 32),(R (R Z5096 u27 27) u91 91),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2268 u48 48),(R Z5655 u109 109),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3373,Z6749,Z3373,Z3373⟩⟩,⟨⟨Z739,(R Z4797 u78 78),Z739,Z739⟩,⟨(R u65 Z1694 65),Z5225,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2648,(R Z5784 u120 120),Z2648,Z2648⟩,⟨Z3672,(R Z6979 u111 111),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3885,Z7301,(R u4 Z145 4)⟩,⟨(R u68 Z1016 68),(R Z4909 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1937,(R Z5396 u109 109),Z1937,Z1937⟩,⟨(R u117 Z2846 117),Z6142,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z332,(R (R Z4254 u27 27) u91 91),Z7654,Z332⟩,⟨Z1186,(R (R Z5018 u15 15) u124 124),Z1186,Z1186⟩,⟨(R Z2161 u46 46),(R (R Z5502 u27 27) u91 91),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3062,Z6513,Z3062,Z3062⟩⟩,⟨⟨(R Z544 u91 91),(R Z4682 u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1496 u94 94),Z5133,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u110 Z2391 110),Z5700,(R u110 Z2391 110),(R u110 Z2391 110)⟩,⟨Z3427,Z6788,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z814 1),(R Z4816 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,Z5268,Z1746,Z1746⟩,⟨Z2675,(R Z5812 u120 120),Z2675,Z2675⟩,⟨Z3719,Z7046,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4008 u78 78),(R Z7397 u64 64),(R u68 Z167 68)⟩,⟨(R u117 Z1067 117),(R Z4935 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1982,(R (R Z5422 u27 27) u91 91),Z1982,Z1982⟩,⟨(R u57 Z2922 57),Z6234,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4350 u27 27) u91 91),(R Z7685 u111 111),(R u68 Z371 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z5051 u15 15) u120 120) u124 124),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2189,(R Z5534 u109 109),Z2189,Z2189⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6626 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4745 u15 15) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5157 u109 109),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u112 Z2499 112),Z5720,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3493,Z6857,Z3493,Z3493⟩⟩,⟨⟨Z888,(R Z4848 u78 78),Z888,Z888⟩,⟨Z1792,(R Z5304 u124 124),Z1792,Z1792⟩,⟨(R u53 Z2724 53),(R (R Z5863 u120 120) u124 124),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3756,Z7074,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R (R Z7171 u64 64) u111 111),(R u65 Z21 65)⟩,⟨Z944,(R (R Z4873 u78 78) u124 124),Z944,Z944⟩,⟨(R u4 Z1836 4),Z5335,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2755 53),Z6006,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4092 u15 15) u109 109),(R Z7458 u111 111),(R u65 Z219 65)⟩,⟨Z1130,(R (R (R (R Z4963 u15 15) u27 27) u91 91) u124 124),Z1130,Z1130⟩,⟨Z2040,(R (R (R Z5461 u27 27) u91 91) u124 124),Z2040,Z2040⟩,⟨(R u57 Z2947 57),Z6330,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4520,Z7801,(R u65 Z430 65)⟩,⟨Z1330,Z5077,Z1330,Z1330⟩,⟨(R Z2238 u111 111),(R Z5564 u109 109),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3319,Z6733,Z3319,Z3319⟩⟩,⟨⟨Z657,(R Z4775 u78 78),Z657,Z657⟩,⟨(R u32 Z1611 32),(R (R Z5210 u27 27) u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2606,(R (R Z5765 u109 109) u124 124),Z2606,Z2606⟩,⟨Z3619,Z6938,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3868,(R Z7271 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),(R Z4896 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1879 53),Z5373,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2808 53),(R Z6090 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4178 u124 124),(R Z7577 u64 64),(R Z302 u15 15)⟩,⟨Z1165,(R Z4996 u15 15),Z1165,Z1165⟩,⟨(R u121 Z2117 121),(R (R (R (R Z5484 u27 27) u91 91) u109 109) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3000 57),Z6442,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4609 u124 124),(R Z7842 u64 64),(R Z491 u78 78)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5100 u27 27) u91 91),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2279 112),(R Z5672 u109 109),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3384,Z6767,Z3384,Z3384⟩⟩,⟨⟨Z748,(R (R (R Z4802 u27 27) u78 78) u91 91),Z748,Z748⟩,⟨Z1706,(R Z5231 u120 120),Z1706,Z1706⟩,⟨Z2661,Z5788,Z2661,Z2661⟩,⟨Z3684,(R Z6991 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z3976 u15 15) u78 78),(R Z7306 u64 64),(R u4 Z153 4)⟩,⟨(R u53 Z1036 53),(R (R Z4913 u15 15) u109 109),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1948 u46 46),Z5407,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2866,Z6162,Z2866,Z2866⟩⟩,⟨⟨(R u4 Z340 4),(R Z4298 u120 120),Z7661,(R u4 Z340 4)⟩,⟨(R u32 Z1196 32),(R Z5023 u15 15),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u110 Z2169 110),(R (R (R Z5506 u27 27) u91 91) u124 124),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R Z3074 u64 64),(R Z6529 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4697 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5138,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2415,(R Z5704 u120 120),Z2415,Z2415⟩,⟨Z3443,(R Z6805 u64 64),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z828 1),(R Z4821 u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1760,(R Z5277 u109 109),Z1760,Z1760⟩,⟨Z2681,(R Z5830 u109 109),Z2681,Z2681⟩,⟨Z3727,Z7057,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4017 u78 78) u109 109),Z7421,(R u68 Z171 68)⟩,⟨(R u30 Z1081 30),(R Z4943 u15 15),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1998,(R (R (R Z5427 u27 27) u91 91) u120 120),Z1998,Z1998⟩,⟨(R u121 Z2930 121),Z6250,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4359 u27 27) u91 91) u124 124),Z7700,(R u68 Z378 68)⟩,⟨(R u121 Z1268 121),(R (R Z5055 u15 15) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2197,Z5541,Z2197,Z2197⟩,⟨Z3211,Z6646,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4749 u15 15) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u30 Z1520 30),Z5164,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5728 u109 109) u120 120),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3501,(R Z6877 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z897,(R Z4853 u78 78),Z897,Z897⟩,⟨Z1803,(R Z5309 u120 120),Z1803,Z1803⟩,⟨(R u53 Z2731 53),(R Z5867 u124 124),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3776,Z7080,Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3786,(R Z7117 u64 64),(R u1 Z9 1)⟩,⟨Z908,(R Z4858 u78 78),Z908,Z908⟩,⟨Z1815,(R (R Z5317 u27 27) u91 91),Z1815,Z1815⟩,⟨(R u117 Z2740 117),Z5958,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4038 u78 78) u124 124),(R Z7431 u111 111),(R u1 Z176 1)⟩,⟨(R u30 Z1093 30),(R Z4950 u15 15),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2016,(R (R Z5445 u27 27) u91 91),Z2016,Z2016⟩,⟨(R u121 Z2935 121),(R Z6282 u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4397,(R Z7722 u64 64),(R u1 Z392 1)⟩,⟨(R Z1282 u91 91),Z5062,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2213,(R Z5548 u124 124),Z2213,Z2213⟩,⟨Z3237,(R Z6670 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z609,(R Z4756 u78 78),Z609,Z609⟩,⟨Z1568,(R Z5179 u120 120),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5745,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3536,(R Z6898 u111 111),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,Z7191,(R u65 Z29 65)⟩,⟨(R Z967 u91 91),(R (R (R Z4879 u78 78) u109 109) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1853 68),Z5354,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2761 53),Z6030,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z250,(R Z4118 u15 15),Z7477,Z250⟩,⟨Z1151,(R Z4969 u15 15),Z1151,Z1151⟩,⟨(R Z2056 u48 48),(R (R (R Z5469 u27 27) u91 91) u120 120),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2952 57),Z6358,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z453,Z4567,Z7818,Z453⟩,⟨Z1338,Z5087,Z1338,Z1338⟩,⟨Z2245,Z5575,Z2245,Z2245⟩,⟨Z3341,Z6740,Z3341,Z3341⟩⟩,⟨⟨(R u30 Z666 30),(R Z4787 u78 78),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R (R Z5217 u27 27) u91 91),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2613,(R Z5776 u124 124),Z2613,Z2613⟩,⟨Z3639,(R Z6958 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3877,(R Z7286 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4901 u78 78) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),Z5381,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2819 53),Z6106,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z317,Z4218,(R (R Z7631 u64 64) u111 111),Z317⟩,⟨Z1177,(R Z5006 u15 15),Z1177,Z1177⟩,⟨Z2136,(R (R (R Z5495 u27 27) u91 91) u120 120),Z2136,Z2136⟩,⟨(R u57 Z3013 57),Z6470,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4634 u109 109) u120 120),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u30 Z1450 30),(R Z5112 u124 124),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2318 u46 46),(R Z5686 u109 109),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3413,Z6777,Z3413,Z3413⟩⟩,⟨⟨(R Z757 u111 111),(R (R (R Z4808 u27 27) u78 78) u91 91),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1726,(R Z5255 u124 124),Z1726,Z1726⟩,⟨Z2667,Z5802,Z2667,Z2667⟩,⟨Z3692,(R Z7026 u64 64),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z3992 u27 27) u78 78) u91 91),Z7371,(R u68 Z160 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z4922 u15 15) u27 27) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u110 Z1959 110),(R Z5414 u120 120),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R Z2883 u64 64),Z6202,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4326 u27 27) u91 91),Z7671,(R u4 Z351 4)⟩,⟨Z1209,(R (R (R Z5033 u15 15) u109 109) u124 124),Z1209,Z1209⟩,⟨Z2177,Z5526,Z2177,Z2177⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6598 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R (R Z4736 u15 15) u27 27) u78 78) u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u30 Z1506 30),Z5146,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u112 (R u110 Z2492 110) 112),Z5711,(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,⟨Z3471,Z6827,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z849 65),(R Z4838 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,Z5283,Z1765,Z1765⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z5853 u120 120),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3735,Z7066,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3797,(R Z7144 u64 64),(R u1 Z13 1)⟩,⟨Z915,(R (R Z4865 u78 78) u124 124),Z915,Z915⟩,⟨(R u4 Z1822 4),(R (R (R Z5323 u27 27) u91 91) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),Z5974,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4064 u15 15) u27 27) u91 91),Z7438,(R u65 Z202 65)⟩,⟨(R Z1123 u94 94),(R (R (R Z4955 u15 15) u27 27) u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2026,(R (R (R Z5451 u27 27) u91 91) u124 124),Z2026,Z2026⟩,⟨(R u121 Z2939 121),Z6298,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4469,(R Z7775 u64 64),(R u65 Z415 65)⟩,⟨(R u30 Z1299 30),(R Z5069 u120 120),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2223,(R Z5555 u120 120),Z2223,Z2223⟩,⟨Z3259,(R Z6702 u111 111),Z3259,Z3259⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4760 u78 78) u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1599,(R Z5189 u120 120),Z1599,Z1599⟩,⟨Z2576,(R Z5753 u109 109),Z2576,Z2576⟩,⟨Z3559,(R Z6914 u111 111),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,Z7227,(R u65 Z33 65)⟩,⟨(R u4 Z973 4),(R Z4889 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),Z5362,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2785 117),Z6046,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z264,(R (R Z4130 u27 27) u91 91),Z7499,Z264⟩,⟨Z1157,(R Z4974 u15 15),Z1157,Z1157⟩,⟨(R u112 Z2067 112),(R (R (R Z5473 u27 27) u91 91) u109 109),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2977 121),Z6394,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z464,Z4586,(R Z7824 u111 111),Z464⟩,⟨(R u32 Z1407 32),(R (R Z5092 u27 27) u91 91),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2264 u48 48),(R Z5584 u124 124),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3355,Z6746,Z3355,Z3355⟩⟩,⟨⟨Z734,(R Z4794 u78 78),Z734,Z734⟩,⟨(R u1 Z1663 1),(R (R Z5221 u27 27) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,Z5781,Z2639,Z2639⟩,⟨Z3647,(R Z6970 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3882,Z7295,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4905 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1919 u109 109),(R (R Z5393 u109 109) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2843 117),Z6122,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z328,(R Z4238 u120 120),(R Z7640 u111 111),Z328⟩,⟨Z1181,(R Z5010 u15 15),Z1181,Z1181⟩,⟨Z2152,(R (R (R Z5499 u27 27) u91 91) u120 120),Z2152,Z2152⟩,⟨(R (R Z3050 u91 91) u124 124),Z6502,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R Z540 u91 91),Z4674,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1487,Z5128,Z1487,Z1487⟩,⟨(R u112 (R u110 Z2385 110) 112),Z5696,(R u112 (R u110 Z2385 110) 112),(R u112 (R u110 Z2385 110) 112)⟩,⟨Z3422,Z6782,Z3422,Z3422⟩⟩,⟨⟨(R u112 Z793 112),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1736,Z5263,Z1736,Z1736⟩,⟨Z2672,(R Z5808 u124 124),Z2672,Z2672⟩,⟨Z3710,(R Z7036 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4004 u78 78),(R Z7387 u64 64),(R u68 Z164 68)⟩,⟨(R u117 Z1062 117),(R Z4932 u15 15),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u110 Z1970 110),(R (R Z5419 u27 27) u91 91),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u57 Z2917 57),(R Z6222 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4338 u27 27) u91 91) u109 109),(R Z7677 u64 64),(R u68 Z365 68)⟩,⟨(R Z1231 u120 120),(R (R Z5044 u15 15) u124 124),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u110 Z2181 110),Z5531,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6610,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4741 u15 15) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 (R u30 Z1512 30) 32),(R Z5153 u120 120),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨(R u112 (R u110 Z2496 110) 112),Z5716,(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,⟨Z3488,Z6834,Z3488,Z3488⟩⟩,⟨⟨Z877,(R (R Z4845 u78 78) u120 120),Z877,Z877⟩,⟨Z1788,(R Z5300 u124 124),Z1788,Z1788⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z5859 u120 120),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3750,Z7070,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R Z7160 u111 111),(R u1 Z17 1)⟩,⟨Z940,(R Z4870 u78 78),Z940,Z940⟩,⟨(R u4 Z1831 4),Z5328,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2752 117),Z5994,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4084 u15 15),(R Z7443 u64 64),(R u65 Z212 65)⟩,⟨(R Z1127 u94 94),(R (R (R Z4960 u15 15) u27 27) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2030,(R (R (R Z5456 u27 27) u91 91) u109 109),Z2030,Z2030⟩,⟨(R u121 Z2944 121),Z6318,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4502 u124 124),(R (R Z7795 u64 64) u111 111),(R u65 Z424 65)⟩,⟨Z1317,(R (R Z5073 u27 27) u91 91),Z1317,Z1317⟩,⟨Z2235,(R Z5560 u109 109),Z2235,Z2235⟩,⟨(R u112 Z3293 112),Z6725,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z653,(R Z4767 u78 78),Z653,Z653⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z5204 u120 120),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2600,(R Z5758 u124 124),Z2600,Z2600⟩,⟨Z3589,Z6933,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3862,Z7246,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),(R Z4893 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1865,(R Z5370 u124 124),Z1865,Z1865⟩,⟨(R u117 Z2789 117),Z6074,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4166,(R Z7538 u64 64),(R Z279 u78 78)⟩,⟨Z1162,(R Z4978 u15 15),Z1162,Z1162⟩,⟨(R u57 Z2089 57),(R (R Z5479 u27 27) u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2981 121),Z6418,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z482,Z4600,Z7835,Z482⟩,⟨(R Z1418 u27 27),(R (R Z5097 u27 27) u91 91),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u112 Z2269 112),Z5661,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3375,(R Z6763 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z742,(R Z4798 u78 78),Z742,Z742⟩,⟨(R u65 Z1698 65),Z5226,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,(R Z5785 u120 120),Z2649,Z2649⟩,⟨Z3675,Z6980,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3886,Z7302,(R u4 Z146 4)⟩,⟨Z1023,(R Z4910 u15 15),Z1023,Z1023⟩,⟨Z1940,Z5403,Z1940,Z1940⟩,⟨(R u117 Z2847 117),Z6146,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z334,Z4275,Z7655,Z334⟩,⟨Z1189,(R Z5019 u15 15),Z1189,Z1189⟩,⟨Z2164,(R (R (R (R Z5503 u27 27) u91 91) u120 120) u124 124),Z2164,Z2164⟩,⟨Z3066,Z6514,Z3066,Z3066⟩⟩,⟨⟨Z546,(R Z4683 u124 124),Z546,Z546⟩,⟨(R Z1497 u94 94),(R Z5134 u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u110 (R (R Z2399 u78 78) u109 109) 110),Z5701,(R u110 (R (R Z2399 u78 78) u109 109) 110),(R u110 (R (R Z2399 u78 78) u109 109) 110)⟩,⟨Z3428,(R Z6790 u111 111),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z817 1),(R Z4817 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1749,(R Z5273 u120 120),Z1749,Z1749⟩,⟨Z2677,(R Z5814 u124 124),Z2677,Z2677⟩,⟨Z3722,Z7053,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4012 u78 78),Z7400,(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4937 u15 15) u27 27) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1984,(R (R (R Z5423 u27 27) u91 91) u109 109),Z1984,Z1984⟩,⟨(R u57 Z2926 57),Z6238,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4354 u27 27) u91 91) u120 120),(R (R Z7686 u64 64) u111 111),(R u68 Z372 68)⟩,⟨Z1235,(R (R Z5052 u15 15) u120 120),Z1235,Z1235⟩,⟨Z2191,(R Z5538 u120 120),Z2191,Z2191⟩,⟨(R u110 Z3196 110),Z6630,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4746 u15 15) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z5161 u120 120),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R u112 Z2500 112),(R Z5721 u120 120),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3495,Z6858,Z3495,Z3495⟩⟩,⟨⟨Z890,(R Z4849 u78 78),Z890,Z890⟩,⟨Z1796,Z5305,Z1796,Z1796⟩,⟨(R u53 Z2726 53),(R Z5864 u120 120),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3757,Z7076,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R Z7172 u64 64),(R u65 Z24 65)⟩,⟨Z950,(R Z4874 u78 78),Z950,Z950⟩,⟨(R u4 Z1837 4),(R Z5337 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2756 53),Z6010,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z225,(R Z4104 u15 15),(R Z7460 u64 64),Z225⟩,⟨Z1134,(R (R (R Z4964 u15 15) u27 27) u91 91),Z1134,Z1134⟩,⟨Z2042,(R (R Z5462 u27 27) u91 91),Z2042,Z2042⟩,⟨(R u57 Z2948 57),(R Z6338 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4529,Z7803,(R u65 Z431 65)⟩,⟨Z1334,(R Z5080 u109 109),Z1334,Z1334⟩,⟨Z2239,(R Z5565 u109 109),Z2239,Z2239⟩,⟨Z3321,Z6735,Z3321,Z3321⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z4780 u78 78) u120 120),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u32 Z1612 32),(R (R Z5211 u27 27) u91 91),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2607,(R Z5766 u109 109),Z2607,Z2607⟩,⟨Z3632,Z6940,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3873,Z7272,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),(R Z4897 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1885 53),(R Z5374 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2809 53),Z6094,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4194 u27 27) u91 91),Z7586,(R Z303 u15 15)⟩,⟨Z1169,(R Z4997 u15 15),Z1169,Z1169⟩,⟨(R u121 Z2119 121),(R (R (R (R Z5485 u27 27) u91 91) u109 109) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3001 57),(R Z6446 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4610 u124 124),(R (R Z7847 u64 64) u111 111),(R Z492 u78 78)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5101 u27 27) u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u112 Z2281 112),(R Z5677 u124 124),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3385,Z6770,Z3385,Z3385⟩⟩,⟨⟨(R Z753 u111 111),(R (R (R Z4803 u27 27) u78 78) u91 91),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1712,Z5233,Z1712,Z1712⟩,⟨Z2662,(R (R Z5792 u109 109) u120 120),Z2662,Z2662⟩,⟨Z3686,(R Z7008 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3982 u78 78),Z7332,(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),(R (R Z4917 u15 15) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1949 u46 46),(R Z5408 u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2871,(R Z6166 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u4 Z341 4),(R Z4303 u124 124),Z7662,(R u4 Z341 4)⟩,⟨(R u32 Z1197 32),(R Z5024 u15 15),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u110 Z2173 110),(R (R (R Z5507 u27 27) u91 91) u124 124),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R Z3075 u64 64),(R Z6530 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4699 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5139,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2418,(R Z5705 u124 124),Z2418,Z2418⟩,⟨Z3445,Z6807,Z3445,Z3445⟩⟩,⟨⟨Z833,(R (R Z4822 u78 78) u120 120),Z833,Z833⟩,⟨Z1761,Z5279,Z1761,Z1761⟩,⟨Z2683,(R (R Z5833 u109 109) u120 120),Z2683,Z2683⟩,⟨Z3729,Z7059,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4019 u78 78) u109 109),Z7423,(R u68 Z172 68)⟩,⟨Z1082,(R (R Z4944 u15 15) u109 109),Z1082,Z1082⟩,⟨Z2000,(R (R (R Z5428 u27 27) u91 91) u124 124),Z2000,Z2000⟩,⟨(R u121 Z2931 121),Z6262,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4362 u27 27) u91 91),Z7703,(R u68 Z379 68)⟩,⟨(R u121 Z1270 121),(R Z5056 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,Z5542,Z2198,Z2198⟩,⟨(R Z3232 u64 64),(R Z6650 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4750 u15 15) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1553,(R (R Z5168 u109 109) u120 120),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5729 u109 109) u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3503,(R (R Z6882 u64 64) u111 111),Z3503,Z3503⟩⟩,⟨⟨Z899,(R Z4854 u78 78),Z899,Z899⟩,⟨Z1805,(R Z5310 u124 124),Z1805,Z1805⟩,⟨(R u53 Z2735 53),(R (R Z5869 u120 120) u124 124),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3778,(R Z7081 u64 64),Z3778,Z3778⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30894 ok30894)
