import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s34695 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408183) (lf 140750239809598) (lf 90117)) (node (lf 125906229436579) (lf 918821191845249054) (lf 125906229436579) (lf 125906229436579)) (node (lf 7896134315035445444742) (lf 139653412798566) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870067985174806694) (lf 792721505414152214) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1006739467) (lf 3408231) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511141) (lf 126455380754476) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306960629901) (lf 1044959919260631078) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927727) (lf 1153022670011826202) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 113254932529159) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 963869282075836468) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734814781461) (lf 828750301762093068) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549813) (lf 936856485370658884) (lf 16980549813) (lf 16980549813))) (node (node (lf 837756402512576650) (lf 1144001175226662940) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8523341883) (lf 8855464088253328293964) (lf 8523341883) (lf 8523341883)) (node (lf 51132995575837) (lf 846773496498749454) (lf 51132995575837) (lf 51132995575837)) (node (lf 3383707) (lf 855780692532379696) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3178821) (lf 8560262142076933308496) (lf 1204363)) (node (lf 1035920284480454790) (lf 125354929586206) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13490512069) (lf 1022408384810631188) (lf 13490512069) (lf 13490512069)) (node (lf 1080992018976014504) (lf 846773497035620374) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 24740957921293) (lf 3408241) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189349391) (lf 927853678659469358) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644899552838074382) (lf 107764756799556) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419363561) (lf 972862188216320026) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 83418980840616371656237060) (lf 918836587491065914) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4228177943) (lf 131953475846196) (lf 4228177943) (lf 4228177943)) (node (lf 103367511432038939215052822) (lf 1153022669072302092) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2072701) (lf 118757993988184) (lf 2072701) (lf 2072701))) (node (node (lf 52228882882575) (lf 102260219002908) (lf 52228882882575) (lf 52228882882575)) (node (lf 140200551866527) (lf 9371909873022863589454) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332690051161) (lf 8117243013746342936596) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326223) (lf 990895284463304760) (lf 3326223) (lf 3326223)))) (node (node (node (lf 188423) (lf 3490125) (lf 188423) (lf 188423)) (node (lf 11879653543) (lf 7600869300864496861228) (lf 11879653543) (lf 11879653543)) (node (lf 13758980291) (lf 103364428587034) (lf 13758980291) (lf 13758980291)) (node (lf 1859787) (lf 1153025968278323222) (lf 1859787) (lf 1859787))) (node (node (lf 81604190059559036492267526) (lf 3391869) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7583703081) (lf 139646433132590) (lf 7583703081) (lf 7583703081)) (node (lf 62127843434573) (lf 124807723860036) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818464107210014896) (lf 1044926383753330726) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7895918115861830975622) (lf 125353251864660) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11585104751532957909034) (lf 12482936890) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332287348821) (lf 8117504218126684389388) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153060609204125884) (lf 7010555472807673069606) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 105014032031887) (lf 138546787287068) (lf 105014032031887) (lf 105014032031887)) (node (lf 13624729795) (lf 15301640276) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 8117315071340380995604) (lf 1859747) (lf 1859747)) (node (lf 3490077) (lf 990893079400251448) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1187975) (lf 3277145) (lf 1187975) (lf 1187975)) (node (lf 12550774955) (lf 113261241024556) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947084) (lf 127558583844968) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980517101) (lf 855771900465889306) (lf 16980517101) (lf 16980517101))) (node (node (lf 5435957261) (lf 1089564) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 9371783757939645825076) (lf 12148170915) (lf 12148170915)) (node (lf 132505178579089) (lf 720654015100207116) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007219) (lf 101165807943736) (lf 2007219) (lf 2007219))) (node (node (lf 12416393365) (lf 1144039658134208519) (lf 12416393365) (lf 12416393365)) (node (lf 846779546229620890) (lf 927853679062138956) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832787611) (lf 720660612304289806) (lf 14832787611) (lf 14832787611)) (node (lf 141304359002353) (lf 8117504232420335550502) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 11208532131) (lf 94568603549726) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 9372026971011221946454) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 8117423157731438084116) (lf 1892455) (lf 1892455)) (node (lf 3375405) (lf 990906279848018000) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548871) (lf 3359035) (lf 1153042464039993412) (lf 548871)) (node (lf 125906229502117) (lf 7896134291938117009438) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 124805308317708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243913) (lf 891800697216483350) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10403029131) (lf 3178857) (lf 10403029131) (lf 10403029131)) (node (lf 130304812916909) (lf 138550008840236) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854109071898132620) (lf 124807187660848) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194343) (lf 103364428546074) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403111059) (lf 131948911902727) (lf 10403111059) (lf 10403111059)) (node (lf 134702859460757) (lf 12080283700) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327403610133) (lf 936836692819181580) (lf 64327403610133) (lf 64327403610133)) (node (lf 8523800663) (lf 140750643003460) (lf 8523800663) (lf 8523800663))) (node (node (lf 51129237020685) (lf 1080958476085461020) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228243487) (lf 138552156323916) (lf 4228243487) (lf 4228243487)) (node (lf 16913244364) (lf 1153022669206519822) (lf 16913244364) (lf 16913244364)) (node (lf 3260681) (lf 1153030368069730352) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3293509) (lf 140751447769168) (lf 1597587)) (node (lf 1384489) (lf 138549069316126) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 1022435872601735188) (lf 14027399365) (lf 14027399365)) (node (lf 909411) (lf 846777895082197014) (lf 909411) (lf 909411))) (node (node (lf 81000834017446539126980612) (lf 3506545) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637770711055) (lf 13690830894) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858267791) (lf 124808529936464) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507191877809) (lf 1153042461221421082) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 810731505810817156) (lf 12483338298) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 466997) (lf 9372080995515052818484) (lf 466997) (lf 466997)) (node (lf 135804250415303) (lf 990895281510514700) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436586065690716) (lf 140752253616220) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10551960982613777399830) (lf 112155823800348) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139650796044446) (lf 125358150811726) (lf 139650796044446) (lf 139650796044446)) (node (lf 12986944728738600517712) (lf 693635712783958036) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277077) (lf 8117423177522647384120) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1237127) (lf 3490127) (lf 1237127) (lf 1237127)) (node (lf 12416524453) (lf 7600896322462261133356) (lf 12416524453) (lf 12416524453)) (node (lf 1695947) (lf 124806382223408) (lf 1695947) (lf 1695947)) (node (lf 1941613) (lf 7969930271034297679894) (lf 1941613) (lf 1941613))) (node (node (lf 113810124972175) (lf 3506557) (lf 113810124972175) (lf 113810124972175)) (node (lf 132503030833297) (lf 1144031961552699438) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750412305) (lf 1022435875957178438) (lf 53331750412305) (lf 53331750412305)) (node (lf 9445818463007429755056) (lf 855780696961564720) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1253401) (lf 139647037456468) (lf 1253401) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 117660227125306) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332287332377) (lf 990868890144440332) (lf 53332287332377) (lf 53332287332377)) (node (lf 69826438225983) (lf 8117396146029278461990) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 855771900802187406) (lf 131948912312348) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1613893) (lf 16107044948) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 846777894947979284) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490079) (lf 882809993186279486) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1187973) (lf 3318163) (lf 1187973) (lf 1187973)) (node (lf 837764100167843978) (lf 11543412780) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121510062301387) (lf 103365099675684) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906676941) (lf 990879889287249946) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456911) (lf 94566926155820) (lf 11879456911) (lf 11879456911)) (node (lf 837768498751226002) (lf 918833286473154612) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1080978823360118928) (lf 6789068428839538032652) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1859795) (lf 107764757299268) (lf 1859795) (lf 1859795))) (node (node (lf 14564139161) (lf 1144040758250029158) (lf 14564139161) (lf 14564139161)) (node (lf 139100906021037) (lf 9371873843126332932172) (lf 139100906021037) (lf 139100906021037)) (node (lf 14765670554) (lf 792721504877281294) (lf 14765670554) (lf 14765670554)) (node (lf 141304291885296) (lf 846777896827027504) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 12013854883) (lf 1080950779504082974) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 15301640288) (lf 1630279) (lf 1630279)) (node (lf 108203214782563297027211302) (lf 8117459186528457113620) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522861) (lf 118759873036376) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286739) (lf 3506491) (lf 8560226107782356140102) (lf 286739)) (node (lf 8412526040113556504708) (lf 1035914782559600670) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286983) (lf 1022425976460066828) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404901) (lf 87970997321750) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11476787339) (lf 3309929) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 963869282075574318) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232238784583) (lf 936845486160740400) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040911055) (lf 8117423161029972967450) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161240211) (lf 139647037456430) (lf 14161240211) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 8855401024664405458996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726246480931749908) (lf 140748226920460) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974935) (lf 108862389338182) (lf 974935) (lf 974935))) (node (node (lf 1302559) (lf 131948911902748) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 13825114190) (lf 4228341791) (lf 4228341791)) (node (lf 69825498701903) (lf 1153030365788028942) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195149) (lf 972874282844225584) (lf 3195149) (lf 3195149)))) (node (node (node (lf 172037) (lf 3227975) (lf 1153049062452035672) (lf 172037)) (node (lf 7046766631) (lf 927836086473179180) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 103364160151574) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133264657432618) (lf 855787293360242710) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 918813498284261508) (lf 3424627) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91277957943849737030778894) (lf 1080977167783411758) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1071971074416656582) (lf 127555966140515) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 141303419347153) (lf 990882088713158692) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 47830836387863) (lf 1080976068271767559) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825639449) (lf 8855355991966666555450) (lf 3825639449) (lf 3825639449)) (node (lf 135804116066455) (lf 7969849200743446724620) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719037) (lf 8560036937906308562980) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88521357615255) (lf 1135019264605519900) (lf 88521357615255) (lf 88521357615255)) (node (lf 21475344440) (lf 139651802185806) (lf 21475344440) (lf 21475344440)) (node (lf 1585320401323098192) (lf 103364831641620) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3227927) (lf 8117450199120411656248) (lf 3227927) (lf 3227927)))) (node (node (node (lf 204805) (lf 3375445) (lf 204805) (lf 204805)) (node (lf 15637881001) (lf 7896125292435443646508) (lf 15637881001) (lf 15637881001)) (node (lf 1679437) (lf 15235252384) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 972859989193064470) (lf 7584194605) (lf 7584194605))) (node (node (lf 927820697673220230) (lf 3408255) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 131953275011216) (lf 15435874350) (lf 131953275011216) (lf 131953275011216)) (node (lf 62128917192721) (lf 1044959922079203408) (lf 62128917192721) (lf 62128917192721)) (node (lf 974947) (lf 96767761432624) (lf 974947) (lf 974947))) (node (node (lf 3825410069) (lf 14362402902) (lf 3825410069) (lf 3825410069)) (node (lf 103916399648923) (lf 12483035194) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691792317210304249880) (lf 8117234003248553295886) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 14093884496544365527102) (lf 936852087726800934) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88521290481808) (lf 15301640220) (lf 88521290481808) (lf 88521290481808)) (node (lf 97926681079912863791333380) (lf 1144052852273938516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644037) (lf 1153022669609173012) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227941) (lf 1044939579771912254) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1253521) (lf 3473761) (lf 1253521) (lf 1253521)) (node (lf 11068532859376786292772) (lf 117659287601196) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121510062301381) (lf 1022438072698765348) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906480301) (lf 8117315074638915878938) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940557) (lf 1080958476085460999) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447603) (lf 9371864822732938641460) (lf 103916265447603) (lf 103916265447603)) (node (lf 5839167571) (lf 8117243009348296425484) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 12617777246) (lf 2007157) (lf 2007157))) (node (node (lf 10404098780955983101962) (lf 16107233392) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 138551150198964) (lf 1135019264605585484) (lf 138551150198964) (lf 138551150198964)) (node (lf 1810525) (lf 882793497424855054) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 891816092124102704) (lf 3195139) (lf 3195139))) (node (node (lf 55528894341157) (lf 7527082316872943042590) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821732469624815622) (lf 16912449632) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805324288167) (lf 1153040261795479572) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457327) (lf 140752253845596) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 990900775981645894) (lf 1335429)) (node (lf 6912598055) (lf 117658348077086) (lf 6912598055) (lf 6912598055)) (node (lf 7047028805) (lf 1022421578547707918) (lf 7047028805) (lf 7047028805)) (node (lf 1080992019110461608) (lf 7010510428015306260502) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7453250302387237781643) (lf 3457387) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 102260219002926) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232104501263) (lf 1022421581366280248) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129454063665) (lf 7969930273233320935450) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46732801187861) (lf 1080962875676033076) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228325415) (lf 1080962874132398132) (lf 4228325415) (lf 4228325415)) (node (lf 48934106488855) (lf 1153018271025725452) (lf 48934106488855) (lf 48934106488855)) (node (lf 139654554501334) (lf 114359947477072) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 34636696870927) (lf 1026919677798285340) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228243487) (lf 8486466157483194499150) (lf 4228243487) (lf 4228243487)) (node (lf 52232641437727) (lf 990869989656068110) (lf 52232641437727) (lf 52232641437727)) (node (lf 3211535) (lf 140749300285488) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1220741) (lf 3375437) (lf 1220741) (lf 1220741)) (node (lf 3825606697) (lf 11543101484) (lf 3825606697) (lf 3825606697)) (node (lf 5167996995) (lf 1022435872735952918) (lf 5167996995) (lf 5167996995)) (node (lf 1941675) (lf 103364160110614) (lf 1941675) (lf 1941675))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 3288719401) (lf 125351037141038) (lf 3288719401) (lf 3288719401)) (node (lf 1071971074416623758) (lf 1022425980218163268) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 141303419314353) (lf 855775199403425830) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 118207768879251) (lf 13825515598) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716906541208) (lf 927843784262795322) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076770979996205891734) (lf 8117450174931155845132) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664395965) (lf 855787294299766820) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 105014166282391) (lf 1144027563506122780) (lf 105014166282391) (lf 105014166282391)) (node (lf 4765294659) (lf 1144031961552699476) (lf 4765294659) (lf 4765294659)) (node (lf 811043) (lf 990879888884596756) (lf 811043) (lf 811043)) (node (lf 3162395) (lf 936849883871707192) (lf 3162395) (lf 3162395)))) (node (node (node (lf 335897) (lf 3424599) (lf 335897) (lf 335897)) (node (lf 3959791659) (lf 9298077842039919706156) (lf 3959791659) (lf 3959791659)) (node (lf 44535388872717) (lf 124808529707088) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 140747555454998) (lf 8389501005) (lf 8389501005))) (node (node (lf 1140973581) (lf 3539327) (lf 1140973581) (lf 1140973581)) (node (lf 434227) (lf 16912449582) (lf 434227) (lf 434227)) (node (lf 114912858316945) (lf 124809066037336) (lf 114912858316945) (lf 114912858316945)) (node (lf 111830139851395718072385586) (lf 882806692772347960) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780631) (lf 1106016) (lf 10805780631) (lf 10805780631)) (node (lf 105015911211163) (lf 131953878499386) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311374549144) (lf 7969669057857863204878) (lf 119311374549144) (lf 119311374549144)) (node (lf 140754603131118) (lf 140750106181670) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 10805772432) (lf 17046683676) (lf 10805772432) (lf 10805772432)) (node (lf 125907571876035) (lf 125358687682646) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074085041039229124) (lf 103364025892884) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162407) (lf 107764756758596) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646745) (lf 3424613) (lf 1646745) (lf 1646745)) (node (lf 97318390292621) (lf 11543511084) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301325) (lf 124807187578918) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211023) (lf 846777895350632474) (lf 7584211023) (lf 7584211023))) (node (node (lf 1204243) (lf 1135001672419213319) (lf 1204243) (lf 1204243)) (node (lf 103915996995733) (lf 8855364995867386429492) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430134419) (lf 8117261023746805940236) (lf 14430134419) (lf 14430134419)) (node (lf 7852564565) (lf 972881983854805054) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671579275) (lf 86867055984668) (lf 10671579275) (lf 10671579275)) (node (lf 1564735) (lf 9298122895628379537484) (lf 1564735) (lf 1564735)) (node (lf 68725987057741) (lf 990879888481943566) (lf 68725987057741) (lf 68725987057741)) (node (lf 3449251) (lf 103365904941104) (lf 3449251) (lf 3449251))) (node (node (lf 88255274414894044026257412) (lf 102265185058846) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 118211393151171) (lf 138553766936676) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805189808295) (lf 720660612841160726) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309873) (lf 972881979425620030) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 1153030369411907652) (lf 90119)) (node (lf 99517413531813) (lf 112160789856286) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486430125394151096454) (lf 138554572243056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 828750302433181718) (lf 1908841) (lf 1908841))) (node (node (lf 1812045835) (lf 3424615) (lf 1812045835) (lf 1812045835)) (node (lf 97318390243469) (lf 131952938975276) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 140752723427366) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735119) (lf 936852086921494554) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403094675) (lf 8926167086) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025317) (lf 1026919677798547508) (lf 134702591025317) (lf 134702591025317)) (node (lf 51133264076869) (lf 103364831576076) (lf 51133264076869) (lf 51133264076869)) (node (lf 16443547829) (lf 990899680899203140) (lf 16443547829) (lf 16443547829))) (node (node (lf 15944730714125) (lf 810742494416699420) (lf 15944730714125) (lf 15944730714125)) (node (lf 516143) (lf 125358016593996) (lf 516143) (lf 516143)) (node (lf 68725718556701) (lf 7010555459613533536270) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178761) (lf 1153025970023153712) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3195205) (lf 1153040265822011472) (lf 1335435)) (node (lf 1035920284480454790) (lf 126454441230366) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399367) (lf 103364025933844) (lf 14027399367) (lf 14027399367)) (node (lf 909421) (lf 7674638250666331865110) (lf 909421) (lf 909421))) (node (node (lf 42334217805837) (lf 3441009) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637904994343) (lf 963882476215304238) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858300615) (lf 124807724630084) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192074449) (lf 1153040262198132762) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 99516071190675) (lf 1080966174076698682) (lf 99516071190675) (lf 99516071190675)) (node (lf 11437512784544570687526) (lf 9372026952319524274228) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 103367511432038389123694614) (lf 855787292689154060) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14020088513050675347548) (lf 140751985180760) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 52231030431767) (lf 12482723868) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819316894) (lf 13825212494) (lf 12819316894) (lf 12819316894)) (node (lf 53332690051153) (lf 720660612706942996) (lf 53332690051153) (lf 53332690051153)) (node (lf 3178773) (lf 103366441812024) (lf 3178773) (lf 3178773)))) (node (node (node (lf 319495) (lf 3539277) (lf 319495) (lf 319495)) (node (lf 12416524455) (lf 810742496564248620) (lf 12416524455) (lf 12416524455)) (node (lf 1679563) (lf 1022424877887946778) (lf 1679563) (lf 1679563)) (node (lf 1859755) (lf 882787996645490710) (lf 1859755) (lf 1859755))) (node (node (lf 81605370651179753903570950) (lf 3416479) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 7583703057) (lf 1080981565829988398) (lf 7583703057) (lf 7583703057)) (node (lf 44535523155985) (lf 1044959921273897028) (lf 44535523155985) (lf 44535523155985)) (node (lf 8892402629997261095088) (lf 140748629737510) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 963853893275631750) (lf 131950321729620) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11585104751532957909018) (lf 1135009369000935482) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332287348809) (lf 1153035863212032012) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153060608667254972) (lf 1153018272770555942) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 105014031999119) (lf 139646433132572) (lf 105014031999119) (lf 105014031999119)) (node (lf 14161600707) (lf 1144039658134208596) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 846773496901402644) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 1153042463234687032) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1253511) (lf 3293529) (lf 1253511) (lf 1253511)) (node (lf 11611234443) (lf 9371873825534146887724) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 17181728928) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177933) (lf 882793498230161434) (lf 16175177933) (lf 16175177933))) (node (node (lf 5436219409) (lf 1105948) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 7600977391653600460852) (lf 12148170899) (lf 12148170899)) (node (lf 1080978823360118984) (lf 8117206980551277395980) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2023651) (lf 1044936279357980728) (lf 2023651) (lf 2023651))) (node (node (lf 14563877013) (lf 15435874309) (lf 14563877013) (lf 14563877013)) (node (lf 855786745484361882) (lf 7896134317226884448332) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832722075) (lf 7969687072256372719630) (lf 14832722075) (lf 14832722075)) (node (lf 141304291885296) (lf 1153035864956862502) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 11476967587) (lf 9297933719155262193694) (lf 11476967587) (lf 11476967587)) (node (lf 1026930679425286276) (lf 138552827412566) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273252903) (lf 855765299369590804) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391789) (lf 1044949475376562256) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 155659) (lf 3391803) (lf 140750642462788) (lf 155659)) (node (lf 6641602578041397330052) (lf 927828391100006430) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 103363489062924) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 936836693490270230) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11476770955) (lf 3211625) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577741) (lf 139649520484396) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 103365905178672) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114734831) (lf 140750106083354) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013723795) (lf 1089582) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 1135006070466052148) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 51132995510293) (lf 972865489838211084) (lf 51132995510293) (lf 51132995510293)) (node (lf 1040503) (lf 936857584882286662) (lf 1040503) (lf 1040503))) (node (node (lf 1279072873654468628) (lf 11543085084) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8523341871) (lf 139651667968076) (lf 8523341871) (lf 8523341871)) (node (lf 53332690001999) (lf 140750105985038) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293449) (lf 7969930285327948841008) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3342661) (lf 1153049061915164752) (lf 1597603)) (node (lf 2751782949) (lf 139648580960286) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 1044959918052671508) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 7010591492808599076886) (lf 909355) (lf 909355))) (node (node (lf 112711552835723) (lf 3539313) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943850287122169894) (lf 1144026463994478638) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967695) (lf 118759873077336) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419347177) (lf 140747823890458) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 98966046916740) (lf 12482723847) (lf 98966046916740) (lf 98966046916740)) (node (lf 466985) (lf 7600977394952135344186) (lf 466985) (lf 466985)) (node (lf 119311441649815) (lf 103363489021964) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050675347548) (lf 17181179998) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551960982613777399822) (lf 112156629106716) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17047216286) (lf 126457662455886) (lf 17047216286) (lf 17047216286)) (node (lf 12986944728738600517712) (lf 1153006176934510612) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326229) (lf 855785090578890808) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1368199) (lf 3178833) (lf 1368199) (lf 1368199)) (node (lf 15637749925) (lf 7896044227642150830124) (lf 15637749925) (lf 15637749925)) (node (lf 13893197963) (lf 101165807984696) (lf 13893197963) (lf 13893197963)) (node (lf 7584194661) (lf 8117504223624242528278) (lf 7584194661) (lf 7584194661))) (node (node (lf 113810124955787) (lf 3539325) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318323159184) (lf 131948912312366) (lf 97318323159184) (lf 97318323159184)) (node (lf 62127843418185) (lf 124807858077766) (lf 62127843418185) (lf 62127843418185)) (node (lf 974965) (lf 936845490254381104) (lf 974965) (lf 974965))) (node (node (lf 1677910037) (lf 1035945571099918422) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559987) (lf 9298122885732774887482) (lf 105016045559987) (lf 105016045559987)) (node (lf 103971162662587912732344344) (lf 1153042460281896972) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14093884496544902529118) (lf 8560118003799113007142) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 855771900802154638) (lf 786460) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 55530505183301) (lf 1144046255204073556) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076771388835266596) (lf 7231952420594004721684) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522847) (lf 936853188714823742) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1253509) (lf 3375457) (lf 1253509) (lf 1253509)) (node (lf 1417261) (lf 1144008871808499756) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 124807187562532) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 87971265757210) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940559) (lf 963864887317676076) (lf 14026940559) (lf 14026940559)) (node (lf 1482805) (lf 8855355988668131672116) (lf 1482805) (lf 1482805)) (node (lf 1080978823360086160) (lf 666609716973174796) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1859763) (lf 114361827065936) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 16107044869) (lf 1269787) (lf 1269787)) (node (lf 139100905971885) (lf 963882476215369804) (lf 139100905971885) (lf 139100905971885)) (node (lf 14765605018) (lf 828750301896310798) (lf 14765605018) (lf 14765605018)) (node (lf 17249059056) (lf 1153022671488221232) (lf 17249059056) (lf 17249059056))) (node (node (lf 12013887651) (lf 10603577374) (lf 12013887651) (lf 12013887651)) (node (lf 56630687948871) (lf 1144039658134208608) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777095) (lf 8117504222524730900500) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359023) (lf 1044953873423073368) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 548899) (lf 3522875) (lf 1153035867104346182) (lf 548899)) (node (lf 8412526040113757855876) (lf 10603888670) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047028807) (lf 1044959917515800588) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404841) (lf 140748227002390) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624270987) (lf 3342697) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884109) (lf 12080021550) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523106831) (lf 140752723509296) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718415) (lf 855768597904474138) (lf 17114718415) (lf 17114718415))) (node (node (lf 7748434236364146507923) (lf 98964972666932) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 117659824472116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 8117315066942334484492) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 140750777221190) (lf 17114783975) (lf 17114783975))) (node (node (lf 17044242358287) (lf 376860) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341883) (lf 1144027563506171982) (lf 8523341883) (lf 8523341883)) (node (lf 53332689936415) (lf 8117504219226196017166) (lf 53332689936415) (lf 53332689936415)) (node (lf 3244301) (lf 1153040263674527792) (lf 3244301) (lf 3244301)))) (node (node (node (lf 303109) (lf 3260743) (lf 140753058463838) (lf 303109)) (node (lf 3288670245) (lf 94563637510188) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 1022421579084578838) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 936852086653059094) (lf 1958125) (lf 1958125))) (node (node (lf 7527046280383705464964) (lf 3506547) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 13825065006) (lf 1450033) (lf 1450033)) (node (lf 936862535504150670) (lf 127558584074344) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 141303419347121) (lf 140748495519780) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 47830836371475) (lf 13690830853) (lf 47830836371475) (lf 47830836371475)) (node (lf 101716906541208) (lf 112162668904506) (lf 101716906541208) (lf 101716906541208)) (node (lf 1108004270019068102) (lf 8117423153333391573004) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 141304224653533) (lf 6789194542823244169252) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88521357615247) (lf 113256140750876) (lf 88521357615247) (lf 88521357615247)) (node (lf 21475344432) (lf 1080981565829988436) (lf 21475344432) (lf 21475344432)) (node (lf 827491) (lf 855771900063236116) (lf 827491) (lf 827491)) (node (lf 3277079) (lf 1153029269094957112) (lf 3277079) (lf 3277079)))) (node (node (node (lf 204817) (lf 3424597) (lf 204817) (lf 204817)) (node (lf 8560118009301034123428) (lf 918828888426643500) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535388921869) (lf 124807321747518) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389501029) (lf 1153040261929697302) (lf 8389501029) (lf 8389501029))) (node (node (lf 927828394321764486) (lf 3441023) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 131953274978448) (lf 16107044910) (lf 131953274978448) (lf 131953274978448)) (node (lf 101553310987325458780586000) (lf 140751447810128) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974931) (lf 140749300826160) (lf 974931) (lf 974931))) (node (node (lf 5972893717) (lf 1135024762902249558) (lf 5972893717) (lf 5972893717)) (node (lf 103916399583387) (lf 1144016568389992506) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564376776) (lf 720658413281001486) (lf 14564376776) (lf 14564376776)) (node (lf 115457101795695841518534718) (lf 972880884745830438) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805821592) (lf 15435874332) (lf 10805821592) (lf 10805821592)) (node (lf 97926681115941660810297348) (lf 14362083414) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 134705812644005) (lf 936852086518841364) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260709) (lf 140750240579646) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384593) (lf 3490145) (lf 1384593) (lf 1384593)) (node (lf 11068532859376786292748) (lf 9298122878036193493036) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 130306155323589) (lf 1044959919126413348) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 846773497304055834) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 11543814188) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740197) (lf 927840484922605620) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839151123) (lf 675616916227932172) (lf 5839151123) (lf 5839151123)) (node (lf 8389566565) (lf 127555966599272) (lf 8389566565) (lf 8389566565))) (node (node (lf 102815008776339) (lf 1144046255204073479) (lf 102815008776339) (lf 102815008776339)) (node (lf 138551150198956) (lf 1144026463994544204) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332555767885) (lf 891800696679612430) (lf 53332555767885) (lf 53332555767885)) (node (lf 3293443) (lf 936852088397889584) (lf 3293443) (lf 3293443))) (node (node (lf 88253503491431971867082756) (lf 98966650126366) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768226848774) (lf 17046683744) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608413863) (lf 990873288190951444) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506479) (lf 17181409374) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 140750776680518) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 9371909846634584522782) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973352521) (lf 1022424877082640398) (lf 5973352521) (lf 5973352521)) (node (lf 8855486620552901755048) (lf 8117315072439892623382) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1155085) (lf 3506539) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 963872580610506798) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929465414) (lf 1022424879901212728) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488510992464) (lf 8117504225823265783834) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 83417800140907063963435012) (lf 12080685108) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228325399) (lf 12080382004) (lf 4228325399) (lf 4228325399)) (node (lf 52232641372183) (lf 846777894411108364) (lf 52232641372183) (lf 52232641372183)) (node (lf 1024123) (lf 1044949473497514064) (lf 1024123) (lf 1024123))) (node (node (lf 52228882915343) (lf 1035926877187244060) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341871) (lf 8855401038958056620110) (lf 8523341871) (lf 8523341871)) (node (lf 69825364418591) (lf 140747018584078) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244303) (lf 855787295641944120) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1351813) (lf 3391821) (lf 1351813) (lf 1351813)) (node (lf 7046832169) (lf 1135001672419229740) (lf 7046832169) (lf 7046832169)) (node (lf 5302214723) (lf 124804636852246) (lf 5302214723) (lf 5302214723)) (node (lf 1958115) (lf 1044938477710147606) (lf 1958115) (lf 1958115))) (node (node (lf 25840603766799) (lf 3187075) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719377) (lf 131948912214062) (lf 3288719377) (lf 3288719377)) (node (lf 1071970524325265550) (lf 1022431477776384068) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132506789224625) (lf 972868789715271718) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118208171548823) (lf 13825531982) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416516248) (lf 8855364999165921312826) (lf 12416516248) (lf 12416516248)) (node (lf 1108004270018969750) (lf 1153029266142167052) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 139104127525053) (lf 140750106165284) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 105014166282383) (lf 117653516222492) (lf 105014166282383) (lf 105014166282383)) (node (lf 13356277955) (lf 786516) (lf 13356277955) (lf 13356277955)) (node (lf 1876195) (lf 87970863104020) (lf 1876195) (lf 1876195)) (node (lf 3244315) (lf 1153035866164822072) (lf 3244315) (lf 3244315)))) (node (node (node (lf 598041) (lf 3539287) (lf 598041) (lf 598041)) (node (lf 3959808043) (lf 7896134299634698403884) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140365) (lf 124809066578008) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389500973) (lf 792721505682587674) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288473615) (lf 98959536390151) (lf 3288473615) (lf 3288473615)) (node (lf 3959857203) (lf 17046683694) (lf 3959857203) (lf 3959857203)) (node (lf 132505178595529) (lf 1044959922616074328) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023669) (lf 936849888300892216) (lf 2023669) (lf 2023669))) (node (node (lf 12416393367) (lf 1080989262411497479) (lf 12416393367) (lf 12416393367)) (node (lf 855787295844221098) (lf 9372026955618059157562) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 119311374549144) (lf 8117243010447808053262) (lf 119311374549144) (lf 119311374549144)) (node (lf 140754603131070) (lf 8117423167627042734118) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 1335331) (lf 1144052852273938460) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 126458199326806) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229092) (lf 140750106034196) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211559) (lf 140750643232836) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1646761) (lf 3457381) (lf 1646761) (lf 1646761)) (node (lf 103915460059301) (lf 8855464070661142249516) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323533) (lf 1022421580158320678) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584210991) (lf 7674674281662374150170) (lf 7584210991) (lf 7584210991))) (node (node (lf 1543675923) (lf 98965106622510) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 113261777895476) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728707) (lf 693631314737446924) (lf 1728707) (lf 1728707)) (node (lf 7852564533) (lf 990896382364319806) (lf 7852564533) (lf 7852564533))) (node (node (lf 12550660251) (lf 86867861291036) (lf 12550660251) (lf 12550660251)) (node (lf 516155) (lf 9371909871923351961676) (lf 516155) (lf 516155)) (node (lf 53332555702301) (lf 87970460450830) (lf 53332555702301) (lf 53332555702301)) (node (lf 3482023) (lf 1044938479454978096) (lf 3482023) (lf 3482023))) (node (node (lf 88255274414894044227608580) (lf 9371783745845017919518) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127007486173379) (lf 139653278580836) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870068535266394310) (lf 7969687076654419230742) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424565) (lf 1153040264614051902) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155655) (lf 3473719) (lf 1153035866970128452) (lf 155655)) (node (lf 125905692598437) (lf 9298077834343338311710) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466154191170060422) (lf 139654083887216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243941) (lf 103364831658006) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812062219) (lf 3457383) (lf 1812062219) (lf 1812062219)) (node (lf 130304007577765) (lf 9298239971626505338924) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 1022418282294476848) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735087) (lf 972880883940524058) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013707411) (lf 117656804573230) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 1035926877187506228) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133264076821) (lf 855771899526365196) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023543) (lf 107762877710404) (lf 2023543) (lf 2023543))) (node (node (lf 51129237069845) (lf 94563637493788) (lf 51129237069845) (lf 51129237069845)) (node (lf 516127) (lf 126457528238156) (lf 516127) (lf 516127)) (node (lf 68725718491165) (lf 1153018271159943182) (lf 68725718491165) (lf 68725718491165)) (node (lf 3211529) (lf 1153029268558086192) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3227973) (lf 990906273539784784) (lf 1597579)) (node (lf 126455112851590) (lf 131951999451166) (lf 126455112851590) (lf 126455112851590)) (node (lf 14564270279) (lf 124807187431444) (lf 14564270279) (lf 14564270279)) (node (lf 893027) (lf 792716004097916950) (lf 893027) (lf 893027))) (node (node (lf 80999653353768227677749252) (lf 3457393) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941189316623) (lf 112156629106734) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300559) (lf 108864268427334) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303419363537) (lf 990876586725834778) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 810731505810817156) (lf 1080966172666970119) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512784544167936022) (lf 138550545711156) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 119311441748167) (lf 936852085981970444) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711436586065756268) (lf 120957017243740) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 52231030431759) (lf 1144016568389681180) (lf 52231030431759) (lf 52231030431759)) (node (lf 17047216314) (lf 1135020364117311566) (lf 17047216314) (lf 17047216314)) (node (lf 53332690018385) (lf 6789095454835348815892) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195157) (lf 1044938479991849016) (lf 3195157) (lf 3195157)))) (node (node (node (lf 581639) (lf 3408207) (lf 581639) (lf 581639)) (node (lf 15637749927) (lf 98967589650476) (lf 15637749927) (lf 15637749927)) (node (lf 13758980235) (lf 124805576917028) (lf 13758980235) (lf 13758980235)) (node (lf 1663147) (lf 891795195900248086) (lf 1663147) (lf 1663147))) (node (node (lf 81605370723237347941498886) (lf 3441021) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91882494582086001678942224) (lf 14362001454) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53331750412361) (lf 140752723673156) (lf 53331750412361) (lf 53331750412361)) (node (lf 9445818464107209818288) (lf 828759099197292592) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 963857191877664902) (lf 1089620) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11585104751532957843482) (lf 1144016568389894202) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332287348761) (lf 8117540246923703418892) (lf 53332287348761) (lf 53332287348761)) (node (lf 1139544861982818492) (lf 846777896155938854) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 720663361889681550) (lf 14362001436) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 14161633475) (lf 15435874388) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 8117360107336654782484) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359007) (lf 140749837156408) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1384583) (lf 3342681) (lf 1384583) (lf 1384583)) (node (lf 12550758563) (lf 963864884029325356) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114897932) (lf 1022408385884373028) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175177901) (lf 936836693758705690) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731956877) (lf 837764097616855084) (lf 9731956877) (lf 9731956877)) (node (lf 12550824099) (lf 918833285667848244) (lf 12550824099) (lf 12550824099)) (node (lf 941365585509941392) (lf 720657313635139596) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023635) (lf 140749837697080) (lf 2023635) (lf 2023635))) (node (node (lf 12416458905) (lf 15436128358) (lf 12416458905) (lf 12416458905)) (node (lf 103916399665325) (lf 927853679867445324) (lf 103916399665325) (lf 103916399665325)) (node (lf 14161633435) (lf 8117261024846317568014) (lf 14161633435) (lf 14161633435)) (node (lf 141304291885296) (lf 1153040263003439142) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 12013838499) (lf 837756396002197534) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878448541828) (lf 139652339056726) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563847118798918) (lf 1153025968144105492) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440941) (lf 140751448539216) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 286731) (lf 3440955) (lf 7969930297422576746566) (lf 286731)) (node (lf 8412490009117514285188) (lf 113260301500446) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899528773) (lf 124807187365900) (lf 4899528773) (lf 4899528773)) (node (lf 13282128667113555558440) (lf 972865490509299734) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624254603) (lf 3228009) (lf 13624254603) (lf 13624254603)) (node (lf 103915460010125) (lf 837768490630152238) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898083468) (lf 1022421580829409328) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194319) (lf 7674701303260138422298) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161207443) (lf 1105966) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 1144013269855010868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632900) (lf 990879888347725836) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798679) (lf 972886381901316166) (lf 7986798679) (lf 7986798679))) (node (node (lf 1279072873654468620) (lf 1135001672419213340) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8523341855) (lf 9372081008709192351820) (lf 8523341855) (lf 8523341855)) (node (lf 69825498701911) (lf 855762000834707470) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326217) (lf 1153035865627951152) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 990910671586295896) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 810742494416715820) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 140752723279892) (lf 15638012101) (lf 15638012101)) (node (lf 811051) (lf 8117396137233185439766) (lf 811051) (lf 811051))) (node (node (lf 112711552868493) (lf 3359091) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943850287122169870) (lf 963883575726948398) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 113813078204559) (lf 120958896332892) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057856721) (lf 828752502127525924) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 98966248267908) (lf 12483354682) (lf 98966248267908) (lf 98966248267908)) (node (lf 466969) (lf 7896125300132025040954) (lf 466969) (lf 466969)) (node (lf 135804250415255) (lf 140750105968652) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436585663037532) (lf 140753058922600) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10551960982613777367054) (lf 1080976068271767580) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4228325425) (lf 131955220676686) (lf 4228325425) (lf 4228325425)) (node (lf 1585320401457348696) (lf 792721505279934484) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162391) (lf 1153025970560024632) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1630343) (lf 3211601) (lf 1630343) (lf 1630343)) (node (lf 12416589993) (lf 102266124582956) (lf 12416589993) (lf 12416589993)) (node (lf 1663171) (lf 124806919094328) (lf 1663171) (lf 1663171)) (node (lf 8389533805) (lf 936831192174034966) (lf 8389533805) (lf 8389533805))) (node (node (lf 711647915559436422) (lf 3359103) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 131953275011240) (lf 786478) (lf 131953275011240) (lf 131953275011240)) (node (lf 62128917192781) (lf 1044959921408114758) (lf 62128917192781) (lf 62128917192781)) (node (lf 958563) (lf 972874287273410608) (lf 958563) (lf 958563))) (node (node (lf 3825410071) (lf 1080981565829988359) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559979) (lf 9371909862027747311674) (lf 105016045559979) (lf 105016045559979)) (node (lf 12691760790363645214744) (lf 140746884366348) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14093884496544902529086) (lf 1153022670817132582) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 855771350710796430) (lf 138546787385372) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 55531042086981) (lf 16912449620) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132933) (lf 7969822183543728963604) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178789) (lf 972881985733853246) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1384581) (lf 3408225) (lf 1384581) (lf 1384581)) (node (lf 26941055131661) (lf 8486466138791496826924) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 1022424878559035428) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484301) (lf 140748227035162) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805715085) (lf 1026915281966759980) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 112162266251316) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080978823225868432) (lf 1153002877862707212) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1728691) (lf 118759873577048) (lf 1728691) (lf 1728691))) (node (node (lf 32437673631771) (lf 16107217008) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916332548268) (lf 112156629172300) (lf 103916332548268) (lf 103916332548268)) (node (lf 120960373571738) (lf 103364831592462) (lf 120960373571738) (lf 120960373571738)) (node (lf 17249042672) (lf 855787295105073200) (lf 17249042672) (lf 17249042672))) (node (node (lf 8338730055520019054755) (lf 1134993975837835294) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 15435874400) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777063) (lf 1153035863748902932) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408175) (lf 140751985410136) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 8560262136579375169606) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1134993975838146590) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 124805308334094) (lf 5436416069) (lf 5436416069)) (node (lf 132506789388489) (lf 738672808569372694) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476885643) (lf 3359083) (lf 11476885643) (lf 11476885643)) (node (lf 6936768500368374268044) (lf 1144013269854748718) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232238784527) (lf 103366441852984) (lf 52232238784527) (lf 52232238784527)) (node (lf 1144046262788341966) (lf 1153025968546758682) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1220629) (lf 98961684070407) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 9298122882434240004148) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232775721031) (lf 846773496364531724) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783959) (lf 972891879459455056) (lf 17114783959) (lf 17114783959))) (node (node (lf 34636696870935) (lf 98961684070428) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638576082975) (lf 963883576398102606) (lf 34638576082975) (lf 34638576082975)) (node (lf 69825498701855) (lf 1153035863346249742) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260685) (lf 990888681353740336) (lf 3260685) (lf 3260685)))) (node (node (node (lf 565253) (lf 3293511) (lf 565253) (lf 565253)) (node (lf 3825541157) (lf 963864884029014060) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 1022424877619511318) (lf 1663051) (lf 1663051)) (node (lf 1941731) (lf 972880883672088598) (lf 1941731) (lf 1941731))) (node (node (lf 918828891447050372) (lf 3539315) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288719405) (lf 1144027563506122798) (lf 3288719405) (lf 3288719405)) (node (lf 8781587041621250719886) (lf 17181728956) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507057660081) (lf 828753601639153702) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5838725143) (lf 13690830855) (lf 5838725143) (lf 5838725143)) (node (lf 12416614568) (lf 9371864826031473524794) (lf 12416614568) (lf 12416614568)) (node (lf 972895731106496662) (lf 855760901323079692) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141304224653501) (lf 846773497975144484) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 105014166282395) (lf 1080977167783411740) (lf 105014166282395) (lf 105014166282395)) (node (lf 21475295280) (lf 14362001492) (lf 21475295280) (lf 21475295280)) (node (lf 843875) (lf 936836693356052500) (lf 843875) (lf 843875)) (node (lf 3293463) (lf 7969930289725995352120) (lf 3293463) (lf 3293463)))) (node (node (node (lf 335889) (lf 3490133) (lf 335889) (lf 335889)) (node (lf 1400875) (lf 8855355984270085161004) (lf 1400875) (lf 1400875)) (node (lf 51132458688525) (lf 124807724400708) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315693645) (lf 990874387702579222) (lf 7315693645) (lf 7315693645))) (node (node (lf 927828394254614662) (lf 3473791) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1080961228892078224) (lf 1135039055815114798) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 101553901283135817486237712) (lf 140752723771472) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974899) (lf 103366442352696) (lf 974899) (lf 974899))) (node (node (lf 5973155865) (lf 1144031962157006934) (lf 5973155865) (lf 5973155865)) (node (lf 105015911276715) (lf 125356808634426) (lf 105015911276715) (lf 105015911276715)) (node (lf 119311374549144) (lf 6124994650483552600078) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304358953151) (lf 103365233852454) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10805821584) (lf 16107044892) (lf 10805821584) (lf 10805821584)) (node (lf 97926681115943860034904068) (lf 1135024762163822678) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108474179749) (lf 972880883537870868) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309861) (lf 936856487249707076) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646737) (lf 3514795) (lf 1646737) (lf 1646737)) (node (lf 97318390292645) (lf 9371909854331165917228) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 140752723410980) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211047) (lf 8117360110635189665818) (lf 7584211047) (lf 7584211047))) (node (node (lf 14027071633) (lf 1135001672419213317) (lf 14027071633) (lf 14027071633)) (node (lf 101716973740181) (lf 7896134304032744914996) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761491) (lf 720660612170072076) (lf 1761491) (lf 1761491)) (node (lf 8389566549) (lf 17181409440) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671579283) (lf 16912523388) (lf 10671579283) (lf 10671579283)) (node (lf 1135011022429913260) (lf 8855401037858544992332) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 68725987057749) (lf 936836692953399310) (lf 68725987057749) (lf 68725987057749)) (node (lf 3326211) (lf 972880885416919088) (lf 3326211) (lf 3326211))) (node (node (lf 88255274378863047984037892) (lf 7600896314765679738910) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768159698950) (lf 1144052852273938528) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 1153042460818767892) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178801) (lf 140753059151976) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 8117540284307098763344) (lf 1204359)) (node (lf 127004935774371) (lf 10603986974) (lf 127004935774371) (lf 127004935774371)) (node (lf 7047094345) (lf 1022425976594284558) (lf 7047094345) (lf 7047094345)) (node (lf 1049465172316979368) (lf 747680007824130070) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 15944059559947) (lf 3285391) (lf 15944059559947) (lf 15944059559947)) (node (lf 8707709974640019669132) (lf 12482723886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465358) (lf 140752723574840) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488510992432) (lf 936833391197290522) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 83418980732527781374738436) (lf 12080701492) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825524759) (lf 125356405981236) (lf 3825524759) (lf 3825524759)) (node (lf 103367511432038939215151174) (lf 7969822179145682452492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1040507) (lf 140751448309840) (lf 1040507) (lf 1040507))) (node (node (lf 52231030431771) (lf 12080021532) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341855) (lf 117661569302606) (lf 8523341855) (lf 8523341855)) (node (lf 69825364353055) (lf 1153049057485979662) (lf 69825364353055) (lf 69825364353055)) (node (lf 3260687) (lf 936852088934760504) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1613957) (lf 3440973) (lf 1613957) (lf 1613957)) (node (lf 7046897705) (lf 1144008871808188460) (lf 7046897705) (lf 7046897705)) (node (lf 5302214667) (lf 140752723296278) (lf 5302214667) (lf 5302214667)) (node (lf 1958091) (lf 140750106050582) (lf 1958091) (lf 1958091))) (node (node (lf 43432789811215) (lf 3219847) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703087) (lf 688174) (lf 7583703087) (lf 7583703087)) (node (lf 1712209) (lf 1022435875822960708) (lf 1712209) (lf 1712209)) (node (lf 141303419117745) (lf 990883188224786470) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 118208171532435) (lf 117653516222469) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716906541208) (lf 113262180548666) (lf 101716906541208) (lf 101716906541208)) (node (lf 1108003719927611542) (lf 8117459182130410602508) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153060609204256988) (lf 140748494979108) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 87421577519247) (lf 6443139100) (lf 87421577519247) (lf 87421577519247)) (node (lf 13624713411) (lf 138546787385428) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 140748226986004) (lf 1892579) (lf 1892579)) (node (lf 3277083) (lf 8117540271112959230008) (lf 3277083) (lf 3277083)))) (node (node (node (lf 598057) (lf 3178841) (lf 598057) (lf 598057)) (node (lf 3959775267) (lf 927836087681400876) (lf 3959775267) (lf 3959775267)) (node (lf 51132458639373) (lf 124809335013468) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315497005) (lf 828750302701617178) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957263) (lf 102263507337244) (lf 5435957263) (lf 5435957263)) (node (lf 483379) (lf 7896044232040197341236) (lf 483379) (lf 483379)) (node (lf 132505178595473) (lf 140752723837016) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007267) (lf 972878685319921720) (lf 2007267) (lf 2007267))) (node (node (lf 14563877015) (lf 15301910628) (lf 14563877015) (lf 14563877015)) (node (lf 855787295844221082) (lf 138550948364346) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564262040) (lf 675618015739559950) (lf 14564262040) (lf 14564262040)) (node (lf 140754603065534) (lf 855775194974240806) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 2617548835) (lf 774706000413687838) (lf 2617548835) (lf 2617548835)) (node (lf 125907840344261) (lf 9298194958719975735382) (lf 125907840344261) (lf 125907840344261)) (node (lf 8707908163813707907236) (lf 7674701299961603538964) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227943) (lf 140750777450566) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7379454317793767374980) (lf 3506533) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 95119232770189) (lf 125355869110316) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 1022424878693253158) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735143) (lf 7969822186842263846938) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812111379) (lf 102263507337262) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447589) (lf 9298086853637220974644) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728659) (lf 1153006176397639692) (lf 1728659) (lf 1728659)) (node (lf 7852433461) (lf 104464342827070) (lf 7852433461) (lf 7852433461))) (node (node (lf 12550627475) (lf 10603446300) (lf 12550627475) (lf 12550627475)) (node (lf 4228341807) (lf 13690994764) (lf 4228341807) (lf 4228341807)) (node (lf 68725987057693) (lf 140748226936846) (lf 68725987057693) (lf 68725987057693)) (node (lf 3514795) (lf 140750106263600) (lf 3514795) (lf 3514795))) (node (node (lf 99517413499043) (lf 7600977379558972555294) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023044291) (lf 131956831289446) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394278) (lf 8117261029244364079126) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522869) (lf 990896377935134782) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 286727) (lf 3522871) (lf 1153040265016705092) (lf 286727)) (node (lf 125906229469349) (lf 927828390294700062) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489772093574) (lf 139654889193596) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273498697) (lf 855771900197453846) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9597722763) (lf 3539303) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511117) (lf 9372026947921477763116) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707800064226900869260) (lf 103365904982064) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449731119) (lf 990895282450038810) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161191059) (lf 131950321729582) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 1080962874132299828) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972254741) (lf 882793497290637324) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800679) (lf 1044942876427747396) (lf 8523800679) (lf 8523800679))) (node (node (lf 51129237069837) (lf 963864884028997660) (lf 51129237069837) (lf 51129237069837)) (node (lf 1040447) (lf 131955086458956) (lf 1040447) (lf 1040447)) (node (lf 16980353229) (lf 7010591488410552565774) (lf 16980353229) (lf 16980353229)) (node (lf 3227913) (lf 7674737344151785357360) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3260741) (lf 1153042464845299792) (lf 1335443)) (node (lf 126455045701766) (lf 9298239963929923944478) (lf 126455045701766) (lf 126455045701766)) (node (lf 15638012103) (lf 1022424877485293588) (lf 15638012103) (lf 15638012103)) (node (lf 892971) (lf 1153018271696814102) (lf 892971) (lf 892971))) (node (node (lf 81000833945388945089052676) (lf 3482023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637904994319) (lf 1080976068271767598) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967751) (lf 114361826566224) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419363505) (lf 8560280126788628873242) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 83572884127876) (lf 12482723845) (lf 83572884127876) (lf 83572884127876)) (node (lf 1515577) (lf 139650057355316) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 972880883000999948) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436586065756252) (lf 1044956070567280732) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10551960965571011592206) (lf 927853678659469340) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 139650796044446) (lf 1144027563506270286) (lf 139650796044446) (lf 139650796044446)) (node (lf 53332555800657) (lf 8117261028144852451348) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227925) (lf 140750106329144) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1171591) (lf 3457359) (lf 1171591) (lf 1171591)) (node (lf 11879653541) (lf 9371756731943835041836) (lf 11879653541) (lf 11879653541)) (node (lf 13893198019) (lf 124805711134758) (lf 13893198019) (lf 13893198019)) (node (lf 1071986468854513834) (lf 1153030366324899862) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 81605370723245044590043142) (lf 3473789) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 132503030833321) (lf 1135024762163740718) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192783) (lf 1022431477910601798) (lf 62128917192783) (lf 62128917192783)) (node (lf 9445818464106941382832) (lf 103365905481776) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 963857191810515078) (lf 1106004) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11585104749883086422042) (lf 8855401027962940342330) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332287332425) (lf 1153040261258608652) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089087) (lf 7231952430489609371686) (lf 2089087) (lf 2089087))) (node (node (lf 855771900802187414) (lf 1135024762163740700) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8338874188302428700867) (lf 1144040757645852756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 1153018271562596372) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408159) (lf 1153049060304551992) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1646727) (lf 3277151) (lf 1646727) (lf 1646727)) (node (lf 12550758539) (lf 1080958476085788716) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082885) (lf 1022413883442593828) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484325) (lf 972865490777735194) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805715087) (lf 918828887084204039) (lf 10805715087) (lf 10805715087)) (node (lf 12550824083) (lf 7896125296833490157620) (lf 12550824083) (lf 12550824083)) (node (lf 8855378520966094717072) (lf 6051198665889813790732) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023603) (lf 104466222415934) (lf 2023603) (lf 2023603))) (node (node (lf 14563942553) (lf 1144040758115811430) (lf 14563942553) (lf 14563942553)) (node (lf 139100906021045) (lf 113263388508236) (lf 139100906021045) (lf 139100906021045)) (node (lf 14765670602) (lf 747685508603494414) (lf 14765670602) (lf 14765670602)) (node (lf 17249059068) (lf 140748629196838) (lf 17249059068) (lf 17249059068))) (node (node (lf 11476983971) (lf 927828389891784734) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878649892996) (lf 9372081014206750490710) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563847118798886) (lf 1153029266679037972) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457325) (lf 990910677894529112) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548875) (lf 3473723) (lf 8117504250012521594950) (lf 548875)) (node (lf 8412526037914533249156) (lf 9371873817837565493278) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416071) (lf 1022424876948422668) (lf 5436416071) (lf 5436416071)) (node (lf 13282160193960214593576) (lf 990879889018814486) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10403045515) (lf 3260777) (lf 10403045515) (lf 10403045515)) (node (lf 130304812884133) (lf 98961684070446) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695823) (lf 1022424879364341808) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 7969849208440028119066) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013756563) (lf 139646903238702) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 8486466143189543338036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 87970326233100) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974951) (lf 990900780410830918) (lf 974951) (lf 974951))) (node (node (lf 1279072873654419468) (lf 1144008871808172060) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4228341807) (lf 963883575726997582) (lf 4228341807) (lf 4228341807)) (node (lf 53332690001951) (lf 8117459183229922230286) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178765) (lf 8117540266714912718896) (lf 3178765) (lf 3178765)))) (node (node (node (lf 106501) (lf 3211591) (lf 140751984640088) (lf 106501)) (node (lf 3825541159) (lf 918828887084220460) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 124805308399638) (lf 14564335817) (lf 14564335817)) (node (lf 614443) (lf 1153022669743390742) (lf 614443) (lf 614443))) (node (node (lf 774698310208405636) (lf 3391859) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91277957943850287122137102) (lf 113256140750894) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532684431) (lf 12617277534) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057856689) (lf 103365100175396) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1237015) (lf 1026932871938015239) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 918836585008037946) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 7674701295563557027852) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719069) (lf 6789149506826970382372) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 86441664369572064459407374) (lf 13690830876) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926021652528) (lf 138552290541646) (lf 175926021652528) (lf 175926021652528)) (node (lf 1585320401457348688) (lf 828750302298963988) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211543) (lf 7969876246530466807864) (lf 3211543) (lf 3211543)))) (node (node (node (lf 204807) (lf 3244369) (lf 204807) (lf 204807)) (node (lf 15637815465) (lf 7600977387255553949740) (lf 15637815465) (lf 15637815465)) (node (lf 1663115) (lf 12617777251) (lf 1663115) (lf 1663115)) (node (lf 7584194637) (lf 1153035863883120662) (lf 7584194637) (lf 7584194637))) (node (node (lf 7600770206283894702214) (lf 3383707) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1080961228892078224) (lf 15301640238) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 62128917192777) (lf 124808529166416) (lf 62128917192777) (lf 62128917192777)) (node (lf 958515) (lf 990888685782925360) (lf 958515) (lf 958515))) (node (node (lf 5972893719) (lf 14362001413) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559963) (lf 1080966172667281466) (lf 105016045559963) (lf 105016045559963)) (node (lf 12691792317210438467608) (lf 720657313769357326) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14093884496544902398014) (lf 855787294433984550) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88521290481808) (lf 139646433230876) (lf 88521290481808) (lf 88521290481808)) (node (lf 97926090784102505085681668) (lf 17046683732) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132901) (lf 8117396136133673811988) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195173) (lf 990896384243367998) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646725) (lf 3440993) (lf 1646725) (lf 1646725)) (node (lf 26941055082509) (lf 8855401020266358947884) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 1022425978070679588) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980484269) (lf 8117306067439661121562) (lf 16980484269) (lf 16980484269))) (node (node (lf 11879456909) (lf 1026915279751708679) (lf 11879456909) (lf 11879456909)) (node (lf 11363716797751741530132) (lf 9298077846437966217268) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1728595) (lf 720658413146783756) (lf 1728595) (lf 1728595)) (node (lf 1108019663920054450) (lf 120958896832604) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 85231410240267290920763402) (lf 16107044871) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1135011022429913260) (lf 13690896460) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14094516378) (lf 855771899660582926) (lf 14094516378) (lf 14094516378)) (node (lf 3162371) (lf 882808892869345328) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 1144001175226794014) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 16107044960) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288199) (lf 8117540251321749930004) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440943) (lf 120958896291932) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1153040265150922822) (lf 1204357)) (node (lf 56628003266595) (lf 963857188119035934) (lf 56628003266595) (lf 56628003266595)) (node (lf 5973286981) (lf 103363623280654) (lf 5973286981) (lf 5973286981)) (node (lf 1080992019110461640) (lf 846767999477399574) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624369291) (lf 3391851) (lf 13624369291) (lf 13624369291)) (node (lf 8707709976289488486564) (lf 927843783054671918) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 43435743043599) (lf 124807187726392) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 8117459189826991996954) (lf 1974385) (lf 1974385))) (node (node (lf 46731190542357) (lf 963869285364187188) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825623063) (lf 9371909858729212428340) (lf 3825623063) (lf 3825623063)) (node (lf 52232775720983) (lf 8117360102938608271372) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781975) (lf 990906277968969808) (lf 16577781975) (lf 16577781975))) (node (node (lf 52228882915351) (lf 98962489376796) (lf 52228882915351) (lf 52228882915351)) (node (lf 69823216705583) (lf 8412679181188222074958) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364418639) (lf 972855591146553358) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162383) (lf 1153042462697816112) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1155205) (lf 3342663) (lf 1155205) (lf 1155205)) (node (lf 7046766629) (lf 94564442816556) (lf 7046766629) (lf 7046766629)) (node (lf 5302231115) (lf 1022425977131155478) (lf 5302231115) (lf 5302231115)) (node (lf 1941707) (lf 990895282181603350) (lf 1941707) (lf 1941707))) (node (node (lf 918828891648401540) (lf 3252619) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 62125695688749) (lf 117653516222510) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071971074416656526) (lf 1022424880303865918) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 141303419314385) (lf 103365234393126) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 84023517438318590189256710) (lf 963883579015348302) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416614552) (lf 7896134307331279798330) (lf 12416614552) (lf 12416614552)) (node (lf 1108004270019068054) (lf 1153025967607234572) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141304224522429) (lf 1153018272636338212) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 88521357582479) (lf 13825064988) (lf 88521357582479) (lf 88521357582479)) (node (lf 1597507) (lf 1135024762163740756) (lf 1597507) (lf 1597507)) (node (lf 811075) (lf 972865490375082004) (lf 811075) (lf 811075)) (node (lf 3326231) (lf 8117504242315940200504) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598033) (lf 3539285) (lf 598033) (lf 598033)) (node (lf 3154485291) (lf 112161729380396) (lf 3154485291) (lf 3154485291)) (node (lf 51132727140421) (lf 124807858618438) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693613) (lf 1044917583902130198) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 1144046255204073518) (lf 1466419) (lf 1466419)) (node (lf 132505178595533) (lf 1022438076188426328) (lf 132505178595533) (lf 132505178595533)) (node (lf 811059) (lf 855785095008075832) (lf 811059) (lf 811059))) (node (node (lf 10268893333) (lf 1089632) (lf 10268893333) (lf 10268893333)) (node (lf 105015911276699) (lf 126456320278586) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564376728) (lf 6789077437138304417806) (lf 14564376728) (lf 14564376728)) (node (lf 141304358887615) (lf 1044938478783889446) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88521290481808) (lf 16912449564) (lf 88521290481808) (lf 88521290481808)) (node (lf 112713432342723) (lf 1144031961552781398) (lf 112713432342723) (lf 112713432342723)) (node (lf 134705543946405) (lf 990895282047385620) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326245) (lf 990899682778251332) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1384601) (lf 3375461) (lf 1384601) (lf 1384601)) (node (lf 103915728511147) (lf 1080958476085887020) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306960662733) (lf 103365233893414) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523751535) (lf 1153018271965249562) (lf 8523751535) (lf 8523751535))) (node (node (lf 14027202705) (lf 1135001673023848492) (lf 14027202705) (lf 14027202705)) (node (lf 103915996995749) (lf 927840485727911988) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430134467) (lf 6789095450437302304780) (lf 14430134467) (lf 14430134467)) (node (lf 8389566517) (lf 936853186835775550) (lf 8389566517) (lf 8389566517))) (node (node (lf 102815008776331) (lf 17046741118) (lf 102815008776331) (lf 102815008776331)) (node (lf 138551150149804) (lf 117661435084876) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332555767837) (lf 972865489972428814) (lf 53332555767837) (lf 53332555767837)) (node (lf 3416479) (lf 990895283926433840) (lf 3416479) (lf 3416479))) (node (node (lf 88255274414891845003001860) (lf 837756397747126302) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118211393167559) (lf 131956697071716) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407143297191) (lf 140747421237268) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244337) (lf 1153035866567475262) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 972891875030270032) (lf 1335431)) (node (lf 92370185240710) (lf 1144001175227203614) (lf 92370185240710) (lf 92370185240710)) (node (lf 7047159881) (lf 124805308383252) (lf 7047159881) (lf 7047159881)) (node (lf 1080992019110232232) (lf 1153012774138593302) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 42333143932939) (lf 3375473) (lf 42333143932939) (lf 42333143932939)) (node (lf 8707709976289488437388) (lf 1144016568389681198) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929432590) (lf 104466221916222) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577312605488510795824) (lf 8117540254620284813338) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 83418980840614172431630340) (lf 1144013270459334708) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7986421783) (lf 126455917625396) (lf 7986421783) (lf 7986421783)) (node (lf 103367511432038939215151126) (lf 8117396131735627300876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007675) (lf 990910676015480920) (lf 1007675) (lf 1007675))) (node (node (lf 34636696838159) (lf 1135006070465789980) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216607263) (lf 9298122896727891165262) (lf 69823216607263) (lf 69823216607263)) (node (lf 12913288357932668928030) (lf 720658413683654676) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3293455) (lf 972880885953790008) (lf 3293455) (lf 3293455)))) (node (node (node (lf 122887) (lf 3457357) (lf 122887) (lf 122887)) (node (lf 11342766245) (lf 7527082324569524437036) (lf 11342766245) (lf 11342766245)) (node (lf 13893214411) (lf 124805308432410) (lf 13893214411) (lf 13893214411)) (node (lf 1958059) (lf 8117423158830949711894) (lf 1958059) (lf 1958059))) (node (node (lf 43433863667727) (lf 3375485) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703085) (lf 138546787287086) (lf 7583703085) (lf 7583703085)) (node (lf 53331750412365) (lf 1022438074846249028) (lf 53331750412365) (lf 53331750412365)) (node (lf 9445818464107210014928) (lf 91270203293734) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 711652314142883974) (lf 117653516222471) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1531963) (lf 963872580610719802) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 7969930265536739541004) (lf 1777753) (lf 1777753)) (node (lf 1153060609204256956) (lf 846773498109362214) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 105014032031895) (lf 688156) (lf 105014032031895) (lf 105014032031895)) (node (lf 14161584323) (lf 139646433230932) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 846766899831537684) (lf 1859779) (lf 1859779)) (node (lf 3391773) (lf 1153040264211398712) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79791760605869320014184452) (lf 3211609) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11611234467) (lf 8855364991469339918380) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114947140) (lf 15235022942) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177957) (lf 103364831690778) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473613) (lf 131948911755271) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 102266661453876) (lf 12550840499) (lf 12550840499)) (node (lf 132505178579145) (lf 140753059471464) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007251) (lf 990893083829436472) (lf 2007251) (lf 2007251))) (node (node (lf 10805780629) (lf 15301927012) (lf 10805780629) (lf 10805780629)) (node (lf 855787295844155546) (lf 139650460008506) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832787659) (lf 1153003977508569102) (lf 14832787659) (lf 14832787659)) (node (lf 140204243271870) (lf 1153025969352065062) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2885984291) (lf 8855211861385427648542) (lf 2885984291) (lf 2885984291)) (node (lf 918844288368394372) (lf 131955757547606) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074083391570215076) (lf 7969849205141493235732) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326247) (lf 972891881338503248) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1138699) (lf 3359079) (lf 1138699) (lf 1138699)) (node (lf 103915460059277) (lf 8855473077860397006892) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886822541) (lf 1022435873809694758) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927759) (lf 8117396139432208695322) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812127763) (lf 113254932529157) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447573) (lf 9371873829932193398836) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972369429) (lf 792721504743063564) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980549861) (lf 140750240350270) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550627467) (lf 1134993975837704220) (lf 12550627467) (lf 12550627467)) (node (lf 4228341791) (lf 1135019264605683788) (lf 4228341791) (lf 4228341791)) (node (lf 68725718556749) (lf 846767998940528654) (lf 68725718556749) (lf 68725718556749)) (node (lf 3547567) (lf 7305766433879904206896) (lf 3547567) (lf 3547567))) (node (node (lf 125905692565667) (lf 918821191039942686) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023109831) (lf 138553901154406) (lf 127008023109831) (lf 127008023109831)) (node (lf 8781695141208057757862) (lf 747685509140365334) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359031) (lf 1153042463637340222) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p34695 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44b43248733163e2c942da86810e1e1c6c39488bf0f021ffc43f90fb07d217a289dd127164e1c541d0875f227318f410e50ef874243ba89bc66506ed14ee1c387228a6b14ec3728534a26b1a1438e870b07361d32898c68d0c8d449e8989126a267112c223802ca26305ec4f9859516351c8e38e8723225f1dec895512d87fe12ec25880eb019944ae38e87070cfa1d32894c5b50bd1449610a8219224a2c7a893cb1b0b22163457d904f162544961ff87170c01448e21f8f80a2431bd4584472d8dea1cb288fc44915f611342278645123a246c88c802d05ce0d8c88ecb1b0b22164c59383a113e522563c088950c61446e2218aeca22f113c88b5119812e05f488bc44d0059445622284410059444e3778097078a0444016511186d219bc14b510f8b0a2672886c2bf0d39442e30285e6a213220c46951078b7e170401651058e12165c3a55103918e4406453883ea1ff1c2c3a550f98ca2130421b80a308c143ce0b98177005943b634e90e79182230c45050e5a08e227a7c0c67121813dfe38e874c9e370afc34f4d83933a160c584480b8b761bfc33385da8fe31c741c3874c8ef307a411345ed8b7619ac86041af8bda2c9c0d7839b152508760bd904c835f18cc31d81af048a08fc10e8b250ef217b4593870b0e3619cc4ce8b090b061d34393877ba1c623323bcc6f10de6176c58e45ed843a2c940d7824100f601cc3398215123a1a4c345868f15f62c845498b1f0c9a089c011802b01a2100c1c185ed15be1de43ab83a113e60af405f8d848ef31a2c5908a930d262bec15e8d831efe12647c045ed8e1e1c6c12d82dd068216d4405880f0eee1dec3f6888111320ac42f484970c61087648e821d0bda2c9c34782268bdb17b410e891d044d17b638583870d2243e438e86730ea623543bd87f11526087448e90e5044e1a24590421d8ef22c84876868b164e1c740d78a930706087458f870f0ce618fc319821521ce2b7c78d8a4504ae17b278dc3691e35439e38e875311a21ddc405825b20791de60d78a930706087458f870f047e09148738b1d0b6619cc10a877921ca43c62f390eb8fde220e45c8882a1cb06bc339863f0c6608548748a451e360da487250e984ae0adc15547798c0618148738b1c8beb0fac2f445ed856a1d4c86f82aa835f43a40f481e1004e08548798b1f0bda17dc2fa86890d221a3c5498b2115f62c9c875870b0e3a43c4339863f0c7a18ec3198753119a234446988d511ae1e043bb87790ef61df445f880b115e200c3f887c921fe13bc36f84f50bb62c4c5848b1d0df216cc32586d905ba2b7c0d7856b06c215c415e872b05562c9412b8369148906be0b581aea1ff18f42b7816b21f62c4c87e8adf035f05ec4f980bf026a06ba87ec25b05ba0d2287dc91d0a6614f40ae812f027e0c940bd82dd15bd43e68758afaa1ef1c6c39250f589e21472873c63b0c66439a879c5e1123a0892878c63f06f20e7c1cb89f315be43be0bd8362a1db1a3457d868b164e43ae2c88b1a8e971c743a550e9923a087a873c6ff0bb5439656f825b057a0aaa871c8cf117d438645387f0a1bf1fc445388d48f1322743c450dd8776100a110c04b0bda088218ac03b047e0784107430b86161b8418a50db81e6076286cc04b0482087a057c037050e02ba86bc4f50ad1435608381050ddd434e16f835aa1a300e40b0807ca19f17cc21390b6a19b16f42fb8646a1971c0c18750c983c20832863c30f06161c0c125861ca18701341e0843f08013c6e120823f052d3c1e8618f07082a3c6a862c1e704d1430e20e84191e0143061308646a17f1a4421f8646a16f012c85b50bd8096090c03e41258206049285dc10302c2049285cc4430c8d42de111802b080942d635b84eca1670134213807ca1633cb434c8f1ca15f16f438986eea15b0a3485350ab85fa0cca854c0ed039d429e01b80ae8f9f22f43e750a3847e428a852c16503ad428e02581e10445428602582410449427e00780030002427602f83ed0f0620b645d882ca1370d240d787c79016230c3e35099872a02fc0d550978cce1bfc39f48ad886201f2312c6250e5622fc3c08809115a0d0431686d88c4b189431386d9068222c445c880ca12b040409550938c5e118a848c0710aa9226e42086310efa226a847c5410b5942360ba81790059422e27a904f0ade42262268402a10f233c40444e98e3a0b74385834920b61d32271c4e300ea13a2842c4bf086e1182841c6ed0add4206132826703ab07542b7507f897e16ba83ec2b5076541ee1048298a0f30ca41d8507785be0c4a2d4c5410b5117662dd85d8a0eb1ec445b879aa0e7110c2b650718dbe15b2837c259068941b646c881d87661dfe3bf881ca0d7411c435506983a63bc2833c1350351419639486270681418e27a90618892159a82fc4490add4176385874ea0ab0d0c3679054a0b7234482cc8c31015415e16d8340a0ab0d143138724a0a710b430f484b8f2e22ec425505182f6413e224904d89ea15ba44bc71d0d0a095c3a683378c6223444618896866b0cdc03b8334a0970b741a35049902e411e46788cca08b028c68150438dda0d82820c0a3031940fe27a8566a07b0b741a0503b8ada075627d84fd0059074e0e9807103a940e61e08408a06f162c21b83eb093540d6038807705a9186612d82591471185e30b807b0c31) (ReplayFast.packedGroup 6 0x21743d6c8bb0f59466e0b2919a915f230c45786d8a35b217c3d2c8bd0f4946ae20b8550a3531e443c251a781f604da8d2c15d027d468e20284ba900722e440148b1917222c436c51a191761e5a8cfc885101d1e4645e8790a33b059c8cdc0f300f9466607a807ca32f1e4445e87aea32b01043d78136a327017c0fa87cf0f09200682c88008f13017c3c48860a3231e1c45b884e8fa322dc3e8518d81d601f28c4d049075d461e0b4807ca30713d41e18400a2ff08cc0f9516b8d261124887c75f20bb1b942b3503d8ad615a431e91829b07097c0164b1d81ea075c03c84ea8e53196c3944a458e3e0e4c82e48cd8e2245aa12ec25904ba07ca42cc0f303ad18c645c885888ab11540d78ade88ab29145848631164a233458984550e762c6c2a985411fd929163188b250cce2c743368aed0c6e2c241e684551236159c27d83e5201216044ce48cd8c622c943368aed0cc22c843338b1d08aa18dc48d84f50ace2c2439d83cd163613347f28fdb08520f9a424c8751091204e07b807c8c93207c40946318c9229143388aed23122c9c887917f117e233c466870b0cca2c8433b8630900b2014442c8a71109192632488cf117e360c8bf4fe18aa622662a0902e8c93202444c8649164d3f5e38f83932079226612c9186907f0ad415647f18e3e0b741c883408c930e4c12c88090e3e40f222ac6490cce19b439a873308aa2c745768b09079a18dc48d8fd707ca13ec2b3464988aa3f8459381af15be192431a8633164a45fc46388a710f620fc8c68a450cd619943388b1d16422bb42d986f30cee22645898b09079a1fc42e3862f0c06181422f8b1f09821c5c57d83ff0bf546367f08b27035e2b7c22a917f117e233c12c918d0726463e46688090e9b1c743a686d5068146367f08b270d0a2a4a3f8c8bf119e20247f08b27035e2b7c38e863711322c4c3f886d5068e05ac82647f1919a3f843f88b268c631c743184899917e233c4668fe1164e06bc56f871d0e1218c61c9874c88ab3f84593918d09ea2c4c38484551b062c9222acfe1164e06bc56f871d0c92199c330866d0cde2c745908aed148a16cc33b825907020afc3a688cd11aa233c45387e1113209cc22a8630a31b15c431b85669fc34634592866d1fc22c6c5768573161146360d7918915bd462e84388bea313360c8bf88bf119e20248c3825b1525461e16e871f0c6e18cc825834102d60de48c2c56f23071b943af51818e3e0dec81e517f8e3e19243944fe18ec219b433787330e6a2c6c5908aed148a133415f8fe11eee45f607b84ed22f701ec16a51798e7e1b841ad5177a20e191a8bac6511e3545ce461886c8beb16d42fa5171873a45b28b7c7070cfa1d2a8b6c71d20b915b632086e90ad945ae09a8324a2d3074c77a50858af619740519084a2cf093419e5165919e205a8b1c4d709694586216807ca2bf19843b547b991761ee28aec78900bd40ee322826504ce40ea8adc43300f945662f9861c8f031e043f051578cc61afa8aac6770e95454e44c8630a2a31a2c3ac514f8cca1124898514d8dbe159a8a5c7150eb145261b191478dda0b941739117a22e15ba8a2c4fb00591dde3bb88c09ebb130434f45e98ebe1b9c1b142d18dce1d7a0d7c1af224e17a41688f5d03a6450e79291418e6e3caa89fc1d31a1d1d4638e8750a27b099c0bf8360a27702fc57d512d8d061d42893cb1b133a44962bb8b088bd317a40d782d120d3074c79548738d161d722f4c1af13e60e1458d8b2510e617a40d789f305a2247483487670eda1d5c549911f148a098433281d318be191c224844f15f6035405f8d7aa23f1c6c32d82b50e5244761d9911b9182230c40c50fb8d1a43022f4c5710bd215aa834c1af05a243ea439c1af05a241a443990fb83a63bf2439c1af070a27ca3bec77d10e541a61a78f5d835e0b4483445e98af2446a2abc109028d06be2f486451eba155c87d876702f606ba87dc64521f61cdc0bd83630dda15a287dc6450c6e0d7c1ad86e10ac61d12877c67721fd155e7ae85e90c7a1d742ab4f5d8bd22c6c168837907422c9c549871d0e161d3c4668781102e21ac7ae8b250ece18f431b82d107660acc15e8b210d8a267425e90838afa16ba7aec2d106f20e84593871d0e161d3c466878110d6205c54986451eba420c0bd8360a10718dc168891d12361b8417282e70e8a4454899857115da41fc57d4f5d86d241f45224557964e0b441c39000835f0b441d083630dce38640d7868f1526155c58f451f8a82147a2f4c5e91635155e10c83831eb9154e2a980790aad38661d0875e8bd3247448d821d02f62c4c2b7856b0dda15c4584854121020b441b1837907422c9c549871d0d0a1d441ccc8cd0f0221ac2d642d18732449c59342cd85a201cc16643998bd22a4c13382650c8a18fc48e891b03aa0d640bd817d0ebe27cc38a8713028e2c4c58f8227026a0e6410c8e188bd3449c59385e91626420c88f844905ca2bec2cc90ef13e5420e2f48b13210615bc0bd90faa107420c2f48b13224e2c9c372875f074243ee4f9858f1635420e2f48b13224e2c9c31e869315f616644f9817b0742420c1b145e9a24e2c9c89d89f30bd21a4c57d8593163517a689d9127164e1c543af8759152617a488e8afa90ff1c6c39445e986f213d448e891b0892413c2b3817f02fa15c488391250c8e)) (q (ReplayFast.packedGroup 6 0x1bfc39e43dd8cd20f742ec5227915e2342908c6672421489604780cca447092419d522182d2157290fc4bf20514876128861ea437023c06a50fd8caa43f290cc2090619485e32d872aa42b1dc43cc52138f5a1dd2908c6ff0bb1483e336873ca41b023c067520b8c6e1cf2904c1090301481e21f84b0a40b15e4901c6590e5547ee33685870e7922f625f88bca3df462c1a251e581d6034a8d3c6932295468e07a81d0a337091c109517f849e186a8a9c109027d43f61e685c6a1e319bc16650e981d2034a259c63d096542ae1dd840482671a4c3ac4131826204cc84dc76f0ee9422e38f909a8c4b1c6c31250658e364192837c04723f5415e2dd91e4a0ab006c8d1504b8e36415281bc5b521e1233e2be8eee9187013484544e9872613a245ec67f206d22ee2da91ee91731c7c82b48b78082469a2f2c5b50bc922d6126919a84bb00cc12e48b38e3e41ba453c03322fd1ca638d8728914b056c199489d8cf643a2449c38f21f904b601b812c911f092485543458e3e0d122e3c5b30b8d046e018811a83f300cc0fc41f5806607d20fbc03303ed07ce01981f287a300d41e843cf806a0f3a1e9c03507a502a601780a8814b00bc05240a7805e029a09bc041026d047e018811e818300fc06040c5807e0312061c03f0185031e01f80c68437010c10d4121806204821eac03507a907ee01981fa823b00c408e488d8e3e412a1f7c04507dd0fc602283f087db01141f643f5808a0fd21f9c04507e51d3e38e874e8bcf16d42f347e391861f8a3dfc8c30f7d20ee461883a8fff233c3ff47c5919e1f12413c89d104d1f4e44e87d28f2b22743ca4875913a223a3cec89d0f3920ce44e8832906322dc4464825916e20923eec8b70fb91ec645b87b08f4f22dc3d3481f916e20c23fec81f0ff91fa640f87e88f97207c3e547c3903e1f0a42ac87510a9210643a88408f9321d43e447c190ea1f02448c8a722a521e645388a48ff722e43fd48539172214a415c8b910f1205640a882a90d320544494865902a219241bc815106d208e43488908ff321a43fc47d590d21f523b8c8bd0ee11f6645e88228edf22ec3b7478d91761f6236cc8b50db11e2e45986d880bf1e3402f47858f16017a3c1c78500bd1dd63c1805e802b1dd400a47738ee600523b8c771002948061e686550df2118c04d829d03de172a8ffc8d90ea5442e33a85b5221544b638e912c86831c7c1a043498e3e0d221a1c71f06850d1e38f83468e571c6c39547538e3a1d4a2e4c5b30b91172e2d985caa113013484451ed808e47b28d2c049234946ee2de91baa3bb135c8ee51d58cc647528c1c04d23051de602587788443090411040af81de02ba86ec04d21b9444613091108aaf01242ab51058d064412864c23f219142ee01c90baa19f0914867412580720492856c0892159087e025821e8447012c11142278096089a202c04d080910260268408880701342014401809a1002203c04d080d40e60269038844b012c112420d8076083205ac037016902c601b80b083db17040f643c78b7e0f1a095c0390255049e01c812681a3011c06840d5808e0352300c5bd0c01425601c9094828301240a041438092050a0a3c049028d0516024814481a7011c06940cd808e0332067c047019d02ce01b80b2816f00dc05b4129807204a209fc049027d47f601c812c8bb716ec2ed45ff8b7a17fa2fec5bd0bf917ee2de85fa841700ec10542138076084a107c03b041d084601d821087c300f41f043df807a0f7a1f2c03d07c90f8e01e83e287cf00f41f345dd8b7617722efc5bb0bbd476e01d91da8edf1dbc00a51fb819a024456ac0930c8d2a1602f811b0f4a1e1251dca85057a0afc51d4a8595aa0ad454243c3880a16fc1e186eea3f31bbc08991f2a3ef190c13382650dde47d627b84f9005947ce32186410132441a8f8cf3f1ed20c7471051ef8cfa179a844c4a3211147b604980cea3d7110c2b783590c8d47a632b81f104e1479e0268534a3cb1704321820f0531478e21b84bf09392f56383870917b92e965d285910b1a2e7a5d2cba50b2e2f528d1c0250896468a8f0c16703b1477e0b48332a3bb1a3421f84b6a3b7019400f820ea3b334146d981891df5475e7348e0f032635e28eac68d09ae1b128e9c68d09ba1b128b9c5b50d021c3c8e9480984b60e5c40448c1a2e623028e9c2190bcd202634287258e361c923c0c78110114746379865321ed1f9e45387e6a2cb0e1c7d650499e76376c1768fa68fd745943f54f2fa0920ec2443c7b902dd201e1c182d9065216cc340870f04323cbc1918603100e179c40f8886a39f096c8c047278e361c9a82bc25b20ad473613b8646a39736f468881831cd9463e34486c08e4b1c94871d0e3231d3f267e48fd0908f229c4234fc98b8a3f228e4cd030306397a897c71b225e1c928e3c5250ddd1f960f887e4a38b0ba437751c3900a46fa8e0c25923011f9637d85b30cae0ad412b85c904e221e445c87e4a36f0ad48db51bf85b20ca419151bd8c7e1b12878c6810e1e086487882aea353233c3f54f4b845632027a3d1a900bd3cbe01d803d1e5e3d2c2e28f46a3771a242fe51b9a10e205a2d4c5730b5146de12b82aaa36b1624831487b914e21ea3cbc03f11761e5c06145e58cfa17923c3c8b70f0e017a8c8d19100bd46ce43c88b9118946c60ad807ca35f) (q (ReplayFast.packedGroup 6 0x60c08e48678f3a219a9a7c76b1dfd4d36201861109d54d2e04480b0a6930c7476b53478102030c05393458f221e629a1c11b25de04da9a0c3bb07bd4cfe18e8eb8818b0204062533d81fe05c409b87b10f754cee2e883e2a673021c07280ce8e9b411c843874ca66f1c7c9918891101e23543a653238da21b5c98ecf7f2637416c1a05317848e083a876d0ed0e554c4e89992eca61b0924106530b8dea15d43935161807a45828fbc5d507cd0fde26b868d0cc64c343618251264a10fc2588427009a12dc1fb930b0c8e024498d861d23ee4c749898489090603948559317263d4c4e34684d7087e198c1fb864709624c343618251084e4c6c30e91f7263a4c4c9918334a63b1d541d253138ae21a3426b8663087e12c425b930d0d8609441fb864701224c94026930b263e097c34684d70cc610fc258930d0d86094421383f70c8e4c6c30e91f726260e943b08b5717fe2a04394918b238147de026843f26160d5419a931d0e061d548fb83c2a6371a3426b843f096e198c1fb8647012212c498686c3084e013498583fb0c224c6c07280cd0382075498bc25f214d1b5636a8340a61b1a3426b843f096e12c41fb86630d720934074930f0c8e097c98b90d90eaa17f4986532982c20bfc19e52b5810a030a1fbc43f09ae1a342de85bb07ee094430e842709610fde37185bd0b821b7426b8663087e4c2c34686c307ee477402380e90196070c258931f26524ad2903c68d096d0fde21f920707ee12da99ac16106250fde37185bd087e03a41fb80cd2156021c243531389ae10fc346931309614cce282811ca66303a4837532f8f0a4cb6411860ea65701e403d833aa63301cc98c53298cc6135c3468755066a4c8c98686c2a64742ac0268251084e1874381932aa62701342f0866309ae1a3498986c304a2109c30e93230eaa0cd4381932921564cae1e182f30bbd4ca6992932789ea14da992c15b06754c8e26b868d0cc64c4c36185e1084e094498e861ca63f47d429b531d887e12dc2dd804d26160cd419d870300e2056c0b0931d07f24c7c990c6e70dda14da98fd31f0dca191c048906f074a0704132811300594c7e32391f707494c7619a87032156101424385df004a08248535313849a4c4c98cc07106754c4e35c85e10cc6135c3469319261b093421f8755096e4c3c1fb90ab090e09e40438647019a4c34988c079067542ae21090aa87ef0934026843f26160fe41fb807d02b614dc36f86ed0dd24c44989931b87c6121a98cc24d09ae198c21f868d096e4c3c98c8f8107494c662f086e30dba4ad298bc3a521820b2a98ac1dd03e54c4e32384b704f24c3a988c04d0b76176c32386ef03c612dc04891f4a61f03a4165530b807a00dc24352b5849a013421f83a507564c2c98686471f020d541a6835905960f0c03492b4a61b16fc3748405096e070c29b530b849a0134037807500f210841658333090e4304130836505be02ac14191070626040c1b05099872a096c84c87c706894c263a89307a0d616ba982c2df26070eac1ae52d384c24bfc969530182c647f297fc6e106c14bf63bd887ea5f7028c0c752f9817e338297bc2e706c14bd63bd87268a1f150408c84f10a1d4bce07680b6a5e305640a252ef8f4a1eba976c6910c8d4bae3428752a5d31bf419482d902320bba5bac4bf16e94b9e88d9078a5cb08dc8ae52e38caa172a970c2db06854b7e03882d2a5bb046428852db86523b5a96cc86f0b594b5e5ef92d58a822f22969c66f06d21cfa157c215055d4b4632c887ea59f04240a052cd8712447a598cb3b097e2cc2965c701259319bc39f52c78d221c5c1ff85fa873f0e7c3a752c5873e4b02961c6d50ea54b063428750a57f1c0439f52bd8c4e1caa2e5c3cd0b954aee104831295f32bac25f8af8a5733bfc1a78e6ca56f44cc32352198e06486295ad1f706c149fe3ad875d0dce49fa959c7170ddd49163489244a56319a4957c7030bb1485e37b9216a55b1c3c5fe52ab8dee1caa954c20906154a9e3888bdea54b055c09f52a38412176a950c21905554a7e38b85fc900b2014191529d8b6a1c3c458529b85be0d7294cc6030bf94a5e37b8726855b02fc34382aca52b1bd45e452938f0e1e6a466c2dd11994a4603d80770ab94a3e05f868723c54a3610a86008a3f13c428f528b8c8a0a6a944c2dd06854a1e0ae8144a50b03b4243528384860892940c07300ee074293fc63f06b549f610c8f4ea2ef05fc0be835922ed49ee03a83e0a2271d5c3aa9113218149e60b3855d00ea075a93bc1d31e4a49d639b8ef0a4e7074c790527182ca0cea937c07109d949b616f830ea4d71c543af52438b3a490a147c28f0c8d49a60ac813ea4cf1e943c15265841219ac2ef526380e21572930c3670e890e66384854107321d3a92fc34f074d4976130835aa4b70b7c37752598dea15048c8c727118216b226ad19109a9495e46887770e55495632986f30e55494e04880d4a4a3092c2ef524f84c2434a926c08b214d492e0fe8296a4932324923c7c1031949161ff84b0a4771bd43848541247616b2921c38d225949061df83dea47f1c4c3478758a47b196c87b484f903e213a91dc86d10d61ddc823872b0c461d2a91cc1d31dfd48de3bd90f6a46b0794105523387761002918c245043d48be17a8128a45b141c6fb522b879e205402f52298cce) (ReplayFast.packedGroup 6 0xee408e9389079d3d960af8126803f094400f4f138bc6086a3efc5e304360fcc41b87de9c8b00bc07087749573173423983e0921b17bc294840486eb161c1ba490182ca039c8b0401f803e00640b4915a8d4710c427686ad0d46191a3cbc7030bbd1e3641b87b68973141c1dc83ce896712cc25c460b808a010472246098d1e1d7a1e0c7850ff20b12062c3c1018a3caa268c04300660774304821b0f1a1f343ba860b03e9094e9b487cc818b0f04062923f0d2e134478982531e3a42c42d28f231202187a129c0c509a20af478983c1247e4b7c34981330eba1b6c129855b00ee05a40ae82251dca3d947094253857a4b7c34b82c105861e5c276843f08a2123c63182bf1e461684794847908ee11c468886471e1200bc20b8253044a24347618a390292010c86087750f060e8c8d087910322031c0548d7d0106070473642538d2e094c928861684a73c2479182bf057a0acc7968a390bb2097c11382531dca0cd4124829f1d660bfc2e28dbd0a0e2ae2129c2b3064e094c13d8ef4921b2434485807c8f2f01cc03880eb01e2427430f855b1afa34447968f23010200bc3cb52df8d2e101c27580710ab64e2c562509d80e601c419d8ee49e2713441e08f131e3a42c42d284331e453c4e205807b00f2134416182c1078210bc211842925be0cec7728f231e263c249c58155008a0ee401a909ca7173c8c28a8f12a5bf134415e80c50b162b12268c3c10d2e4e2c268848f018a48fc34b840725be13ac07b80eb1f1212646c252df89a2131c1e08f1c89a30f0434b84d108a2133496f938b80ea01ec1698ed2a5bf3b4c78e88ff81ee13b2268c3c1018a1a5c47f84d0a05711e427648ff9da603bc47f8f1d0b4a3c8c1698b1d80f6240603b855a91ff318c07782cd05a64de413c807b0d264dbc27644d18782031491f869711fe035c2688ed31a223c7406c8d7d05a64de403d8077049e0904254855b1e5a3b0c789939d1e4523fe1e080c50d2e23fc4808d111afa2c74815503180ee4b7a815c08101861e643c880a904d60b327b2c31d1d852c760c8819b034239b42ab8e1292030f0468880e90d2e0b4c1268241048e08a4166826b07823acc7618ee512021e4c054807f010603440668e6d0d2607043ae49018fa207749c548ff87823b4a204c16503b10f0647f8409163a031491f8697078201d403980d701e603b4073861f1eca40ac15e82c10d32408c6a18d95005e02043cb92711f751e5e01f841f02aa2b143ba858f0b161e5a1e0c8ff08122c74062923f12020f0481881d8a73b14542f18bdaa0631a5c03b861f05a640ac7b28699057a408c809851515890f0691f8407080a1a4c01283c10eba12dc0dd80cc91ff03149cc4409963a031434b8409232601d403d843311fe0b4c7cc440988122c7481484cd0d2e4e147b282bd1551102658e80c508120af49cc8f650d2e4e12204c0c50aa62c74062923f0d2e110c0e99031270a3d94204856f036a06c40bd939f11fe4e8c9ce539fa7421a649cf902b2747109c20353a19fee408c727851706f62a6a204d23f0dca13ec3ad8409037606e49ce939f2046393c8098d950a2e1264556539f898e16945569393202d4e76814902f203639642638519155940c6349843f20614e6e0dd84b6a733059c8c9939780ea0762818c4b703761d72815d02b0b4a40c29cac6330c7a12227b2cf991f2616947c64b1d818a48fc58e86931eca1d729c6ca690a8229c27b2c697271a0af49c880f5272a464c0ec807702ca05641128fbf1ca60c747b2539581ea01e4211842f03ae405c81781b9158a4e4e28d8e52a7232b142a08abca71b03d49c281d303b206e403b81651c4e08947b5831d1e854e2640a87aaa327059c2ad4b1d81ea1a5c275890180f20762062c0c5229618f438a875b03a606d482644cfa10e205c1d840c5963a469c06284cf271923fe81486992065182601986090c0a464a267c077057e0b0c16082bd1e3a42c426384cf04a2091412588ff12023b947618eb303ba4e229c6c0c5163a48fc34b8f1d1e5642c42d28f230866187a9c0c1690675031658e82bf05860af438a91a70d2e138c2288f2b270213ac07580f11afa344404080a90f1e4684060859301894e06211842f09ea14ca58ec7150eb6469c34b938126f22c747c9842f09d603d476953818d2e4e049c684d127214e3638a875b27024e4c1bc914b0ce64e34266864f0d3e207640e88aaa7271a5c2639391a70a3c729c6d3810d2e4e147958f1d0d2e4e14166826b099e1694791938d05a603bc0748d111afa0204054878f2342030c0c8819b034239b4709938f821246929c6c0770452093412382411dca3acc761803303ba010c9c4d3890f061f3c9c5c32903e54e260a8814d1b7a384c9c3c101024d4e1607982d3270701dc0ec53819f323e3476985a526fa3e4a9bfc0ed23c14df60b381d900ea1572876c64d21d94dee2098786963b14fc7698b1d01ea06e427584230a694de607b84eb26ef01ec1695375a0f2446c9b9c64d0dee43da9b8c66f0e021d129b7c46b08f6191a9b6c44309114dae25480d0a6d31e3410d53678f4e1e6a9b2cefd0342381a9b1c10f0ddd4d8607d811ca6bf174c107535d847e087a9adc11b001602929acc52b02854d5e29585588aab144c2aa53558206049a9a4c5d507c53ae69a48eb8a6a711c41ef535181fa)))) (q (q (ReplayFast.packedGroup 6 0x2cc01283dea9cf064c95a54a78062529aa72c03102a6106ca5354e3836e4e22a70c3b90bc60fbaa6fc1c12449537604084590151517e332945ea9b7039485354d9806e03b403e54d7894a12ac32354d5885e13b2a69c6930ebd53461be88b8a99f0e0412c874ca3131c2c1c3832923123dfa9b8c36b26e153361df83e4a88f1a4ca23875c895b12b42578646a997102c03a88210972114405854c98a3204da235c0f108d6023405954c781fa0bb408d54c584de02a2972c033029e010420f92e4a9871cdc3b354c1804a0342a5fc163024d424603a9090a97b008c06654bb845607740fb54b98cc6122aa5bc09101a10c16182833c915b03dc45654b5806a105c8ae535388524d4aa59c085018152c61829458852f0a5c14e80ef016152b60479106a9371ba482f4b5386f62d4a164d49b05920c3aa52c69918b15286217855c9e9718145c24cd1a942330c20a8cd098e752947a58c72a9571ae430b54a7a2ba1ea408e4c7f807600dc14e4c3d81060292163d4a70cde1b7461e82c7295a190c3758c7f272e0c3c98b829d01de478462853178b76170498b539782c6157263fcc3d18fd4e1e093830e992f01e49cb42c7987a0b1c2dd85bf07c631fe03a8079295530960ab9386859352bc0af90db05350b1e61e94ad058e0b22610c0f3163f057c0ec42c9a70a3142163d4ad294e1b7461e86eb0b7616f42e082c70592088c62881d902b2057c187820f192e1bac36e830f18422c7c63f831d18712c7e58f8c7d063a30d2610cc2505da31aa58fc5bd16122c7c549850704323082a56c66f187a190c14d94ad18a252be0af80ed03b152b63378643187a0a5ca5386dd0dd616ec2e0830f041e01cc03b94ab83b23142988c5bd0b760944988861ca95311e405854a78cde190c61e949b18a14cd619a93350675529611b823118c9528e01a803318d9528620e84191975527e0b09354a93b16ec2df83e4824304843c1535b8f4a4d6a090c7a50241526e0b281d901e603b414d549981d20b4aa4bc01b00c202c2a4ac1612927093419d5491810e0342a47c6992875523662d8c5f0b4a3162a45c13900f952260b49487884a1572a42c7b3026d520e03980710679520603c807b067951fe0ac947d8372073aa3dc15f23f90d0e1a1818b0f822042a3ccbc10c0a2f12a3bc137235e152aa3ac103025551ce24884d4a8e310a4a22544d8b761704a26546f804202c2a36c4a9080551ae2e28c54a8d31cdc63154678dc61ba429b5465819212daa31c5bb0b82092c1074cdd998a141c66e545f85921b12a22c5bb0b7e0f8aa1dc2a50781470e387838322e608648e1543983b2318a641c47108520f8261ed43b0e6e0dac2de85c10cde318ca22945f287232740ec807702b230f4111831d1905518618e8c2ea87f00e4a1f545f80d201ac0ec545d8b7616f4a2dc9d113aa18144e9545982c247f2a2bc42901e211d4276545591a241641a15445a88a059403481d885df0614177502b81e240aaa29c0f109c951462cb8a0aa89705e4a25544f8b3a2e52a26c249041d512e0ba9106a89305ac2b74cd99996336428c8c3aa88f070425d5445a8721022a21c16b28831904374856ea87f040c0449106a87b16ec2de807900ee186aa1dc6410dd2159aa1cc07301e603b482b543780e60762a1ac80f21c24a829fbc43327ed50ce3b09150a8631bfc3a2542f86f64704a16d1b907654a8e38192a2a2b3109c8ac47898f12152a9acc15d26b150ae0ae94298a5650928acc24522b1509e1dd83e2a84b10942ac4531889212da297c52f0a621bbaa11c2430445508608081570285507e0f0820aa83b03bc853541b85523cfa172c2e504ca0d6aa0cc601246217eaa0bc5df04961762a0ac13f043a050a550c4cd098e2a82a09c66907b6177aa08c6710539503e0b18124a81b03bc07b8486a50b03d4942540b8cc61384076848887af198c26f83d7090d50260739224a80f1ad43548646a80b012402381cca80705ec8a393fea28b191413291450acd50068408360a7ff05ec1b190818c8a42029fec0f323c14fee0b2833ca7f31d849e253f782ba15729fac79d0f791b263308367257d1b1e36486330d8d4fce0ac8140a7e31a4c70c53738eee4dca9f7c027043d134611b84d0a7db3b2c77b83ad1db54fae09a8e10a7d3056c0a253e78e621db29f2c071027d4f8e39593e191921df42d753df8a7e14da9eec7150d26413c1ab875ea7b748dc7bf53d987fe1c5c29953d7a46e1d2a916c66d0b0e1d1285fc5bd217d402e805922d205d4f5632488d91efd4f4e221904ca7a305ec82f53cf8ec21cfa9e6c2e321aa0c4a9e5c3790ebd4f267bf862b06814f1e15f8270a21b194488653c58d16452a43ec5c708be210443e53c3885a0f9a9e0c67707024cda9dfd1b9075d4ef642088a8a77709641a053b984a20cea9dbc44d07c14ed6373830ca7670b7c83b830d02c2049a9d8c64d10fd4ebe8238f7e8fd31fa445553ad8afa21fa9d5c70b1efd4ea60bd83aaa1cb43943a553a789ea1bba951c66b25451cb62ba872c8273009c0108139263d4e9686a8f64a7430bb40f9539f880a100486192eca73b050c9c5c10d02161bba9c4c08701ca03329b4c3ed0f4320dc3d0481f81ba029c3c9881f09260fb296fc507091b03ec08f4485891a18dc2425251890211bc323515b85ca09941b0509d881a) (ReplayFast.packedGroup 6 0x549671087a30f5a03e401094c903220332865c01d002e00a4254813908010a7e68a8555014203e46e1955d065600a4a53840b053e114486584172a49432e6e180a11a2a155414f84512aba03e419594a7081600a47ba9525081617c620a90ca853f557407c832b294e102c08e87a90f2a00a464480a7001e020c0408e731b020424088810f1c421bbc14f8f75121a3dc420790ca853f03e419594a708160474018802929ca0a7c7b98f71095217be2f784028aab557405085551e6a370c018832b01f2007401485f11eea054c28385051ede3ddc21683df08a211c47b980e1083645743c187a90f22046c05382ed01023da46c089011d8d427629685588be310cca5d8ec68143155479a8dc30142045c08c8ec72a5634540c181891ce63ddc0848111021e388484e85f11eea52ee0b3855c8be3427402080310656009c0148c890a0e549c7b7847107c63dcc2e185d101c2106c37787830f9e52ec2f8552b8042007407680b126ae3dd428385051ede11f47bb53578866556a2e9c5072a4e11f47b740a19d8e370c2e9935f1c42155479a80a12a024d5c07a8f7301ae052c0208031065603e420d915d0f52047c9fdc2eb05da4fec7b440a19b8615542e9935f1c4254ac68a81891eee052c0208f3500620cac07c802702ce05947ba8f6906160bb408f87a90fa602840f9931500263cfc14f954f1ee10a7e208956681430cac05080a322ba52d420d8f6f1ee611c45764295852a18e414f552b82963cd419580f90042007401394d901da429c0b2826b1ed20bb408f87a90fa64c54aa3535f803a042473981831d8e34540ac94d88ba701d42058427086210cc2168f711ee63dd47b78153213a38842e98ec6a13b10cc7ba8153085a3dbc2138f71077210c47b9840b00ea03e401085192a9a20b43d6951b2992123c249952a8ba700c41958021021239cc0c18d1529c602c46c084512ad915566e180310656008400e85551c42042473985d31d8e05649af956b213a060c0c28d151eee536407694e3016211e4aa084271b0211447b98f6f1ee255b606e94f2aad7056401493491ede141c7ba955f8866157284ecdc30aaa38849af955d1d8e05642e9832b01f2008400e80172abe529c7b780d700fa42cc2188f711ee6427407084512a514d7e644815302a23dd47b4935f2ac714b4a9c555d804e01140218f712a9e3cfa9abc55d1ee9174e2aa8e210816558c7b8955f1ede105c7ba815d26ad15562aa8f71084e557c7b785d3082e10547ba90cb9ee63b1c863c16701ea54022e9c5551ee2557c7b784271b86052c02080310656007401380290ba62434863807101ae1e1c3c9955d1d8e536407a80e71a2a3dcc6c094dd04d6082c10682e321955576010801d002e009c644953923ea0bcc19c50c7802e559485945d38aaa3dc4aaf8f6f084e370c0138f75218e170c2e9820b2aba173c2e18507084e052c0208031065600840148c892ad60f543ec885f0f0655b413e80b1273e144c2a6556d9a2a038406c8f7326d63602ab5c02108a202c468a84591ee642d47be555d8a0e052c02080310656007406b805f102a0f54763955380e2536407a8d1508b23dca2e9d0c70ba6370c2aa8f712abe3dbc0a5804100620cac00b82eb05c64b7c18787a92aa64572863c5551ee2557c7b784271b86052c020812f00620cac013820f05d60b8c96f87a922ba557486385f323e1557600b955381ae554c85945559b8600a4ab185551eea02f4aae556981c23dca05ec51902960104018832b01f2008401383b90a0e559c96f82eb041e170c1e988210fb220b43d680bd0f05559e28c8041065603e401087a30f5220b43d6915d017b0fb4a6480d7091e02f4a95c1912a551556ab18dc30866557c7b78555003a005c06b807d2acb059c76345558772052c020812f00620cac0138775105a55942aa8223067647c22aac4330bc215541f85565825e05a410f91f0aac71034aaf8f6eaac31e341f8555f80524d22aaed3491edd55360a5804106560084218842d1ee63dbc72294cb1a290caeaa6832b1ed1556e0b394d8aab3175430e55578bc2088a2f8cf3f0be2088aaaac1b32711554e0b28ec6aaa316947bc554f8be6088aaa6c22924e23b1aaa5ce212a93145c7bc5547843e3cfaaa2c1832a3d550e21683e2aa83060c68a953f81da54f623e80b0aa7754d468a553982d210cc2ac5537803a005c2149198aa6b1144a99c0ed016154c60ac8ec6aa5f14547bc552d81da429aa95c0cf1b0154a60588d14a6bf0434013938b05e64d7aa93c5072a4b0f7c7b75523877610841ef486788ea13922cfc0dd092a168c06188670b3d54860708459014d547e04180a6aa3b1c54a69551b881e0fb2a8cc25100f9545e0b3951581ce075a967c1b1259d544e04080d9018554469c58140aa1f1094200550d8212050aa85c08701ca02c2a84c51b07d9539e83a94e6aa0f1a4c3ae550584a20cf2a81c42f0ab552fe08194bea6f701149bd5501802e007403e54ff83ca0ba2a7ed0d5024d0bce18182f30ddd53ee207849109a54d6e3c8935aa9f3520c8f054f7885e03d427248af915e220489454f588fa0f7aa79c045077248aa85ac431216953c6128861ca9df1a442fe50bb85fe42eaa76c08b011a191a9a4c42d2691507e15480c0847f08fca0f54eb8926030aa74c193054a0302059c07300f6)) (q (ReplayFast.packedGroup 6 0x55a468a4317817a042473982c91b8603e418b811d26a24d7c7638d1529c6108c2f8431781ae02f400e8017062e3dbc210953100f90c5e18b8ec68667108c2548400862f1eac43280bd1ef2035c14f8f7505920564a8084231ee616948d540bd81423dec14f8f750592370c07c8e21017a0c5c7b785072a92107c2f743179c420a7c7ba95491d8e02f40508f7b053e3dd420f82c91b8603e401083171a2a03b4a9e8f770a0a17ba18bc3331ee2108405e8e21008202847bd829f1eea107c1648dc300620cac07c8029062e3da40b2950101ae039c3c194a71b021e442aa43179ee2108420f8031065603e40148c8b190e17bc28484ff2a4e0f8c2e183170a0a3dcc2388f76862f01040708785104618343078317063a0c7c33a88ae8bdf04748d6854c8667370c0508f7b05920a7c7ba8e21008202f42f7841f00620cac013881f10c634541998d81150a3dcc24980dd07e6391641b805e950b00843c44333804e02847bd881f017a388414f8f75083e0b246e180f927de3cfc8f890cb06423db419981bb05d64ce408d848f0f4620b41f94863804e087c05e8e21008202847bd829f1eea107c1648dc300620cac07c91f1219654dc1998f7305d6038454245ef883e00c419580f9005201d406b80ed01ce4deca538d151b021e4c2aad5270102114405340bd9c4201040508f7b053e3dd420f82c91b8600c419580270aaa3dc428c8ec7017a3dbc2f780d701ce03d43ba8d811ee620b424983f3103f178caa340bd853e3dd40508f7b083e0b246e18031077202f4ab38f3527f64b7a2f7c0a11ef60a7c7ba841f0592370c1958021005217bc7b984290f1234540c48f7708e2549c27683e10a9a1a5c2e1932d10c51e2623a80b08bdf02847bd829f1eea0b246e185ef004e207a2f7c041083e0cac01085ef0a0a3ddca9e8d151c8a1eb445b8191039d155671080a11ef60a7c7ba841f0592370c1958555084610847b98f6f0a0e55242f743d587aa0bac2e185c5041e3cd22f7c04100623de42d2854b0f12217407080dd0f5a17ba2aace21008202847bd829f1eea107c1648dc300620cac010801d002e009c2aa85131d8e3de498f8717044642743d9915d01ae3d1a84ec2c91b86427445b481f843e432a2aace21103e15547bc909d8322065c0d08ec71ce650246c04f47a19601f240fc029080201040508f7b053e3dd420f82c91b8600c419580210f661edc8ae886501ae3de428b881f1ee612a46c080d91a2a02c42a684790a0a3dda40fc41f0b4a153a2f8cf7301ba36022aace21053e3dd416480f92a9204da14fc29f1d8d0ce607894a8853f3de419c8f71053e388402080a11ef612e47b9841d02ce0b246e180310656146c248855508563dbc1dc83ed105a20dc3ba8e450f6e03742f7cd15116e36040c893888aab124428d80410656007400b94d900fa345406b80e71c8a427c6c091a1034253aa19cc29f1c4201040508f7b09723dcc20e816705920cac00e8017084a536403e8d1501ae039c7228d81234202047bc81a1092a030a14fc167053e50a47b8429f821239cc0508f7b09723dcc0b382c91b8600c4195801d002e00a414f8f6f08564d7ca6c807d1a2a035c041937b0f26029c22883de853f01140848e73083a00c4195829f1a2a0c0e0c1808301c23d1ca90429f821239cc0b38031065603b414f81d129c606446c080dd26f61e6c95a42c981423dec6e180270292016c0a5815302a23b1c7108f751ed204240868e73059234540c1808306723dbca158f7107720c0c7b984b9885e431a19cc029191210ac84e938b07c61c0c19c430399121164a908793104a0f442e185c51e6a083c179852d0aa50b266e1814b1c42042c0a88f6902a63dd4763805b029202847bd8021003a009ca6c8425085610bc7b88f6f1ee60ee414f9535097220bc3ec83d1079e170c2e2850b1e6a3ddc107820d2a661204181827d059112e61dc94e107de555c79f429f89223de2050cdc3003a0a7c05081531d8e4d5c7ba40a1853e02847ba801d26ae3b1a050c29f2aba02846e180f9002e00a42aa811d0f52209c2f8881f08a217bc7b7841709720f547b885c32166456476390cb82b205948f8481f9b860284aae829f00521554a3785f1865603e406b80f129ca3dca2f7c0f90052155408e87ab10ca5574195801d08fa11d47bb8f7329ca106c2d380d70a96458476381592a95155628385051ede3ddc21694f4853f370c050955d1a2a155414f85ef1eea054ca4580f9023a1ea436d832b005217c440f90cb294e5394a5a84111ee63dbc7b885d10802188426b83e0a19754047ba815301c203647638f731b02056486595251ee1522e19580f9081610c4ab494a6903f34542aa80a11b860a7c2f78f750db6007400b948b0be303e40a9811d0f525574195802901ae5394a5a8f731ede174431084e107c117beaae832b01f2007400b802908664cec7b785ef1c42052cab2807d01ae17c4a5345ef8866557419580f9003a005c0ae807d01ae17bca53840d28563dc22f7c1091ce6020c00b8433003a057403e805b02a23b1c7b490c72aa6039ca9c8f731b02144c2958f710772207a14fcdc319120a7c0a5815302a238847ba8f692ac64e2a14fcd150aaa02846e180f9003a005c014811d053e035c07080d91d8e3dcc6c08431218e01f47ba81592a4a3dc425485ef2195) (q (ReplayFast.packedGroup 6 0x3e6aa95c32907063e6aa94c25b23a2549e8c59180aa4b43dc45f908707021c2c8c0862b27b5548634086051915547e87b877b22e143ee332844921f51f26342859d017e1f243a9551b8d0a0af48368750aa13008c12f8296a2f319bc1309178a7770b6c9dd4131808204c2989c5bd26250cde38e8336a4af193492b52378c9a48da8a2c26722891f7e20987dea69b108c9a652598aea49621ccc58d07310f0e02683c29faf1c2c7eb533b883e4cea645c64d1915002606e80088b3f02142cf54e9810a53a209cc06b02714d0608092a4a64710a49a046298c524c8a82bc63520ad53ae16e94eaa9cb1a3ca7253ab8cee4eaa9b0c41126c13d1e0248f46950b161c54254c782a2531a452c4791149005e06e8016a98b037ca6254c9829e5322a6ec0dd29b90c160b08304a68f03649a3550182be468a480c25112014b7e0a792de9e2708c478953a1846a4e82947c593251d50ae0ae942aa7f7092c9fd5357884e4d5a9a8c24b26a12ae62188ab8a13f109c84f54f582ce540a307c4450c1d53ce122954ea62b08ac98a43d788820f5a969c36925a522ee38388ba916f052c45b45e58e0e1792449c71f112504b60af812ca9b7021ca6d54ef82be4d52a5bc0e9296d509e2109426a9230394a4853d588565112304c7130c1149963819264a467108491950898846422286ec42121b9432601d90c89faf0e4c9ea8fd6a9d709641c98340a9cb1c4ca0c43378b6a0cdc89554e3857a52d292bd25727554276171909ca46f48dc9d554e1857a4622a65c761212d52d61be93bf29a10f7630a83dca9531b6ca1952bf86d64afaa53d5230bf5188e31186272639522e23c86c4a86f110c81f5187849a461aa18c247041550ae2968142a7df05849f7429f87be0a7c1f154298836038c3ba53ff81e202da9fdc42d2ab14fbea5894fca6c706f491253618a2a12441f652af84164abc106535f83ba07d29aec68d05a52b5607480d1296e2b529abc5f3080547de21691f6a6a31754107533381fa054c0c29332a67708f40aa8786a65b1994361531f824e47f401095010406429a8d6c0ef0f7146ae07492249097212c26951998c7e191425d515981ea0762865c0f108f24d2a863c0f523c142ce07580d0915b093c4564097812e0254323509f8bd6129c201478981e21e2284ec2e100593dee015820c9ef307849ae4f7381d613927b8c68d087e198c3234f6f83aa3da60be802c9e8f05648cc480185ba0c9440083409e7f0b8417191329e6b198c99891dc9c4310dc22f4c8b857a1a72644c42308052db60af81ce950b110c33685670dbe1d12486c667286122be46c8750914b11ec044856d29d9218e27e85668f931f240d5482781ce48323e4c7c911ad207e07687b98112429a33ac6ed27fd183e0558263013117c62f889bd0afe26aa2f8c5850b062db2274c25b09d117be0f88f348ba705c43dc87a28aab06d42b54509882a0ee4248950889ff052c9b044b990c2153a1eac4b32156548c8618691096d0f3e1ef9523077a12c2195c65f0bb50c5e20094ef08090446088936280073b1c00182c980ee50da14fc6690bb5041e13e8646817b0ee4a8d40a1a6de02c2001c0031d8d0076212807c802f0214a7540038006041c082801d005232240af80171ee60284a8094d91a2a02f420e84150836103c7bd8f6f1eea3dc499d890d0ddd02f60818e73020238840738d810326020c01780d700820cac05e8f7129d61e6c3c3814f272e3dd205ec1031ce604047108193005e010419580f900524e5c7ba814f0eea46843d692b5026e123c2898400814301d458f8002802f000c0af81011c4203e400e8017004e12e407a95371eea01f47b7814f081610c42118f7b1ee214641dc81d1032253243d988330be1000e19580f90042007400b8dc3006202847bd82c9053e3dd420f80bd021239cc18b8ec702b2000c7b980f52a6e01f47b784230a0e3dc402294f3294e11440c19528800702f47638159053e3dd46e180030a0e3dbc1e78045007e3dc46c0842101ce54021e7c0211b8602f40848e731d8e0a7c7ba80030a0e3dbc2828f772a820c5c0508f7b083e0b24018832b00521e0c3c883cf00ea03b4a938d1508a2547a1e7cdc301f2008405e81091ce63b1c14f8f750006141c7b785051eee550416480a11ef6107c1958317006245743d4811b05d61e0c3c880272a7a345404180a504d6082c79a82ed114a3da2004c19929d5000e7638317017a042473980a11ef60a7c7ba841f0592370c018832b01f20084013800326be060c0c280751a2a3ddca9994e32a7a11446c08f6f007e45743c187a90fb20f5408f4003817a3b1c0ac831701423dec14f8f75083e0b246e1832b01f2008400e8017294e0474022803f000600243d48f711b021e5441380e700fa10847b795212a760f3a18bc0bd053e3dd46e183170a0e14147b78f771d8e035c01081592a6e54f427f4317862e3dc405e80a11ef60a7c7ba841f0592370c07c850926be54bc2f74509817a142418b8f71017a042473980a11ef60a7c7ba841f0592370c010802708523dbc1dc85551a2a532c41685d30be3207c1f845d3853e3dd418b952f1ee1155606b80d926a23b1c6c087a3036e033c416848f2a5e0fb2284cf7301c203747638d1529c6360218bc29f1eea370c01483170a0e14147b78f770842548c2e9847109ff) (ReplayFast.packedGroup 6 0x5b4449565da07e18f48a5565b83a63b9258cc63d20992bde58c84c115ed59669ff95870d89595e0bd90d6acab0afca6787e12b4134e61e68d38aca71c5437755bb8e2a40fc86b8641089e56eab28d4cf0fc1593e83a80c2ac9b19843b0873cac97096432e963e8a0700f401c8502ac930bdc3775647885212c2b1dc75b2c761d7a950c257056a4a82b22c1d31da946160bd91850439572e87095ca939b16044e655e9abd24132b21d3ff0a61590601d8039062558fe3418437266d58f6935963b2c414f7e09793deac771a2c3b6555782ae555ab1cc38b289d58de1f484baac6b1a149ed54a79072118a900c689294d457e3a0915f0e893ec6880887b0b6619547d89200a94f1844a5385d8a7874f0c1f384290d7d28de51b8a77056a2b2ab19c0ed081158c610c9128a65b416c996562f8d1a135c36146298e3a18a2a28c6232a49513e3428f7e942f285c2cd9450942f513c50b46d9a75e22fa316c5830e4d18a631486d91162192446993c88c5318b4314562d8396071c04780d0a5eb1a141c592f51efd58ae7f68fdb0a0e376ab14c08101b202a2b13c42b0ab9589629b853509ee100a79acf3523a9568e3bf95a2ac47025cadd56218e2a1d6a9bbc07526ed3ece7df8dd10a0e3ecab0fc70123f558767f98d8b034238f2056c4d701595796af283629b8b0e840bd8dc4ac370d4c323552784b6549ab0cc6110d85585e38a8e18ac2b198c26b95a6ac27135c21f8486ac2310a41f34a37857e0af451b47ff8ffe205ab07d31908115836ac09418ac170da492e486f90de16c2b04c16703ad4a66aaf84332531581e34785faaaeb0af4aba501d9fbe1cdc80e560588560f9a44dc89b1c4146563b8814b2329580e33385deac030af433d869eabff00f401d85deabfb1c5429955fba9aa10bc9315481a9024882afcc44f016957de0b5932c9dd3340c77584591dd157d6843932cabe707f414c40ad887e1a3433184b123ba509c24380ab015a0332af8c04d23ea14bc08955ef84ae0ad4ad055eda9da02d2af5d5230bb157a688b95e78c821bba312c2dd0dea1892af2c26106ed445e1709116abc7427437755e182da4cb236bc62d0dae0d02312c4f10c490d7e1b1835f05be0ddaaefc41d0f0d57760c18d0ca753563c9d4924eabb710dc44855d983263662a93d5270e4d18963888624abaf232c3bf95d0abab05ac45955d38096013430055d1857a0eca93ec38324f9573e03d822293d30e141d849df93be0ad44f455cd8e06496aae5c3890559572685584b0855f14c405c82aeab8f0eb477d55c58cd21762ae1c0fd02350abe34787130c1217f41bc82aeab83435409555bf889215aa8e2c02900564712adec4c11c4156ee088818087bb1c0c1ee55b98a0e3c7a996c37b25112156344932c8f1721543c5479784b60df43cb55b78042049aadac1b5039d55963f4869ea53301dc31042738fce09ca886c8b3057e50b2875c255230122762fe95650c01179e33d90e110f2227494c910c85570aac87585e6ab6704bc29e469da1c221e4155869d2533085494c553185c254c2ad8c68f0e2617f27d8c2551121372e21583de8a07372c2818fb0aa63097ca9843bf877e56aaad7c2bf0765133e2679288ab5300ec01b82948f2f05b4ad795a288a7114c34f45db8f2e56a42ed55af903241641a255ad804a00a40c055aba4ca4a8cad4c42d07bd569e21f8488a5771c0c95d50b98cc642e2ad2d4832149568e1c483b2ab43028c32e8272ab3f01dc03882caab3b0a5c0fe911922ed566e7688e5b032e3802accc24d0595565e70681a11aed56566b68e0503423bc27d7c1891ddd372e7d885050a163eba6bccd791c1e068479245039b96140c6e655939dc2380c0d08d6aab23397477081971c0533be6878ce1034233baac7c26105be0d941b0524f86ca493a7aec6791eb956367688e01034235a2ac5c329164956268409588a30b19141b04dc586c618fc32291849a2f1b942b7447f9b8a39d40c18d1688db11b423f8646ab13451c1b0429da9da02c214bc29701120a72ac3c0ef016d56161de83e4aafb04646e44a87950e3b3aabac67b0d39505ea0b957507bd373e1de83de950f36b40c28e5a947b55f451e8a869a3f373c73f81831a3d560e1948b26ab0301341fe802c8ab301ec2ac557f8dce1bb43af863d0add55f615f82b515ad3ec67de8dcf0a0e3ec251ec2bd147955ee31e8566aaf3469429e5577870627baabad41700f610b410585da93db0e0c1c289ecaae71944139557180520a7aab7c33b062145268409148a82f177ca0b820aaadb1c245da556b8cc61a3421f91dd0962536ca138486aad30e1c9d55567811202d29c3c895113d41de16f9387020641dc986830ea70f0b7c9d9820d00ee09249c35565884e18829dac6db2769492e12f924aaac7056c0a0555d86f60e1c5a240c9819212caa00c17b2801556690d80d501220d82aabc10102814fa69f4814502ae0c3aaa9c70b208e421c7bf862b2301553e221866322ed553615986c68b93194c37985c8aa97110c2b551178dda0b8c88b5549889245da89ec2df227a05f427a910724b5322e33d8c8aaa8f15a42b584fd089e00b2aa0c4fb089a159aa9dc4431f0154e601d806d007201ac19d830aaa6f4cd41865535805a0134a72553183fa07b23f8d0f723161fc28f4c2b504ae47a2a97c32906f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1df483f5103a20656f2645cc8b0e021db26cec7010dbe5cf2645cc8b0afe160c4d74c8bae6a1b6c099973b12be492c38186f10dbe1d6491f863d0c2e15bc90d8c8b2e72280c5c28aa90c0a3672b9cc653079a56f488088c70e55322e36d923f12be5ce45d58ab3105618144518c8aae77257c3298b870afe5cec463910117de2e1c4af87010dbe5b745d6973d8b124182b9dc57f24aa257ab9cc133247e5ce45d5860521f95ce60998b66ae6b5cd45af924b0e0230143b18a2b13b22f3c3808c070b06257c92a88cb0efe074c77a836515160afc1c283b2ae6b30149258a2b0e02301c5e797350b062762b9ac6f112be1c04603864b0e5622fc84395e113b146ce2bf90fd23661caa925d24b15b6492c6028701180e257c3258bcf0eca1bc436e867b057a5cd45af8bf30aea1cb487688c70c06181443c8c012c0213342638b8b17621a44963912317ca154c16685411f255cd615e837d223a4742b99c77723a1492e4af87010eda492cb99896d12e22b4cb7d952916b15cce062895912ae2b34b7d952916a1492e3b68c0317f303145f84bc187f65062446c2591119257e3818acf0e062fe45e097332e725cd4465877f17d25cec345857512ba257c36e8383223e0ecc53e82b304c20d94ac7866524964464323573b97ee2b3cae8c3832ba15ce63818bc117f21bc45fd9739117e1c9c2c189d0ae731c0c8239135159d5cde38596b0ae671c0c5fc8b5517825ccc4e857358e062f045fc930b17d15cce37c88bf210e473c567573182f6563ab45c4430add491696386b724894f6696393d92d165ad244ecf7904062272acec3592b39438e342825b072e438c37c488787f214f23d1c8870f45367605f8d9c97f31c0c3808bf8ae5f22cc15a942caceb418c2c496752ad55cb6aa78588ae5715dc78f5729825e069ab93c69309615c960479208ae471094202508f8b1e423a83fc59320fd5c862c79258a7c71bcc9f1571f81e60b52873d0e72c0154662189518ae3b40bc39b8fe89ebb0afc7ae45a9897e162c2d451558b1a1c248aa551b8716546ab8dc8bf208e44d2b8cc6c30d8e19843b3571784825c560f3821eae27020406051ad850e46b2b88c5610ddd5c3e140823ea6bb03a4998935d01a55c362289522a30f10ac01e804701d2461ab85cf931b8e141c7c2412582be0492173c2e706c5499e0a980fd24cd5c2668081891b5d5c1e1c28ed6ae0b01c409457038b4a3e72b80c3fb0e31455e26b868d22ad5bfe39b8fc4adfb21e440742538456094ab7dc3a128051be637a862c8b971be42e54009810a00222cfc19b0b3d53a606d94e88273018c09c56198cbe5862b59c7092d6557362dd95cca5c71be497156658dea5992b09c6632c2543f637c90fca2f30da48bc4901808e2402b7cc0730c415a7eb4f9288adef1954b6e56f59e4a36ec0c48d0eade706d468b432385ba0c8c8e7505d8c6618dc82e87588c4b15fc31256f1885e1392b03c7132c0d4536221866d229942660b6859321315bbea6d90ab2c255bb626b84b0add7092c18556e9897a1222907c701241d5b9e1d1875aadcb079c11355ff8cce57fab6ec3cd2db95b8e30885dcadc301c4272568d8d225a32931c07524c55b7eab380b5089e413244dc43711355b7625f8e20971b15cc5c652b38e060b8495956dba316473ab6cc679098e1a6ab6bc3c90c064842b6ac8230ee55b4ea54873ea68703ec9a156d184b60d027aec64f1eb95ad638b96b4ad1b5a34b3d56cf87760f82b66c4bd0d855b2e2c495bead93131c34f56c7899a193c34f56c58b2241fab0cc6892c314ade34692b6a8ef053ca3b56c3aa1612daaedc6592bb55b062d986550e3e1a1412d88908e831c043a056bf83fa5422b5ec16b20bd5aee2668ae2ad73164489656b7874a07222ffc6890bfd4afe33792bead1b0ffcb465267a4ce047a129c1dd04a607dab5ac3ff0a79482e2b4856b0dbe482ab59c6830b2e1d4ab58c2dd28a30e4ca2856af8c6e18f43605247a48e2042142c275050a191a6c6d21b1b1913a634284e89b1b02fc2ce8d8ca3df18b40b691ee96332c648a556ad84c20b2ab55c25b01460adc1a087812ae55aa60b59288ad4f17ac29e56a58b7a4aca8a6c587229a1cf22fdc6890e2e18442fd56a386c21bac7b84d178892345c09956a18216051ab4fd18b0e5548de33b9236ad3b04ec2ae569b8c664e54245842909d55a6612690d0a7670b7c189810327655a5e1fc83c68bff197c30885feabd710d4a2452b389ea4aca191c219101a200c19145ffabd617fab4ac42309c95a4e0138180a403198437f9200acf713d4b3d904ead234e2c0a3568f89ea15bcb4390d6ad1b1c5c27a853d0a6617ecb45c13b2abd4af682c8777257a0d02b44c76f2851467e449919f22e55a1e2218588ad0b056c0a1568388621392b40c67724ad59fe12d8894acfb110c2c3903eacf71c5c1ff93d9271e14f2ab5c4d72ad55536044953288cb028c1e6865710f644043f390fd08ca568430184bd2a9936fe0f88dbea63b0e5c342825b263959e604b8180acef49ac31e903e912b1a1c21b8894aceb418c0568588ace718fc14d56718cbe1762b37c66505310f6e1ed83c6a793411c84393c8acdb199414d566ba3de1c9ab34d5ff00f9599e07380ce95ef09041674ae995ee2ba2b32c57f2405598ea918534acc35614a66856eacbf) (ReplayFast.packedGroup 6 0x2ebc16e8501063d14ee82f973d03824772280c701073e301c05e86db0d161d7c56c825b0e3e2fc424b8bcd12be1c0c36f86870b3605ac0e081b5037e0d244eb853d0a6e20442bb94270a7e1df43e0818b0b6216b428084951ae10c7e36f870112be2f341cf8c0715b21b6c05e8bf10a761a2c3af82dd04b61c7c24b85b30de24a744588bff27b22ebc343859b02d607040da81bf0692275c29b8811210e15dc29f877d102e0ec42d885ad063e12546a9459b8b664f4c86b8b890ae20f3432a85ca8a77203441e889302d6417c9e990d7175e2e242b896f6892f02f4380839f180e1a2c36d93ca873f1c0456c839b0e02192c5ae8ad90a761c745e6895f0b661b7c24b8b89079a19541cf817b2b1e417c5448baf13ae028c21b88950b02529a1cfc95f0e02125c5c48655179a0f3456c86850a761c7405e85b3073e2f8c5f885730a3a172c5d7451d8e061c04b3a439f8e0228a44af849717122f341e68ad90de21c242cd839f11a6214c5f885730a19125e380864b16ba02f438186dd092e43ecab5449788861c043258b5d15b21a1429d871d179a02f44af85b30db62ebc2ce817b043a563c5f88be3174a2a242a0870909e25acc32b88d511a6224487086310a3a0fa41f5849717fe0ac4344928c8b3b1c045d78a290e1616743808ad9017e192c5ae86850a760e7c3e488d502d64384ac7883f15111436278850c908b3f2479c4723a0be06f48ee973c8c971c0456c895f0e462ebc422864b17c5211616e870b0e022b6438e8bcd12be16cc37886df09e222c440696bd11251c8e16e870b0e3a1c045e6895f0b661bc43918be309e2489cb5947238e022b644af864ba26a23544689059112605ac826843508865b045c4450d8a8214322f2c71d0d0610dc448880f11aa4b0c1a045cb897e226a29dc7010a762d742e583651512095c56c45cb8e0214ec5ae86e104aa0d840bd835b0e8e0eaa29dc70104b62b62192c5cb275e21da157c6df0db655e429941dfa2520c941f495b281930e4cb4f40bd855e02f45e4867701921c2c4af8701179a194c37893da81930e1c15740bd8c96211415786f10dbe077c5fc84430ace15bc2b8853b017a2e8c2ca8a0d02f640dc59e40bd855e14ec33b895f0c96211436f8bf90886159c2b89255117e411c2b780c9017a1c242cd8f7f143a05ec2e3c39316a102f606482af0a7619dc4af864b108a1b7c5fc84430ace15c492a88c710f2221443d845103be194c3788bd32d1a2fb430290ed0b8e1a6c2f280e3017a213ca7d40c9855e14ec33b895f0c96211436f8bf90886159c2b89255118e221432986f10b2a16340648a192d1a288c30287070e46442c87682a313d5032642282af0b1a192c36f8bf9088615bc0bd80c9169227148718ac481931b7c5fc84430ade05ec157853b0cee257c32585670ae2495446386530de25a34064889924ad032630280c88a77211436f8bf90886159c2b881df12be192c32982af0de22fbc5d685950b1a28945ef93d90a752fe60ef8845055e1c045fc858d1b3a2f7c8da8bac9b3b192c5fc82af0e8e1c043b1857503be36745b384e3099a16248134e218c0a288a5fcc1df0e021b7cb9e8ba291330e4c5ab453b8a762ff2261d665061322fc823956883bf211415785910b2e2f4c15788450b3a164432581df17de1b7c2b385710de2287410e903716a1077e15788450b22110c5be84430e06561421a8637055e1a0c4af864b0ca61d1c38e85b30e020bac2bf83cd2cca43fc463896b12de21ec88095db21fa4b8c710846313aa08dc20e81df0986028c54181f31f621f3c18487830eca045c6f3464b908a1c045f8895f0e02300c32582af0dbe16542c6859114522f8c5d7905f2d1a48140bd8bff16ba032446a83932255032633b86df0db6221443c85e50d360fa425e853d096603249b148458e0222645f888451fc22ebc2639103260e2fe27f0c70111322fc415787470ec621148198fe117c540ce15787470e021d8c4af87032d1a481430b9032a2df15045f151038aee275a44cc95f108a192c44c872d24aa160c4e54899855e211433b8899117d43fe325857f079a440cb324899a08e43fa422c95f0e02300c32982af17de1cb445f9047113221145d6489997de0abc3a387011806257c329872d117e411c8b78bfd0ec65a342a9889917bd48163018605258e2ffa81bc3932d012fe61578845870e44b241dc6770ea10abe157883b17465cd438086db108920ee15797350e021b6c3b68133018a2eb2157c95f1076194c92582af1426289433c8a1d098e15d492a88c710f21a7c5e2c2bd13d50abe5e28bef15a6164c05f8bc910760abc36f8bef0aea257c36d9255117e23243e2877d211e16b45ef853f27a614dc0b59728978b257c41d8bf9098e164c3298bc527c6322e2be89be97f35cd441d8bf9057a0e2405f895f0e021db491f8bed0c0a40da5fcc95f157a2b345e2c6530b2615d426393e10e5920ee380876d18062fe4b9a42af8e020abc56c8701055e257c9258a292e6a1b6c41d8baf108b1db4099483b98062f345c483cd0c9620ec9478bf09077211441d95bd0b02275a157d7352496257c37886df19162f245098b6f240a41842b88abd0cf6480c463887921c21a4c32982bd21ce5484aba84bd178a180c15750e7a1ce480a902cb6f172248142c289bea40b1bc45dd92051192)) (q (ReplayFast.packedGroup 6 0x5cf427683e70c2217fc7bc880a90131a442de80a90dde0b845e0909c8fe302a418693ef06251f2e05482df2c82147a395c2bf13b91c8e7ba87371f1d1c062bb908e8de31db491f46d5887e5bb232bc68b074649aa325c76d018918ae1ac90808a3f147cac745cba47a446c83e45c9a50a10222d5c71f2cfd16760f182688b3718fc331808b015e522a2a3c38320f914ee13c941c8a3f5674927451d8d7e1b0407b84e48a1b12f42d84501827614da24bc1b3104d0c7e34883ff2d6a06f425d425d8ade5a1c2b4411782f641ca064c5770ae626c205ec6830d0a2a5a054c0c9015202f418f87090de25ac2064c0c90de20c7c4af8653015202f44048ac481931bc405e831f12be194c08b825d0afa02a4380968f02d6032205ec0a9022e02f438187010dbe1b7436d84970b2a16442c6850113f224b44948b3d16921a34391973d20be14f485c956b012a05d41fc8d828a03045c05484970b1a164438086df0a0205ecb47905f1739140608b80a9092e16342c88595017a283428e8a18892f0c7c08b80a912be09742be925508cb22fc8238463870e45b21bfc38b2581097618f895f0152474445f904704b90aee2ca92c4815302a4380876705762a2c1cf837f16bd0e7e1b2958f02f645a21bfc0a9063e045c4af8653179e0dfc46391010aea0e7c5d896dd171622fc56d8443210e1b7ca248892873f0dfc45f9087017a02a415d8a8b0dba1a341cf912315b6473c5af439f817a1a3405482bb1516199408b831f179e15d44af87030e022e2c1e6876727861624804437f8152045c18f8bcf12be194c39642bb822e0c7c0548bcf12be194c396837f01520aec5c586df2d150dfe1bf83c911921f043be80bd01520aec5c58663022e0c7c5e7857502d6110c1cf8a2b13b2062c0c685070136584c2438bb1097a164c2d5439f82d622fc84380a902f622345af437f81521bc45e78117063e15d446288530a1a2f9445f908705762e2c1bf8a2b088641340bd91c116bd0dfe9668ada857702a45e7895f079a114408b831f0aea194c38086f12cca231c462910110a65b742868bb1236a2f9215cd135159906b61c3912b16ad045e08b8b51035a272a12ed135132506b65dd831f12be4744463910110f60ae42c284510152194c05e87010de20f3497181ef035a1d9c12e8a7885732df418f895f05725ccc46842b9817a198c36e84430dbe0c7c15c895f0ca61c0c38086f1159a0e2cb1c912f0e122fb45e98689043a59d4b4791eb143a36345d142b981522fca12ec4650146424a0d6c261035906ae3a8874f0c561b5208bc31f0152257c32986f12a4a2fca054c117063e257c05495291599045e054831f12be045ca948abc822f02a408b831f12be474445f9087017a0bac37881ab2bee0dfc8e888cb0efe0ec41d98239056615d4464877d118e440443d868b0ca6413c9e9904d0c6e0ae4499893516ce164c2d79191097a131426485490d861e0c30187cf0b9209743f842b9886a18dc32983cd2366117c30196cc835702a408b831f12be4744464877d0aea423c45f95f502da271208bc31f0152257c08b9529017a1c0436f86db156627ac29d94d2822f257c18f80a90aea474445f9087118e440405e868b0ca61b7c36e96dd022e2aa487590b8822f474445f9087118e194c38d85b30d0e096c44995eb112102a64af831f0ca602f438086df0db602a408b81ab167a2d04a6985750e5a14ec46489f90efa423c5a486df0e0202f429d87032ce906ae05e868b12be0c7c32987030e021b7c36d8e190356074c15c85010d162e4449d8939141a15d439688c90efa423c5ce926b2e5a40fa15cc4490ac626dc3af834f119d06ae36d80bd0d16386418f86df2b1e15bc2248b91141a29842ba839e822f02f434587010dbe1b6c4ac895717462d44a69906108925cb42b740a992be0c7c32980bd0b661bc424b80a916a2045c5be857f079a10dc0d5872b118e21ec88092e308c607bc0d68a790146272a0d6c6652b1e0d9414b41ab8e3609545668895117e1caa08bc6db0d16386450e86f10dba272c85c953b0b06095453c8acd0e560ad4ae588c68153125c05e868b12be0c7c32985b30dbe1b742ba9255118e232446591010efa1f043bf96dd03562ccc85c8255153a1c6c3438891087a2ccc221892b124e15d42b789a3070605ac83e818b031a0ecc08b82bb057202a43c987870a8e13142d841ab92be0c7c329857524aa231c88096dd11961dfc464877d117e1f1405e868b0a3e06b40d586dd0db63864a9d89e1279641f20d5c5750b26423c1c480bf259a06ac0b5958f27a629c20d6c6df0db638645018593211e0e2405f85ad16ee4f7c0d6451f955202f434586db0a3e38644f5451f817a198c18f895f0aea4954464877d0d16423c36f86dd158a47ac9354497817a1a2c4af831f0dba1b6c5dd8b411c32284c6458abd0b26194c96693e314d212fca9d8b6e873f4b34559431f8e020c7c0c88ad9092e2f3405e87030dbe2fc41cf8be30b1e1c4409a851f10b61f2c0d680bf175e140683080ad0b110e7e18f870117e2064456c80bd0a3a2ebcb4781d3017e164c90d8d7a815b02b4ab5431f817a1c041cf8c070d161b6c514831f1c322d7218fc70114522b645e6895f0b661bc438f82dd063e2f8c2788711116220348e7431f8e021b7c05e86db073e301c345875f0a76) (q (ReplayFast.packedGroup 6 0x1a042ff8a25072a096c0018219112605ac68b8bad017e0ac43f787f3100621241c8928f17be4f4c5c345ffa47e2b4c5fe92ad0f2e0e3c10c8681101e203432490e1110a200c46591b722e646fc541860316424afc95185ff1805249ea418408919b0e049dd48bba1ba14d2392c6850e490cde33e82590cba0cda329c9d517924afc1b4826116420cd432983292af921be337836904c24bfc3a2483fa52a1c9a1c8c39111991f8634984ba8f2f25c44b696fb16b2473c56945ffa3a22fda1cec5910b2a283215bc85310dd0a5e327867b056e5594ad04003852e000a139d12b221222ea001c00316a209cc12d8acc84e7000c5a8827317e62b343428fd6857309cc5f9867716fa272c0018b51057229e412c965485732df4566800316a209cc34b876b05722fc495f8b1b05b62eec5f986fd12be2f4c327825b263a249cb1f87070c062e8c9638bec84e70ae45f889cb073a21040018b5112b2255c3f08bef159a096c33d82bd0f2e28746c68b1b015236745be864f191629e4163866f26e215c45dd883f2b7a2e8c22486930c8e097c131827303aa2fb42b085ff211936766c68b1b0fc22fbc0018b5105722fc42c3844326e215ac53c816b2219363656687e117de000c5a88d838652538a645c2dd2d551f8656687e100062d444078acd04b6221415c8bf10ec21a2c3308d8305661b043018c8a9b070ae45f8876100062d4491f8bed1ae31a041394c8b85722fc43b0923f22e62fb22fac70d0be92fe6b6d887e8573272c0018b51159a5b6c15c4be98152190422795e293bb579c2b749b1815213d438a95e892bf13c4384862892771c1c3a943238e1e0c8a49cc44b019612ea496c1191ba5249ea6896fd2ae922c62de85bb0c3920fe1e483cd24ca2fa2392c725107e1b3c98d483f9efe1b2c39247e18006473c5a8467fa3f6110c2c39070873b0e74408800316a20decb688acc873b000c16e8b5085731be45dd429780060dec5a84273871e50d48e7427184960832001c29714f22b3415a827100062fcc34282b906ce09ca193d4ed015d0ae65f9829714f219fc2e58bf0800720fc0014271959a0a5c53c82b500060e7433f827107420d747b682df2b3e459ca958b1a84e7462458d427197e60a5c53c82b50cfe41b415c4003873a249c13988b1125a0c9c1948b1b01520c347bc81ef24da0d8432286430c7e18e414b8a79159a0ad412b915b143a19fc00182cd2662091c165820d01ee532c5f8865b04e21f848d482ad096e2e8a001c003254a47c2496c273052e29e456682b503a624b498c95991d8d24b61399644916309cc458492b866a22361948ed484e709cc58d8329066a249c0e98a1d0cfe0a5c53c8377189a3b5c1a68acd056a3b14166868b0cc24cc44464273924e074c50e839d0cfe0a5c53c836713962fc456682b504e6398472d8c3f069a0b3434590b913960e7414b8a7916fa561c0518cf484e70a5c53c867f056a095c32d92cd20fa061c139881a924f19fc14b8a7917e6249c4958b1b06ce2fc42e58acc92570bac19a832903a619fc1d58ed6924f0e7498188b185be2c6c19a83292c89172e342907d0b96205c36593ae911b42e44e582970c8e57e414b8a790c8e42e42248b7d1746028c97c439d852e05ec0e9839d069e05f44464899a492485a1cec89917e605ec33f81d31dce0e745f883671636226e19a92da913305ec50e867f11321a2c9358bd30aae04d40e98e0691330a5c53c8bef159a0adc0bd867f03a60b34764489581520c4c187824924e1223653c8acd056a2874763959f235604fcaca467f870e2fcc1c2883f143917d633f85f48a3f11341e3429793960a5c5f883690a3d194e095947525ed0e7639087470ece3bfa177c2bd2b46232a14bc29716360bbc50e839d17de0e149ba439d85de28743298be90b760a5c58d90fb17460e745f9868b0bda113c19a81d306522b3405f80d51ad50e763298be90b7643ec5d189cb05de287414b8b1b073a1a0c92188d511a243843bb887716fa54ec3448acd17da02fc10c82b10c4e4aac2c18bba90ef161432c92aa85df272c14b8b1b0dee1c8416c883f17e61c2c0bd83350ece0ca474082b9159a234c97a87fb05dd20fe4ac89572df5194e4ac8957107e0da4329876710ee5bec50e4877907e0da45f891d111961dfc14b8b1b10b70e1483c4653907e0da45f88653052e2c6c37d895912ae21dc50e96fb17e60cd43858329070e48dc9ed8c9d17de1a0c42d487797e22c6c1c292e723a1216e87d8ba2909f05ec969483f9396147e14b8b1b1776046441f86e10dce1bacae0851e907f0a5c58d89cb17760464130836128ea147e14b8b1b066a0ca46e4429792b2255c05482df2b1e493c1b2851f052e2df4338884f058e4afc41f93b2864b0d94ac782df2576527c90c4297909e255c4ac958f02fe05f4883851f17de193c228924f06f20d940548261257e19bc9b887cb052e1584339875703de08245dd925b17e62fa43828324909f147c3b6839e907f07f4889876a8f930224016451f86ca19943e4883f12b2255c28f47c98d162fcc3448bed0e0e1a345d18acd249e0de4ac7816b02f61f2450e483fa49e563c4ac89572a9d1f2e1b287ca907b110c2c38554904f2fcc2a08be489b31364a32480b815201b401d803900d655ba2ffd06108921a441fd83c7096212ec214847101d6) (ReplayFast.packedGroup 6 0xb1ca2682fd0ed232d253cc2ff28b105de3b5931119be331463a85c514f105ce0b98177220d27be10c8bc6921f0e144f743638c861bac2e085bf121e24441bd8a9f21e60d8a5efc43317bd241e128890697bf093c4584bd3981a328c22c8ca8979333746164bbb981231241378c44975b083417e829a974701b403482ca970f20b41f64b7d88ea0f825acc5bd0b7e14ac2024b5198ca171463e4b218aea15e45b94b1b82b2073a569d46b18892b3637186e90dd61b740dc81b523f12a0e2dd85bd00ea01cc30d4a798b762fea512c699192528762dd85c105022756123820c93973184a528c4892e331c42e28cbe92df19042dd86350b7e10a424483e492db123c069496b821252b24acd263125b10bc2754907886222c2459c9d9164e04645e748939cda061c68847ed8fda36f2440c42f23191fb60c48d108fc71f8c3f64849abca0d7241fc4192425207615a82bf120d0f3e21683ce901b3bec39b8ee6901340946cc84932031200e6ca849920251fce814901b0926366a2adc06300ce156a3f7c71509ea148a3f0c4490fc11e5e349843f09751bc603180670ab91a1e346804d008e10fc8b1467f8d1e1c4cae94673884a10bc2584653aa824234aa345ff857a2074b0045cb884a4d642958029080115161c585ca8a470124026853c8a431bd497a450da42a030a279c5a51ded13a639b876c887b05ecabf8dc48723145428c8e58863f02c405b866529d90076026801c855b08642fa888120b2473a0efc9d5063e000c0ef8b59072205ec0e982ad1e4a15dc5e4431f83be2d641c8817b03a60ab418f8b870b0e1db4795439180060c7c5c3844303be2d644b8896d087a5bec8268390887b0c7c5c38c050ed619fc0018bc90aee300c21e968f17bd10f62c6923a863f13cc21e84e9063e2a0c56982cd056a074c76844f3887a13a418f8a8303be2d641d0876b15a60b3415a8f9889d3077c5ac8003055a13cc51283a1180a16442c684e889e70ab4001858f0b2613a65ef904f175910f618f8a8308a2077c5ac897112da500c8a482ad2ace2754051913e863f077c5ac831f249e10f2250c66f0e8910f659081df16b225c44b6833506521284b7d843c894330143b59164887b28940e99706863f10f40ef8b59000625c44b6831f06d219bc4ea857b0ca61dacb7d87572b12074c8bb85631e490c7e1bc8c0303be2d643b689d5073e0c7c590443d83be2d644b8896d055a4524ac7958906f22c841b48c0313aa0c7e001857b25ce20fa156c1df16b2000c4b8896d02f605fc0be8a25220e16542c78593180a2f7c5d684f50e2a4f740999061274e1cbc3b642178146491c45941df855a085c0ef8c050006164418f8bac855b000c1568b8703be10f45d684e3097e127e3b59028887b077c6028217063f413c0b5831e855b0ab4b3e8216872b15ccb7b42ad9792077c6028c0313aa438c569421783be30140018bdf0b1a2f242a992d5055a000c0ef8c050b1a4b54b8e8216863f13a456942178ec640ba0efc00303be05ac10b8bdf087a2e1c1ca86e50ade11242a992d5063e2eb221ec1310eda077c0b5843b8886161c2b54395970e085c5ef800302621db40ef816b1792154c96a8573063e2eb4224869329a615ac39b839515a6473c776881103761df42868530863f123c2c584bf09c6407a10bc00302621db40ef816b12e225b438a90d7209e26c482693d30e6e1cbc5d68b210c822e1c2718bc92b82275425f892c842b413431e926a83bf2b4c0018217175a077c5ef858b042a154c96a837d1ff1085610b8bad03be2f7c001858b042a10ec0da855325aa3c820efcad3042e2eb43438215000613d438a82dd071e224c407880d10222214401877d03be182418f85370a7e1bc44ea967d170e12fc2bd85b088770cfc1d1431f84b6000c09781bf144a164c05f908a83bf13d45fe92ad0432077a10bc21515a61a4c10b951d06f2112412d8893101e4384442831f17fa4ab421d431f89ea112418f967a842f1a4c224821515a6096c098897112da085c830839502f20e3c9538893101e4384442843b17fa1c4c3048809036a2c8419a876d06521cdc76a443b8d0208641589129017258da1cac00307232f7c512858f0aa64b54939421797be112400186e50ac2534c5e4855325aa085c512858f055b40b42bb89d4842f000c2aa972b13a908560988003042a2eb4224904f0ad62f7c2a992d50eda1cdc7424215842a000c24782ad09c50856001897112da085474e8217175a162c5ef89b116420cd41948e7a842f000c8278bdf0aa64b5474c42158006085c5128391175a1124349904f096e417c10a86e50b4a534c2a981bb1ccd0e4600184bf170e0ab622193d3042a162c5ef42178006085c5d684bf0b262e1c2218214842f000c224904f042a163c5ef4215800641345ef855325aa3a82098cad30bfe289412d8395087a203c87081312296469c91f8673175a2ff405f8219056104c621e880d0c62200c407884721c217fc512839504b6000c4b7896b17be0e440998bad0d0e02fc15682b1042a04c45fe868f0c020fa4953800317be163c4068631087504c611680bf0d0e1c341f5821702610e463898bfd04320e4221ec79717fa1c4c0998bad0bfe2894001909913a910ee0018bc925aa43d2098c593093e128426284c9087a10ec09885230a4213cc2a296888f2f)))) (q (q (ReplayFast.packedGroup 6 0x2ec64d8151022a00c437586dd12da241c62180fd000e0bac188811b17921ea464781fb183600fc06d915d18aa03d40ec816702b22faa0fdc0bb022a1bac36e800706222f246478c9b075a244462a400798aa02ec64d800717de27bc63e4007930631b44838c4301fa02ec64d8151121e046c3d48795191e001c607826f12e1001e07a863b000e4ffc45290a6800f323c4c18c6d120e310c07e80bb19360544487811b0f521f4c3d2896d0b7a09ac0fd9315274231f4003899b132e216466149978176326c0a880310c0e2efc3c14983920e310c07e80bb19360544487811b0f521e5408a85bb0b822f241088c8f04d625c4607828d194525c604180df0149243e4838c430176326c4b68151022a00c437186e90dd616ec2de85c10b7e1b741768c6d194600ec5e4820f28c6476c1088315051a323c03d8cc304d631f460780df008630f43c9878726f6273c65c946d23f1241e05d8c9b0b76170462a80f5120e0bac1768c6d2706083a483c0bb022a1bac36e8907062225c464d8bf118da303c3218635191e0a641378982920f31544b88c0f132e02ec64d896d02a200c42dd85bd0b82241ca318211062a330c1358c7d26b6010c3c1899b0c0e2662483cc5512e2303c4cb80bb193605444cf8c1b120e06d465b890f16d9241e05d86eb022a1b741878c5519362b3461a831b120d2b3607a8b1a933f02ec37581150dba0c3c01d8c551936054402381b312d6330461a8bf72686068c483c907196d25c662a80f50176045437586dd12e20c44856830e932f036460d8995836650224b8cc5501ea432c65f87b9132a0b1c4cf8575132d25b62dd85bd045208f411c8cc3191e1aec218861a920f0d3c1d140bb8176315243ec29906d91f6e32a887c817702ec07a84088bc701ac0de813e817702ec62a41d78e6e0dca05dc40917ea323c4b88c7d03ae32dc15180bb015e1e44034806101da039c6078c1b0bc6020405281831886512c60d8cbb0c76190466084b7034a12544f341d7822a075c034806101da039c56681d283af05944b88c7d17ea323c11680af0086075c01895b5039e310c0dc81bb186a306c0a5929329d1178e2dd85c104d609bc9868c6c815f32ec07180dd01c202bc64741d78816300205dc9710f5e00c463e804316a230d40a58bc3120e1e0c05d8c03197502ee3ed8c7d16a230d40a58bc30062010c3d789070f06035c07d81d701ae1ebc417842f084610c465e8cb91986532428c85e3032202ec1f9896d18351f6e63e8b51186a052c5e1803100861ebc483878301ae300c3ed8cba9807038c6478bf58a9231523edc7af16a2241c61a8c7d0fb620bc0eb842f084610c465e8cb91986146478985e300260fc20ebcb51186a1ebc07d86e30dd616f436e81d7197a519c1e18cb9299206445fa41d796a230d43d78c0302d222dc0c881d6920f30d42de85bf081630044838cc3082632e420184050952144c6608c1b034222da5f5c40b0dc61bac2de86dd197a1044a338bea980316ec2de8c0098072fdc66041d783ae31525a8cc0316a232dc0ad947d18a9300e0ad807306753006a788cd097fb09349924b5186f22d425e1c22d0462323c5e18cc297ef144c2de85bf0a2e146c65e972319712fd68528c5497e7010c118878296db306c0c88b6d2e264d9c08d4bf193de31f45f78c54939f102c4e7841316b32d6465c4bef863232dc18e8c3517db03cca3f4bc98dd61b7450e830f262d2f0e2dd85bd295633125dfc0db075a315460d8911922232da057cca31836303c04380ae96db026c5b68bc9037e30d407d8c2717862efc63e4bc3863a2f0c64d4beb878632e25e4c0f9188603f407f8c27186a00e402491f2978742ec6514bbf96da03e404d85bd0b82012c111806d23e606d462a4b6d996e2d46371863b0ebe0e1c0bb490f8b7a1704154822718f90d8e30281de82ef05dc1c1817706f20d8c48749fb870a0dec4fd4ad3a87e51024f7c5bd0b8209041114969a52652ca4b3c0e716d925861a7837082ef05dc56d49118376074a42cc5bd0b82091411141778b7a17041138177074a258463d4177a88216f42e0822702ee31ec1a78c7882ef25a40bb85bd122208644b381730756326418e8c531866056442c49698b7a25a4488821912ce51040b983ab18a63234a0482a5183125a62de85c1044e31ec63c834f28812586600821915b5142e2858c5682ef05dc99594448b9316ec2df8c828a93059486d450b988e178c630417797de05dc17e944c82ef2fbc53c89ef179216ec2e4896112e24c4463994a317de25a40bb869717862fac4e78ad30a9230a428594c319ad15262838549265e035c2048c1e95a7273c6138cbd02a64cbc06b840918a9273e20c841f197917265f789cf265217224e7c96912e22d442de89cf17e2178c60049cf80f62fbc2de85bf2912172420282ff212a519a4b8c5bd0b82508a2e4cbc917da25a44e189710b122b4c32086350b91270e5df89c313b615d44e74bbf97e62efc2c18bf497e715f42bb8bd097db2fbc4b48737179e000c4b8857713b12f265e78bed17912fc665c85c518dd2fbe98c840918a12fb60b48177262218ec31a94930d8125a64b489ef82d20cec03d855c92d325a49888cb32622090c6408cc319b616f453c8c2b0a0e27bc5604969a62249c4630491192d2086448841778b8216ec0bb8249041a) (q (ReplayFast.packedGroup 6 0x17cc70a82991cae1b0c13784af11e10ac601f8d5d008638743058c3b163612b40f382b1043d12be53d86991c490ac630580431c3a2d442f98e57007e357458d83ff0bf230ec2568255095e41bc2548e4d0482389436186991212253438882b112e63864a69892506f22002158c03f00860e6c34282b121be1d4a5a8c60b0086387401f8d5d163630ecb7284ac9637034401280230122024c86695cf080529fe21184a909d529ee34b80431c3a00fc6ae82412931289621184e78952139a50ec0eb084612a4a60840283330664a5949efa60202a4a7e49cf80ee01ec8fe8127015255c24e5c2792499267eb45858893370a1c1bb4999aac222da02ac05700aa208c30649978b7a16fc64449838862260a4b5c3b907d92296114823b047a08dc4528c84817716ec2de80ba921f104c8ae48a58c8616ec31a85c118ce2eb4a26486181d2537a2a8c25122c10f9635e876c800b001448783e4896b03fca3b43e5896a00142dd85bf182a550ca388997133227bc62380e907ca011c01e85c10b7e15446048087005a0404617831d292a31322a8c551189a311c61294608aa3026c321824d293a4ca4a0882ca87cb318462c841d183e154460480e110c20f940a88153189a461c62d43e5933231144f78c470086318411b8033007a16ec2df87830f22229461f83e52a8922964f78c4701d2011c4b58c2f0642537c62948618aa231844cc863b0c8616ec31a85bd13961b0c5dd829914f60d8c53f43e588a20f922a8cc1f0aa2054c4cd455198b215440718c49008e16fc2e0803d010e00b407286e90dd652440668861022646b462848618c7619042de813d2b911546a858c611332311411b803318b21074452915d10c211f49ea8c5d183e107462d85a70a0a1542452c5bb008a22924cdd3d518b52666a388997143a31424cbc63b0c6a272c4b6c6c303bd1f2612890d0896b00142de84b5091e4374a2284290f91243e64b94448b93052c9a144b58b9200144cb84b50b762296a138c56896b00142dd85bf096a10a407a88a507c211444b68c11268e0644487496d8b7616fc21483e10b7a437426b8451114a03d44878191268e185ca2e8c12896b001405c863b0c8225b425a49978b9202e4002863b0c820fa4a3884b5896a26da4c8c51b2679243e48781d0930716ec2de86bb22fd25c666f8a2519a925be03181d892db18ec32085bd096e4372487c079288917262e49440914b16ec2df842916f9172645285c90dd20014320890f0acd172600285c912de51122e4c0b9000a18ec32085bd0b9212dc86e896d0f931f246678493199525b600293d50b7a437437486e30a66241c5ce891199b2244428a8517186d2446664851b1871241e0ac92ce914b229405c80050dc618ec32086e90b7a317c60f8907096e316486e849518ae4f5462d948d0a6614545ca490f8b7616fc044847d24f654f2483c5bb0b7e10a42e483e118ba11d40c48c08914b0014081944500f2049a42cc1b103a11f2624a8499198d02969a280a482e34fd40b845e38d7a23fa108c4790b1107ee0b1950283e756dc85340bb8d6e185a005c47927fd00160028c2700163154057c15f22b1004637186e90dd61b74008400b98aa02bc65d8cc1000a309c371863b0c821ba42de85bf02be074c0ec819100ea039ca218c1b096e310c24a8403001632e429e8c350a362e52057ccbb1982001461386e30dd21bac36e85a5197a0046a5f89dc801732ec6608005184e00e431d8641009225ac0d88c1b096e12545054007836e5452002cc550016323c05d8c9b0022001460780ed0016323c05d8c9b02a216f42e081d3032206d40dc81bb188630d460d8cc101fa2fdc09b87b303b21e7403b822329d231f2002c007000a060c6218c55015e046e0da81d2815f02ec0058c8f193600461d68cb6801702ec5f88c9a800f02ec64d8115047208d46478bc918d9001600380bb193605440028c3501f6004460781f3023602bc00541f38176326c2dd85c105d60bb46368ca3051a0842008c005186a03ec0038cbb0176326c0a885bb01c2002c08d82eb05da31b418a831d18f9002e02080bb1936054401887a922ba334418e885918f900160038cbb0176326c0a88031009207ec45287a9120e001460d803f0f061f3c0058c6d05da531c08d8c4301f200440f985e3181e09bc5f88c8e8bc717042df80370f91002e0038cbb120e00c40fd80bb193605440028c1b007e1e0c3c888a50f52012408a863b0b7618d42e085bf00762f2464785e305d6046c07c800b01fa00b46218089181e029413582712192330c3618c7d0d320a944c845e3817604545e48c8f007e326c0a880310b76170418a9463042231f4661826b291d00160038cbb120e22943d481fb009202ec64d8151006216ec2e085e3191e0014636803b12d6310c07e811b05d60c54a318211194631f4661826b051a2fcc607879112e1001645287a90bc6323c0038cbb120e07ec02480bb1936054401882ed298e046c6218005002225ac3c180370f9e303c13781f28bc7012405d8c9b02a204545e48c6d05da531c08d8c4301f2178c4b5490781ae03740708c1b181e315446dc087036e0332452c007015e00c40038cbb03f602ec64d815122ba010c63e80bb193616ec452831518da0bb446d48a5822a1bac2de86dd21460c420fdc40b0836103c5ac8cbc800f) (ReplayFast.packedGroup 6 0x249605493e8924702a49d947038ca24f1a2edc7030bb52486ae38ece92370e1caa9491381524f323efc2310fbd242e2e092b292070064219824f233923f6183970e91e706840a580fb0a36003ca42403d8b4a00f2478ceff1e5606946be48e9964e22cc5458dbf17f5239eb8d920291cb1c24a28450f8dfa143a470cd0d1e2e237e22c8f0291bb3c646bd84931e2120762d38f18901700641328f68900f455c8ea824f09ae1a3421f84b11e6a109c458480182124f94912431181520c423f2ca130006150450c46138c26463a3c2c0872a6518b600c95188c4309bca62800d03e9003e3ce88330186003c1f6461581f653222f7c161245d178e01780e10f09173e01780d90ee9170e25480ce8a07058cb13448b8b2a4c1c41d44738dee448221ec42f0bc50cf6018802f19c90c8e0b189ee83e33bfc1d68ee4826303ac9b540ab8ce2098c055829880df02a4171831280db053c09b406b899a130459c40698cde0a5414d81e3041d00f60a985170342153c8d788b68073006402491b0806f060ca6340199216006401b8928803300e401e801924ca2574a948322807300dc00c8039100100de46f8019921600dc15e801880770e8421e40198032077a01bc06d00d60cf4034801905a600e430a876d1ed5006648d862d12ee00ec01e803711ce01b4035833d006e07c44b280190446242c403895c806f01b4035833d0646180c037895d0c2a00da037c90b11e2470c4b24037921600dc01d806d00de170c098861d11e619948e888bf210e5344494826105321ae491f4323807225d20f8c713003201b410f91ba826300ec13582b503e22e8c799403980d201b419182d30cc200e44ad81312da50c8e1918473103a04c401c8f7c88e704c44ad847300da01bc492892e864700e401b803b052a23ca098c03912b601a401b803b00da1d84169829511e611cc4ad8761007254e401d806900da0b4c40e895d0bde246a01cc06b00d201bc281836b03b20c8c09887370aba255c5d1803911c2173c48188e906fa0ad4b97816b150d0c8e03580690a0607641b58ba306ce00dc47e88e511ba0ad467f80a30916248215cc37b064504c6245850306ce256c40586e70eb645441bc8131018a0ae2281c95b08e60064036806f043e140c38995b128661882281c7e500da256c239806f0c3a140c33087610d161b04159890b125218541bd93bf239d23b612d8d708a071f944ad85030262185447641318262248a476c90b1252538c48d450380da01ac19e806f0e6e157430a850312891f96036806b067a256c239801900de0da447687610e6e18842ae821f2b6218543f2850328f2250a476c06b00d207641b48ba300da0cf42398721006e00ec01e806f1226187430a8fc71d8a3ab46808ed904de17144764913a47e256a3f2c6150a06240c4a089130fca23a2512c7371d9d25ce39b8ede92b718b44bb492f8cc21a2c3604925a47e1872316c90b226a18b4239895d00d201b449782d3121600ec46a87e7124a24a488888f323d2246c1b39538924b24bc0ef890b0c5a23643bf88d120b20e2ca68891b124a56bc479494d830639da316c62d12e924c616d931c925f242c497838b0e1658e446c877f20f924be316892f12ea198449888f318fe0984494493191e624bcad4953912360acc485892f2a721854a5a492f8c5a25d449788f28b9f15dc2e7492f86d224a4485868504b63f5a492c06900da0dac16995a892130b4c14c4725872e1c92316c62d12891c9612d872491e3197c47848f7872e22e2316c62d121523c601d803d2dc518b637a913511a21ddc31688e091df1bd4b9b48ed91ee11cc47648e78cbe1772245c66d006e00f422185870915237e16f880a90030dcca9c47539b6e342c0c18e668d5f066c0c98e108cd735ec0cb8d528c2b0ca448d460b8b1e4faa2e7c039007a173a2fccdb92bba39a22fbc58f1e41173e78195b91b71173638a932689cf399c2838da287d70fac87a40a5810203640529712895f100c29e44738dfe57fa167c0a922c2499416a865f0c2a59a2072c043007e182c70e8d5d01ca17e467984e7059e198c33490c91212385472b85cd1c4a09bc47888ef095e171472684731c8517360748af6859f039430582cf0cbe17dc2e68e4d0086387427380e5059e197c8648e150bf233cc22c88e7125e09bc2e28e250d5e395a2e6c0431c3a139c07282cf0cbe432470a85f919e6182c21186b50d5a5b3c7128e571c8609bc2e288ee859f00fc6ae860b059e39340758a24859f0b3c72b84af0ea50b3e33584e70bf233cc072803f1aba010c70e82450b9a173c7218e1508b2239c1378e2501d20b3a3a9c4e70bf233cc47889310146237a335c4e70bf233cc0218e1d0c1643244848e151cae12bc4ad89310b8a1d4cb678e4289cf17e467980e50086387430586710cca19ac4848e5709ce108c3a98e4d095e24c2273c0e50cd61994338803f1aba182cb678e431002393407584e69003182c0218e1d01ca199433589091cae19c42fc8cf3095e116449845f981ca00fc6ae80431c3a182ca4884a91c9a200433882910cca19ac70a89091cae12bc2fc895a9213091421385f30c35200601f94db1ab91d4e21184211c9a116472145f98b8a17de72182b188425b3a072c03f1aba0ac40758e4d01ca33cc0748e2500e6010c70e860b043e08947bc81e70bee))) (q (ReplayFast.packedGroup 6 0xaf45184a2f857a28ba550c69715422abc5524ce1881e405266fc04d084201f266ec249062529f61378a7c99b7036c06f8ce099b3056ca864cd782a6052c7064cd58b8218d437592af0621243e022890e99a303ac65e4ccf837e155a665c66f2a660a62664c4512a89331e45b92ef09fd331601a922a9987039c0ec4303882a0c0a660c6350c82121a3d0c493002e1e844ad4bf383864d02522c1b926810bee05482fb0ddd175e2eb83e6929b010c01f8d6691e73d341168f6a91c708c411e8eb490f73b041178ee2905706e49f9478d847a577a1f9c51929921e341f9480f92fa028c4f0478183be13342638b668a731c5c29c46afa39236c2335c7810d5e19aa3c0cd611bf20684735471f881e1244479445d88ba1c7c6a584571a751c7e22c845b201111768028d4308ba409a381c7f3092a12446c8467d929a34621a4c1df0dce0d24a1989d88693330416b870b263a264a17bc71f04b621ea0f7c2f703de33040ef867d1316082466081ef05ee077c33e898b26e227443c08cc11056238c65f82d70e06203c1a4816b181d21ee33d93872c0120ae660825b13251e062c389ae8e0721ec0f78a448cfb09648e087810e050bde17b86e10cc21cfc3b089d905ee1b8433087450b0e0bdc37086610e7e000c661882b03de26bc33e898b04122744522d2e3137d19f64718cc1197e096432e91c11fae58fc324867d136e23644e98bf3148a163492289c499871c2c65f88d3289e264a660c2df134532fe1c18992997b10a4276451f8a3e00b2519cf29030a36f2161c16b2b7d0b0616182c08d370afc519445f8c9e21e4880845f2dae1a6a65dc6fd25b918b60b280f50c5932e60549648996f1d8495f4019808e0062105c1e3041532a607f841b18c92bde0a981551b5d09de13b82890959002624980090f420fba433c47d26950a16078842910cd08860f08221009610b42ea90c9050a2bdc9db4ca38212558a472c2db0dee239264dc0a924c130e61be8c389933009c010826883d307a41114c938ae6409a647cf0108ba3422645ce5906363f125a9c4bf14bd29762668a5c969f060c6d940e981d201f2598cb311a9233ac0c28cfa96632cc475281891b512cc60c181871be52b2ea0281cd038e039c03e42e983d609a401082e8848b012c122807c83cb322ca0b83df03c90ac6158964707cd2abe56584c1155d2cbe26684bf136927264e489ab098226ca52ec4c114b92cae7ec8dd90a0e3fa2035c06b16622d3a035c06b165e131c59545c78b8e2d4a646d4bd043d07960f285de9437164c2c78ba0942f28245078a1f0b16286a504ca170b2a16442c68a08991700a401582e8990b1a342984c8391ae1df4b624c81899a4c1a63fc7770df131f6170820c98f713d4b29496984b60e5c1a2449da65a55a224dc0a906ce457a160c879108e131cb6c82c1093a126c209896898f30b6c1a04be98b2a3caa460c44d17d121fe2d788c110fd31d62bb83988db31b6437c42978d0258c212bc257052d246e42992d888a719dc12c82bf0702533c6229337113e114a311c3870e160b7448d8623117e21fa4afc6fd05b6257a639c07924dd31c686487f5214531be12582510621229e32e8f1a8feb1844b38400d81b61fdc3fa87d12342229c00680c098db0c34170821e84fb11d41ef40a181e209f4a7680a0987b036461e4c67805e037c8ae4c65829e153c8d7806c98bf0384aa24c5d870e3cbc2314c5b8c6e18f423794ed2a652a9e15f82b5154d031e24a80c698b30e8493f4c578892418c86596c298ab0e940e34c53872e4baa626c2470619311e21184a91ee524ee33e893a988b096433b82bf2ca255ca299c2b1299a58142994c43a3ba4e24b0a4c3f8d12198432344dd89ba519261dd0752a2530e61d991b9117130de21884ec986b193415e911d10fd30ce22083c689e3143c37e84f08f17193497e915489e313c43c546cf87023dfc46890590eee1c9c367906492d713044b54c2f8baa3aca4f7c39b13dd2206112822700f600ac2014019803222020b9c01902e526c600c89b097d300645f4401d80320072616c0192291194e00c86528c5700643154c2b80325cb2614c019256d309e00c960c983f0064ac44c1b8032423260cc0192be1304e00c958098230064a014c0f8032445a606c0192a9d301600c954898070064a9a4c01803250025fbc01922792fd600c8f4697e7006479f4bf1803242725f7c0191edd19d600c867497d700648a24bc980324202456c01911592f0e00c944a977f00648a34bbb80324c4a5d6c01923e92e8e00c9176972b006482b4b7d803247e25b6c019233922d600c88b496b3006481d4b51803244ca59cc01922312bde00c911483ab00640ea4a7b803242f2016c019005901f600c807c93df08644f749fb8d160eaa4f7c5f522125aca4e7d09129a925de37486e50dbe5a42409c6830e12162c3a5906b0b51081600c842f102502ce03d8475016608141f34975939e01dc03d812723fa00a410383e292d7196487349658dea47ba01ec41b0079188611986208a1f15dc287480b812a202a42cc15910b125761c389fa89b310fc26c40c98aea03222e1c0eb0b85256e206896a925f1d8449744f789ee5a5a4abc0d92e252516054926c928702a492d430d81520c32189c0a906250c3e054830e81cb01040724941815241da494c63d2d35) (q (ReplayFast.packedGroup 6 0x1042ee87b308a2319c63984cb1e3930be826904f089e0342510d3f70415238e1dc840d07e120fe65c94fe8bbb06442898ed31a22037c6de8d111cda315c7094477822206041a893a68607238c19e8f1d1da636f47728d111cda384c62f823900821e4c18187a71e1200dc617420b9c16032474e842f272e1a5c815851324c652ec2ae84ed02ba11c41058191107e384a105c0c91d3a1a5c217926309da15740ae807712b2382ca5d8ec108e211dc21f92c71afa288495885dd2b8a1b6c74b84a70c8e0a3c1054f2da09e2562510ca211e593b06912904e9d67536c3dc81cc9d3b382c93191e11d65382e70580c89d2f13d429e4de98322074a6ced34b016233d6046904c907f0cf40208d111b7a3cb47698f09029622dc11d80df107d315e45b91972a8914962928d9c987f4f4c2c44527a41a35f2064cc3f02ba03248a98c3f0a4e15a261fcc571bd203240e98c3f02c6557c7594c579bd2032461f943703a6498c78e8c57269631bc83189c898af418c7604c3f987e190481f4c3f81921a5c27a876b27ce56ec1a5967692f316044bc448b871a122a613d28319e9286e2ca8a1a89bb1a3426e45ef98ae413a063c0dd018d114e3278452820b04142f745cf807e173a4d8c091218912360a5848c925b03b4496427d885209f2220c5bd187d08ae115935e87b711041ed46d58d1a1b52400c1bd10011a76372832289ef1fbc4d84447888e13da33dc67b0d392276104889c9833009c60c4bf78062499a167c24f059d25fe38b8c2692f702a45fb497992fe25ec2ba89788983130478e4a05a9da28126f4c69720c650dc27140c98192435a69ecde91d2e060c69e487da482548c29e445d9d6a125467143e381ea13aa064d4370192498c9a540c9a0c650dc81f8e9d0c6e13d4a5f887d01921cf41f186db0362059ca43853c8193498c34b84e323c203221f1c69712b221f41f18485297e117261dcc3b116d07c60f88ed29e7f17cc4404f358d2e1daa43ed03f0c82191431b9541286e595c0bc81750d2e498c9a593e70ed631ec3f78bf129fe21f270dc31b0632386a78ccac10b1a2ada502cf19214d27fe6f281851d2916064ff8a050b0228521f1d22908560f8cb024e9b862e46640f648e1955e3b8222bc45711c1323e9c48f328d331a6474d445788ae323a799cf251cd6061c6874f2f857a0afc51a4f119e4a39ac0c28dba83df0c2c0f7830e99eb3de411382e106191a6673a86991d4d33961ab83a688f711ec78848df91be34322fcc5f919ca33d40c48da299cb061c0c28ce49e37439434f4d5198fa084a671cd5119c6060c6b24ea99cd2383c0cb8f249a0f39b470981971e552e0e07592249127224c79449e79e962e0a496d46f1ec9218e683900e900703d449647038e06279c15e8ed28e071c0c78e40898112218c0c047f38e06200c3f94e6586e60dc414683109c9f03740718d849c2b104c6334d7d9c263cac0d08d7c9beb04cc37290609b27364c0b4830e9b270c3c91183129abb00ec1b84d4b8382486a66dccdb1ab927fe2c2858313fd341e24c8d9293573aa46fa81831a9524a67328e151b69116e9ca80f51251115e22d84571a0d26a67278f63063a3eea3f6cbf10625117679487ed1e350326794845d0fda26a406489aa9e37272478e43e3890a19b4914848908820f8a78cc67104fe191a789c14b02a238ba788d4ed214d2e565ca8376946728cc7364f0b830634b2780c67104be0a6277bce411c3e0c647174ee3845e3d5a76cc28f24693b1614395869d8313044e48c6f267219aa637c7ed1e51186e34b837706e657344a182df0b7a25c4637861a86bf0d7c1b94eb59bd635040c18e9a9d6742c47694e4ba3164eb2222ce4b1f6e0c747b04099888a02620f4d0a303d20c42757c3ad1d8d31f663e830e9c87390c7794c7d98fa0c2a756c34f06e535261d68f7694172fc41874a01861e0c2c37581068983352450084c114153a762158dce9d330b841884e09808a0104704455982d215649c04e1da9da387273dc25f03a9395e14491cc9c171a5c27440ab8dde0a3c0558bf0972b0dc45ca8f8081d3093c0744dad9c1e3bec0ca8e6885173b3c7058dac84f309e414586469c9b18d4321829a9c873b1c34c8eea9c5318dc9454e258c6659ca710cd031f5e36c270ec4430161272634b89c9165e131c4d3428f84f60a3a1f0c42b07c138560c18d089c17062467f4aaf9da20eb477e4aa1857e2aba516c4cd15d90a8615f82bd14590a467148f9b06423d12083c291020d09b615e8aa0814b09b415080a49ae335c46d84d759e3235d424c8f0a91c7238c6cf814d1b5d28066a48a009bff1a5c57484c72d7537ce20297269b8b010c0208dfe9ac3358407180df1a11339e0188033005e339a510ce21144136fe18d83211e9136a618d83211d69342e6858d749b3b100c2df91c49aab01046aa472b857a1caa6ccc61f0c2e092cb014d958d2612dc25984470809364618c8dfe86971d541a586ee9aab010c01f8d549b1b012c120807c9ae33b541768eae824300c40904d6987f65392471c1510296380a43dc8e310f503a602380e89acf012c03e4991832e26426b0ccff01c23b2a6aecd6901b233fa6a4c4cd098e27f269dce6d1afa064c7094d0b9c16068478c4cfb841a0c42679c247049a0c42675c2e105c62fc460983c6955f0af451c4aa5857e) (ReplayFast.packedGroup 6 0x396e05a80b727fe3b14b2c8025004601d403986c70d12505c30e4cff9cb63b3c0c38cfe9a033b7c6808e5ca00b5c2476f4d01830e34027fccaa714a929be15a8a6e9fc306dc25b47ff8d1a536c8ee8d5e875f0ca415e838304320ebc3ff91be9fb300ac2024fd7950e0ddc5df4a5187061a04950487790ee485c5284c018e524b4452b4bbf82f62efc600445388a6296a7e4d3c10d3e026c21a96e892bf2dbc576895f16ed3f1eb7e96009f63306c0ea42b1ab0a0ac2477c15b273914863858520914723bc5c743bdab564994012802b077a075236bd47b1bb116ae843837d0dae16aa3f1c3830d021f8a402c8a32ae91c46b0990ab0da917d63888219070620142fa4c3586fa30d27d7cf5d277a43e2543c17b293643ea473c6f711cd212e06e884b256915b60bd8587022e20f42b686e52b822a1a7bbc3791eeb05eca028c109edf3fb471e85171fe51f8eaf787e325413da633191dd2dde1b5238ccc1b20bd120e3b6950688db02dc853847b24a211b4331808d09050f0e38c83c29ec711a466648b9874a3bfa2eec3970bba22e27b0c5f90e6e1aba250c36909411d461c094550ea12d3e7308b4f1a093d7e1b8837305c207f41884e418dd21b8c7204daf9b5e34040c18e5c9eab49d4b7a4969a89e416c4b44e79874a3b9a720c6eb1786277271ccfa31c720c747aa4845908a3db270ece411f5a0c747af4d1b9a3637240c18e789bf318dc31e8e1c832b065477e4bd797ae39840d18df89e973b3c2d08ed09e734cc433090f09cbf335c6db4e4d845e08e47a14cc1800a0f2466049e587060dec4f24bcda2de2f32109cd5105e6084a17dce4d05f60a525c4cba70af22e225d3cba716ed13ae03c807109d5373e19482909a472c242a08b1294fb397c7914845908a3ce453e8d228d6b10a492043558852373a089d15b06aa099c089802c8d531ad435493309e9318dc31e86c29e8f48cc86194b89e8b48942594a5da18a2972757cff70b4e3ffa74dc42d04891aee07b86bb186d397e79585a51e392f5e0cb819d1c0d2ef607e85d32b852e9e2a08b6e96ff3b9c7578ed494ef112473d8de494bb09a42ce802b1d35287e607830e8ec71d8c7f9459994122f5c50f8599174d294e5298a5d14ed273668181871cbd17c62f88b7f139a2ef2798c541138911ee078847b27fd39ae76e8e0d063a3aea0cace6b032a38424d6c9c913592c865908efc9e5b19b49b649819302264a78ac4430892138a784c0f126953b6603a96f8971b104c8064b219df2168477d4b0396422e345e846f38dea1bcc37b8b029d83191ca76859c97132e242b98bcc9d3b090cb8a4e1f903a387a74bc0a922bd26061c583891301382e7058eee8e871dac3a14e55904e2ee42a08bce9af715ec5bc4b659caa3ca24d9cd7b1e5116165b2858513653a563b38ff29c3f3c7c79285a51e2d207670f881c9d23138426f807c9d1b01e4b704e6d84be00b2705ce0b1de1395679185a71e39207640e8f209af735ec7954e1f8b42168c78a4e0b8b423bb26bdc5a11e45067e6bd819f1c2133363528ccc9bcb19948984375815213d41ba4d9d8c6e18f43624d739d26378c0c18d349abf536cb214d33a1d2479436245fb9d5635340c18df6862b0c542fd90a2965f378474881831a6526b659789ac9a1f36ec68781831cd534ee11d8233045a3cc269bcaab071e2cd2490c9211dbd344624486a50c8d33ae72a95d91d4911ae2358ccd8d62191a62fd001075a3f1262bc433085e1b0a629cd5f054a387a609c68d09752e5676780df1a192a0e0028419081a3332510c64117864132502c8d10ea122be32488ae9333011c02684b292170e3477e487f8d16585a43ec3a12c41219e32c8579097e21fa381c1191b751b460e5834f038919f623486c48cbb1964392461b8cc658ba2f5c4bf261117961948c5c8bbb416c62945d180465a4a274c6830cba09649dd85e50c921b448ff44af8bfa12ba260d03524c645ec2ae40ab81561a5c81893770ab912060ae9626841712542488d7281933ca478e85a31e5502ae34b80c909d202ac1058971218e318a105c0ab0d2e50f45419438815702ac0b3955f041511de20789988013103c004446f9bca34dc0c18e9487fb19f46e343039d1a34bc0c18ddc8157032434b84e901921a5c1058303015610cc931955f25324d2c43390ad0f7201dc0ae86690bbe09fc30f86db0dbe5a9c928437599d65a92055c0c90606082c21986972abe01dc0ae861f0e2e0dd405585890e721cec27a84770a7a17ac04b40ab81921a5c10584332abe01dc30f815d00c64a6493193970b0e19a438b8e9709ea110cb4685eb07fa4d342438b950c36174405543758d2e082c219955f00ee187c38b815d00c64a64064830306ea162439c873b09ea158c0bc96a50a7a21f467585eb1db2177a1bac697041610ccaaf80770c3e057494c80c9060605ec33487171d2e110c0ba81790bd6304c323890b04be0dd2181c0c90d2e13a434b820b08660324181902b0bba557c0ae93891a76130434b820b0866557c03b861f01920c0c2ee815d271240ac69d9263090211bc50285eb0d221c0a181c20b08664e5c34b955f253205a40ae8a211e3a0c0c26680028983413c2604a218d2e3cb22eec5dd24c64f4c6ce45dd9442082c21993972abe05a40a481910d2e144c7698dbd1dca344470988b70472)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x63608b837100061d9c0c68ff30b1a1972314c57d1af514462bd85fe831b063408b80030a2218a42b884d70d0e477406586d317aa4a5c45f88c9210e1f0438381190316063c0b5809b198229da383cb3f11ee2ada369c58d12361d2c44c88e5153118a608b80030a2215c46f586d3023218a42c88ba511462cda314c3710c511b4e5c78b3f176e164434182db07021bdc95e8a048a23110c08b83710006297428885431dde375c2aa81191f9e0e2c55b45438afa15dc5db451186e21c242c6891b1fde15f480a8abe831b045c1b887691dea063428896cb036a0e1c7e94511822e000c1b88769031a3fcc2c68ef528f62f546ed857d02322cfc5d98c35156d063608b8769022e0dc40018ef528f6376c08c8ff30b2216345c7411780060634593818d17ca150c0c681170cc205ec28885871caa154c38386d30e6e1ce472d9583066a347476e8e7d030651ec6e6470786d21b4eac183351f3d14462a1817b031a21bc28886d28daf01844b746d39cf639542a98e9f1e3e4bcca3d8d450d97060c6f74511822e19842a182c102f6063422185110bea25245ac84408ceb567c86d45f595822e4c5e382d9065217d22a1c18d164e06345f2818d16be2f3c2878851210e534456d45118aee0464413855314ba37ba12dc5531dd9063608b825b031a144433082c1162640342a145118586063612d818d1626144480683991611150e57685ff15f5063612d8b130a2244940c6451187160e04546425b822e096c33082c10bca16442c68b9c858311249e8868d1eea403c374862b0c8d096e16081170bca16345b58b4907022b145bb90250d0a096c36986cb0e0a1c1c3a68bdb0a86214490081190a220f345ec46298dae3bc22ffcc83220917ae5d380a32719177634185ea85830b0c160858d0bb90b0616085dd8a861c341c08b488a872cfc55b956d12610b0648d8709157a17745a041178582045c2a18be105862dec32784cd0c520de42ff8ac88c532554608454383be045c160854305862b9c32784cd0c522a422a1c677022e0b0416185e50b22150c79791888a870da48098b7510750a8633b94e1156d045e0ef82c1022e150c1508af10c9e133433a83790bfe2a5233ac117123e30422a1c2c1022e0a842a1856d8a1e215c3fe92e88a872dcc32784cd1eea0de42ff8ac085430b0c1604117822e37ac48c82c315d615ec60882a1160d0b0e0bd843a85430de41cc41178b1a19dc8aa88d511ae21e43be8deb022e0a8464085ad0a822b92150c17b0ae215ec43795bf147e37fc8ba411782f6161c08b886f0dbe546c15088fb059a15b433a42c18a861d0c160854305862c4456e8ae70702193c26685ff15210b0e160854305862d1c596864f099a18a454d46fd8b221792314c38b0bfd0b0e16085430f7e0e04161891505b62ecc37e8119068605ac82f84ef0e1618a248acb75173616443a8c68326110b0e33b83811b061d44984859105b60b0c48a893d08922adc08c834302d615bc36f86e50dd257046f688d91b7924f62718b8f1e3a0464a3d8dec922b0b6c39787371076112455b8119068605ac2b786e50dd257046e98db111b331cc8ac483b89c62e3c775811928f6374a3a8c4cd15450b0e6c1867707020b6c16185910ea256fc0b5834302322ada3a8c4e316ea2e3c08c8d6885870e04984875105862dd23dfc2c10a862daa160c54305821d0e58b8be1169a360c56442c18cda161c3a1836d0a860b0448b8b1115ba0e043df859108762bd40b58ecf15222c3c38389688f7f546c54842c18a860b0459f83870e190b062c383810e1a0b045d9470d8b0e15dc08c8a5d1b710b066c18f191b0619dc1c082db032220ec3a888d511a223640b590590efe56fc63c83b107662e3c49f893d0c4e18bc19882c08a87150c593876b0a86453473d870d1cf62e2c75181de8e1b2d6c59a8b45099a0ada2a1c76b229a1c340ef854316651c363b5914d0702257c0ef85438af632021f5c70d07d506362c3858d0e121d3c1cc88d111ae23643df877d0efe16bc2d683b3076212f4071854304723cb404d818d031e24545fb44cf86f60ca4267491b8aee246a6dccdb9107a3782751cd83099a2b0415bc50f0a820ada48dc50f0a82246a640c58d190245526f5c58d0bc92d862bd857716c135a66f5947b1e2d350e80e902296d715ec2bb8b6a96eb2dd45b184cd17352dd62638b749787060c7514a5da8ea04ac27e9072915f15045c848998e962afa1cbc397115e5b4233fc67f0d261124323826304be07546b48c1a90ef0e849f886e72c150ba6224900f178605e43aa81c10fc232142118ccd0d6e0ba452e4811aa0e06d477a434791320b6c12c8347102219243e088cb031a21dc0518b7891332cb45a580a3113135066a187371a8119765a48be316ee1974562417389ae1a1c3468261224605cc66082872d4540965a48931158940663b5914ca01b15dc2bd8ae496e315f45b84e7b8aee15ec5b94bd58ce210fc58a8ac712a62d2c4988bd51d9e42fc8068e7aa02b15dc2be8b0b12622d0a3a5c7090b1a1a143a588d10eee234c42989310a1e4a5c5a14f679ece3f1418e8e58a02709840bd93d106d2410a5b8c5770af62dc2807c047009a304a806c0cb0c1d402633884490d2242fcae9826304be3ec2767c67102f205d42248691217e097c3298c1b0ac20fec28f84710961) (ReplayFast.packedGroup 6 0xba416486d704b61cdc3b0803b088620f4329836d221e159c304845a84b7000c08c825b08ca045c17487610006046446c8927273251ec6918fdf0a1e1a4c298950b037606cc1d84465950a0ba608b8d5d08ca000c08c81170eda1a2c19a803b0bca31447788ed51626162c57d96cb0892137418f85e9037e0ba470286651bca19fcb7285f5863a3ada2f4cd03005e112476a868b0d2e18245bf86bd0d723bac29897271de6428407081bd215608f420e8dc51c0a3ba40a684d48bcb04640018465273240342c48d231fcd119608b8d5d0006046412d8465000604640da8907124e4e646918f9f1f9a0c6c71a456da8363602232c0030232096c0018117066a1db4345811927320b24221856f1a461b7c37286e91f3e119485c8e352e2a151e18e8f528a8b3a246ec81831a55143e6ff8af884b7348c12d44e981de272c92841778306375a08cc1170a1e046419a800309d203140da85208233000c08c81770aa60cd41948542856f15dc15b45439dc2062c2d08edc8a230cd476a41778232045c6ae892a8233045c01d811702ee143c08c85110ec21cdc16481b50c121b5c1b68443221e194c2b3845ba2d618fc376822503da0a3422d45118232357408b4119822e143c49381b528f60ca46e4803b023254bc5a0450f866a1444001850f09d1148643981de8a230cd40bb81170006143c446843b0eda0dc41bb868b074209842f4450f82ee045c28783a10a2220f41b84511a8f6143c9cc833502ee110c2aa83291f46346c7cf84792e05143e0bb8117087658ec372968a89df42540af8cc3039913a61948ee48907374474081831a410ec69cc938509060ec2267cfd31f4e0eb47be448389064b5c15e939089073e7c1d68fcc88cb05649ce43b19b8634540c18e7282ef000c08b8177018a154c19a83291dca3efc7e285a525ae3eec43996f3031d06367dc85a11f6905de08b81770ec20cd40c683af8af615dc5b7437d868e20741984347897a387c39b8ef10b4a3bb20c6c32903190cc678b87371dd506360c5939911b2063439b82a19f465c0c7cf418d9f823ef42d28fb6831725cc76a417782ee000c08b818b00760dc419a958b1daa3e8c0c68b79173e12fc7ce818f9d1a45620c6c58b175d062e08b8177000615f494b88cb0efe00ec1b88335031641e41bd83831535062e194907906f63e8c2c58b3c82ef045c0bb848307420dc4b65876d102105de08b833502ee562c01d96cb08920dc426e8ed503b206d40d9890700f201dc30487e1216e373a0bbc117000615f494b88cb0efe5b2c0b5803b065e133c54e4117822e000c0c5818d162e2ca4198818d03160a84570811700062ca42be8177164630d454a4177831e06340c582a115c2045c0018b290afa247c0bb84d70d1a321485c8b0d0196095454a86f506fa59ac88f816b14ee291a0c7c1170006062c0c68b29162e2bc40c781170006062c0c68b290afa2bc496888bf210e0a8457095f72d950a8608b8003031606345948b1705420cc657f858b06610a8608b8003031606341504331a4b22c32150cb29123e3dd47eb8379161a2c8c54a95d72615063e57f858b10cd063608b8003031606345f3857d252e23143fd92e917710636001818f0afa4a5c465877f031a3dd41bc9078831b000c0c6818f0afa4a5c46288530a1e22fc843818b168a534478c418d822e000c0c7857d252e2314429850f11921df40c585af097a063415089991eea3f5c1bc937517950a862be929711921df42d788c510a6143c465877f05420cc4433832f15550cc62be929711961dfc55a832f870641e2150cb93098e2f2c56082a10a8e29aa150c1772a761a242fa418f8316045c001856d17a1062e0c581170006063c150817b2d960cbc2c8858d15e90cbe08b8003031e0a840bd96cb03160cbc58a8ae710ce2bd2197c17b2d960cbc2be83310bfe2bb2198cae308ca4b42197caef0a222bf2150c18f0316045c001818d0b1a2c545738add0cb21c94548418f8316045c001818f0b22163457a8b15122e2c042a1930b117e411c3118add1eea3f5c1bc93ab03bd063e0c58117000606340c78b1516021194985418f831e15f4384844324b21e2c583866305822a3c579854525ea290c37985ed0d1227bc582418f961615dc1c38398831b045c1b88e948317062c08b818d06ee000c0c7817b2d9617942c8858d126e2efa0c7c18b022e0634001818f0afa4a5c45f90870bca16442c683af2d9605ac1a38a4b07024b820c7c18f0b1a2e943148a732d9605ac1a3418f831e18a45bc8b4b14e60e041a384e902d65b2c5cf418f8e12246c5b88b4305b60e0449893c90e9e205c43588d107660ec42d685af20b223340718331065e106c52c88f511f232041e0418b822e000c2f2858d031a0ddc2a1818b1eea2efc1bc88eb12a6447c482418b822e000c2f2858d0a8616440c6837705424a5c46288bf1192214c84387c1075e062c59f88cd14c9062e08c818b031e05ac04d905f0dbe13bc37286e92b8232ec6ed83c92c261da21d7cb37119a296a150c5e5022e000c2c68be2831b063408b800302f60a84b6585e50b2216345d28b63155a18a447342a185422a1c2f285910b1a2e945568b8f0a861482150c5e5088605ec2c681df0ade150c33b86e509f619747ba900906f21c2c15086d9158e0ebc5ee465d974a3dd437b83792d01)) (q (ReplayFast.packedGroup 6 0x448a3b1c0ff092a4ad43cd87b100da22dc7df93011ba1076e369837704d6045c22d82c900d220747cc8eab18be144c0c881b91cb23d9c0a680ff043e08947bc813703b61c5c79e87b502721f549d08df68da7133c22d80690ec63e9c7be8851036a1b4a428c117103b000cac18591209e1d2a3fece3d1b163e9c7f9831d0e963d6424c88811fb9116e22d8069103a1a52267c4cf06e205ec26783710ffa3dd2280d37f0a0253623fec7fd192e133c1b88069022e06e427a93d327a2087444c94f71b391ff626780690ffa20764b081f08ffb133c08b837100d220748e58a3310c61ff240ec069022e4254368813926021c5c29a8a1d0ffb367482644cf80d21a5422d81b5099d1b4e1d68fd28d2b01a477a41ff83fe1b62309d0011ff616947fb44ad895a3e322f2ca7d001626ca292c00b1465129e253869489d3293451c88ed150112b67c48d851f0a1e8473b40ef81de087a150c6392379096e6ce96832d5d05ce294852481df184c11340b18822105c8014069866a01a408b80b101de4ff40d8853502e613d483195410a6e1c5c64b840282e7045c2f2806901de4ff405881b10a6a06cc09286bd04b6530c3b3887f190a000ca9182a12b061d2c3fd8591165503be08b825b016205cc07784ad281e5bd4802958300061644831874a895b17940b980690d7a17ba077c173016201a408b80ef286e4d2a148c23d1dc505ce058825b0ece1cdc76a825b0ece1cdc0bd883f1cf102c608b90d7022e01a405880f327fa0b2436b8c9700fa04ec44c40b18522096c0588f610ecd02c612d85e500d205cc02486b30d4e02c436e8e40816303bc0584173838e05cc0e24291822e096c2f28069212a071c0e293010a6a1acc35383a502721b8c56a84ad04c2567c8fe4173a922536ca858173074907fe148831b0632385a058c4e9053901a603485e504b6045c45186612cfa418c81f90d72cae191431e844f02ea02c436b82c9192e06c40c786530da65c64398836d199653fc0ff96a50c3902c63fe811700d2435ca3a833504b6214408b80691146435c81f844f2cfa02c478492630bdd1ff608b80692cae096c1d246d38e8a4df440e45ef9c3e000a2a3cdbf1c3638b22a2d23110aa089a111c7fd1cfd01a62a2886f0bca096c08b817b0ac6088c346968d201e17bc51088a30cc21cdc323833528ea0e9436996e5059206cc0d884b718261adca91921100d2354436c838711d1088e2a2811709ea21bc12d88a30e6e0cd4a3a8003110e230c1648c970362063ca5d85350a6e1c5c201802b0446151a461c3351eaa3b54446d5830b221d2a443c8a30a8a000c39b886f21964d2caa692630a1d151608b904f209a221c43785e511461cdc4468f61192e063ca5d8544913313d429a88990a6d2236a3d888d23fa3a347a448a384b61d9a44cc7171185223684a9301038a14d421381390e2e100c01280292e0a0342443c25b298621bca4b825b022e2efc8268a21209e316c32e45458a8a000a43fd67d022d21be08b825b2cfa1d9a369c33516fd0a8e15186d28db31b647cd4867a09a28846fc486399ea0ce2287ceed0a1e3bc242bc5a50ea5214e02683bb18350e3e1c3838e90a340148ec883f870e560a149c27f0526191a41dcaa103bd209e0168bad110d207636d86df0a6d204606e8495256905de69481771d0d1ff66fe831d1ce11fee1948b088fdf347c3f78187030a33a23f7ccf7031236923dfcfa91c7e0c747ad478b894e14d23b4c9cd1ddd1d3e73081851b65179612d876a85171794145474d8a52471a3a1c74310c51d2e1948afa8e87124424a8d8e8417082c6ba472581d629fa386ce111dc20c7475f47078b4a3b322f4ccd71cbe053c6cf45c795ee1c1a2a3c5e91c7216942a3438f9a6e171c2668b5b071e2b5a384c0d104d212b2383cedd02a236da32ed4912d6d151632e85450b4a3a1469381831ba91bce6c88e028bd33e742f48e328a8f3e7c2a38e348db338c418e8f4e8da70a9c6bf465d9d06374c0c18d2485d30b1c1744629932e33022ffc25f175917a618e8f5084b7045c38a825b10fe1d84b1d8371066a17fc86b81b50bd117fe08b825b0ec21fbc510887f0e2a58ec345833506e25a3c2c481b5037e42e42e692912e2a17d676a85f51c0917a676a958b119e000a12dc11704b60ec6349951d209e11240df81c1096e17343b6967d2bf5096e12d81170bd21db4001967d09c60ec480683308bd3096c08b87150eda04e42f485ff0c520e840df865d0e621cd41b682c70222173427a903f18f6498c948883f0c8a37e4484465d9c421734931967d269518a62f49677022d17fe2f490d7022d17a63b6873704b624aa09cd1fd02564c0409c45e5875a4012287c5a51dd5096e08b825b2a3a06d482743b18a1e2ba212dc117076206e412d445bad1e045a1d8c1170e2a182464b937d2c4a06c410a425ba6fa173208cc3ad08fd045e08b811904b6000c22d83b11a4611962a98f22876345443728873247e06d42b7905f088640e41d8445b84b6045c0018445818a077a1d8c8730376063c3f98afa85d309843378e251c52191a12dc3b105d2096c39b80030232348c2a991251e3d0ec6174825b0e6e045c3b0800302321b5c49393990762236401d865306da008c12f845b036a06e49c295bf1996143c8068f790889116e8b5850f201a348c6a143b1822e) (q (ReplayFast.packedGroup 6 0x2dea8580b5016e19ac0108071028116ee995921c8ab70e1483340cf984a47f4095947500e2008427e905f019e19aa2a2d5971e41142e2858ef0832b2f5c0ca4523abc22d7a285c1a51ad90fce37a89be87cf0ca458940efa1b203ba1e4d0d90a890e5e342839686ab58547a342c78b2a242a14cd6a11249080eb8b83e683e7161c79641e588ce0d5205dc6e103c9004620883f2800b1904374856700221b5c0024011800a2154026804b00921b8c37485bd0a46156c488850b1295001605d8005184202ec0f98203058e0044138c6bd0599080e0f980bb07ca00420f9ccb50176001461080bb002251a431440118022220205dc005040602bc05d82c7000a080c14c81f30c6a09c431d86c30b761704164820d0b890a66002820301761cdc05788c284e322c4101401180220012101cc5128d202ee4438c51000a18ec63186e30dd21bac36e87670ebe02ec18388e481771b8c31d875f040618d437486430dd61b7414c80ba84072b4c002c88718a20014138820328d222641e485bf06e522665ef8983110352340014271800a0b1c138862987ca318a138c2c7115e080e62888c5000b314463187370dc61ba437586dd0ece58ec00280bb9d5a2772002c8e718c602ec138826b0406510439b86350c761db436188810dba1624228861b09c23a44720920d0c52052454188991146001401a8c61114a1e0c3c88c092c523052138cc630e6e18d431d80bb0eda1b0c440864305321b8c37486eb0dba1d9c1b9963b069e277205dcc5118c61cdc05d88af11d216ec2e0827091d31bac988831111cf1b8c63187370ece58ec37486eb0dba23964b089dc879300141e486eb06ee33cc4728cd483e7057c07681f29163325c16488b091cb093437186e90dd61b74992930f16f92336a49830c8b8b330400283c90b7616f45e985c51966279c5c048c5a35a5102461c63b0b7618d42de86c50c2e25c40ef48878dba221a2e2c00518d6171465948af99821622451cc4901be302244cc045007e3072138c28d04e1221e72081d2823f141c08f488184220b1c00545bf8c8217042df817f17dd21fe03481ce80cf019c03084ec90df041c7604867a8421aba431c661279d21560338065116121466a38bc31be10e3e59783030b4e0e3a427cf791d32087a424cf870a32388a12dc44304b5147607b851d00f60b2a40ed34123951cae39589de85ab2c749c082d4901f0dec5af47fda5de1232241cef70636120a33ec68b0cc619f432347fb8b3a3a6413443e78c720f9a3c5c8af17391b2e6a286cb1d3d17b672688f2852b0a5418d8d90852b4cfc703420f9c4a0a5471485ed041d1d8e19489f28d4f1cec89b42d5963a424416a81f08037008c00d802104c630a234ac6650d160a74078945e8adb1a9c72b44efa0e21cf222dc7e51e45100e23c945287ff3abc7fd43e783ce03ba1c7ce8f1a62060c6ef42a388923a32144c66326d90a1e36286c70d12187213bc41d08363382112c5bd08924bb20b9c0ab0aa504e64078a02824b0a8c2b64069866a01a208bced5111a3bc2034c277192e01a408b8225234e123c0b981390a26064414481b1024a06cc40f838f0ec60a1c8a6836d26fa1fec84b83e72c550e3e6fb8d9b1cb230ec6a64289822e413c112427780d2045c11281731dea41441b64225844a05cc09c8069022e144c0c8947b04ee06c40da81b3103e4df429a914d1eea063ca91836d08b63f146e88e2f1b1234847dd88b7092a020406e964e84ef045c034822528f61b5c64b82c902e609dcb10828901da536409d8eb284ef089408b937d192e06e444c422580d2045c11296210d29089611281c1037e05cc034811704ee48fc43e836d0ff909de0348694844b05cc03481170f1621f413b417380d204e40b99179022e5884163881d05921b5c9be8849036214d420183ff07f245342248c1b044a097c6f288d91c3a0e3c4d44403822e01a409c881d26fa21240d8853502e613bcb1091790006100c8a69523201622347d94849822e01a440e817309de1b5cb10828901da219a41fc5a51f75207608b806902e6588477f883f1dc91e2e03481171dca207479547639ba234847178c3b1b1113be09284ee82e704e41638069022e05cc0da86d11632482c8268c5b05111b4e01880351bcd05ce09c8069109e045c0348173234e0e920b9c117027201a427a86950e2a48fc58c965d037e14dc29e84251dea1ce40b946d1a12a51d498091fd00f2226234ac0031e562234772448386423d32201d55d0ff63eb213bc36d1de9076e36386c5084e1a24201413984ee076c08b806906e221f409c813b21b63b941438f2a84ef076c08b81390276436c34a413983b609dc09c9384850f05ec40e4139822e01a49e281db02720a1c1b8899b02f60a2603481170bf62074241428784ee045c03493c51fe63e9c42881b5107e3f4a13bc13900d2076c34a837106ee0a1c0bd91ca8273076c610811703b61a541b883770da20a2498081390a6a1b8c13b913915a914067458ddb030a3fc2267c4752a45116e7f68ddb1fb6141c3fd41db80d2045c22d81db247e469cb10887d037206ec1b887fc83b71b4c1b8817b0da60ddc1b884cf08b6325c16486d700d2045c0ed8fc51d023dac3b184ef1092120c37386ed0a011d8e64e8c970a2606440dc81bb1c5e362406d87631f76236486383e30f16) (ReplayFast.packedGroup 6 0x156c59381a724ee2c920d3d1271612267439081a718fe21b20d3c99d00d227cc0018b090e0216b4589853f09ea1c54b47853702d604bc0d481a706f2534c89d8a9284b319dc32882bf04b2533c622889f1f91156e034904722e227ca296d6011325122e266848a82db05b4af087c70ab513161668018895b245c484440b991e246a201c36726090ff6335934112a50ee638a86ea863f27342969286847f0c0411f40199da600640e942f9a4c65bc208fc083267902e69b492b48033006476940a781d6311c39284a90cc62c6a01ec2f90c6900667cc893b1c4e102c0c8803d1f26059c0538d85008e039c00c81bb003a01f47c68f831f1210ac28d8f850a1220dc3db831b116e3dac6e383211eca52c47a180270c8e508c38b8552814f00f47c9893b1c4e029c289851b1f1210948c940a78172029c01e8f930322047c217842b084a12b208fc93b1c4e029c73b803d1f26059c2058191023e01f486380d71f1a125495a879b0f6222dc1fe411f814e24ec7138e7701fe064402680611f12126408f87b313de10247b5411f8f3a20cca89801712b634647c6831f1f09029e26281b31b0a029c7c684951c9e00f47c981671276389c2058191029603ec38f8f89009a109400e955b1a32544c3cd87b1026e144c84840a7836a3e0c01e8f9302ce24ec713840b01ea10bc6b383211e8500f649d8e270322145c1dc8e77036606d46c2811f02be05946e388b7007a1ebc3d98f8d0f221e7405384031a31029e7c18e270816064404080d92a260c842478f431d1a1144053884f00d1047e1dc811f1ced0ee649d8e270a2e06444828f8d1276389c07f806d0f5e1e9407a816b0a7e07642048c97015e3dac1dc8dc7266613fc2e494c71f2e3df4b8582eb1e6e11c465e91f71d1a1a3435386c0920b145c2d28ca8823f53bc0da8f830366361449d8e270a2e14fc2058dc701f600f47c680f5023e01f46b389971e860aa448249d5ab7e27524c8c083030e26424f7c93b1c4e05340c881370a363e62205c2c91da50c7e14294570d1a0c7a1fed3971b8d0ee673b8dc7030a0ff419c8f96823f371c205842f0852108c7c98f852e163e240a983b9093214541f6882f0f4a047408f89e785d601a249dc15903a607644ef8dc7036239dc07e8f9901da03d41fe893b1f19001e0ac800693bf04047b2493b832206dc6c28e4f010a12540b8c171018524d62188244921f08f44874933821206c493444c5a9de371a18fc0f108ea0c7a201c079067213147cb43398672002c81584030993199400244c59f321684001432d8aa629f20d5c9af03562ddc4ef8b6e835706ac2c88b67209e5a340b58b8507264cb489541ab835623441c9893b170a5a348968b66835713d449a893320b20b741c9870b238206ac8e792892792317411c816b10d60cb486b905f0ae22d9c2d784c50992131c1e049df8aee0e041cc49dd8a0a152a4ead1830ad11a06219807d04a25baa155c68104320aaa4e6c6eb2349272e275814492df09044b746058c0a2d524cdc4232c0d1ff63fe88b6932f01248f349838dd6051a258c4bb19a212c24bccec7059a25cea54886292e313d4460904c927f164c841439b87361c2cb1a480d901a3bfa47fc1b52b1d20661c18f6c81ab494c49f80d4902f4ddc47f41ab8766206440b9059208e06aa136c26d146e3fe425f8a5f056a2ac22edc0290bb5225e1c1889692df3de463649698afa1ca248dc19112363c421b1cacf06c62b424afc6092a3a101244bc387112d25561318e6c92a736ec6a7819b1b45003e06e8493001d252e2b8907312f1252606881c4924f249c6834943815254da320c6650c812336acf89d51199225e1bd8a9e8d9b1b3444b493f812618ea49ecaa7145e3fe234dc2bd0d351a5634586952cb123ce47991ca914f193c4534937a6aa2512453c0a3114e4ef423042ad93a6268c4db82ad138924c620287e0924f48946be4925ab5a16fa48fd0870a45246eaab866a8b7b3b9c2de8ef0803703ac9064005800a006a33ec0050cf91a560028694923300147b1456d800a15b248bc0052c351d36002874c8e1300143844293800a0a4a477c00511dd19fe002867e88db00142364915800a3ce2489c00514ed084e00282128d5300143544279800a09e223dc00508f524460028ccc921700148a7486f800a21ba484c0052cf111ae002846a91f7001468848f9800a544214ec005053923de0028e5691eb0014b1148f3800a57b2476c0052739041e0028106851f0014147434b800a0d2a475c005197123a60028c7a8443001411040a1800a0282473c00526b91a76002869c86470014191431f800a0c7a193c005064d23960029330918b00149d347f1800a1fc2461c0052e2122c60028c18812f001404b48af800a42e2452c00521f5228e002953a913300149f74887800a3dc2440c005128521d600294d6822300140884855800a53f2179c00505e51bbe00294068a5f001429746eb800a4e2a374c00512251b8e00293a48dbb00149cf46a3800a1a8a36bc00526dd1b0e002906e8c8f001486a4643800a3e02320c005218118ee00286468c6b001437742ef85de4ec2314d3b103bd17160d18e02877b0ef4b3045c190ea12e22dfc025005611340ea45bd83463812285c50b1dcd02deab380b6835b188c0d641418cca0502273c4e71cc5050692789fb0f95)))) (q (q (ReplayFast.packedGroup 6 0x134a8482ab17750136024843f217e0134155cbc112a9019659e86271565018e032806284130b2464b861e84073b443838eca80cb00ec034869706de0dac61382030c4e0dec15583630152185c2dd806524ca082482993b500ee21521b1cf571fa23bcc16481b924e238ec18e8fa48557180c951836284070dbc0348203153a0aac30192a30c090dbe00f8a610e022cf2032c6170b764aa2031cad10076189c5ab40618afa3ca2025c2df23090126031806103b21bc44cb806500c60cec001804b00920dbc73544e98d1618ea26cc6771e35109e817839120350dbe4a3854112a10d0640e8d06857319e4b6442978e1e0a5a159c743101109e649088e10b464fb2101c38306f62a72083c047007600140838993135e275c4d185ef0cb22fe2083c693003e011c01d875d06f21d6437280050006041c56c8aa9153a15f496888bf089215bc84396a8820f041c5c28bff16ae19642e44107843211242b7890b036a080c7614047803e1d8443b8cb7247e01a44c983f713a60ae44d140058daa1a1c349843f003e013433280050566011c36a8687003e10fc3498643009a17fc3328005020e09fc1a0827921560eec38a85ae84f3007c33280050d2610fc02686d5008e041c2ff827f068209e430d842724ca53c430e830d140201dc171812686831c4c1fd86e91805011e00f86930bfe0fdc1a0827f008d0d0636a8687003e10fc349804d0cca0014159d61307763ec20f5c6112b61011e349843f23ba135c00f804d07920cd4298401f8d26011c21f84d909d2477426b8663110e1b5406583410ec200ec4d8870903d6007c159836f07ee14c676a81bb1fc207fa1fbc32902d9007e02384e923ba032c34984d90daa198c1a0803b0e1200acacc932b003e186a1a0c4e9008e48fc323401f92be007c1fb42b38b3a0dcc1864047808e077c15983410d261d8491f875d07422d5c4d18a4d16661f8c54e434186820ace1bd82b30c3250b48c04341868200ec5268b330bde2ccc4d1800312d22324b6587c102d641021a0c03b16b90ace15985310682169c2ef91c10c92232c394857122d5177e2d382b500762a722d3c03b14ae29341bd83412a3a29c43128a68868300ec1bc85a70bbe295c52682dd0c320d0432488cb180217be2bc80028bbf169c01d82b5153a470432488cb1552000c2bc87288b4f0acc298c531056a2b62298ca89056713a415986930ec2198449786c523a61a4c3ae83a10862469c91f84491a2e05e435194471fb209a2274c04703bd128e15a8988858729bc56140bb857a264a023c69707621a4c05d80470a6108962d285a71f29011e05d80470c12154c0dd85ef008e18240dd80bb0d2e14dc91f85530e6e143c00140bb8d2e011c16184e901d61a5c29b82c3008e48fc274931901ea01d4639860907421c4c2518ed90dfe23b40e285df0e6e199c34980970dfe1c4c46182250176215436e45df8d2e14dc161804709d2128c76c866701ea1c4c63986ff11da071498c87450d26025c30483a10bbe08922fecf4b1d99128e34b85370586011c91f84e901ea01cc38985530d2617f4b0397150946433439987350bc3382c00144e989da30dc4cd4047889213a4023916a8bbf32641b681270ff5011e3498697058613a46fa84b10006011c2a987550bc2387c390863b2dca159caa086530ad61b7c0f181c10bbe12ec30b8423062d1c8634b8537058613a46fa80030aa61a4c2f0867b8e6a382a274c6970a6e13a436d872f026513a6224869705861a4c29b82cd09d204cca6987370bc22a8476345e191b24e6a274c2c30d2e14dc3498003096213a439980c4896342ac25844e98d2618ec00186e50586357c34b8537059a00ec82f81790b3a177c34b86170aa603143aa873709d20e0c42244e98c2e0d8c9c88fea85871a4c2748e19058629343138a388587194434b853709d220eca6983790d263864161866d087e18ec12a85e10e022a74ae8867b103517863808b5689d30b0c34b85370e262a0400182bf018a1d54274816d0e022d5c1b382cd10322b42274c2eb00d2274a161c6970a6e1a4c336843f0c760b0c51c85e10d2e0af41c18219059a5b9427483a11e810b0e38086970a6e1c841618a9c8e4329443f595d08e030afca1746ebab421fa4b6346dd928a1fea353c89d06d61ba22d7c06717e21fc42d7859c8c8f477421f869322ae47548d3824f261e09e438843bf877e499229bc53703bd17fe21f85fe8c4f473c8dc95d080cf02a45f88634809b19c412f863a808f011c02689990f2e019a1d8c6930762452a2ffc6710c751726b6d93ac8b5f19c431d82630bfd156e41d84c48a6f192c00144558ce21b72155c70f057a45cc15588830c4e20120d7c64f099a3f1ca6841a98d1622ba0d3c665000a244a0b6c99d035227cc22a8b25034e06bc56f800303a62fa459380c503be4fe4589858f02d9115639081af034e26741b8806922d106a6034899c834f1154592899d000601a40d481a710d6449c2d6853f0b5e074c1a3445588aa1c843b344558352069c45f899d1612115437c8b2488ab000c4ce806913e62c240d481a710d61c0458991270b5e1d84b3e8a2d03bd06a60018b09133a01a44f98455123a16542c9858f164e2bec589844920c61a4c827951d0e2a025c31d8ba306f2095456f818112ca04443978b24834f1f144ce8069224e) (ReplayFast.packedGroup 6 0x1e6c3ee8831043631dc1218e9b192a08c46584059817210a407b8291192a313c0ac8bf5076636341148247196231dc6348059195608c444587cf03ee0c646118a45193d0166a7a815d040a0ecc1148247196201646344291849a0bd2127c41f0b8208c205ccc4f17fa32542da85b3049e32ac215861b06de02e46588291048e31dc6348059250e50840dc81b71846327c60b82ed0552094a02cc0330b6a16cc02c805b00aa20d2127c0f302b22ff464a8ca7009e106c1e98d8d00fa31dc114824f048e010c6588c69046200cc434882300be178c06e8c0b11b6305a1e9c5b7085a10846588ca5046222244169361195d0bd621480f70071053e20b814e83ef16e42d982ed03ed08c62da85b3047a107c306414f8b6e16cc28383d2817309041b7405b8a563294022804f00b2104c72240598b6e16d4289852b194a104c1f84053845a08c4643861b1961013e627804f126630c40a594ef1845013e029805b0b6e31040278c9502aa05440a68cab184630c49a09421195e06440db85130a56305c6528051893202e2027cc41029e308c19a814b1862054c65580fd00a6014402780590b7216dc2d982eb01520c7c0c881b9036e327c60b80850ee21dcc3cc87d5283e07dc63b8f7918d1053e02d85b70b6a122c417814f1862508484a851301520bd41f8852f1949053e028804f00b601640a485b90b6e16cc0a780ff195653e423087cd0fae1dbc40a80850106305c60580e72a1611441e88ca1085624044ba807c891701643e7945908c316e42d982eb060207dc634445f9f5606846c3439587024c22052c0a5072a117c4db88090c9e276cab4867911aa21e405d869e88bf117c26189be88bf27641cac0a508a2162405289d7136e2024228869709c60e544de8579103200ec4c98c3513410e562bf86f512d6264a052c18d014a26dc21b86791012193c228869709c6000c1ca89d1121a15c422f887120fe25f401d89bf134616a44e28993057a06bc17b8c9102da0efc1664395800626fc3278395108222a4296418d936e20244ec8003100a26fc2b9818d13a20e5488088712d89063600189bf0ae610dc33c845f11aa43ba052c80908a21a5c05287310e72138c0018c93137d02960c687370ae226dc40484510d2e138c00180c513b21c7466995690b22122c05288d4876b1fb44c2418d936e05cc1da800308a21a5c27189b7101211844c59371066a0fdc0c68fb688c33d74450905923810ed64d184a113163d74455877f057e268c1b383f707690ae640585cc814b10dc33c864f2202211c43c889108c2478c05282b8903721247c5481983a63c5a405c1b103720852404c451139120160018591136d1fb613586970e8e1dac23447eb8a0a062427f470f8702592a2f3c36b257e19bc38788a30bcd1fa633b94e08f9755a49b988d08f93502c0ec47c7839a071c07380d08f8b111cb804797a09e418c397873311e91b1633089150dba1b12234c697057e13120bfc17f08d11d3e34b901887fb323c788811507f91d0e0018f31137d1cd63a78efa8897098c225863a8e433a348d143d99dba3b6c2d28ee0877f1c5493295ab077e548c1ec853d2d3a57f238cced502e6150a387c63f0eae434a384c06920d11c1e3b5801889ab038c26a46f381520dac3b592c88c17155c30546f18836107c80846e98c7e18e436ec0eb0d8508160ae82048dab13f482f414180ca0502360c2bd0031019e2a98e1e8093012403341a78092069a340c0490d011a9e02489708d4701244aa468f809224920a0c049028116fe02485be8d0f012450f43bd80920ef2316c0490c5919f602488268ccf01247d8465380922efa323c0490e31190e024969886eb01241ba462b8092282a313c0490fd9147e024851e8aa301242a846258092202a102c0490409187e024955a8c370124481461980921f22167c049059d184602488c08c0b012461645ff8092194a2f3c0490f95177e024862a8b93012461545bb8092307a2d7c0491835169e0248c0e8a63012460244e1809225ea244c04917e111a60248bee887f0124a6c43dd80922faa1edc04917910ece02488ac86df01245b64363809222d21b0c04916b10cbe0248b508557012459c41d580920752016c049005901f6024807c83d7232c3bf832e80cb0194345875f0227012431588ae813302646d48eb881331bcc70340658d1622bc02480650e2a000c2a980990eaa493c38986e50ec2198c13281131ed2267c1a9880b12820f7420383da8227099c32284891c3e493ca96409980ca1c4c38a86e509ae137c2038099009211c42348919078e099c1328bee81331b940d486450acd019604c844300c903be16f80a911d1026607782df015223a443980490d16475433186c10d8a10c427082df01520e8414c8d3303d642bc9d182ab0132094493887c929e20f6c00189b30cfa0d640894099809210c416f8663061e0c3412593fb1d2218749328c3302460804016847b012e099c04c42ab8ab207ec18741eb8dca4542077c04905be1a2c33182ab22b6563c1b080ef2b3e2334322949303d60c3412382cb1d2250349fd86be85570124439868b1819019634586630c760d3443940638d2e1db4026c0630c120de41d0868f0e2601a4026801f154a0aac032881b07650aae5188627149101962f38701152d013602486970cde0dac44e86a700ca)) (q (ReplayFast.packedGroup 6 0x43168c4e801f005465080010062308c0198c69005e302c0078cab08ea16d44b180091862133c35a8ca50a7214644a7400f81e210a40b180b300f90006627801519420004655842b194e00246188041009e16e42db8167001e310407f8055181600bc07080830ee21dbc3c78059182e039c03e822900a61e0c611840f2a8a5c346524059801230c407f8193018d014e2db85b9001230c40078c4101fe0154605802f0082020c3b88ca701c200546508001195610ac027807304521e0c029841d19610156000937f1955003e00a8ca1000232ac215800f0a26464a007c009186200546508001195653bc61180fb0062329c02085b90b6e37a445b87af0f661dc40078055194a509ca91866900b2017460595a70102125c60b405d802a32840008cab29de308c018842b194e00246188041009e187caaa8229182e03748ae4059802a32840048c31194e000465594ef184637a402a8ca52a4611441dd88b70f5e1e443da87d50b7216cc02e841d1962186c9a48c8718d207d4310826b103e302a02ac5b70b6a11da007c16700fe305c07381b303a100066278de9189e329c02c8c23001230c400080ff013d00066538c4f00b2308c0af841b002a32840048c310082013c0078c1701ce007403680b90f661eb4000883329de01546208ca50106337ca138c0b045204b4a148975059e321a05cc15f002a32840048c31008216e42db806d0f5e1ecc3b88833006600bc02a8c6901d2302a007cca7189e0164611815f083600546508009186202e40638033005e31a460580ed003a01b43d9800f01d34c7c2108ca4803b002400e8c30818f037400a8ca1001230c4020804f0b7216dc3b8809d0f5e123c2498137194a144c91940b980b2308c042809fa9de310202cc059195d02762dc85b70a1901fe00a8ca100fe0204a9f8c0a80b3002461880fb0836145c2d28c6480ab16dc2da851907e100562db85b3002a01546558417029e0f44611845100b2329c22c8c0b00b724b4627405980aa32ac00a814f184602bc627405580aa329c21794bb189d01562db85b3002a10541e8845918164dfc6274015802a313a029c0091862058c30c824500b100de18e8c76803b145c6574015806a016c01b801d1956141c611815f26aa51ec00a8c40803b016c4128793102a208401a80091862010402785b90b6e431c653801d01ae03cc07380ed00be321c60b8c0b00a608e411994dd010231dc64a8c6904d61dbc11f80fb184500768638ca702ce016c410882d006a0024618801d194a1424657401d902a20a40048c310082013c2da85b3084a0074114805f01ba038c60b8c8701d20154658405b801230c420b8415083232ac6538cb102ce03d449a862d00b331dc18e8c94806f20543d587d9109a20844168035001230c402085b90b6e16d401b8c2301f613fc246876f05d601fc03480591882016c6058081013e027460b849701ce123c1f78ca50b8632bc65384d30b4a5824655405b806e20543d580091862308c27f85b7006a208402085b901f61dbc24682eb00d20164620804f2aaa207c60b90a902ca32541768c690506321c11c80db00bd01666118183010a302c9c48c16806f20843d68035001230c4020804f0b7216dc0af8f6501f2040c3b78c41010a020c60b8c0b01ce4e240c881bb026e32bc64f851b06360c8428b8ca5192a31dc655824300390056175882110521f540048c31008216e42db85b301fe1dbc0428083182e302ca6d938904d606ec0fc8c9f18d20c6c1808c948013313c00489df184500266278933188205640048ca1006a16e42db80fd006e06440db8c17007e02143b7877110421e640a78cab002a464ca818425194e005c6524015801232842db8035189e24cc62080fd006e06dc60b803f0b7202143b78821029e32ac00a88370b6a144c29588e3194900de6278caf02b20024650804f0b6a4bc42898037105e217c4718ca50a5632ac20b85070a9616948d18ca6806f313c4998c4101fa002465080350b7216dc2d987d9029e32ac2958ca5008a10343b883d1010a020c2288c170f0a302a004cc4f018e3104004934118460164643815925e249a401480270042016c658819903ee325431587d326a21ea463480372152302a02dc00925e2000c9a08c230062016464380b9194e038c11d805b1956169465741f78042009c0148c2303323254315823903ee4d44634419989f2541403782f30e2e4fea004c009018f24cc6274009995e310405c8ca7001232ac20d81910b4a031c6528c4f036e305c24a970d1095031e05c8ca7001232ac2d2841b009e16dc9b08515105a21742a74009989e064405c8ca700b2321c2dc85b70b6a24cc0dc81b71882327c6578c1700120a9c01f8085194a031c9ac879901f204043b88031184502e605c8481195502e605c8c4e819b0eec84f8ab929e617cc0f390890c7502e62148059190e013c2dc85b702b22fd449980f50452310405c92f124d24d0401080f90216308c0188199192a154453d8cb118ee107c02180cd182e036c042909a8333308c01082290b6a16cc0cc8cb1049624d46348c7705da094c15280cd182d066661180210a26310421485b70b6a107c1188889111620b43d287cf07e24ccc0fb8ca5195a31a445884710bad02e64998c410452056402c8c870b7216d40dc81b7193e305c06d82a70332) (q (ReplayFast.packedGroup 6 0x542c74581911fe63dbc03687af0f4a4ccc7f884792a7a3f94b1585a50969006e00b800f1c7a004c6ed814b1a5a3dbc0e9819103663a2c785811e802b005c7f68003002a00cc7f24015802a000c00b8fed001e38f40098ddb01f6052c7f98f6f2c3a16840368ef51fe21edc07a802910ca00dc2a640158006005c7f68ff30b4a3f9402280150822010c8f24015808a005c7f680031fe616947f280eb0b423fc477a800f1ede38f40098ddb029600c402080152c5611c49a9801b23ca548c1db8775091e2e1c7ee4015802e3fb40018ff30b4a3f9402285a11fe23bd40078f6f1c7a004c6ed814b009e123c2548fdd00a2256c7ed842908e200544ca8e8a80a3005c0078f6f1fda38f40098ddb029620b442e854c809f004c6ed800f1c7a125c99c8e8b1e16065c6634045802e3fb40018ff30b4a3f940758ef5001e3dbc71e80131bb603ec0a580310082064403687af0f661e9401b915d00363f6cb1592df13ce047200dc4290452006c0b2807c806f005c7f6841b082e107c2088fe51fb63fd47ee8ef50c5a3e9c0078e3d063a03347ac40179dea37a401b800f1c7a004c6ed8017085610947ee8045116e146c7f940459fb63f940078e3d0f6620cc2848ff2806f10bc00bc55d02ce3bd2009cef5002e3bd401b80131d16035c0738d8b008a3fb40078e3d032603fc7f98f6f092a539c0364045806e01d49cb4037963e3bd2019c5a51fe5005e0578fe4802753bc77a400f9dea003c7f680131fca005c7f940138026003c7f680f5006e3a2c0228acd032206dc09e8d8b1eca02146ed802902a603f40198f0b00d230fc965800a808b00dc86b8012808712a47ee403781ea2162009d2f1120e3a2c0078fed1fe606440db8d8b010a50846ed8013002e3f9407a8029006e3c2c0348479001602a49648588806f376c07e8fed02a602140c880338ba60472014d62b03ca10a42388cbd09ca548c60940178b4a000a009ce8b1bb603f47f885010ba64cca007c1590052003c009813d2345004e007842f17ea24cc74580290a56144c0ac8ff3027e06dc0dc8d8b1fa600dc0098f651bb5004e6c58085032203d42178fdd022a005c00c82a701b60304009879b08261e9c7fa862d0d02092c7d38069298e3cea00bc24d1b1a3e9c18c8f58802700c46c580850452011406180510f36004c3c381511f4e094412682431fea04943ef8f58801f24cc74580290a563f742898ff31fca103c0078191036e04f46c580dd002e1e8402887991fb60edc3c88f6526fe376c6968cc91b95003e7f980290a563f747f28491081e24cc022851302b2469418f9341021602a46ed803100662fb400c80e32c4e3f6c4ad88372b4a3e9c007815100bd00ce7f98fdd1fca12447458fd32c420d740ce80332a2e12ca019ca0f072627d2014c15902864a1c4838e8b005234b404181011bb63c2c07c8ff3032206dc6c580d9006500de7f9848f0932172c7ee4033800627142c58170805303b40ac81d8801f3e9c1178239046a3d647be800f1e750076135846880373e9c11a801b1e75005607a84ed2a1634b401784a91fba3fcc28d84ab008203fc0cb81370f6600747d380150d52006406f890f0dba1ab47fa4015891e12a47ee8ff30a3603fc0cb81370f6620cc4ad8fdb03763f4c01486bb1fea104c1f683b7002900a61d68018803b18b41b18ff5003208ec70a401b9f4e08bc11c823d1eb23df402a8ff4802b10a41ef401183ba00cc116804301b6004426887f707821f443ee822b0c0e086a008c23701b60a9426882c4801f078486c4009849617547bd93488003313c0e98191001230c40148c2301f6006c655801d00da1ebc00a8ca1000216d4007848f002232946578059099e302a007c5b70b7200246188029184603ec00780410ee21e9400d8cab002a32840008429050a302c3f58081195a305c2388f728037313c02d8053182e006c6528037181600546508001001230c402794f7092e11c46208cad132232ba02dc00100a6305c00d8ca5006e302c0048c310052308c07d800f008216e42db85b5091e32bc28d83f5105e20dc3b887b7010622dc62081911705014e0048c31001e00a461180fb006e302c00d8ca5195e036424c8052803700dc6058009186200a461180fb001e005465080410b7216dc1dd8caf00b2543c289801b182e02040d091948037017400a8ca1077600dc6058001195e0164a878513001230c4991845100b606440cb801b1881017601b8c0b000200546508caf00b2037c06c9323189e321c60b8467100652dc377405b8052308c0048c31116e1ebc3c88c4f2a8a125c62040538082014a02cc009186200a461180fb001e0004020848f0952305c06c80538102068404e4037802a3284000827d004a000400a8789194100a6014816329420002014c001002a32846558053181600dc656935300520172029c001002a328423a805a806f00dc6348053006e31a464a805900bb3d946274059801e00546508009186201042dc85b7005203e40819349188232c404196d5046101569a480290441014e1809458806f00546508001085200dc1198235190e325407b8642806f00dc2d08cae806f007402780371962107c1278c950972003c00a8ca1000210a40048c310082013c8ae8c6701ae190c64340378002005465080091862014c64a8c4f01ea057c74d803680a7) (ReplayFast.packedGroup 6 0x2a491680811245041e081806f04920c3a07bc2df01ee041cb56408180fa13941038081088d0466007810b05be1a9435b86b1023205840ad8313023e048c4888f79253e04b2091c15b00ee09841328e9d255e4a7c45d411f82320b7c0b0831302b6135c35886a50216413c298817d05ca049208cc6b10d6e1a9403b810b05be02a44a2830d02ae048c0208119023e4b1c09281e3122204b68448534824b1ac435b86a500ee0cbc3209663255d046635886a500821adc35e80a90ece1d141748118823f1ac435b86bd0d4a01dc06b85352a464abc638802b253e322208cc91908e20994957410b885e0b7c9cb8d92820f0934626410581da0a72080c767001d03fe1b9800e81f715f44be40f191021a3c02440e9a7ba0272065c0cb04d1038e0c3818519d903866b281a11bf9037e172820e81b33efc41f8fc481af0984b3680d705d21d9400740d79c4a035c06c80dd8eaa003a06dd22524362e0c03a8df281b338943ac82e904c259b43b640d785a24972069d381061503363318486818f158c25640c39df213cc77e40c188be38aa05dc66b12f902e61b9806506ed02ce1668ed081630fe432340ab82661c4c083409da34e1a4c38a876107621e5a041c08301521cf433086370e820d9c907809d074e155481f80b100050276054905d0e79026e166809c81074dc4054873d0cc2020c81a809b21b61d049078ec511264d5463740838136020c054873d0cc21d041b3920f26e2006444b8a371ffe15ec49e409f932602ec251409b8e824dc490780a90e7a1984001809b03be027c05589b30005027e0ef8003013e0b545b2917d01760062058c9b3139e0322053c5531365026e054873d0cc2483c04186370e820d9c04d40a1932a003204dc8d9207e4e6404d409f85925c7c04ec1df00320afc4c5409b912e0ffa041c0a90e7a18cc3ae408189ae584203fc0b1200e103480b405f81a61a34361405d89f60f1a02dcf2f0585016633f801e80af1a942354055855605fa029c4110de101460de9724809f0df453e404585262802021c8812dcd0106050847a807f322c80040378906387201ad097257e31f2019d24d08d900c605486e30d0d00be09f83b90289006e32f88e52c3100360068015aa96542a006c00d003639a2006c00d00361da453c801b1a0200c478f8155001a00545f98e0f01fe3ccc75480350a2e04dc78b87b30082000c686802f00663c3c01f804300f610c4a4c8036808703acaa584ec8067108c019404197e6383c29a831d014e3af201fc1551366343435e86b7005e00de7938b95121d00d67078f331d522412018c00d02c6528401840338e4a0d546234031801a006c191816300623c3c29494248063006c006801517e6383c68080310a363cca018cf170ed2140c7818415090a00d40a680411a1a237c0708b77063a02ac75e8f33006251ca00bc6e910e900560068c25002e0054006803304864ca2019c01b1a02383c18d8efa806308d411c8eb111fa33fa00dc00d01ce2c7a00bc00d0ed2039c0af887f002e00544b7801a802f00343b480e7002a090c08290a5060a01a41809334802b005c07384090029006e7d08d491f9d005600a8fa1002e001c71b831b0f7d00560068017002a0bfc003801b0a8e3d6a00dc5471c7e0c747d44017802e003400d8c251c1d00a63b3963b0e2a050a00dc12f038d005e00680150ed20bfc6809341052900560068015212a0cd46d680690ec6340200ac00d02be039c43f40138ad2004637286e2801b00342fc80e7000e004400a81bb165e0c6c19087ef02ca005c68981831b8100466d0818319e100366d38cf9022a026c2fc8183001a039c0088b2f002637f418d83210fde39c40b28017a65629ea009c1150136003400385f8802317e40dd801a801b003408a809b2c1e17e2006c115013617e40068ce303061fbc014947f1bfa00443cd801323c21b2a008c115013600342fc8031166201a40c187ef005251fc6fe831d1ce2338c00b951308ba213c00882411ce900c604d81150029004e0c1831d1ce2036401f80170136045401887b1267622dc30a80131d4d00a604d81150bf203d475a80730fde05440068ce30102036401f8017030600c40e98b3100d206e422e8dfd0446030c38f81e90f3634f43c685f31d4d003608a809b19c617e40c18b2f001a1fbc18d8dfd02b200a408a809b03b217e2006c09b022a2cbc00b81770bf2060c204809b0bf2059406c80f301ea520c23f82eb05fa0a9c737823304de003416293b90d3100a60798118803717e40739281039e42940ac87ef1bfa0c746468e70802f045404d8191002b074c2fc40139a7a144c8674011822a026c2fc8183218e1b2c0098183002239c406c809b0296045400a87b30f5a1e74a89848f1ef239bc11992e50b9e3a9c2088f3f1a7900560c188b70a2e3a92008c08101b2045404d81770bf2060c07d814b0062010411682a5063a1fbc0b2801512ae1e6c3cf87990fa21e1c3fc8791111e39bca62826f03ba08ac0089315058a1dc41e586fb099610e43ed40158306004e0d08ea4801f3bd400a801b1b16036c7be80d91a5a03747f2805701ae005c7f6800f1c7a004c6ed80fb02963fcc7b7961d00da1edc43280331fe2002c1418549005241243fe40338b42277200dc01500ae035c00b8fed001e38f40098ddb01f6006caaa80872712))))) (q (q (q (ReplayFast.packedGroup 6 0x137431d806f0246025c0ba823b112e0e9440641238462000c115816d00421124826905f0b4e154c37284fd0246167411d87f10e6e07e408c4123812224e482a8423096d01be22486610d1a18ec02382310ffe1374115816d0b0e5a342a98c9900de417c2d386e52402048c0118091024e0b247b2840919f5049e2a98003038a30947b0811882473264001859d04d208ec3f881e70e6e18040278119026203a661281c480df112431d8c9904625a342a980030042161c04b823b112e0e9468285eb1df1011e115823102da00842c38449257e19bc1b586f32d7e1a3426e84c9034e199c2b0817500b20ac402383fb0a3d016693292a3216a0f3a023c6f30d1a0ac4223836b112e0e946138ee7120e583c36c40218462161c1158449091e03a4349802102da011c00f803b0cde0dac225817700b20754258816b24ca01bc4c9945b1346467c4e941078e8601be02681de804303a42a980030456123c0e980211a463c8419a8edd040e163c3b140218d2603a41188587089202a401083670bce16ec4b98239024612c46cc9211128200ac06d89308043074c074855300061a4c34780210ec21b1453e923f0fc2136c20240218462161c349868f046a357c05481d3000603a422484450e661cdc31d802120be169c37284fd0fe2078c0ea8091096e31cc47c81271ec20532010c23101d2000c22287370e661a3c11a80a90d26161c22485d104722424258810305c60084315810700de4cac90e92ae84731a4c11884490e2648fc30480270e6604da11ac0a90d2603a41188587089219bc1b5844b196e18ecb5f84890d46075427e8103215e0c3c06d9319265613b46ca4231845608c411a8239047a074c1d4895d1dfa05b49b882cd1d921cac51b8595147908f611c823508921984346856b0ace13f44844239846a08c4831822b089205b483095bf0bfe000c0bc954101064dc437284fd0472198434684dd0c76154c0f3823b1c3e136c35b83172332537c44b8b2084773d9420487fa847308c4115816d046f1dac0414235846208ac24d816c8463418c11584491bea41848b5856b0006154c3b086df046a074c1188e1f09420d3c1388b830aae17f4aca872a846b05b49b8801e8463418427e8df520c6154c00184490ad61a4c0e9867b121108b61c5880c8457112411586610d1a18ec11681d305d608c445282650bbe0f6ca3a8917066a0bac5bf94311ae108ce01386a2846308c411681d305d60e9c4ae889a8463112411586610d1a18ec11687612a0e177c1d1422b8456077a116c22b03be0bac03489930cc2011c16089d913460b6c385931c845708ac175822d00d21a5c4c982bd04621fa461c89a484631124329817b06d215ac39b809a845b08ac34b876b01f6000c0e982eb17d2033c4598dbc84570bac00180c5045608b40e9833506521c62117c0030e8617dc4e2422d80d200ec4d1422b85d608ac03483f729c6264a115c003018a03a42a981d3068e360c4c98abd056e2b12111c2cd10761c1a110d63d0ecd086e15f8677099a1bac2bd862f114d083e1c994eb20b645b2103c3e70e9603a60749063234e1cbc474408983a60ff45b7947508860224b7a418b83163b92102cfbf1f8614146e841f9984a31520fbc127060e176a0f2c2cd0d81029605289ae80eb548c1ef86b500ea3d12013c027004204440ea41af9b3a0a8433084e881f7027451480030d2e06bc51580fb061218a20d7c0030d2e192c04ec97d013a278400181e51406133412b89ea813b000c0f28a03099a1a5c4be81d30af607dc0d7816d257e1bcc1b5833109c631cc04e950301ed06be0fb89f903ca280c00181af13d507de0e9800303ca280c266869706d23bac40b81d3178a3b1a0f2c1e5141a000c2c3943703eb28642c585530fca49ca0f2c74f0b0e110c33680030d2e418c83086930aa613ec27e863b0d46074c4f082cd057e17f20f0d21b0019077690d8d6f069e35b20e8c36d001d073e1458980837b213c01b41b79e56068c70941b3836601a40c041b3ac0a0dd430b4199800615dc2be8a14831b34d469785a51a61061e6ef8ddd0b4a378a0bfc05b003105de170953103fa0c34121894282e34a0c0f6416195760ad453341579ad6066c7704155832e066c6ad415385be22520a7c6d71e11053633581c512f900f6054803c82971a7412e413f81520bc431a413d8ac2220209bc90906b204be2b1863a825b1d5c4fd876a824b52fc6c9412380f24cac49b41198bca472a085c18d136903ae2668b52817726b400140818b162dda031c063167500b6227802c80f7096c2b7405f9b7616946db404b8d421aac31d4041801e042c02580810082194c4a295570d620464075805e808301ec16f80410ca605849aa93028083194c35886a505be0c4c020824900f61d9c04081231ec21b7499280ba8247042c040804b19462e0c08cd59501ef1f94776408185be03d40578409061d01ee03d80810eaa03da040c08100f600ec02587130532309c08c411fa6ca35ba08cce051d6e0c84773408180760b7c04040f781ee019405488630216000c2c489b281ef0b7c62c8081aa02225203dc2df015218d427d91510b761894358856509d1012e16f80a911d2012c03d83ab21a501ee07b804b0756012c08c82df2536047c03d810700e6099c132802d02320204080411fa3460cec5bf4081a536) (ReplayFast.packedGroup 6 0x164135803500d202a401085531caa02249168eed25e63fa469380a301022da2044c021176239542a980891cf6025439b84650aa63954044805904d60084979818f1716028c25f8d3e812b0084aa08f1f192e063c05084010565022601a806906ce39542a9805904d6161c221961f0ed610ec0bc817501123c8478f858b0aee2ee2044c66d2a5a1f247b288fb02ca1fea02cc03500d2008402c85872cfa4dc42a98e5514d6298c53a85770b1640b202ccb8b1cf600d4034802100862a2c5d88bcf0de612fc4078b5f00b22fec32a96dd15b616ac41c4059a57e0dac95186b7074a3f2a021c059006901064db806f0bba276201ac09d012a000c01a8021014e010402185710b0e26bc05284bf03be4fe43a889d8808701040e9809d012a000c7929437135e15cc4df4041808600d40e9809d1dfa025400180411de202c4792808921ad02c604e81d322823bc2053c04302da02740e98041004226dc06787031721027604a800303a6010401085930b2a26dc5d8967d27f22d9c0ef84e30f0215ec19880c4812b000c0208021012a163c2c98b9c812b074c02080950aa608ba04ac04303a6000c77880351dfa0104384873708163c94044c34f0af615dc044406f966601760d58b8a808701740548041006a00840e9809d014e01bc27a967d09ee1c5400195bb09c604440c08043012a023c39b87332b2a04bc8d28757018501be020805d03a602740538035004201bc21d8557016101be02e81d30006008403740b18746486c08f40a7815200841b382df0bce16ec54288e9059a55642ab84e32b1a09b4685409d83a60174010809d06ce0b7c2dd8a8509c61dac001812514f9027602e83a703a600d49a7409994a603ac52784c714a901763308041006a008402e876103a6000c04c83a713f60d9c24d85bb02fa04da04ccefd058e164c5c989b90aee203202ec66100820084b0f92bf0d92074c001805d0d164fe434a86c50aa6013c746814519de15142f5874280bb01045f4803500422ec41d385932001015650d8598808f157c30840418082000c0108a0d008e4fe40fa40419456074c0208ef1000600841ce404183a600d4010805d145601042c384430ad60d3ca1b8a091df901060018a2b00ba0d9c4be8021008215ec4fe86fd13e101061b4836703a600d4010880d069e010402a84f50da2435c2b787370c7a23ca02eca2b03a6000c01a805d0b220e9c77e405d8042283202aca092285011e04e81de808318dc39d856a806b00d4020804703a6000c4b98021066a045a020c047006a017402082df0b76074c02a800280bb00d4023897312b9011e023805d12b901be2718553009d01760e98379008e00d4010805d0aa6498c10a920d0a16279202ec0350006008454284e3009d011e0108035150a138c1bc85bb03a6000c02382df00ab04940274047866a000c2dd81d300422a142718047009e498c948934b05a6037a023c2cd16fd00d601a80470006111402a8367066a074c1b48379008e000c39b96770aa60b342a183ad0bf901561c289e4808f0de4023895d0ec221ca023c661008e0de4302835309d200d2023c379004218dc322863d0886113402e86db0dbe1b8405486ff0e721cc43af83350006482c4ae817d06d201540e989b303e2011c8d292630982466c29e96f103da4d5c35f405d8c6e0de4010805d06ce18140e98003066a158c39e806f0ec2026470f85430d7a223455740998c6e0de402e86050ac61cf41b3806f0ec20d442b28635066a000c0e9844306d2559c0be844d2856503c2a9874d013210f40e74099866a074c1bc8099062a09e435c832b07c2115c1c28a0281330de404c406f8c0a158c00181d30c7a3c543b58e1f24d6154a02ec63d06f225743ae926b0e6e1d8478a81d300ce000a023c731014d00d61c283872aed0086118806f209e154c00180350e721cdc39d804703a600842c3844920be29f4372805d0c761a3463988f91a0e116a02ec3db00b901be11880350e721cdc39d804703a60084224806f0aa64a440b980b10ce6031c2ae802702d214a492f84bb11ce07c2058c68d03bd01be1188003006a1cdc02381d30042161c53e80b118e601bc34884a70956454c6be853508b502c6346806f846200d422480470e76245c39b81d3004201761d3895d1dfd00d6118804703a600842c38449006a000c02e9475297e4d5408180a900e201bc399876b0d1a24240209225240d01be39f8a7d0cc231ca02ec04700420174201904f0aa600d4612804703a600841d3819501ed017601a86d5025500d602e804703a6008411580031de200d4a408ed5164e16543b1403580ba4a442a9804700424e044a2830f006a1b9c3b5868d0f2d0176010804703a6017403780b1045605b2058c04703a6008402083ab12ba3b9a037c76b1de90176023800303a6013a023c047045605b402cc3670ca5011e115823102da02a401085870892011c03792bf0cde0dac37996bf0d2e1a3426e81a70b5e0d2402c88c305621f1402e406f808e01bc0238231004215c44ec83a5045a264a037c231004208ac0b680a90b0e112464b82c900de1a5c330868d09ba0d2431d81d90812057c18881e3041a032c8cc95230fea049c27a80b0824f05b405483c280df1dac04d40478042011c03782228247225c45c406f808e08c4115816d004215c422486610d1a)) (q (ReplayFast.packedGroup 6 0x107c5c6402d878a13f401640138152004a033c92712f9018e150808b0a75013e1c1826b12fa000451489e11426160c88f404d80020dda021c0e31b56062467e4041800203fa01ac001015614da010c2cd02fd005e07e87a30239002600b91e4800300d400087470012013403480410de60082020c035009a01a400480010e8e08da010c02100060024027804d006a0104b3e8069008601ac271800100ce1cdc814859116ce018c10d8a4c80d70264380806a80cf0024000874700bb1dac0074041806a0134034804300ce0134027804100060004010805d0cda161c0378b37149616442638651057e1c2c26c406f8cee096452d8591098e0e542bb8a6480bb019c0268001009e19dc0018041001200845bb8b750af601747d78591072a292a033c035009a01a4000804f0cee000c020800900424dc42b8858716ea5cc4037816b00ce164424e8b3680df00d4026806900120104010800326e2161c5ba8b770002138c2b8836b009e19dc03385910b7e0ef45c795ab172e0f347ea4067870e4c22026c041009a271202ec453166d01360018001009e00243a380212cfa138c4e4804d0b22127a027c00903bd013600480010e8e008408589a68083010400480010e8e1dac001858d0a2600842a9878b205d010600480010e8e1dac001858d0a2600d402092bf00d2154c3a1902e8083002400087470ed6008402084e30006163488288d70efa487c004804100021d1c3b580030b1a144c01a89af00d2020c5d385710b59010600480010e8e1dac01a866d0b0e110cb0f84ef02f60742004c04d00021d1c027804100120e04001802100ce4dc42b8858700ba0e640378b9c80cf01340008747008200241c080030042019c2b8858700ba0e645ce870f14e1019e00080090042019c402820f1315019e000804d0082154c0048381000600d4010857707322e7453885910e1e3ff48168f25107a2e9a026c001009e00241c0800300ce164489688d111ae41643be89bf009a2dbc2c3937114d2575421d406780422e42020c00900020e04001833f0e8e00d4010967d00ce01a402e89bf100a15cc020406780ce000400480210e160b7498e8ab280cf000400180092cfa1d1c0338e970ae206ac037c5910d0612fc1ca4067acfa002400180010042013c1b581ab00c702a41c0806314c226dc5b0821702d641342d384352d4a0cdc5d540638b221a0c38784bf14d215cc1ca404f806a0024000802100d205b416d8805072e264a004c009009e010c4c98001004220141bf88d30c62018c0008021100a00d4b2b865307ee0cd4b7f4063937e00844db8001100a00d40bd80030e86271440983eb135e274c2c3844306c21102027c009134501362bd96c4801300d4034800100420e1c38580091efe010c05e400980020e1c01a80690006198400485872cfa326c5a08c751691002600080030e8e0134004806e809b00d402180688013000446b877d000615ecb62802116790006001800113b20084004804d031e325c2c38a85229a0f8c398964c809b002401a803b004201348a6923f09c6264c9fc82ac809b0024010876109c625649bc85870bfa264c15e81de80130024053802100ce02940ef4009806a00ec01080090ec24fe491f82ad132500260048035007605b44d181df1b06264a004c04f00124afc04d4009a6fa0b2464b8035009e02a401080092e3e018c02687370bfe550417088e9138a100404481b901010226b8f903d0362020604f881a809b00d41648c97009a0164b0781ee80b3057c61294ef159500261648035009e02a4010836b245a02ec004804d8eaa06d4938803080130dac30482092546516c7f14001806a008403480a900b200ec00482c926fa0134000804f0112018c337836b245a0204b5f806b270a0a6c714826303aa06c40da927106f6087c36c406385920084031971f04da02542b887372aa21c8a04ac2251f1e168c7c840898042587c95f971f0139013e3b08cb7009d013664b8021031e0f8c3b0961e8003002401a82b9001200040268761009f19d40d7404d801200d4000806303be013c02640638876207c0f9404f875e350c9c68faf174d000601a806901520dac65b922d009e00047ef810703be2e9c21b864f05ee4e42027c03500d24afc65b803b0042018c5a4858b203e15045a04009806a01a4054800906d60254775803500d200241b5866f015248b4b5f93710ae232dc04a826b00760084035804f0aa6498c94884f511d21c5427b83bf05a64e0416b810f0c220c8c0b5817926960dec10f853303663b1c0c58343067a03446b0894d1d6e21ec7838e4302a250ec6b64009801212f4053808900cf161cb3e8066814f1d849fc832c813b09b400c4089801200841d784bd009e13041368979144a0062004c03500d202a401080890012161cb3e964d0aa64de441d85fc8013008427186610ec21a2c004851d125d002601084e30ec200d48a886e50dce48fc9fc8e8d2a06198403480a9012a10c4b4193a300e64c6430e81f702320c440bc81750402002428f4095804248b443184e281133bac027855302e64fe40ef4081806a01a4054922d01da24b4aa684090d0d016601a80690042016413580812cfa5b7c73d8b8b1762028c25f908510861f0c82092fb02d6045486b85a701121cdc04a818f1a81025668482f90231022644a90448103) (q (ReplayFast.packedGroup 6 0x6dc77f409981521b7c085856e80b7276404c805b179e28ac37c891f117d016e0718133074e016c515413381322f3c51586f9117e421c302852281c70d3c51580c9870a48e205fc0bf0202031c4f080c9071a02fc0e980e302d6033c95c40e3809a031c02d89e081932a2c05fc9e1017e031c0e9838507463b9a05fc1d3017e0bac026892a817f013c00181d301c602fc02680c9148102fe00180bf0b1e496453440bf85be02a447481d314b628d405f838903ba016a071c00303a60084a6980e3069e3bc42c7816d027a1384467898682070d3c00740e38b76038602d804c816f1d5c0da81bf12fe1de42fa40b380d202c2053c04d001d02960108132813f074c794406f82ca223c9dc932b00dd019e675815501c1016e00180f70322074c02d8553024e04ac7338f2109fa065c0a38e0c80b7029404f80f70322074cac7857d02561b9402d8191011602dc0c5405bab1e02a40c880a700ca0b344c1959b00ce5c8402d40a7814e29d49668ac8814f163c92c8a6b259a2b02052c19103a61d1c0678be8813f563c001809f017a16541c380a5130a4c2c3bd916c814b165432d89bf0dea547a04fc0030322074cac780a901660274053809f004213dc05289930a820ad44c181351c1a38049318b1d059502ce001819103a6563c4c980e3020615d42bc84f7130a26ec5b782b50b1e019405940e38006563c966898f130a13dcb90898681bf19943588180816302c405e40dd8cca08cc27440c98b263bc2058c0031346264c8e7864911964c2c4df40ad811615aa051c0a9063d006e4e280030036037403a803b003501d65a48ac52db6032200dc003158a2864058801b16ee032445f90872cbe2d24465877f208e15f415d8be500ea019406f407590b605b200dc0b11432196403a8b4900362e7425f928f108e21c449f40759c96597a00dc01b176a56fc04580e307b6221a00dc0b1176a160c224817d0036418427d80e307ba310c34688a50ffe18ec5bb807514e2197c0518d3917b1006e5da808b01c602b434688a50ffe1c448ee84d70035038e0588583158a286406fc2ef03bd0376058857d17ca03743118b4881bb01a4058857d01ba23443bb92550e522f641928a7081bb2f9489a8ac4819302c437c8bb4812b03ec0ef406b84a249c2029c27700d6014c81040678d360582010c0210005013e4f0804f13d5008638987150dce04e406e80c903ce037c3aa8021017201941ad835d066a01a4b72855703fd008604a813901ba032406f875500ce15c439388c90f82008438a803b0c0a074c0b5860b01c5037e0f3800f0172022a06ec1390ae2019c04a871b00421c1406f81d10e4e074c06e88cb066a05b41fb877f18960b6427889e91425037e01087150076074c4be80df0b1e18143aa8f2a8273008438a86e5027207b401d80df0ad107b604a857d03a2074c06e833507ee3b7a09cc095019215f403380210e2a1b9439388c90f8200ec2b4856703a6182c0b5844301c727848208a028193019c04a871313a6262c91e88c721c229444c94067812a008438986e50dee05b40f680e300ce032c03280c913a626bc2bc92d1118e211c83088bd136d032604a86f702da019c065806503da038c01087150afa0324ab3803b03a6182c09c8d0c8193019c3aa860480cf07b407180950dee05b438a855b00ca21cc1d081d31366032477a9091250e4ffc0fd834f0086019a0f6c0950dee03740b640e381c6079e065855a81c715c404a86f702da1b9436d868b00ca00ec0e980e30b7618142b7834b06f218dcb2c81e71316447c4c941e78682278488f89ea81c7025437b816d00ca00ec0e980210e261c5406f860b1406288c4f087e313d5037e0e9860b12f9025601080950b1e00ec0554095812a037c3aa803b03a6038c77e40df90e60e848344095817a008406580df03a2074c795858f018a02520e8c3a1249e01a2010c0210005073e10c8b9880431c540588715004200ec50c40218322008419a871507ce0e140e98ee50eaa3b5a010c0210e2a2712010c713039e309c38a80dd001e00843aa8a6d24fa28d20e7c71506ca2714538804d004325a446387e70e2a00840328b772bde2b12010c0cb00410376927836501b906ce1b2816c835f1c540b8801f0992242c827951d04be05d40df867c831700340c585f8835723fc92741198232000a0a5d4bf0295010e02189aa81bf037c2624199834235ba0b4c43302d201f20c5c1912682475a0c4c92910ae343a0c0c0c70a1d05fe3f680a680030004110414b8002052a0bbc001033102e600080b8820300040804029800200a20b8c0010a6d0546000894a829b00042c041458002084209bc001187d04c600096ca825f00047af412b80020972093c001179904960008b88823b00042f8411980022c0a08bc00107c904560008e64822300041af410f80023ab2085c00112c1041e000899e820700044e140ff8002172207bc0012d1d03ae000963a81c700044f640df800228ea068c0011749033e0008766819700043b640c780020dca061c001173d02f600089d6817700045d740b180022f8a055c0011451029e000898c814b00044e3409f8002270204ec00113b5026e0008ad88133000460340958002289a045c0010b11022600089e2810700041b840818ada59ba037c5ff0ad227542b586ed2c0e19140b8406b883a) (ReplayFast.packedGroup 6 0x19142b794bf036e49ac2ef929124c60b2c13a80d3010503060db914b0aa500a6014942102b60c42056c0210e2a1c4c00e92092b5a074c06d806081431d7c04fc083007601b40e9810b07ee1442043c0a1011601b4050809f039a039c7ba8443010602c408380a90b4e1b943718087015a3fdc0a2846e815b020c204830f0622031c146828f1e6a074418140879eea020c2d380030162027c0e680e7097a061c04385a51d1e060c2048fcd022a0632043cf750106169c058809f039a039c0508d730812021c759831103fa05a2050c0a11d263ff404f80ad003a073407380c1030a2c7c6f140c18c0a02c2050d0d7207a0284aa595bf0232034406085ef16ed03062c685970b09028604f80ad003a07340508139003902b60c8806c814f005c053402f815200ba036c06d0ade13d44bb81d3003a341c06085bb00da074c00e809f015a03841d540c180da074c00e81210ad501b603681d3089218f431b801d01aa19aa036c06d021a04aa036c0f7028d005e03680171ee901b600b8133066a0fdc0a0801d0182074c03640c184c2050409983f7066a005c060801d000e035c0ce88011cb9035e130814102660fdc19a80170182001c76b40c1803a030406b8ed7034a35aa06bc93305ce49a2060c0c1034a068c6ab406d8b8a3b5a00bc133066a0fdc00b909500da007406b896701d6564206bc06d003a04cc00b9095066a0fdc0e9959280db04cc00b9095066a0fdc0a0833f032201a401d812d01fa06d40af812901f2033c7408d891c5e02140b787bb0f7a1ec43ce81611f76431c7df851700d9005e06b8017025b06ec07ec03b02660cd41fb80cf1dc9019604984a52165005e06b815702820194099833507ee09ac01d8191067e033c7408dd11b1203f4042816f0f7a1e743ca8161187a3eec6908ee50372325c164861f1e260ce4102801681af0194099833507ee00740e9814d02660cd41fb826103a63b9406580cf025a066c111844901a9019603281c101d50196099810b0ca60074099810b066a0fdc130800303a6564c2ab938f07b2019406b81171dc9019627a806482af04cc19a83f700d2074c0ab810b1da9055e00e8daf271205360ab8e5c828305040a6816d8076033a0a6c133066a0fdc7e2414183a604cc19a83f71dc103ae1a7938901d504ce1cf80cb04c20d9486981330742033a099c26106ca434c0a083aa823f066c11240fb9aee3aec1528ecc81df1c5481f80b389ea184404140ab812a02c204fc195038e0072041c0b303a6020a028c01d0a1601442de4083866a020c03ac3f71da9018608f8061033d01960a790cb2af501860b881a51aa5016e00e805580aa016c79a806103ca026a030c1e51539016e02a833f1e6a010202ac09503bd013e1f483912726109a00ec01d02da007419a8329009e1d1c067965a809f013c02d80fb015628ac0db89eb00aa19644518a0280ab0074055847303d643da00ec17713f20074055897d00aa019400181d3019e018202ac01d12fa0b7c054814d03a6015447485530fca3c7a02ac01d12fa0534067809e803b007402d80ef01560404067805480b705dc4fc40558266016a00ec17713f201549d4801c80ab0194045401d80ea015479a801c80ab074c0678f2b00aa07dc0454065812a01920bbc97d045602ac0bb952713d508ae05586f51425077e0658040823b04740ef40958d2e025206fc0df03bd037606e81de810302040ef41e58d2e0792031c06303bd089614381de817302e40ef41a98352077a025c04b03bd088e27481de819b03340ef407b80f6077a02ec69700b905060a081de80cb01940ef41a7834e077a110cf6903bd044e08981de84370a240ef42198ada077a0edc1db03bd085e15081de842b0f240ef42118e22077a019c03303bd083e7a481de841b1a5c78a42099b3a077a103c91103bd080648581de83ff315c0ef405780ae077a0fdc59b03bd07e632b81de81ff03fc0ef41f7900e077a0fac8af03bd07ce44381de83e30f5c0ef41efa3aa077a065c697019507b635b81de83cf1acc0ef41dd8d62077a0eac6ab03bd074635281de836f1a2c0ef41ad8d12077a0cdc66503bd066633181de82fb197c0ef413d89be077a098c6c703bd04760bd868d0261026e04d803b15b5026e7bb811d132628e4001809b12d222fc82396b908c62acc2c69051003504c67ba8113026104764c9973100d103863ab834f11460382052c3af02390256065803b000602940be80950aa600843ad813d03a6341c4e58a7c827b155c6a5813c82fb21f48d3802116325974b10817d06ae352c2b181d30006231404a82af1afa14aca0a84eb14f9062e0fe8f0082e3068c0cc41698ac207520b0c19b102105561288168800b00140b8403d807a0bea0a8c17b01ed04f60e98d7c82733dd4058405f80be36d209ac15b26320cd49958cdd00f90486083819109fa03dc0908147032904860c883a281d7218406b40bf8d5e02c2044d15d02421ea4ae184e680ab015450b4001800232fc7734075817e0222000c00f16fe000403a8cd910cd01d65bf800f019e00042ac8eed01d600847788e050a2e01d2099c0f702661d1c08080cf069e0e1c91c4133800604cc46890590eee4c2c4fb8381209605ac27a81510c4504ce001874712ba44acb5c81330dea15d409a973713e904d6b4681ac82672844b468a0681c7)))) (q (q (ReplayFast.packedGroup 6 0x16fc09584fd0d46115401780070063009c00d402f825600ac0348443039a183c0ac816921b610fc0c54029888612f49be80290056074c1648c97209a06d403481b100b24c8444a40298886074c1648c9702a241340da81b100b2031c99085350ce2583c0148853022a121a015c0bd0162005c4c5865b07e6000c015802f0b1a1c2c4c9868527ad00be00d802f0162005c4c5402f80561c2c1c3865b005e02c410e843513261b341cd402f805600741c68747000a0eac91c402b93b2000401580ab013a05fc00b80b0805702ac4ec80b10c9a000c015956911a21ddc39683b50f9606cc007402b81563cd2013c04f084e391c28b90168043029c041401f8002002600280c50005001606780cb000300040368001036e001400480010056008400f807509ee5084343401f804200040048003004e007c016c6e50255007e0e2801f036e1d6428780652166024410340218056000400f80090006009c0db8021038a00b403290b30ade024437282070eb100b601d85bf1c3e29f41ec875507ee02a402380dd018d0086000801f036e002400181c300421b7c37284f509fa1d644768079230600b43c5802f0002007c2df81b703ba3a3403886a3017100be10588dc805b009c0db8001003e070c01084f50dca1d6436f88ed00f2460c03b8009005650842e381911e423b746bb8e671b6e3c341fb808509320bac4278ab3177a03ec3a981e7064d00ae000801f066a4c6499580a909ee169c01582ff005a5a144778039021a1d54679807a805b06dc19a82ff05fa4cac00084f70b7e007c20080a905d64c640048003004e071409589490bd25244372802301260244673875928320204103804b25065664704805f0312014c14f82031ac234ec044402b80020cd42d384f7003e00ac016401f834e007a016c001001204ac37281c50076524444c80be8057508409a40098002009c3a38009005656fc2b4856b2a96435c27e844f105600d401683a1005e059498c932b00d6524c272820e805f15a43728031010500b60048747004e000401595bf2a96435c2b5844f0ad213f441580350dca00b436f802f00de1b8c097403580060074390966700ce049401a8dfb1ac606847504035806a39446ac859f1c9100d60c981971b2d00ae000802b005f00ec036402b800216fc0158107018e1b7c372855f01b900ae01086e509fa3d943768895036e0282010c0010255002600081b7000b1d7c81e86e5020d000601381b7000a1d7c29086e7004200048b5910f0c6e1914221800900561784a778895010500ae001802b0bfe02c400e81d3075e0784030402b800600a470f81170106053caf980c6805353bcb07812e801300140db8001221e191431b802f0006009c0848907028601c470f4001836e00143af80210dce14840178001021250840a1815b011606a4041802900120c3a000c1b7000a14843af86e7004200ac2b186e50c1200bc00180270116020c06f81a9012e00d401e800103c60604110805108e204f43338407186500060db875f0042020c29080df006a00f40d4856310de09d4000403d8dce4ed4a4f8312806b06dc04b81a90ac61d7c01086db0a4218240eb827f043209ec12f8211015a199c0e5962d03e2504c85980730c3a25b2015d4ef0116020cb07889503520c44004c27b03ad001608d8027000600240db80ff006a1d64002808301be01f2002c1b7006a009c001802f008a002407f8561011607040bc81a9000a020c024802b04d200f400d85610056085404180a90a1e04fc47594130132162c386403d810602a41db819908a206dc3ac80032196045c0f68471027a00f466d85d9186617a420395b12e2a08a400d80990b1603947828f21082e1504662409995662ea405d9529167900d60138003005e00240db80ff0ac61584389875514fa0e8c01a808b02f205d40d48471027a020c20383c70a3e1a8c0f180b9276a527c313400982360022038c1f5054618ea004d541008a00bc0018027036e26cc70f875503ba025c00483a10bfe020c17080a90092159410380dd03c6043c3f840099366387c0ee801d001215146bc8127024a15f408980b0808b333c017c027036e49ac2e681bf008a01c4017809e808b06dc93580270b9a06fc27a95fd000651fc022856701fe07e2022c56308861124b4a8e1e804f06dc060855324c61c5493584f5004e07540f681552abe05740b181670a7a02641d080ef0166022c04b85630352020c02487fb0776011424340b3985e071204cc4f5003a026482f904d23da19aa04cc4f50e2a07540db926b012e02641a780f10105026600e81b724d6537caca407d815223d2013c55309ea06dc9358715004e184404f40278aa61c540db926b004e07d403e8099016649e427a9291044652fc0be819b0426034c8ef80748167154c27a80b30116159a059c34f0166154a04cc0f70aa501f60db802703ea154c93583a1011603ba013c1b70182154c935837909ea1c54001853f04aa18e432285df0ace15bc2b8816b012e02dc03e81d7013223dc045808304be009c4b6847106ea147c25e83e90b6221c4436888520b20d1454e829716ad02de0da927880fb18e40db80c10aa613d4322856f012e52fc93585df0e2a4a4493180d103fe25b403e922102ba03540d781752e2a020c2578d93005602da06ac01d00125652068c55309ea) (q (ReplayFast.packedGroup 5 0x560068013002e004c002800d0012005402b8524802b005400680cf1465005600880c700da00ec06780270115004600480010201003e00683a5112e2d3a002c009001e00140088015003600840638029005b0034036803b019e010a014c021018e099c00a800f005200b2017ccf3059500b6063800900da076433a803b01160564a6181ef0f8d00a600a800901e603d410b816d00d900860368015001e003403488950dce18fc3af8100803703b49264015801e003400a801b0d5e536c0e4806c8037005431f8009018e099c00d80b508f602e4067806280370034036803b002f033c8e54015801e00140048011802e000444b400f8012000400680cf0042003c0088ef502a60102008c0170749003e1a683a4800b00140078011001a002404581fb08dd004600689ff1ffd0036036802d00d20044006814b0d4e50840e2808b0b7e002400080cf004e0ccc018401182be436c0578069015200240008011019e0822008c0110add003600694af001a435ca10806d002a0712009c009000100360048001001a033c449400d801a0024057821a801b01b4009800d01d1004e0098068801b02940064009801200a400d803529de05ec0da81b11e6a0174b07812f005e00da00dc003007a00d403480a91e6a00a4106856b209a022c2b7847929ea1b9437185fb10a239542c6801a807b00fc01e83a4807f00f444b80291e6a000c9be8612807b00f401ac1d3005300fc036801d006a025479a801700523bd201fc035007b005c02a40358006032c01a40398a2e006a01ac0c5024500be164821e8053031c08780951e6a032200fc43f0336085c83d811e800f001c25e8005003e009e0018a7d25224e040018a7d004e3bd42a980f702ea05e427a92632522052c015806902e600a4b13813b0a7a1b9c38b831127f604c414082ca805313d422183750a3e03340f495310f71009e0018a7d0aa603dc0bc802b00d2054427a84430a52109402483bb000629f4020867124ca121c77a9291235a05cc112401f800a001c00f84bd003a01b42b0800314fa154c93180210152028c01385290e9a03c40478ce500c1009e00e8f450a4d001e00f80cf0052325c8c9802b03a601a40c8801f097a001c1bc81b5037606e42df812b005e177c0d5809b00b619d40cc811d03b607d40d68131004e1fcc5cc86031742073c139402f89fa16fc02086a308aa009c25987f31739001e00f81d30052325c8c98003088615c425e8f75008219c40038907132a00bc942840901b200d42d2803e806b3fec18d8e52805f0f5491980270fe62cdc3c580c3174240bc7fd870b0e921b3a003c1d31eea010464b91930592) (ReplayFast.packedGroup 3 0x6ac002800d0012000410090d7074a225c0c7800327320e3a008c00b001e074c03481ab0592325c004819b087e0414a858159036e0e940e6400f801e004c005806d00d2563c0458010801f004c005806d00d2563c002800903e619740074011801a225c1d2873480170044002800d0012005402680c702220b7c009801729b64bcc076952d006611440cc81f328fe00bc0128023011a06b41138d550ad6530c005847d03b658cc9bf81d90da601fc4d480190bda1fcc0a484d4802f00440638013009a00140888015001a01b401680cf2c1e325c16481b9037617ec42786750136006462980172976214200bc1370071))) (q (ReplayFast.packedGroup 2 0x25740678efe800f0e9c002c0cf0006040c001801d11e2200407140038012000c005800f03a601a40d58c97033600049e98443074a225c8c98007250a00140ec40078016003c0e98069035600240008897074a00440018007001a11f423883028023552c001400582b2021a001c08b0022002c00781d300d2) (q (ReplayFast.packedGroup 1 0x24000800b000e057c0418009192e0b2406780af21b6007c020400b819e000c00389330106074c164960f036a06f2003c013019e048a002c005000e) (ReplayFast.packedGroup 0 0x2b000e000c0bd800b00120004002400b8006001c0bd81d2800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34695 : (runProg 6 (evenMask 217) (s34695,get4 s34695 0) p34695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h60 h64 h78 h87 h91 h96 h106 h109 h111 h112 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s34695 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,(R (R Z7795 u64 64) u111 111),(R u1 Z4 1)⟩,⟨Z899,(R Z4995 u112 112),Z899,Z899⟩,⟨Z1813,(R (R Z5867 u60 60) u124 124),Z1813,Z1813⟩,⟨Z2665,(R Z7190 u16 16),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z176 1),Z3786,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1113,(R (R Z5184 u60 60) u124 124),Z1113,Z1113⟩,⟨Z1970,Z6442,Z1970,Z1970⟩,⟨(R u53 Z2819 53),(R Z7352 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4211 u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1328,(R Z5373 u106 106),Z1328,Z1328⟩,⟨Z2145,(R Z6782 u16 16),Z2145,Z2145⟩,⟨(R u121 Z2979 121),(R Z7462 u16 16),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4750 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1557 32),Z5694,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2366,(R Z6972 u30 30),Z2366,Z2366⟩,⟨Z3341,(R Z7657 u111 111),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,Z7835,(R u65 Z28 65)⟩,⟨(R Z966 u87 87),(R (R Z5044 u60 60) u124 124),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1848 68),Z6118,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2718 u124 124),(R Z7228 u30 30),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨Z242,Z3827,Z242,Z242⟩,⟨Z1132,(R Z5247 u87 87),Z1132,Z1132⟩,⟨Z2003,(R Z6537 u30 30),Z2003,Z2003⟩,⟨Z2890,(R Z7389 u111 111),Z2890,Z2890⟩⟩,⟨⟨Z466,Z4374,Z466,Z466⟩,⟨(R u27 Z1358 27),(R (R Z5412 u60 60) u124 124),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2214,(R Z6838 u64 64),Z2214,Z2214⟩,⟨Z3158,(R (R Z7480 u16 16) u111 111),Z3158,Z3158⟩⟩,⟨⟨Z723,(R (R Z4816 u78 78) u106 106),Z723,Z723⟩,⟨Z1595,Z5724,Z1595,Z1595⟩,⟨Z2455,Z7049,Z2455,Z2455⟩,⟨Z3390,(R Z7693 u30 30),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3677,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),Z5077,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1903 117),(R Z6253 u30 30),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2747 117),(R Z7264 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z302,Z3874,Z302,Z302⟩,⟨(R u32 Z1200 32),(R (R Z5276 u87 87) u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2033,(R Z6618 u111 111),Z2033,Z2033⟩,⟨Z2907,(R Z7421 u16 16),Z2907,Z2907⟩⟩,⟨⟨Z541,(R Z4566 u106 106),Z541,Z541⟩,⟨(R Z1469 u30 30),(R (R (R Z5548 u60 60) u106 106) u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2243,Z6870,Z2243,Z2243⟩,⟨(R Z3207 u125 125),Z7569,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z745,(R (R Z4866 u78 78) u106 106),Z745,Z745⟩,⟨(R u65 Z1698 65),(R (R (R Z5776 u60 60) u106 106) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7103,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3456,(R Z7727 u111 111),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3729,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1058 117),(R (R Z5145 u60 60) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1948,(R Z6342 u16 16),Z1948,Z1948⟩,⟨(R u117 Z2781 117),(R Z7298 u16 16),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4038 u60 60) u78 78) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),Z5339,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2072,(R Z6716 u16 16),Z2072,Z2072⟩,⟨(R u121 Z2934 121),(R (R Z7441 u16 16) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4691,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1498 u125 125),(R Z5653 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u109 Z2328 109),(R Z6917 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3292,Z7619,Z3292,Z3292⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4918 u60 60) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,Z5813,Z1761,Z1761⟩,⟨Z2613,Z7141,Z2613,Z2613⟩,⟨Z3527,(R Z7755 u30 30),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3589,(R Z7814 u64 64),(R u1 Z11 1)⟩,⟨Z908,Z5003,Z908,Z908⟩,⟨Z1817,(R Z5970 u16 16),Z1817,Z1817⟩,⟨Z2672,(R Z7195 u16 16),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z206 65),Z3793,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1117,(R (R Z5190 u60 60) u124 124),Z1117,Z1117⟩,⟨Z1974,(R Z6454 u30 30),Z1974,Z1974⟩,⟨(R u117 Z2833 117),(R (R Z7359 u30 30) u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4239 u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1333,(R (R (R Z5379 u60 60) u106 106) u124 124),Z1333,Z1333⟩,⟨Z2152,(R Z6787 u16 16),Z2152,Z2152⟩,⟨(R u57 Z3011 57),(R (R Z7467 u16 16) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z670,(R Z4764 u78 78),Z670,Z670⟩,⟨(R u32 Z1561 32),(R (R Z5705 u60 60) u124 124),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z6991 u64 64),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3355,(R Z7672 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R (R Z7841 u64 64) u111 111),(R u65 Z32 65)⟩,⟨Z970,(R (R Z5054 u60 60) u124 124),Z970,Z970⟩,⟨(R u68 Z1857 68),Z6150,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2726 53),(R Z7238 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z251,Z3831,Z251,Z251⟩,⟨Z1146,(R (R (R Z5255 u60 60) u87 87) u124 124),Z1146,Z1146⟩,⟨Z2010,(R Z6546 u30 30),Z2010,Z2010⟩,⟨Z2895,(R Z7394 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4410 u60 60) u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 (R u27 Z1395 27) 32),Z5417,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨Z2223,(R Z6844 u30 30),Z2223,Z2223⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7485 u16 16) u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z728 u16 16),(R (R Z4839 u78 78) u106 106),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R (R Z1603 u87 87) u96 96),(R (R Z5740 u60 60) u124 124),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R Z2475 u64 64),(R Z7065 u111 111),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3417,Z7701,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3686,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),Z5104,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z6302 u16 16),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2753,Z7278,Z2753,Z2753⟩⟩,⟨⟨Z316,Z3878,Z316,Z316⟩,⟨Z1224,(R Z5284 u87 87),Z1224,Z1224⟩,⟨Z2039,Z6634,Z2039,Z2039⟩,⟨Z2911,(R Z7425 u16 16),Z2911,Z2911⟩⟩,⟨⟨Z546,(R Z4588 u106 106),Z546,Z546⟩,⟨Z1473,(R (R Z5556 u60 60) u124 124),Z1473,Z1473⟩,⟨Z2255,(R Z6878 u111 111),Z2255,Z2255⟩,⟨Z3231,Z7584,Z3231,Z3231⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z4885 u78 78) u112 112),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1712,(R (R (R Z5783 u60 60) u106 106) u124 124),Z1712,Z1712⟩,⟨Z2582,(R Z7118 u30 30),Z2582,Z2582⟩,⟨Z3465,(R Z7733 u30 30),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3756,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1070 u87 87),(R (R (R Z5154 u60 60) u106 106) u124 124),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1952,(R Z6361 u30 30),Z1952,Z1952⟩,⟨(R u117 Z2785 117),(R Z7303 u16 16),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4150 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1282 u91 91),(R Z5356 u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2080 u112 112),Z6737,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2942 121),(R (R Z7445 u16 16) u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4708,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1535,Z5662,Z1535,Z1535⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R Z6934 u16 16),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7633 u30 30),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4933 u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R (R (R Z5840 u60 60) u112 112) u124 124),Z1765,Z1765⟩,⟨Z2639,Z7154,Z2639,Z2639⟩,⟨Z3534,(R (R Z7760 u30 30) u111 111),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3595,Z7821,(R u1 Z15 1)⟩,⟨Z915,(R Z5016 u106 106),Z915,Z915⟩,⟨(R u4 Z1827 4),Z6002,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2693,(R (R Z7199 u16 16) u111 111),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z213 65),Z3799,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1121,(R Z5199 u87 87),Z1121,Z1121⟩,⟨Z1982,Z6469,Z1982,Z1982⟩,⟨(R u117 Z2844 117),Z7366,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4252 u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1338,Z5386,Z1338,Z1338⟩,⟨Z2161,(R (R Z6792 u16 16) u64 64),Z2161,Z2161⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7471 u16 16) u111 111),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z705,(R (R Z4780 u78 78) u87 87),Z705,Z705⟩,⟨(R u27 Z1565 27),(R (R (R Z5714 u60 60) u106 106) u124 124),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2409,(R Z7021 u64 64),Z2409,Z2409⟩,⟨Z3373,(R Z7679 u111 111),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3645,(R Z7848 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),(R Z5062 u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),(R Z6193 u30 30),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2736 53),(R Z7248 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3837,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1155,(R Z5264 u87 87),Z1155,Z1155⟩,⟨(R Z2024 u111 111),(R Z6561 u30 30),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2899,(R Z7407 u16 16),Z2899,Z2899⟩⟩,⟨⟨Z500,Z4499,Z500,Z500⟩,⟨(R u32 Z1406 32),Z5528,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2235,Z6851,Z2235,Z2235⟩,⟨Z3197,Z7499,Z3197,Z3197⟩⟩,⟨⟨Z732,(R Z4847 u78 78),Z732,Z732⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R Z5751 u60 60) u124 124),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R Z7072 u16 16) u30 30),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3425,Z7708,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3707,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u68 Z1016 68),Z5129,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1924,(R (R Z6310 u16 16) u30 30),Z1924,Z1924⟩,⟨(R u53 Z2757 53),(R Z7284 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z330 u87 87),Z3882,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R (R Z5304 u60 60) u87 87) u124 124),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2050,Z6666,Z2050,Z2050⟩,⟨(R u57 Z2920 57),(R (R Z7431 u16 16) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4612 u60 60) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1479,(R (R (R Z5569 u60 60) u112 112) u124 124),Z1479,Z1479⟩,⟨(R Z2268 u60 60),Z6897,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z3235 u64 64),(R Z7591 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R (R Z4891 u60 60) u78 78) u124 124),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1735,(R Z5788 u106 106),Z1735,Z1735⟩,⟨Z2600,(R Z7127 u64 64),Z2600,Z2600⟩,⟨Z3491,(R Z7739 u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3761,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1098 u30 30),(R (R Z5162 u60 60) u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1961,Z6386,Z1961,Z1961⟩,⟨(R u117 Z2789 117),Z7328,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4175,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1315,Z5362,Z1315,Z1315⟩,⟨(R u57 Z2086 57),Z6760,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2946,(R (R (R Z7450 u16 16) u30 30) u111 111),Z2946,Z2946⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4712 u60 60) u124 124),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5670 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2348,(R Z6938 u16 16),Z2348,Z2348⟩,⟨Z3319,(R Z7645 u30 30),Z3319,Z3319⟩⟩,⟨⟨Z882,Z4940,Z882,Z882⟩,⟨Z1789,(R (R (R Z5850 u60 60) u112 112) u124 124),Z1789,Z1789⟩,⟨Z2648,(R Z7166 u64 64),Z2648,Z2648⟩,⟨Z3540,(R (R Z7765 u30 30) u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R Z7827 u111 111),(R u65 Z22 65)⟩,⟨(R u27 Z935 27),(R (R Z5026 u60 60) u124 124),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u4 Z1834 4),Z6066,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2714 u124 124),Z7218,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z225,Z3806,Z225,Z225⟩,⟨Z1125,(R (R Z5225 u87 87) u106 106),Z1125,Z1125⟩,⟨Z1995,Z6498,Z1995,Z1995⟩,⟨Z2878,Z7383,Z2878,Z2878⟩⟩,⟨⟨Z459,Z4300,Z459,Z459⟩,⟨(R u27 Z1346 27),(R Z5399 u112 112),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2198,(R Z6828 u64 64),Z2198,Z2198⟩,⟨(R (R Z3050 u91 91) u124 124),(R (R Z7476 u16 16) u111 111),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z719,(R Z4793 u78 78),Z719,Z719⟩,⟨(R u27 Z1570 27),Z5720,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2419,(R Z7031 u111 111),Z2419,Z2419⟩,⟨Z3384,(R (R Z7686 u64 64) u111 111),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3671,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),(R (R (R Z5070 u60 60) u87 87) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1877 53),Z6214,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2741 117),(R (R Z7254 u30 30) u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z281,Z3861,Z281,Z281⟩,⟨(R u32 Z1187 32),(R (R Z5271 u87 87) u106 106),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2028 u111 111),Z6602,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2903,(R Z7414 u16 16),Z2903,Z2903⟩⟩,⟨⟨Z523,(R (R Z4542 u60 60) u124 124),Z523,Z523⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5535 u112 112),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2239,Z6859,Z2239,Z2239⟩,⟨Z3203,(R Z7522 u30 30),Z3203,Z3203⟩⟩,⟨⟨Z737,(R Z4858 u78 78),Z737,Z737⟩,⟨(R u1 Z1663 1),(R Z5760 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7078 u16 16),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3441,(R Z7720 u111 111),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3719,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1032 53),Z5136,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1937,(R Z6326 u16 16),Z1937,Z1937⟩,⟨(R u53 Z2761 53),(R (R Z7291 u64 64) u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3886,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R Z5310 u60 60) u87 87) u124 124),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2060,(R Z6678 u111 111),Z2060,Z2060⟩,⟨(R u57 Z2929 57),(R Z7436 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4664 u60 60) u112 112) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1487,(R (R Z5581 u60 60) u124 124),Z1487,Z1487⟩,⟨(R (R Z2292 u106 106) u124 124),Z6912,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R Z3258 u111 111) u125 125),(R (R Z7596 u30 30) u64 64),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z4902 u60 60) u78 78) u124 124),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1741,(R (R Z5804 u60 60) u124 124),Z1741,Z1741⟩,⟨Z2607,(R (R Z7134 u30 30) u111 111),Z2607,Z2607⟩,⟨Z3498,(R (R Z7745 u30 30) u111 111),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3778,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1105,(R (R (R Z5175 u60 60) u112 112) u124 124),Z1105,Z1105⟩,⟨Z1965,(R Z6410 u30 30),Z1965,Z1965⟩,⟨(R u53 Z2809 53),(R Z7343 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z387,Z4183,Z387,Z387⟩,⟨Z1320,Z5369,Z1320,Z1320⟩,⟨(R u121 Z2125 121),Z6775,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2954 57),(R Z7456 u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u109 Z640 109),(R (R Z4741 u78 78) u106 106),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1553,Z5678,Z1553,Z1553⟩,⟨Z2362,(R Z6942 u16 16),Z2362,Z2362⟩,⟨Z3333,(R (R Z7649 u30 30) u111 111),Z3333,Z3333⟩⟩,⟨⟨Z889,(R (R Z4976 u60 60) u124 124),Z889,Z889⟩,⟨Z1802,(R (R Z5860 u60 60) u124 124),Z1802,Z1802⟩,⟨Z2659,(R Z7173 u16 16),Z2659,Z2659⟩,⟨Z3550,(R Z7788 u111 111),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R Z7802 u64 64),(R u1 Z8 1)⟩,⟨Z901,(R (R Z4999 u60 60) u124 124),Z901,Z901⟩,⟨Z1814,(R (R Z5869 u60 60) u124 124),Z1814,Z1814⟩,⟨Z2666,(R Z7191 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z180 1),Z3787,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1114,(R (R Z5187 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1971,(R Z6446 u64 64),Z1971,Z1971⟩,⟨(R u53 Z2820 53),(R Z7356 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4214 u87 87) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1329,(R Z5376 u106 106),Z1329,Z1329⟩,⟨Z2147,(R (R Z6783 u16 16) u30 30),Z2147,Z2147⟩,⟨(R u121 Z2981 121),(R Z7464 u16 16),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z657,(R Z4752 u78 78),Z657,Z657⟩,⟨(R u32 (R u27 Z1558 27) 32),(R (R Z5695 u60 60) u124 124),(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨Z2367,Z6973,Z2367,Z2367⟩,⟨Z3351,(R Z7659 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R Z7836 u64 64),(R u65 Z29 65)⟩,⟨(R Z967 u91 91),(R (R Z5048 u60 60) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1851 68),(R Z6129 u30 30),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2721 53),Z7232,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z248,Z3828,Z248,Z248⟩,⟨Z1134,(R Z5249 u87 87),Z1134,Z1134⟩,⟨Z2004,(R Z6538 u30 30),Z2004,Z2004⟩,⟨Z2891,(R Z7391 u64 64),Z2891,Z2891⟩⟩,⟨⟨Z469,Z4406,Z469,Z469⟩,⟨(R u27 Z1363 27),Z5414,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2215,(R Z6839 u30 30),Z2215,Z2215⟩,⟨(R Z3179 u64 64),(R (R Z7482 u16 16) u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z724,(R (R (R Z4823 u60 60) u78 78) u124 124),Z724,Z724⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z5735 u60 60) u112 112) u124 124),(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨Z2456,(R Z7053 u16 16),Z2456,Z2456⟩,⟨Z3412,(R (R Z7694 u30 30) u111 111),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3679,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5078 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6262,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2748 117),(R Z7269 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z303,Z3875,Z303,Z303⟩,⟨(R u32 Z1202 32),(R Z5281 u87 87),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2034,Z6622,Z2034,Z2034⟩,⟨Z2908,(R (R Z7422 u16 16) u64 64),Z2908,Z2908⟩⟩,⟨⟨(R Z543 u91 91),(R Z4574 u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1470 u30 30),(R Z5549 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2247,(R Z6873 u64 64),Z2247,Z2247⟩,⟨(R Z3208 u125 125),(R Z7577 u64 64),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z748,(R (R Z4867 u78 78) u106 106),Z748,Z748⟩,⟨(R u65 Z1700 65),(R Z5778 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,(R Z7108 u30 30),Z2560,Z2560⟩,⟨Z3458,(R Z7729 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3730,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1059 117),Z5147,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1949,(R (R Z6346 u16 16) u64 64),Z1949,Z1949⟩,⟨(R u117 Z2782 117),(R Z7299 u16 16),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4040 u60 60) u78 78) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1271 121),Z5352,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2077 u112 112),Z6727,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 Z2936 121),(R Z7442 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4697 u60 60) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1499 u125 125),Z5654,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 Z2330 109),Z6927,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7622 u64 64),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z843 65),Z4919,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u106 106),(R (R Z5814 u60 60) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2623,(R Z7142 u111 111),Z2623,Z2623⟩,⟨Z3528,(R Z7757 u30 30),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R (R Z7816 u64 64) u111 111),(R u1 Z12 1)⟩,⟨Z911,(R Z5005 u112 112),Z911,Z911⟩,⟨Z1818,(R Z5989 u30 30),Z1818,Z1818⟩,⟨Z2678,(R Z7196 u16 16),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z207 65),Z3794,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1118,(R (R Z5191 u60 60) u124 124),Z1118,Z1118⟩,⟨Z1975,(R Z6455 u30 30),Z1975,Z1975⟩,⟨(R u117 Z2834 117),(R (R Z7361 u30 30) u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4242 u60 60) u87 87) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1335,(R Z5380 u106 106),Z1335,Z1335⟩,⟨Z2154,(R Z6788 u16 16),Z2154,Z2154⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7468 u16 16),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R (R Z4765 u60 60) u78 78) u124 124),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u32 Z1562 32),(R (R Z5706 u60 60) u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2406,(R (R Z7000 u30 30) u64 64),Z2406,Z2406⟩,⟨Z3357,Z7673,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3641,(R Z7842 u64 64),(R u65 Z33 65)⟩,⟨(R u4 Z973 4),(R (R Z5055 u60 60) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),Z6162,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),Z7239,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z264,Z3832,Z264,Z264⟩,⟨Z1151,(R Z5257 u87 87),Z1151,Z1151⟩,⟨Z2013,(R Z6549 u30 30),Z2013,Z2013⟩,⟨Z2896,(R (R Z7396 u64 64) u111 111),Z2896,Z2896⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4411 u60 60) u124 124),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u32 (R u27 Z1399 27) 32),Z5521,(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨Z2224,(R (R Z6845 u30 30) u111 111),Z2224,Z2224⟩,⟨(R Z3183 u30 30),(R (R (R Z7487 u16 16) u64 64) u111 111),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z729 u16 16),(R (R Z4842 u78 78) u112 112),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R Z5744 u60 60) u124 124),(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨(R Z2476 u16 16),(R Z7067 u64 64),(R Z2476 u16 16),(R Z2476 u16 16)⟩,⟨Z3420,(R Z7702 u111 111),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3689,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),Z5106,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1913 117),(R Z6305 u16 16),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2754 53),Z7279,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z322,Z3879,Z322,Z322⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z5294 u87 87) u112 112),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2042,(R Z6642 u111 111),Z2042,Z2042⟩,⟨(R u57 Z2914 57),(R Z7428 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4604,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1474,Z5557,Z1474,Z1474⟩,⟨Z2264,(R Z6880 u64 64),Z2264,Z2264⟩,⟨(R Z3232 u64 64),Z7586,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z756 u111 111),(R (R (R (R Z4886 u60 60) u78 78) u112 112) u124 124),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1724,(R Z5785 u106 106),Z1724,Z1724⟩,⟨Z2585,Z7120,Z2585,Z2585⟩,⟨Z3467,(R Z7735 u30 30),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3758,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1076,(R Z5156 u106 106),Z1076,Z1076⟩,⟨Z1954,(R Z6362 u30 30),Z1954,Z1954⟩,⟨(R u117 Z2786 117),(R (R Z7304 u16 16) u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4156,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1288,Z5359,Z1288,Z1288⟩,⟨(R Z2081 u112 112),(R Z6745 u111 111),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2943 121),(R (R Z7447 u16 16) u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z599,(R (R Z4709 u60 60) u124 124),Z599,Z599⟩,⟨Z1544,(R Z5663 u106 106),Z1544,Z1544⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z6935 u16 16),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7642 u64 64),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4934 u60 60) u87 87) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1782,(R Z5842 u112 112),Z1782,Z1782⟩,⟨Z2645,Z7159,Z2645,Z2645⟩,⟨Z3536,(R Z7761 u30 30),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3596,(R Z7822 u64 64),(R u1 Z17 1)⟩,⟨Z916,(R (R (R Z5018 u60 60) u106 106) u124 124),Z916,Z916⟩,⟨(R u4 Z1828 4),Z6022,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2699,(R (R Z7201 u16 16) u64 64),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z214 65),Z3800,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1122,(R (R (R Z5205 u60 60) u87 87) u124 124),Z1122,Z1122⟩,⟨Z1984,(R Z6490 u64 64),Z1984,Z1984⟩,⟨(R u117 Z2846 117),(R Z7367 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z436,(R Z4274 u106 106),Z436,Z436⟩,⟨Z1339,(R (R Z5387 u60 60) u124 124),Z1339,Z1339⟩,⟨Z2189,Z6814,Z2189,Z2189⟩,⟨(R u121 Z3036 121),(R (R Z7473 u16 16) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z716,(R (R (R (R Z4781 u60 60) u78 78) u87 87) u124 124),Z716,Z716⟩,⟨(R u27 Z1566 27),(R Z5716 u106 106),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2410,Z7023,Z2410,Z2410⟩,⟨Z3375,(R Z7681 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3647,(R (R Z7852 u64 64) u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z5063 u87 87) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),Z6198,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),(R Z7251 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z277,Z3840,Z277,Z277⟩,⟨Z1182,(R (R (R Z5265 u60 60) u87 87) u124 124),Z1182,Z1182⟩,⟨(R Z2025 u111 111),(R Z6562 u30 30),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2900,(R (R Z7410 u16 16) u64 64),Z2900,Z2900⟩⟩,⟨⟨Z506,(R (R Z4501 u60 60) u124 124),Z506,Z506⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5529 u60 60) u124 124),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2236 u111 111),Z6852,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3198,Z7501,Z3198,Z3198⟩⟩,⟨⟨Z733,(R (R Z4852 u78 78) u112 112),Z733,Z733⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z5757 u106 106),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7073 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3427,(R Z7711 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3710,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1018,(R Z5131 u112 112),Z1018,Z1018⟩,⟨Z1928,(R Z6314 u16 16),Z1928,Z1928⟩,⟨(R u53 Z2758 53),(R Z7286 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z332 u87 87),Z3883,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R (R Z5307 u60 60) u87 87) u124 124),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2052,(R Z6669 u64 64),Z2052,Z2052⟩,⟨(R u57 Z2921 57),(R (R Z7433 u16 16) u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4616,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1481,(R Z5571 u112 112),Z1481,Z1481⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z6902 u16 16),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3237,(R Z7592 u30 30),Z3237,Z3237⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z4895 u60 60) u78 78) u124 124),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1736,(R (R (R Z5799 u60 60) u112 112) u124 124),Z1736,Z1736⟩,⟨Z2601,(R Z7131 u30 30),Z2601,Z2601⟩,⟨Z3493,(R (R Z7740 u30 30) u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3762,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1100 u30 30),Z5163,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1962,Z6394,Z1962,Z1962⟩,⟨Z2806,(R Z7333 u30 30),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4178 u60 60) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1316,(R Z5363 u106 106),Z1316,Z1316⟩,⟨(R u57 Z2099 57),(R Z6761 u111 111),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2951 57),(R (R Z7451 u16 16) u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z637,Z4719,Z637,Z637⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5671 u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2359,(R Z6939 u16 16),Z2359,Z2359⟩,⟨Z3325,(R Z7646 u30 30),Z3325,Z3325⟩⟩,⟨⟨Z885,(R (R Z4949 u60 60) u124 124),Z885,Z885⟩,⟨Z1790,(R (R (R Z5851 u60 60) u112 112) u124 124),Z1790,Z1790⟩,⟨Z2649,(R Z7167 u111 111),Z2649,Z2649⟩,⟨Z3542,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R (R Z7831 u64 64) u111 111),(R u65 Z24 65)⟩,⟨Z940,Z5028,Z940,Z940⟩,⟨(R u4 Z1836 4),Z6070,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2715,Z7223,Z2715,Z2715⟩⟩,⟨⟨Z228,Z3808,Z228,Z228⟩,⟨Z1126,(R Z5226 u87 87),Z1126,Z1126⟩,⟨Z1998,Z6502,Z1998,Z1998⟩,⟨(R Z2880 u64 64),Z7384,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z461,(R (R Z4302 u60 60) u124 124),Z461,Z461⟩,⟨(R u27 Z1347 27),(R (R (R Z5400 u60 60) u112 112) u124 124),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2207,(R Z6829 u30 30),Z2207,Z2207⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7477 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z720,(R Z4794 u78 78),Z720,Z720⟩,⟨(R u27 Z1571 27),Z5721,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2420,(R (R Z7035 u64 64) u111 111),Z2420,Z2420⟩,⟨Z3385,(R Z7688 u30 30),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3672,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),(R Z5071 u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1883 53),(R Z6222 u111 111),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2742 117),(R Z7255 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z289,Z3866,Z289,Z289⟩,⟨(R u32 Z1190 32),(R (R Z5273 u87 87) u106 106),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2029 u111 111),Z6606,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2904,(R Z7418 u16 16),Z2904,Z2904⟩⟩,⟨⟨Z526,(R (R Z4544 u60 60) u124 124),Z526,Z526⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5538,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2240 u111 111),(R Z6862 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3204,(R (R Z7530 u30 30) u64 64),Z3204,Z3204⟩⟩,⟨⟨Z739,(R (R Z4859 u78 78) u106 106),Z739,Z739⟩,⟨(R u65 Z1689 65),(R (R (R (R Z5771 u60 60) u106 106) u112 112) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7079 u16 16) u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3445,(R Z7722 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3724,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1038 53),Z5139,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1939,(R Z6330 u16 16),Z1939,Z1939⟩,⟨(R u53 Z2762 53),(R Z7295 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3987 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z5311 u60 60) u87 87) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2062,Z6682,Z2062,Z2062⟩,⟨(R u121 Z2930 121),(R Z7438 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4679,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1495 u125 125),Z5583,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6913,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R (R Z3260 u111 111) u125 125),Z7601,(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨Z811,(R Z4903 u78 78),Z811,Z811⟩,⟨Z1744,(R (R Z5808 u60 60) u124 124),Z1744,Z1744⟩,⟨Z2608,(R (R Z7136 u30 30) u64 64),Z2608,Z2608⟩,⟨Z3500,(R (R Z7747 u30 30) u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3780,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1107,Z5179,Z1107,Z1107⟩,⟨Z1966,Z6414,Z1966,Z1966⟩,⟨(R u53 Z2810 53),Z7347,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4192 u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1322,(R (R Z5370 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6776 u111 111),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2955 57),(R Z7457 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4744 u78 78) u112 112),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u32 (R u27 Z1554 27) 32),Z5679,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2363,(R (R Z6943 u16 16) u111 111),Z2363,Z2363⟩,⟨Z3335,(R Z7650 u30 30),Z3335,Z3335⟩⟩,⟨⟨Z890,Z4978,Z890,Z890⟩,⟨Z1803,(R (R Z5861 u60 60) u124 124),Z1803,Z1803⟩,⟨Z2660,Z7183,Z2660,Z2660⟩,⟨Z3566,(R Z7790 u64 64),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3577,(R Z7807 u64 64),(R u1 Z9 1)⟩,⟨Z903,Z5000,Z903,Z903⟩,⟨Z1815,(R (R Z5870 u60 60) u124 124),Z1815,Z1815⟩,⟨Z2667,(R (R Z7192 u16 16) u30 30),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z186 1),Z3789,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1115,Z5188,Z1115,Z1115⟩,⟨Z1972,Z6450,Z1972,Z1972⟩,⟨(R u53 Z2821 53),(R Z7357 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4220 u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1330,(R Z5377 u106 106),Z1330,Z1330⟩,⟨Z2149,(R Z6784 u16 16),Z2149,Z2149⟩,⟨Z2999,(R (R Z7465 u16 16) u111 111),Z2999,Z2999⟩⟩,⟨⟨Z659,(R (R Z4758 u78 78) u106 106),Z659,Z659⟩,⟨(R u32 (R u27 Z1559 27) 32),(R (R Z5699 u60 60) u124 124),(R u32 (R u27 Z1559 27) 32),(R u32 (R u27 Z1559 27) 32)⟩,⟨Z2368,(R Z6981 u64 64),Z2368,Z2368⟩,⟨Z3352,(R Z7666 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R Z7837 u111 111),(R u65 Z30 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R Z5051 u60 60) u124 124),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u68 Z1853 68),(R Z6130 u30 30),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2722 53),(R Z7235 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z249,Z3829,Z249,Z249⟩,⟨Z1135,(R (R Z5251 u87 87) u112 112),Z1135,Z1135⟩,⟨Z2007,(R Z6541 u30 30),Z2007,Z2007⟩,⟨Z2893,(R Z7392 u111 111),Z2893,Z2893⟩⟩,⟨⟨(R Z487 u78 78),Z4407,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u27 Z1367 27),(R (R Z5415 u60 60) u124 124),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2217,(R Z6842 u30 30),Z2217,Z2217⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7483 u16 16) u111 111),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z725,(R Z4825 u78 78),Z725,Z725⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),(R Z5736 u112 112),(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨Z2459,Z7057,Z2459,Z2459⟩,⟨Z3413,(R Z7695 u30 30),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3682,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5085 u60 60) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),(R Z6294 u16 16),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2751 117),(R Z7275 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z304,Z3876,Z304,Z304⟩,⟨Z1205,(R (R (R Z5282 u60 60) u87 87) u124 124),Z1205,Z1205⟩,⟨Z2035,(R Z6626 u64 64),Z2035,Z2035⟩,⟨Z2909,(R Z7423 u16 16),Z2909,Z2909⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4578 u60 60) u106 106) u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1471 u30 30),(R Z5550 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2249,Z6874,Z2249,Z2249⟩,⟨(R Z3209 u125 125),(R Z7578 u30 30),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R Z753 u111 111),(R (R (R Z4873 u60 60) u78 78) u124 124),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u65 Z1703 65),(R (R (R Z5780 u60 60) u106 106) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z7114,Z2576,Z2576⟩,⟨Z3460,(R (R Z7731 u64 64) u111 111),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3732,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),(R Z5148 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1950,Z6350,Z1950,Z1950⟩,⟨(R u117 Z2783 117),(R Z7301 u16 16),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4134,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),(R Z5353 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2078 u112 112),(R Z6733 u16 16),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2937 121),(R (R Z7443 u16 16) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4698 u60 60) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1531,(R Z5656 u112 112),Z1531,Z1531⟩,⟨(R u109 Z2339 109),Z6928,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7626 u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4923 u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1763 u106 106),(R (R Z5815 u60 60) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2634,(R Z7144 u64 64),Z2634,Z2634⟩,⟨Z3530,(R (R Z7758 u30 30) u64 64),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3593,Z7818,(R u1 Z13 1)⟩,⟨Z913,(R (R Z5009 u60 60) u124 124),Z913,Z913⟩,⟨(R u4 Z1822 4),(R Z5990 u30 30),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2690 u60 60),(R Z7197 u16 16),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u65 Z208 65),Z3795,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1119,(R Z5194 u87 87),Z1119,Z1119⟩,⟨Z1976,Z6458,Z1976,Z1976⟩,⟨(R u117 Z2835 117),Z7364,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4244 u60 60) u87 87) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1336,(R Z5381 u106 106),Z1336,Z1336⟩,⟨Z2157,(R Z6789 u16 16),Z2157,Z2157⟩,⟨(R u57 Z3013 57),(R Z7469 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4766 u78 78),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u32 Z1563 32),Z5707,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2407,(R Z7006 u111 111),Z2407,Z2407⟩,⟨Z3359,(R Z7677 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R Z7843 u111 111),(R u65 Z34 65)⟩,⟨(R u4 Z976 4),(R Z5057 u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),(R Z6166 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2732 53),Z7244,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z270,Z3833,Z270,Z270⟩,⟨Z1153,(R Z5259 u87 87),Z1153,Z1153⟩,⟨Z2016,(R Z6553 u30 30),Z2016,Z2016⟩,⟨Z2897,(R Z7400 u16 16),Z2897,Z2897⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4412 u60 60) u124 124),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u32 (R u27 Z1400 27) 32),Z5523,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨Z2225,(R (R Z6847 u30 30) u64 64),Z2225,Z2225⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7488 u16 16) u64 64),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z730 u16 16),(R Z4845 u78 78),(R Z730 u16 16),(R Z730 u16 16)⟩,⟨(R u32 Z1611 32),(R (R Z5747 u60 60) u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z7070 u16 16),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3422,(R Z7704 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3690,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5112 u60 60) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z6306 u16 16),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2755 53),(R Z7280 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z328 u87 87),Z3880,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R (R (R Z5295 u60 60) u87 87) u112 112) u124 124),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2044,Z6646,Z2044,Z2044⟩,⟨(R u57 Z2916 57),(R Z7429 u16 16),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4607,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1475,Z5558,Z1475,Z1475⟩,⟨(R Z2266 u60 60),(R (R Z6882 u64 64) u111 111),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3233 u64 64),(R Z7587 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z4887 u78 78) u112 112),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1729,(R (R (R Z5786 u60 60) u106 106) u124 124),Z1729,Z1729⟩,⟨Z2598,Z7123,Z2598,Z2598⟩,⟨Z3488,(R Z7736 u30 30),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3759,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1079,Z5160,Z1079,Z1079⟩,⟨Z1957,Z6370,Z1957,Z1957⟩,⟨(R u117 Z2787 117),(R (R Z7306 u16 16) u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4166,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1302,(R (R Z5360 u60 60) u124 124),Z1302,Z1302⟩,⟨(R Z2082 u112 112),(R Z6747 u64 64),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2944 121),(R (R Z7448 u16 16) u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z602,(R (R Z4710 u60 60) u124 124),Z602,Z602⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5665 u106 106) u112 112),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z6936 u16 16) u30 30),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7643 u30 30),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z859,(R Z4935 u87 87),Z859,Z859⟩,⟨Z1787,(R (R (R Z5844 u60 60) u112 112) u124 124),Z1787,Z1787⟩,⟨Z2646,(R Z7162 u64 64),Z2646,Z2646⟩,⟨Z3538,(R (R Z7762 u30 30) u64 64),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,Z7825,(R u1 Z18 1)⟩,⟨Z917,(R Z5019 u106 106),Z917,Z917⟩,⟨(R u4 Z1831 4),(R Z6042 u16 16),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2704,(R Z7212 u111 111),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z218 65),Z3801,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1123,(R Z5207 u87 87),Z1123,Z1123⟩,⟨Z1986,(R Z6493 u30 30),Z1986,Z1986⟩,⟨(R Z2857 u87 87),(R Z7369 u64 64),(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨Z440,(R Z4275 u106 106),Z440,Z440⟩,⟨Z1340,Z5388,Z1340,Z1340⟩,⟨Z2194,(R Z6819 u30 30),Z2194,Z2194⟩,⟨(R u121 Z3037 121),(R Z7474 u16 16),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z717,(R (R Z4789 u78 78) u106 106),Z717,Z717⟩,⟨Z1567,(R Z5718 u112 112),Z1567,Z1567⟩,⟨Z2411,(R Z7026 u64 64),Z2411,Z2411⟩,⟨Z3376,(R Z7682 u111 111),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3649,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),(R Z5064 u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,Z6202,Z1871,Z1871⟩,⟨(R u117 Z2738 117),(R Z7252 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z279 u78 78),Z3841,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u32 Z1184 32),(R Z5267 u87 87),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2026,(R (R Z6566 u30 30) u64 64),Z2026,Z2026⟩,⟨Z2901,(R Z7412 u16 16),Z2901,Z2901⟩⟩,⟨⟨(R u27 Z512 27),(R (R Z4503 u60 60) u124 124),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5531,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R Z2237 u111 111),(R Z6853 u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3199,(R Z7502 u30 30),Z3199,Z3199⟩⟩,⟨⟨Z734,(R Z4855 u78 78),Z734,Z734⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R (R Z5758 u60 60) u106 106) u124 124),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7076 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3428,Z7718,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3713,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1023,Z5134,Z1023,Z1023⟩,⟨Z1933,(R Z6318 u16 16),Z1933,Z1933⟩,⟨(R u53 Z2759 53),(R Z7287 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z333 u87 87),Z3884,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R Z1234 u96 96),(R Z5308 u87 87),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2053,(R Z6670 u64 64),Z2053,Z2053⟩,⟨(R u57 Z2922 57),(R (R Z7434 u16 16) u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4620,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1484,(R (R Z5574 u60 60) u124 124),Z1484,Z1484⟩,⟨(R (R Z2290 u106 106) u112 112),Z6904,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3244,(R (R Z7594 u30 30) u111 111),Z3244,Z3244⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z4898 u60 60) u78 78) u124 124),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1738,(R Z5800 u112 112),Z1738,Z1738⟩,⟨Z2602,(R Z7132 u30 30),Z2602,Z2602⟩,⟨Z3495,(R Z7742 u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3763,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1103,Z5164,Z1103,Z1103⟩,⟨Z1963,(R Z6398 u64 64),Z1963,Z1963⟩,⟨(R u53 Z2807 53),Z7339,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4181,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1317,Z5364,Z1317,Z1317⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6764 u16 16),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2952 57),(R (R (R Z7452 u16 16) u30 30) u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z4722 u60 60) u124 124),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R Z1551 u78 78),Z5676,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2360,(R Z6940 u16 16),Z2360,Z2360⟩,⟨Z3327,(R Z7647 u30 30),Z3327,Z3327⟩⟩,⟨⟨Z887,Z4968,Z887,Z887⟩,⟨Z1791,(R Z5852 u112 112),Z1791,Z1791⟩,⟨Z2657,(R Z7169 u64 64),Z2657,Z2657⟩,⟨Z3545,(R (R Z7768 u30 30) u64 64),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,Z7833,(R u65 Z25 65)⟩,⟨Z947,(R (R (R Z5039 u60 60) u112 112) u124 124),Z947,Z947⟩,⟨(R u4 Z1837 4),Z6074,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2716 u124 124),(R Z7224 u111 111),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z230,Z3823,Z230,Z230⟩,⟨Z1127,(R (R (R Z5232 u60 60) u87 87) u124 124),Z1127,Z1127⟩,⟨Z2001,(R Z6530 u64 64),Z2001,Z2001⟩,⟨(R Z2881 u64 64),(R Z7385 u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z462,(R (R Z4304 u60 60) u124 124),Z462,Z462⟩,⟨(R u27 Z1349 27),(R (R Z5405 u60 60) u124 124),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2210,Z6834,Z2210,Z2210⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7478 u16 16) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z721,(R (R (R Z4796 u60 60) u78 78) u124 124),Z721,Z721⟩,⟨(R u27 Z1572 27),(R (R Z5722 u60 60) u124 124),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2421,(R Z7036 u64 64),Z2421,Z2421⟩,⟨Z3386,(R Z7691 u30 30),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3674,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),(R Z5072 u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1887 53),(R Z6230 u64 64),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2744 117),(R (R Z7256 u30 30) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z290,Z3868,Z290,Z290⟩,⟨(R u32 Z1191 32),(R (R (R (R Z5274 u60 60) u87 87) u106 106) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2030,Z6610,Z2030,Z2030⟩,⟨Z2905,(R Z7419 u16 16),Z2905,Z2905⟩⟩,⟨⟨Z532,(R Z4553 u106 106),Z532,Z532⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5539 u60 60) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2241 u111 111),Z6865,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3205 u125 125),(R (R Z7565 u64 64) u111 111),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z742,(R (R (R Z4861 u78 78) u106 106) u112 112),Z742,Z742⟩,⟨(R u65 Z1692 65),(R (R Z5772 u106 106) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7081 u16 16) u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3446,Z7723,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3725,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1041 53),(R Z5141 u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1942,(R Z6334 u16 16),Z1942,Z1942⟩,⟨(R u53 Z2763 53),(R Z7296 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3994 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5331,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2066,(R Z6686 u64 64),Z2066,Z2066⟩,⟨(R u121 Z2932 121),(R Z7439 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4682 u60 60) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1496 u125 125),(R (R Z5584 u60 60) u124 124),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z6914 u111 111),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7602 u111 111),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4904 u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1750,Z5809,Z1750,Z1750⟩,⟨Z2609,Z7139,Z2609,Z2609⟩,⟨Z3501,(R (R Z7753 u30 30) u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3782,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1108,(R (R Z5180 u60 60) u124 124),Z1108,Z1108⟩,⟨Z1968,Z6418,Z1968,Z1968⟩,⟨(R u53 Z2817 53),Z7348,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4198 u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1325,Z5371,Z1325,Z1325⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6778 u64 64),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2956 57),(R (R Z7458 u16 16) u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u109 Z644 109),(R (R (R Z4748 u60 60) u78 78) u124 124),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u32 Z1555 32),(R (R (R Z5690 u60 60) u112 112) u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2364,(R (R Z6945 u16 16) u64 64),Z2364,Z2364⟩,⟨Z3337,(R (R Z7651 u30 30) u64 64),Z3337,Z3337⟩⟩,⟨⟨Z895,Z4991,Z895,Z895⟩,⟨Z1805,(R (R Z5863 u60 60) u124 124),Z1805,Z1805⟩,⟨Z2661,Z7184,Z2661,Z2661⟩,⟨Z3570,(R Z7791 u111 111),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3579,(R Z7811 u64 64),(R u1 Z10 1)⟩,⟨Z905,(R Z5002 u106 106),Z905,Z905⟩,⟨Z1816,(R (R Z5872 u60 60) u124 124),Z1816,Z1816⟩,⟨Z2669,(R Z7193 u16 16),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z202 65),Z3792,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1116,Z5189,Z1116,Z1116⟩,⟨Z1973,(R Z6453 u30 30),Z1973,Z1973⟩,⟨(R u53 Z2822 53),(R Z7358 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4238 u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1331,(R Z5378 u106 106),Z1331,Z1331⟩,⟨Z2151,(R Z6785 u16 16),Z2151,Z2151⟩,⟨(R u57 Z3010 57),(R Z7466 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z661,(R Z4759 u78 78),Z661,Z661⟩,⟨(R u32 (R u27 Z1560 27) 32),(R (R Z5702 u60 60) u124 124),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨(R u109 Z2382 109),Z6983,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3353,Z7667,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R Z7839 u64 64),(R u65 Z31 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z5052,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u68 Z1854 68),Z6138,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2725 53),(R Z7237 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z250,Z3830,Z250,Z250⟩,⟨Z1137,(R Z5254 u87 87),Z1137,Z1137⟩,⟨Z2009,(R Z6545 u30 30),Z2009,Z2009⟩,⟨Z2894,Z7393,Z2894,Z2894⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4409 u60 60) u124 124),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1394,(R (R Z5416 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2219,(R Z6843 u30 30),Z2219,Z2219⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7484 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z727 u16 16),(R Z4838 u78 78),(R Z727 u16 16),(R Z727 u16 16)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5737 u112 112),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2465,Z7064,Z2465,Z2465⟩,⟨Z3415,(R (R Z7696 u30 30) u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3684,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),Z5087,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),(R Z6298 u16 16),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7277 u64 64),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z306,Z3877,Z306,Z306⟩,⟨Z1221,(R Z5283 u87 87),Z1221,Z1221⟩,⟨Z2038,Z6630,Z2038,Z2038⟩,⟨Z2910,(R (R Z7424 u16 16) u30 30),Z2910,Z2910⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4580 u60 60) u106 106) u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1472 u30 30),Z5555,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2253,(R Z6877 u64 64),Z2253,Z2253⟩,⟨Z3211,Z7580,Z3211,Z3211⟩⟩,⟨⟨(R Z754 u111 111),(R Z4874 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1706,(R Z5782 u106 106),Z1706,Z1706⟩,⟨Z2581,(R Z7117 u64 64),Z2581,Z2581⟩,⟨Z3462,(R Z7732 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3754,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1069 117),(R Z5153 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1951,Z6354,Z1951,Z1951⟩,⟨(R u117 Z2784 117),(R Z7302 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4143,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),Z5354,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2079,Z6734,Z2079,Z2079⟩,⟨(R u121 Z2938 121),(R (R Z7444 u16 16) u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4706,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1533,(R (R Z5660 u60 60) u124 124),Z1533,Z1533⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z6933 u16 16),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R Z7631 u64 64) u111 111),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4926 u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u106 106),Z5816,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2635,(R Z7151 u64 64),Z2635,Z2635⟩,⟨Z3531,(R Z7759 u30 30),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3594,Z7819,(R u1 Z14 1)⟩,⟨Z914,Z5011,Z914,Z914⟩,⟨(R u4 Z1825 4),Z5998,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2692 u60 60),(R Z7198 u16 16),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u65 Z212 65),Z3797,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1120,(R (R Z5198 u87 87) u106 106),Z1120,Z1120⟩,⟨Z1977,Z6462,Z1977,Z1977⟩,⟨(R u117 Z2843 117),Z7365,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4250 u87 87),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1337,Z5385,Z1337,Z1337⟩,⟨Z2159,(R (R Z6790 u16 16) u111 111),Z2159,Z2159⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7470 u16 16),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4767 u78 78),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u27 Z1564 27),(R Z5708 u106 106),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2408,Z7018,Z2408,Z2408⟩,⟨Z3372,Z7678,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3644,(R (R Z7847 u64 64) u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),(R Z5061 u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),(R Z6174 u16 16),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2735 53),(R Z7247 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3835,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1154,(R (R Z5261 u87 87) u112 112),Z1154,Z1154⟩,⟨Z2022,(R (R Z6557 u30 30) u111 111),Z2022,Z2022⟩,⟨Z2898,(R (R Z7401 u16 16) u30 30),Z2898,Z2898⟩⟩,⟨⟨Z493,Z4491,Z493,Z493⟩,⟨(R u32 Z1405 32),(R Z5525 u112 112),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2230,Z6850,Z2230,Z2230⟩,⟨Z3196,Z7490,Z3196,Z3196⟩⟩,⟨⟨Z731,(R (R (R Z4846 u60 60) u78 78) u124 124),Z731,Z731⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5750 u60 60) u124 124),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z7071 u16 16),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3424,Z7707,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3691,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1015 68),Z5127,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z6309 u16 16) u30 30),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2756 53),(R Z7282 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z329,Z3881,Z329,Z329⟩,⟨(R Z1231 u87 87),(R (R (R Z5300 u60 60) u87 87) u124 124),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2047,(R Z6662 u111 111),Z2047,Z2047⟩,⟨(R u57 Z2918 57),(R Z7430 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4609 u60 60) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1476,(R Z5568 u112 112),Z1476,Z1476⟩,⟨(R Z2267 u60 60),(R Z6886 u16 16),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3234 u64 64),(R Z7588 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4888 u78 78) u112 112),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1734,(R (R (R Z5787 u60 60) u106 106) u124 124),Z1734,Z1734⟩,⟨Z2599,Z7124,Z2599,Z2599⟩,⟨Z3489,(R Z7737 u30 30),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3760,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1088,Z5161,Z1088,Z1088⟩,⟨Z1959,Z6374,Z1959,Z1959⟩,⟨(R u117 Z2788 117),Z7316,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4167,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1311 u30 30),Z5361,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2083,(R Z6749 u16 16),Z2083,Z2083⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z7449 u16 16) u30 30),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z620,(R (R Z4711 u60 60) u124 124),Z620,Z620⟩,⟨(R Z1548 u96 96),(R (R (R Z5669 u60 60) u106 106) u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R Z6937 u16 16),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨Z3317,(R Z7644 u30 30),Z3317,Z3317⟩⟩,⟨⟨Z864,(R Z4936 u87 87),Z864,Z864⟩,⟨Z1788,(R (R (R Z5847 u60 60) u112 112) u124 124),Z1788,Z1788⟩,⟨Z2647,Z7163,Z2647,Z2647⟩,⟨Z3539,(R (R Z7763 u30 30) u111 111),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R Z7826 u64 64),(R u65 Z21 65)⟩,⟨Z930,(R Z5022 u112 112),Z930,Z930⟩,⟨(R u4 Z1833 4),(R Z6061 u30 30),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2713 u124 124),(R Z7217 u30 30),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u65 Z219 65),Z3803,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1124,(R Z5224 u87 87),Z1124,Z1124⟩,⟨Z1990,(R Z6494 u30 30),Z1990,Z1990⟩,⟨Z2859,Z7379,Z2859,Z2859⟩⟩,⟨⟨Z453,Z4280,Z453,Z453⟩,⟨(R u27 Z1344 27),Z5389,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2196,Z6825,Z2196,Z2196⟩,⟨(R u121 Z3039 121),(R Z7475 u16 16),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z718,(R (R Z4792 u78 78) u112 112),Z718,Z718⟩,⟨Z1568,Z5719,Z1568,Z1568⟩,⟨Z2418,(R Z7028 u111 111),Z2418,Z2418⟩,⟨Z3382,(R Z7684 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3651,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z5066 u87 87) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1874 53),Z6206,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2740 117),(R Z7253 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3854,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1186,(R (R Z5268 u87 87) u106 106),Z1186,Z1186⟩,⟨(R Z2027 u111 111),Z6570,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2902,(R (R Z7413 u16 16) u30 30),Z2902,Z2902⟩⟩,⟨⟨Z515,Z4520,Z515,Z515⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5533,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R Z2238 u111 111),(R Z6855 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3200,(R Z7511 u64 64),Z3200,Z3200⟩⟩,⟨⟨Z736,(R (R (R Z4856 u60 60) u78 78) u124 124),Z736,Z736⟩,⟨Z1659,(R Z5759 u106 106),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7077 u16 16),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3430,Z7719,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3715,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1027 53),(R (R Z5135 u60 60) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1935,(R Z6322 u16 16),Z1935,Z1935⟩,⟨(R u53 Z2760 53),(R Z7290 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z334,Z3885,Z334,Z334⟩,⟨Z1235,(R Z5309 u87 87),Z1235,Z1235⟩,⟨Z2059,Z6674,Z2059,Z2059⟩,⟨(R u57 Z2927 57),(R Z7435 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4662 u60 60) u112 112) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1485,(R (R Z5578 u60 60) u124 124),Z1485,Z1485⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z6906,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3246,(R Z7595 u30 30),Z3246,Z3246⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R (R Z4901 u60 60) u78 78) u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1739,(R Z5801 u112 112),Z1739,Z1739⟩,⟨Z2606,(R Z7133 u30 30),Z2606,Z2606⟩,⟨Z3496,(R Z7744 u30 30),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3775,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1104,(R Z5174 u112 112),Z1104,Z1104⟩,⟨Z1964,(R Z6409 u30 30),Z1964,Z1964⟩,⟨(R u53 Z2808 53),(R Z7342 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4182,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1319,(R Z5366 u112 112),Z1319,Z1319⟩,⟨(R u121 Z2123 121),Z6768,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2953 57),(R Z7455 u16 16),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z639,(R (R Z4726 u60 60) u124 124),Z639,Z639⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5677 u60 60) u124 124),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2361,(R Z6941 u16 16),Z2361,Z2361⟩,⟨Z3331,(R Z7648 u30 30),Z3331,Z3331⟩⟩,⟨⟨Z888,(R Z4969 u106 106),Z888,Z888⟩,⟨Z1796,(R (R Z5857 u60 60) u124 124),Z1796,Z1796⟩,⟨Z2658,(R (R Z7171 u64 64) u111 111),Z2658,Z2658⟩,⟨Z3547,(R Z7786 u64 64),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R Z7834 u111 111),(R u65 Z26 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z5041 u112 112),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u4 Z1838 4),(R Z6110 u16 16),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2717 u124 124),(R Z7226 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z237,Z3826,Z237,Z237⟩,⟨Z1128,(R Z5234 u87 87),Z1128,Z1128⟩,⟨Z2002,(R Z6533 u30 30),Z2002,Z2002⟩,⟨(R Z2883 u64 64),Z7388,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z464,Z4312,Z464,Z464⟩,⟨(R u27 Z1351 27),(R (R Z5409 u60 60) u124 124),(R u27 Z1351 27),(R u27 Z1351 27)⟩,⟨Z2212,Z6835,Z2212,Z2212⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7479 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z722,(R Z4797 u78 78),Z722,Z722⟩,⟨Z1573,Z5723,Z1573,Z1573⟩,⟨(R Z2425 u45 45),(R Z7038 u16 16),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3388,(R Z7692 u30 30),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3675,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),Z5076,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1900 117),(R Z6234 u16 16),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2745 117),Z7261,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z301,Z3873,Z301,Z301⟩,⟨(R u32 Z1197 32),(R (R Z5275 u87 87) u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2032,Z6614,Z2032,Z2032⟩,⟨Z2906,(R (R Z7420 u16 16) u111 111),Z2906,Z2906⟩⟩,⟨⟨(R Z540 u91 91),(R Z4555 u106 106),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1447,(R Z5542 u106 106),Z1447,Z1447⟩,⟨Z2242,Z6869,Z2242,Z2242⟩,⟨(R Z3206 u125 125),(R Z7568 u30 30),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z743,(R (R (R (R Z4865 u60 60) u78 78) u106 106) u124 124),Z743,Z743⟩,⟨(R u65 Z1694 65),(R (R Z5773 u106 106) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7085 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3452,(R Z7726 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3726,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1056 117),Z5144,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1945,(R (R Z6338 u16 16) u111 111),Z1945,Z1945⟩,⟨(R u117 Z2780 117),(R (R Z7297 u16 16) u30 30),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4035 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),(R (R Z5337 u60 60) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2068,(R Z6710 u64 64),Z2068,Z2068⟩,⟨(R u121 Z2933 121),(R Z7440 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4684 u60 60) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1497 u125 125),(R (R Z5585 u60 60) u124 124),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u109 Z2326 109),(R Z6916 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7604 u64 64),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u1 Z817 1),Z4917,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1760 u106 106),(R (R Z5811 u60 60) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2611,Z7140,Z2611,Z2611⟩,⟨Z3506,(R Z7754 u30 30),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z175,Z3784,Z175,Z175⟩,⟨Z1110,Z5183,Z1110,Z1110⟩,⟨Z1969,Z6430,Z1969,Z1969⟩,⟨(R u53 Z2818 53),Z7349,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4209 u87 87),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1326,Z5372,Z1326,Z1326⟩,⟨Z2140,(R Z6781 u16 16),Z2140,Z2140⟩,⟨(R u121 Z2977 121),(R (R Z7460 u16 16) u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4749 u78 78),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u32 Z1556 32),(R Z5691 u112 112),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2365,(R Z6961 u30 30),Z2365,Z2365⟩,⟨Z3339,Z7653,Z3339,Z3339⟩⟩,⟨⟨Z897,(R Z4992 u106 106),Z897,Z897⟩,⟨Z1808,(R (R Z5866 u60 60) u124 124),Z1808,Z1808⟩,⟨Z2662,(R Z7189 u16 16),Z2662,Z2662⟩,⟨Z3572,(R Z7793 u64 64),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34695 ok34695)
