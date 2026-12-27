import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s33526 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293463) (lf 7231970454783723536440) (lf 90117)) (node (lf 125906229436579) (lf 1026916379263352860) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161600707) (lf 1144031961552699446) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 1022421580024102948) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1006739467) (lf 3244369) (lf 1006739467) (lf 1006739467)) (node (lf 12685025421) (lf 136347495645212) (lf 12685025421) (lf 12685025421)) (node (lf 13758980235) (lf 123159127523406) (lf 13758980235) (lf 13758980235)) (node (lf 8389501029) (lf 990869992742436876) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013723795) (lf 3391869) (lf 12013723795) (lf 12013723795)) (node (lf 92484965266054652776169490) (lf 9150666011339979096094) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12544308436063486509076) (lf 9298276018015710412876) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023651) (lf 118756785979406) (lf 2023651) (lf 2023651))) (node (node (lf 837756402512576650) (lf 12483338298) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 136351858360472) (lf 123157382692916) (lf 136351858360472) (lf 136351858360472)) (node (lf 8523620439) (lf 9372063008604333998182) (lf 8523620439) (lf 8523620439)) (node (lf 1121531562716496056) (lf 96767358402586) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1597575) (lf 3227943) (lf 1044936275599687736) (lf 1597575)) (node (lf 8486285992611741450374) (lf 963872580610506780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 918844288368394372) (lf 12482936890) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 132506789404873) (lf 1022420481854636088) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887580933094851559428) (lf 3359067) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941189316623) (lf 95668115193886) (lf 26941189316623) (lf 26941189316623)) (node (lf 990904631520952460) (lf 14362034262) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584211023) (lf 7305739392490930634764) (lf 7584211023) (lf 7584211023))) (node (node (lf 810731505810817156) (lf 98959536390151) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025198314593337364) (lf 102266258800686) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415255) (lf 1080977167783510094) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566549) (lf 6936804515414115024916) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636696870935) (lf 15301910628) (lf 34636696870935) (lf 34636696870935)) (node (lf 105016045559963) (lf 8855401024664405458996) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843297) (lf 78071970005006) (lf 1843297) (lf 1843297)) (node (lf 139104127525053) (lf 7010510435711887654948) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1613957) (lf 3408183) (lf 108864402407486) (lf 1613957)) (node (lf 11879653543) (lf 17046683676) (lf 11879653543) (lf 11879653543)) (node (lf 7896134315035445444742) (lf 9150512904345811009594) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052578913616040) (lf 15235252284) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113811198713999) (lf 3506533) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015105904783) (lf 112160789856286) (lf 105015105904783) (lf 105015105904783)) (node (lf 113813011087502) (lf 126458870415456) (lf 113813011087502) (lf 113813011087502)) (node (lf 17114718383) (lf 6124994650483552600078) (lf 17114718383) (lf 17114718383))) (node (node (lf 963857191877664902) (lf 918829990421299246) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9002857885867424759956) (lf 927837186387722286) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769417) (lf 1117024657037197396) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523800679) (lf 84672461881366) (lf 8523800679) (lf 8523800679))) (node (node (lf 105014032031887) (lf 113258623877198) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685107381) (lf 9372062981116543303732) (lf 12685107381) (lf 12685107381)) (node (lf 57731139018789) (lf 1022425976996937748) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326211) (lf 7231952430489609371686) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1187975) (lf 3359043) (lf 1044943972181082182) (lf 1187975)) (node (lf 1400995) (lf 1135020364117164060) (lf 1400995) (lf 1400995)) (node (lf 13490512069) (lf 9372062984415078187066) (lf 13490512069) (lf 13490512069)) (node (lf 1941707) (lf 124809065988176) (lf 1941707) (lf 1941707))) (node (node (lf 9731956877) (lf 3359091) (lf 9731956877) (lf 9731956877)) (node (lf 11879702697) (lf 9371873817837565493278) (lf 11879702697) (lf 11879702697)) (node (lf 101553901350691461298454544) (lf 139654083887216) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132506990739632) (lf 8560117990604973473806) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1515673) (lf 1080962875541815348) (lf 1515673) (lf 1515673)) (node (lf 93696104730988573316399126) (lf 1080959575597465646) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6107586587) (lf 1035953265466703962) (lf 6107586587) (lf 6107586587)) (node (lf 13872496543863466164312) (lf 104463671476246) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013838499) (lf 1144031962157006934) (lf 12013838499) (lf 12013838499)) (node (lf 105015911243935) (lf 963882476215304246) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731273252903) (lf 16845553686) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326221) (lf 127554489745446) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286731) (lf 3277083) (lf 103366441533496) (lf 286731)) (node (lf 15369412773) (lf 1144013269854748700) (lf 15369412773) (lf 15369412773)) (node (lf 46734412128323) (lf 139646433181750) (lf 46734412128323) (lf 46734412128323)) (node (lf 62129454243913) (lf 1022421580158320678) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9597722763) (lf 3391829) (lf 9597722763) (lf 9597722763)) (node (lf 15906152589) (lf 1035953265466703900) (lf 15906152589) (lf 15906152589)) (node (lf 1679437) (lf 136353267253326) (lf 1679437) (lf 1679437)) (node (lf 16980517101) (lf 6936642381429482881036) (lf 16980517101) (lf 16980517101))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 9372080983420424912926) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587159) (lf 1080977167783460942) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056403) (lf 82473304375316) (lf 2056403) (lf 2056403))) (node (node (lf 102264984453258) (lf 1144016568860000314) (lf 102264984453258) (lf 102264984453258)) (node (lf 34638710399003) (lf 138550545711156) (lf 34638710399003) (lf 34638710399003)) (node (lf 8523620383) (lf 1130504670935449612) (lf 8523620383) (lf 8523620383)) (node (lf 1007707) (lf 103364428267546) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1335443) (lf 3440943) (lf 14765457464) (lf 1335443)) (node (lf 1384489) (lf 1144016568389681180) (lf 1384489) (lf 1384489)) (node (lf 1026932878649892996) (lf 125356808634426) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136905372803301) (lf 120958627897400) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13758505101) (lf 3490139) (lf 13758505101) (lf 13758505101)) (node (lf 91277957943850287122169894) (lf 10603642910) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472097415308) (lf 131955757547606) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449927727) (lf 990895281510252556) (lf 7449927727) (lf 7449927727))) (node (node (lf 47832447049751) (lf 117656670355484) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973740197) (lf 113261375242286) (lf 101716973740197) (lf 101716973740197)) (node (lf 972895731106496662) (lf 9371954909019137376334) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7852433461) (lf 990896381558767636) (lf 7852433461) (lf 7852433461))) (node (node (lf 4228112411) (lf 16643981319) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276715) (lf 1080962874132348980) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101296856) (lf 124809334865934) (lf 15101296856) (lf 15101296856)) (node (lf 1139548160517701820) (lf 101166076067876) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 581639) (lf 3178809) (lf 118760007204926) (lf 581639)) (node (lf 12416524453) (lf 1026932871938015260) (lf 12416524453) (lf 12416524453)) (node (lf 8486466157489704943750) (lf 1080966172667183162) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893003) (lf 1044959920871243838) (lf 893003) (lf 893003))) (node (node (lf 6420178585566483398790) (lf 3457383) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715651750) (lf 10603937822) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071970524325265550) (lf 139653010145376) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129856913489) (lf 8559982882616152113166) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3825410071) (lf 1035923580733145134) (lf 3825410071) (lf 3825410071)) (node (lf 34638441930803) (lf 8486430111093989425198) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709622509769) (lf 1144052852273938516) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986798647) (lf 96767089967126) (lf 7986798647) (lf 7986798647))) (node (node (lf 15100797073) (lf 1144027564110495822) (lf 15100797073) (lf 15100797073)) (node (lf 138551150198964) (lf 13690830902) (lf 138551150198964) (lf 138551150198964)) (node (lf 130307766132933) (lf 1044959918052671508) (lf 130307766132933) (lf 130307766132933)) (node (lf 3547567) (lf 990895283255083046) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187973) (lf 3342661) (lf 127556637229126) (lf 1187973)) (node (lf 12550791339) (lf 131948912214044) (lf 12550791339) (lf 12550791339)) (node (lf 15638012101) (lf 117661435084876) (lf 15638012101) (lf 15638012101)) (node (lf 1958091) (lf 120960775381080) (lf 1958091) (lf 1958091))) (node (node (lf 11879456909) (lf 3506547) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849681) (lf 8265105202209998159902) (lf 132503030849681) (lf 132503030849681)) (node (lf 6107603027) (lf 7896134317226884448332) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 855761999895183374) (lf 974947) (lf 974947))) (node (node (lf 32437673631771) (lf 1144013270325116980) (lf 32437673631771) (lf 32437673631771)) (node (lf 66524279136297) (lf 9298194936729743179822) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103322218701) (lf 1144050653250650202) (lf 139103322218701) (lf 139103322218701)) (node (lf 13872496542763149099064) (lf 108861718052886) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8338730055520019054755) (lf 1035953267547095140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105015844126878) (lf 963883575726948406) (lf 105015844126878) (lf 105015844126878)) (node (lf 131407277777095) (lf 1022420479841370138) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260687) (lf 990895283926171696) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548899) (lf 3490077) (lf 104465953177656) (lf 548899)) (node (lf 56628540203047) (lf 117653515976732) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042054213) (lf 1144039658134208566) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454227497) (lf 15235072038) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10403045515) (lf 3408215) (lf 10403045515) (lf 10403045515)) (node (lf 1062946280492531852) (lf 1080990361923141660) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 12249124496039062568972) (lf 737364) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906676941) (lf 82472767504396) (lf 15906676941) (lf 15906676941))) (node (node (lf 29139004497941) (lf 3408255) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538930286643) (lf 11677384750) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106488855) (lf 8265105228598277226574) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 990876590349172756) (lf 1728691) (lf 1728691))) (node (node (lf 33537051025421) (lf 1089620) (lf 33537051025421) (lf 33537051025421)) (node (lf 32439015923739) (lf 8855364995867386429492) (lf 32439015923739) (lf 32439015923739)) (node (lf 8523571279) (lf 15234859020) (lf 8523571279) (lf 8523571279)) (node (lf 2056379) (lf 107762474844186) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1089541) (lf 3211569) (lf 107764756545596) (lf 1089541)) (node (lf 7046766631) (lf 14362001436) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821735768226848774) (lf 138550948364346) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835899561) (lf 15235219512) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 81604190059559036492267526) (lf 3318163) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015240155307) (lf 1144001175226859550) (lf 105015240155307) (lf 105015240155307)) (node (lf 7449747535) (lf 15033172058) (lf 7449747535) (lf 7449747535)) (node (lf 16175194343) (lf 8560172032700990390284) (lf 16175194343) (lf 16175194343))) (node (node (lf 84023517546408279848181766) (lf 131950455947292) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 103916265447573) (lf 123156980039726) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108003719927611542) (lf 1117010363385823316) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549861) (lf 107762072190996) (lf 16980549861) (lf 16980549861))) (node (node (lf 4228112399) (lf 112159112200268) (lf 4228112399) (lf 4228112399)) (node (lf 9224227824150619963546) (lf 8855464075059188760628) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 811075) (lf 1022407285298987028) (lf 811075) (lf 811075)) (node (lf 140204310388927) (lf 104464611000356) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1630343) (lf 3359035) (lf 990900782826569796) (lf 1630343)) (node (lf 15637881001) (lf 1144026463994478620) (lf 15637881001) (lf 15637881001)) (node (lf 5973286983) (lf 8855401027962940342330) (lf 5973286983) (lf 5973286983)) (node (lf 909355) (lf 1044942873944719428) (lf 909355) (lf 909355))) (node (node (lf 7600842271574514024582) (lf 3457387) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8781505959233624260750) (lf 131951999451166) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434513) (lf 138553766936676) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510795824) (lf 990883187016384526) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5973155865) (lf 12080685108) (lf 5973155865) (lf 5973155865)) (node (lf 31339772698647) (lf 963865983540953134) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762043033) (lf 1144031961552732246) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130775) (lf 990893083158052886) (lf 16712130775) (lf 16712130775))) (node (node (lf 123155906756752) (lf 131950321729620) (lf 123155906756752) (lf 123155906756752)) (node (lf 69823216705591) (lf 737334) (lf 69823216705591) (lf 69823216705591)) (node (lf 134705543946405) (lf 1022420479572934678) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227913) (lf 7969849215037097885734) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1253521) (lf 3260743) (lf 1044956074325377112) (lf 1253521)) (node (lf 11879669925) (lf 1008923970718318620) (lf 11879669925) (lf 11879669925)) (node (lf 5167996995) (lf 126457528238156) (lf 5167996995) (lf 5167996995)) (node (lf 2056395) (lf 16846094424) (lf 2056395) (lf 2056395))) (node (node (lf 1812111379) (lf 3408249) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 9371909846634584522782) (lf 1466419) (lf 1466419)) (node (lf 117661905731730) (lf 1144026463994544204) (lf 117661905731730) (lf 117661905731730)) (node (lf 679987) (lf 7305793436785970806798) (lf 679987) (lf 679987))) (node (node (lf 50031738724379) (lf 442375) (lf 50031738724379) (lf 50031738724379)) (node (lf 11511308765289750265880) (lf 963869282075590708) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 138553499295948) (lf 9150666047623862812768) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905641238745) (lf 14765178902) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10773132748219717271556) (lf 1144050653720461432) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 139650795946142) (lf 117653516222518) (lf 139650795946142) (lf 139650795946142)) (node (lf 128108608413863) (lf 972862188551864346) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195157) (lf 990896383437815856) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 7969885253729721565240) (lf 1335429)) (node (lf 96218610196643) (lf 139646432886812) (lf 96218610196643) (lf 96218610196643)) (node (lf 97926681115941660810297348) (lf 1135043453861691446) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789404901) (lf 124806381568048) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13624369291) (lf 3227993) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 1144046255204073500) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 16107044948) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941709) (lf 6936768482219049484300) (lf 1941709) (lf 1941709))) (node (node (lf 83418980840614172431630340) (lf 98964972404743) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538930286613) (lf 1080959575597170734) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748167) (lf 9150548944137946316878) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131109) (lf 90169885884436) (lf 8121131109) (lf 8121131109))) (node (node (lf 10478020865789331144716) (lf 1089626) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 94905178115550791936065562) (lf 98962086985780) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 5839118367) (lf 1130488178395004942) (lf 5839118367) (lf 5839118367)) (node (lf 1711436586065690684) (lf 118757591285786) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 565253) (lf 3375413) (lf 118759872987196) (lf 565253)) (node (lf 3825606697) (lf 15435874332) (lf 3825606697) (lf 3825606697)) (node (lf 127008023060679) (lf 7896134307331279798330) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579048063144) (lf 1130507972691607612) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 81605370723245044522893318) (lf 3375461) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131403519221927) (lf 8264979101420431556638) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364581849158054887438) (lf 16643981402) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718439) (lf 118756651761676) (lf 17114718439) (lf 17114718439))) (node (node (lf 118208171532435) (lf 139647037456412) (lf 118208171532435) (lf 118208171532435)) (node (lf 103915996881045) (lf 136351119769646) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106603545) (lf 1117015860944044116) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523817079) (lf 1044956069761974292) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671546511) (lf 1117004866700378188) (lf 10671546511) (lf 10671546511)) (node (lf 33539064504349) (lf 9150620987438333214772) (lf 33539064504349) (lf 33539064504349)) (node (lf 1859779) (lf 1022420479438716948) (lf 1859779) (lf 1859779)) (node (lf 140204511707326) (lf 990888686185218086) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 335889) (lf 3506491) (lf 118760409858116) (lf 335889)) (node (lf 3154468875) (lf 1008919572671741980) (lf 3154468875) (lf 3154468875)) (node (lf 7047028805) (lf 1080966172667232314) (lf 7047028805) (lf 7047028805)) (node (lf 109412288176133264657432618) (lf 1022435875957178438) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5435957263) (lf 3408241) (lf 5435957263) (lf 5435957263)) (node (lf 1369121227842846736) (lf 918821191442595870) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 62128917192777) (lf 138553901154406) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367919587504) (lf 990888684574605326) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14563877015) (lf 98964972716084) (lf 14563877015) (lf 14563877015)) (node (lf 34638307581975) (lf 8855401021365870575662) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008925627905540248) (lf 9372026971011221946454) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2039929) (lf 103364159832086) (lf 2039929) (lf 2039929))) (node (node (lf 2885984291) (lf 139646433132551) (lf 2885984291) (lf 2885984291)) (node (lf 34638307647519) (lf 16107044918) (lf 34638307647519) (lf 34638307647519)) (node (lf 9003056068993060733092) (lf 1022435872735952918) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178765) (lf 108862791794726) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1646745) (lf 3490125) (lf 1646745) (lf 1646745)) (node (lf 12684976269) (lf 1144031961552699420) (lf 12684976269) (lf 12684976269)) (node (lf 5302214667) (lf 139651667968076) (lf 5302214667) (lf 5302214667)) (node (lf 1941613) (lf 15571116136) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 3506553) (lf 10403094675) (lf 10403094675)) (node (lf 3691405347) (lf 1144001175227154462) (lf 3691405347) (lf 3691405347)) (node (lf 48933972254741) (lf 1080976068271882316) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007267) (lf 990900779202691086) (lf 2007267) (lf 2007267))) (node (node (lf 85231410240267290920763402) (lf 131950321729590) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 101716906541208) (lf 113261777895476) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510305359) (lf 9372063007504822370404) (lf 6510305359) (lf 6510305359)) (node (lf 1121531563521933528) (lf 8560036932408750424090) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11342749859) (lf 1144001175226662940) (lf 11342749859) (lf 11342749859)) (node (lf 13356277955) (lf 117653784674358) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394278) (lf 15234973722) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162391) (lf 11811815472) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 155655) (lf 3326231) (lf 7969840217733447778360) (lf 155655)) (node (lf 12148088997) (lf 12080021532) (lf 12148088997) (lf 12148088997)) (node (lf 14161633475) (lf 126450683035702) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755045) (lf 15235055652) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1812045835) (lf 3260753) (lf 1812045835) (lf 1812045835)) (node (lf 15906349233) (lf 139646433181724) (lf 15906349233) (lf 15906349233)) (node (lf 13893198019) (lf 125358150811726) (lf 13893198019) (lf 13893198019)) (node (lf 7315693645) (lf 78074720927756) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161207443) (lf 3416479) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 9372026940224896368670) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 963883575726997582) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 14765113358) (lf 2023635) (lf 2023635))) (node (node (lf 86871821664394) (lf 12482723847) (lf 86871821664394) (lf 86871821664394)) (node (lf 1116994424494424216) (lf 125356405981236) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6510272543) (lf 9298276037806919712880) (lf 6510272543) (lf 6510272543)) (node (lf 1121530463204868280) (lf 990893083426488346) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1204363) (lf 3260711) (lf 12348686392) (lf 1204363)) (node (lf 1035920284480454790) (lf 102260621656092) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412634141899923931268) (lf 117660227125306) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404841) (lf 1022421581366280248) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 81000833945388945089052676) (lf 3391835) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637904994319) (lf 98966650126366) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062962225558880396) (lf 123159664394326) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584210991) (lf 828739302619283468) (lf 7584210991) (lf 7584210991))) (node (node (lf 98966046916740) (lf 1089564) (lf 98966046916740) (lf 98966046916740)) (node (lf 93091568007182266614972436) (lf 7600896323561772761134) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 118211661586583) (lf 1135020364117262414) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566517) (lf 990893083023835156) (lf 8389566517) (lf 8389566517))) (node (node (lf 2080595991) (lf 15436128358) (lf 2080595991) (lf 2080595991)) (node (lf 103916399648939) (lf 9150548929844295155764) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288977) (lf 124804099866638) (lf 6510288977) (lf 6510288977)) (node (lf 1139548161054703836) (lf 990888686051000356) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 122887) (lf 3424567) (lf 120959030394942) (lf 122887)) (node (lf 12416524455) (lf 927853678659469340) (lf 12416524455) (lf 12416524455)) (node (lf 8486430125394151096454) (lf 9298086856935755857978) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909421) (lf 16845865020) (lf 909421) (lf 909421))) (node (node (lf 96217938911371) (lf 3359079) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105872015) (lf 113260301500446) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071970524325265550) (lf 131956428636256) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040714415) (lf 990874390923231246) (lf 16040714415) (lf 16040714415))) (node (node (lf 963857191810515078) (lf 95666437783598) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9002839869819446395028) (lf 7896134300734210031662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103971162662587912732344344) (lf 1144046255204073556) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523800663) (lf 990882088041611286) (lf 8523800663) (lf 8523800663))) (node (node (lf 105014031999119) (lf 1008919575154917454) (lf 105014031999119) (lf 105014031999119)) (node (lf 139100906021045) (lf 9372080995515052818484) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280644) (lf 124804502519828) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3416479) (lf 990893084231794726) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1253511) (lf 3195205) (lf 13288210502) (lf 1253511)) (node (lf 1532075) (lf 1144027563506122780) (lf 1532075) (lf 1532075)) (node (lf 14564270279) (lf 9372080998813587701818) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 15235514448) (lf 1941675) (lf 1941675))) (node (node (lf 1187983) (lf 3391859) (lf 1187983) (lf 1187983)) (node (lf 11879702673) (lf 1080950779504394270) (lf 11879702673) (lf 11879702673)) (node (lf 101553901350691461164236816) (lf 138555109113976) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974965) (lf 101164599672846) (lf 974965) (lf 974965))) (node (node (lf 1777817) (lf 1116991672560844852) (lf 1777817) (lf 1777817)) (node (lf 1515577) (lf 1144009971320176686) (lf 1515577) (lf 1515577)) (node (lf 6107521051) (lf 1144040757645852762) (lf 6107521051) (lf 6107521051)) (node (lf 13872496543863466164280) (lf 990899680227917846) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11476983971) (lf 123154228576346) (lf 11476983971) (lf 11476983971)) (node (lf 140200551866543) (lf 112156226453558) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798918) (lf 1022407285701640218) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162383) (lf 990893084902883376) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548875) (lf 3375389) (lf 855785089639366712) (lf 548875)) (node (lf 8412526037914533249156) (lf 442396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55530505150531) (lf 1117015860944044086) (lf 55530505150531) (lf 55530505150531)) (node (lf 66527500754985) (lf 1130507971215212582) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10403029131) (lf 3424597) (lf 10403029131) (lf 10403029131)) (node (lf 15906349197) (lf 1080989262411497500) (lf 15906349197) (lf 15906349197)) (node (lf 44535388921869) (lf 138552290541646) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177933) (lf 7231790286609372577804) (lf 16175177933) (lf 16175177933))) (node (node (lf 1220629) (lf 3539325) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 810743594062610478) (lf 12550824083) (lf 12550824083)) (node (lf 5973401671) (lf 1117005965339295822) (lf 5973401671) (lf 5973401671)) (node (lf 2056371) (lf 6936669407425293664276) (lf 2056371) (lf 2056371))) (node (node (lf 837756402512576650) (lf 13691297868) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 33539064487963) (lf 139650057355316) (lf 33539064487963) (lf 33539064487963)) (node (lf 6107619407) (lf 1130507969470382092) (lf 6107619407) (lf 6107619407)) (node (lf 1007675) (lf 990896381961420826) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597587) (lf 3457327) (lf 127555697705016) (lf 1597587)) (node (lf 2751782949) (lf 13690830876) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 126456320278586) (lf 1630279) (lf 1630279)) (node (lf 132506789388489) (lf 120958628094008) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 918813498284261508) (lf 3539291) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91277957943850287122169870) (lf 927828389891850270) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1695823) (lf 136353804124246) (lf 1695823) (lf 1695823)) (node (lf 8523735119) (lf 103363488743436) (lf 8523735119) (lf 8523735119))) (node (node (lf 84022336846697872777953286) (lf 117656804573212) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103915996995749) (lf 11677630510) (lf 103915996995749) (lf 103915996995749)) (node (lf 1108004270019068054) (lf 9372062995410194464846) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980582645) (lf 104463537258516) (lf 16980582645) (lf 16980582645))) (node (node (lf 34636696838159) (lf 16912523388) (lf 34636696838159) (lf 34636696838159)) (node (lf 105015911211163) (lf 1135006070466101300) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 15234875406) (lf 1859683) (lf 1859683)) (node (lf 9335178535360133824700) (lf 990895283120865316) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1171591) (lf 3227961) (lf 14765506622) (lf 1171591)) (node (lf 15637749925) (lf 1035940071326973980) (lf 15637749925) (lf 15637749925)) (node (lf 1646665) (lf 1116994970223018042) (lf 1646665) (lf 1646665)) (node (lf 892971) (lf 12751495230) (lf 892971) (lf 892971))) (node (node (lf 7600770206283894702214) (lf 3539303) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781442908838841073806) (lf 123155906297886) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750412365) (lf 126459138850916) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129454063665) (lf 84671925010446) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972893719) (lf 1080959577006932014) (lf 5972893719) (lf 5972893719)) (node (lf 31339772796967) (lf 9150512897748741242926) (lf 31339772796967) (lf 31339772796967)) (node (lf 136904298930391) (lf 1008923970718351446) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986667575) (lf 6936804516513626652694) (lf 7986667575) (lf 7986667575))) (node (node (lf 10604445840) (lf 117656670355540) (lf 10604445840) (lf 10604445840)) (node (lf 1564735) (lf 13825065014) (lf 1564735) (lf 1564735)) (node (lf 134705812644037) (lf 15234924564) (lf 134705812644037) (lf 134705812644037)) (node (lf 3383707) (lf 103365233573926) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253509) (lf 3162439) (lf 14496235600) (lf 1253509)) (node (lf 11745452171) (lf 136347495596060) (lf 11745452171) (lf 11745452171)) (node (lf 15638143177) (lf 13690945612) (lf 15638143177) (lf 15638143177)) (node (lf 1958059) (lf 1044959922616074328) (lf 1958059) (lf 1958059))) (node (node (lf 1450129) (lf 3539315) (lf 1450129) (lf 1450129)) (node (lf 16174686377) (lf 8486466131094915432478) (lf 16174686377) (lf 16174686377)) (node (lf 6107619411) (lf 9298086866831360507980) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 7969849201842958352398) (lf 974899) (lf 974899))) (node (node (lf 50029859676187) (lf 1144013269854748679) (lf 50029859676187) (lf 50029859676187)) (node (lf 66524279119913) (lf 9298276001523035996206) (lf 66524279119913) (lf 66524279119913)) (node (lf 138553499295948) (lf 1144052852273938522) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905775456473) (lf 10066984982) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1351717) (lf 1117018059967332359) (lf 1351717) (lf 1351717)) (node (lf 139650796044462) (lf 113255738097718) (lf 139650796044462) (lf 139650796044462)) (node (lf 131407277777063) (lf 1130506870898262042) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293455) (lf 103365904662576) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 990899682509619256) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 6040240156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55531042086981) (lf 1117019159478976566) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500738601) (lf 16845684774) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11476787339) (lf 3424599) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877965000844) (lf 1117019159478976540) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 12249124497688531337228) (lf 15033172052) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941733) (lf 990876589812301836) (lf 1941733) (lf 1941733))) (node (node (lf 46732801187861) (lf 3441023) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661834773) (lf 927837185984872494) (lf 33538661834773) (lf 33538661834773)) (node (lf 5839151127) (lf 8412679181188222074958) (lf 5839151127) (lf 5839151127)) (node (lf 9224480056518695862450) (lf 84672327663636) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537050976269) (lf 1106004) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550665770) (lf 9298086853637220974644) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6107553823) (lf 16845471756) (lf 6107553823) (lf 6107553823)) (node (lf 1711436586065756268) (lf 108861986488346) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 106501) (lf 3244337) (lf 108864268189756) (lf 106501)) (node (lf 3288670245) (lf 737308) (lf 3288670245) (lf 3288670245)) (node (lf 118210990497987) (lf 139650460008506) (lf 118210990497987) (lf 118210990497987)) (node (lf 136905372803273) (lf 12349038648) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 81605370651179753903570950) (lf 3342687) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318524510351) (lf 102265185058846) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436465167) (lf 15301640282) (lf 5436465167) (lf 5436465167)) (node (lf 17114734831) (lf 107761535320076) (lf 17114734831) (lf 17114734831))) (node (node (lf 84023517546408279781031942) (lf 136348368306204) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101716973625493) (lf 125356003328046) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 1144031961552699476) (lf 1777753) (lf 1777753)) (node (lf 16980549813) (lf 9932767252) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671579287) (lf 963882479369502796) (lf 10671579287) (lf 10671579287)) (node (lf 9224218816401005428890) (lf 9150611980239078457396) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 811043) (lf 1022408384810631188) (lf 811043) (lf 811043)) (node (lf 140204511772910) (lf 14765293604) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 204807) (lf 3391803) (lf 108864805060676) (lf 204807)) (node (lf 1400875) (lf 113255335444508) (lf 1400875) (lf 1400875)) (node (lf 7047028807) (lf 9298122885732774887482) (lf 7047028807) (lf 7047028807)) (node (lf 811083) (lf 15235317828) (lf 811083) (lf 811083))) (node (node (lf 1187857) (lf 3506539) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 136350046027806) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 139653278580836) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192074417) (lf 91268994875406) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10268893333) (lf 918833288956182580) (lf 10268893333) (lf 10268893333)) (node (lf 34638307680295) (lf 1116988373153251374) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930377) (lf 9150593984532266614870) (lf 136904298930377) (lf 136904298930377)) (node (lf 17114783975) (lf 8560117995003019984918) (lf 17114783975) (lf 17114783975))) (node (node (lf 15033630864) (lf 136348368306260) (lf 15033630864) (lf 15033630864)) (node (lf 34638576082975) (lf 15033172022) (lf 34638576082975) (lf 34638576082975)) (node (lf 9003074085041039229124) (lf 1130507970141470742) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260681) (lf 990896382766727206) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384593) (lf 3342663) (lf 14765719640) (lf 1384593)) (node (lf 12685025451) (lf 1035945568885194780) (lf 12685025451) (lf 12685025451)) (node (lf 6107537483) (lf 131955086458956) (lf 6107537483) (lf 6107537483)) (node (lf 2056363) (lf 1802339) (lf 2056363) (lf 2056363))) (node (node (lf 3422724115) (lf 3424633) (lf 3422724115) (lf 3422724115)) (node (lf 3691421747) (lf 1008893184392773662) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369477) (lf 9150548943038434689100) (lf 48933972369477) (lf 48933972369477)) (node (lf 111830139851395718072385586) (lf 882783597659455502) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738740763) (lf 113258757996598) (lf 50031738740763) (lf 50031738740763)) (node (lf 11511308765289616048152) (lf 98962086740020) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16913244364) (lf 9372081019704308629600) (lf 16913244364) (lf 16913244364)) (node (lf 136905641238713) (lf 127553416003606) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10773348921001831055364) (lf 10603446300) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1597507) (lf 123151745450038) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 124809334964250) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227925) (lf 104465416306736) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 8560181064089500958776) (lf 1597573)) (node (lf 127005338443943) (lf 12482723868) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713432342723) (lf 1144052852273938486) (lf 112713432342723) (lf 112713432342723)) (node (lf 136904835916005) (lf 138003474677808) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7453250302387237781643) (lf 3277145) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 1144050653250650140) (lf 26941189349415) (lf 26941189349415)) (node (lf 121509793800333) (lf 16643981396) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 990888684440387596) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840616371656237060) (lf 136348368306183) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339638464533) (lf 1116988373153005614) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 9298122896727891165262) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131093) (lf 6789149498030877360148) (lf 8121131093) (lf 8121131093))) (node (node (lf 1279055281468375052) (lf 15033475168) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 94905178124557991190806554) (lf 1026919677798547508) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8523538463) (lf 1022413881966198798) (lf 8523538463) (lf 8523538463)) (node (lf 14020088513050675347516) (lf 14765211674) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1155205) (lf 3424565) (lf 14765490236) (lf 1155205)) (node (lf 7046832169) (lf 16107044892) (lf 7046832169) (lf 7046832169)) (node (lf 118211393151171) (lf 927843783860142138) (lf 118211393151171) (lf 118211393151171)) (node (lf 8855486620552901755048) (lf 1022425979681292348) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 96216999387275) (lf 3391845) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015240155279) (lf 8412553054010376405022) (lf 105015240155279) (lf 105015240155279)) (node (lf 113813078204559) (lf 16912449626) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 14765096972) (lf 16040911055) (lf 16040911055))) (node (node (lf 711652314142883974) (lf 10603446277) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 134702322458773) (lf 138550143057966) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526963769431) (lf 1144037459110920276) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147495) (lf 14765162516) (lf 8121147495) (lf 8121147495))) (node (node (lf 12819095703) (lf 1144026464464650316) (lf 12819095703) (lf 12819095703)) (node (lf 68723570860085) (lf 9371981916323250487348) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859747) (lf 1022421578950361108) (lf 1859747) (lf 1859747)) (node (lf 1148555360443678910) (lf 8560081975002093977638) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 598033) (lf 3522875) (lf 14765555780) (lf 598033)) (node (lf 3959775267) (lf 1035941170838618140) (lf 3959775267) (lf 3959775267)) (node (lf 5973352521) (lf 1135009369000984634) (lf 5973352521) (lf 5973352521)) (node (lf 1958125) (lf 124809335324742) (lf 1958125) (lf 1958125))) (node (node (lf 3288473613) (lf 3441009) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795094032) (lf 9371864810638310735902) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 101553901350691461298487368) (lf 139653412798566) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1085498367919587504) (lf 96766553096206) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1253525) (lf 1026919680013271092) (lf 1253525) (lf 1253525)) (node (lf 65425170161687) (lf 9150548926545760272430) (lf 65425170161687) (lf 65425170161687)) (node (lf 1117015867454570648) (lf 9298276023513268551766) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 66528440295513) (lf 855766397941694486) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3422855203) (lf 1035945571099918422) (lf 3422855203) (lf 3422855203)) (node (lf 69823216672815) (lf 16643981366) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003074083391570215076) (lf 124809334931478) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195149) (lf 11140726822) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646761) (lf 3457359) (lf 1646761) (lf 1646761)) (node (lf 12685025445) (lf 123151745499164) (lf 12685025445) (lf 12685025445)) (node (lf 6107521091) (lf 13825114190) (lf 6107521091) (lf 6107521091)) (node (lf 7584194661) (lf 6493893502061884063756) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 3691405331) (lf 9150593953745941037086) (lf 3691405331) (lf 3691405331)) (node (lf 12544308436063486623812) (lf 1144026463994593356) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007251) (lf 108861181181966) (lf 2007251) (lf 2007251))) (node (node (lf 85232590831888008332066826) (lf 139646903238710) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136351858458792) (lf 12080283700) (lf 136351858458792) (lf 136351858458792)) (node (lf 8523620443) (lf 9150666050922397696102) (lf 8523620443) (lf 8523620443)) (node (lf 1121531563521933496) (lf 91269800181786) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 125905424130211) (lf 11677319196) (lf 125905424130211) (lf 125905424130211)) (node (lf 13624713411) (lf 1035945568885194806) (lf 13624713411) (lf 13624713411)) (node (lf 9076843046387410583718) (lf 1022408385884373028) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211543) (lf 118759067680816) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 548871) (lf 3162395) (lf 990895284463042616) (lf 548871)) (node (lf 15369314469) (lf 927840484519739420) (lf 15369314469) (lf 15369314469)) (node (lf 8338874188302428700867) (lf 136347495645238) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273498697) (lf 1022418281623388198) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2885787659) (lf 3342673) (lf 2885787659) (lf 2885787659)) (node (lf 15906250893) (lf 1080987063388209180) (lf 15906250893) (lf 15906250893)) (node (lf 13893197963) (lf 126457662455886) (lf 13893197963) (lf 13893197963)) (node (lf 8389501005) (lf 6051198665889813790732) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013756563) (lf 3441021) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 9298275992726942973982) (lf 12148170915) (lf 12148170915)) (node (lf 5973401683) (lf 113255738146894) (lf 5973401683) (lf 5973401683)) (node (lf 2023603) (lf 127552879132686) (lf 2023603) (lf 2023603))) (node (node (lf 102265185853586) (lf 12483354682) (lf 102265185853586) (lf 102265185853586)) (node (lf 1531963) (lf 131953475846196) (lf 1531963) (lf 1531963)) (node (lf 8523620431) (lf 9372081032898448162936) (lf 8523620431) (lf 8523620431)) (node (lf 1024123) (lf 101165404979226) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335435) (lf 3309863) (lf 118759604551736) (lf 1335435)) (node (lf 1035923583082487942) (lf 1026922976333217820) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1026930679425286276) (lf 12482986042) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835915977) (lf 1130507972423172152) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9887797105876965343236) (lf 3440987) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 25841409253391) (lf 8855247890182446678046) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472097464460) (lf 125358687682646) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8523735143) (lf 990893082486964236) (lf 8523735143) (lf 8523735143))) (node (node (lf 98966248267908) (lf 112159112134684) (lf 98966248267908) (lf 98966248267908)) (node (lf 93091568025196665124454420) (lf 9297996778346138517550) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804116066455) (lf 1144027563506221134) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852564565) (lf 101165002326036) (lf 7852564565) (lf 7852564565))) (node (node (lf 34636696870927) (lf 16107217008) (lf 34636696870927) (lf 34636696870927)) (node (lf 103916399648923) (lf 9298122882434240004148) (lf 103916399648923) (lf 103916399648923)) (node (lf 193520556769360) (lf 1022435872199081998) (lf 193520556769360) (lf 193520556769360)) (node (lf 1139548161054703804) (lf 96768029491236) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 188423) (lf 3473719) (lf 12751339582) (lf 188423)) (node (lf 15637749927) (lf 112156226453532) (lf 15637749927) (lf 15637749927)) (node (lf 8486466154191170060422) (lf 9371873833230728282170) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893027) (lf 120959030550590) (lf 893027) (lf 893027))) (node (node (lf 113810124955787) (lf 3408231) (lf 113810124955787) (lf 113810124955787)) (node (lf 131404458746023) (lf 10603888670) (lf 131404458746023) (lf 131404458746023)) (node (lf 130855776895118) (lf 136354475212896) (lf 130855776895118) (lf 130855776895118)) (node (lf 9372026984762097385646) (lf 82472901722126) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1253401) (lf 963865986695086126) (lf 1253401) (lf 1253401)) (node (lf 9002857884217955877012) (lf 927837186790375470) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103972048137830297584074776) (lf 1135043453861691476) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523800631) (lf 990883187553255446) (lf 8523800631) (lf 8523800631))) (node (node (lf 855771350710796430) (lf 1117005966212005966) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980091067) (lf 12482723894) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076773038304280612) (lf 120956211978260) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3482023) (lf 8560118003799113007142) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1384583) (lf 3227973) (lf 118760544075846) (lf 1384583)) (node (lf 1400971) (lf 117653516222492) (lf 1400971) (lf 1400971)) (node (lf 15638012103) (lf 113263388508236) (lf 15638012103) (lf 15638012103)) (node (lf 1958115) (lf 1859664) (lf 1958115) (lf 1958115))) (node (node (lf 11879456911) (lf 3424627) (lf 11879456911) (lf 11879456911)) (node (lf 16174686383) (lf 1144001175227105310) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 139654620758136) (lf 1728595) (lf 1728595)) (node (lf 958563) (lf 990895281644470286) (lf 958563) (lf 958563))) (node (node (lf 14564139161) (lf 1116991671687872519) (lf 14564139161) (lf 14564139161)) (node (lf 31339772813353) (lf 9371954891426951331886) (lf 31339772813353) (lf 31339772813353)) (node (lf 50033349713947) (lf 1144046255204073562) (lf 50033349713947) (lf 50033349713947)) (node (lf 13872496543863466033208) (lf 107762206408726) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12013854883) (lf 136348368306266) (lf 12013854883) (lf 12013854883)) (node (lf 140200551866527) (lf 1117004865827602486) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798886) (lf 1022408385213284378) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211535) (lf 8560118009296671146032) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286739) (lf 3440925) (lf 7969849224932702535736) (lf 286739)) (node (lf 1368103) (lf 112155286749212) (lf 1368103) (lf 1368103)) (node (lf 55531042021443) (lf 1144037459110920246) (lf 55531042021443) (lf 55531042021443)) (node (lf 66528037642341) (lf 1022425978204897318) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476770955) (lf 3473749) (lf 11476770955) (lf 11476770955)) (node (lf 846773498378748044) (lf 1117018059967332380) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 44535388872717) (lf 139651802185806) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974509) (lf 81373255860236) (lf 1974509) (lf 1974509))) (node (node (lf 29139004465171) (lf 3359103) (lf 29139004465171) (lf 29139004465171)) (node (lf 837768498751226002) (lf 98967723868206) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 7986683991) (lf 1144027563506171982) (lf 7986683991) (lf 7986683991)) (node (lf 1859795) (lf 7010456383720266088468) (lf 1859795) (lf 1859795))) (node (node (lf 15944730714125) (lf 13825515598) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064422427) (lf 9371864822732938641460) (lf 33539064422427) (lf 33539064422427)) (node (lf 8523571287) (lf 124809334849548) (lf 8523571287) (lf 8523571287)) (node (lf 2072827) (lf 104463939911706) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597603) (lf 3522863) (lf 990896384243122236) (lf 1597603)) (node (lf 3288670247) (lf 13825064988) (lf 3288670247) (lf 3288670247)) (node (lf 56630687948871) (lf 131953878499386) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789388457) (lf 138003474743352) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1171471) (lf 3162463) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 1008893184392478750) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465223) (lf 138552827412566) (lf 5436465223) (lf 5436465223)) (node (lf 8523735087) (lf 990896381021896716) (lf 8523735087) (lf 8523735087))) (node (node (lf 84023517438318590189256710) (lf 126452763508764) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915996995733) (lf 117659421818926) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076770979996205891734) (lf 117653784674388) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114405) (lf 7969876226739257507860) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080563215) (lf 17046741118) (lf 2080563215) (lf 2080563215)) (node (lf 9224227824150620029098) (lf 9371954894725486215220) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 827491) (lf 16845488142) (lf 827491) (lf 827491)) (node (lf 2089087) (lf 103365099356196) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1237127) (lf 3277113) (lf 127556100358206) (lf 1237127)) (node (lf 12416589993) (lf 1080976068271767580) (lf 12416589993) (lf 12416589993)) (node (lf 4899528773) (lf 963872580879171642) (lf 4899528773) (lf 4899528773)) (node (lf 909411) (lf 1022425980218163268) (lf 909411) (lf 909411))) (node (node (lf 7600842263877932630150) (lf 3359083) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715651726) (lf 125354929586206) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434573) (lf 131956697071716) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992464) (lf 90169483231246) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825410069) (lf 1116988374025961518) (lf 3825410069) (lf 3825410069)) (node (lf 34638441930791) (lf 9298086850338686091310) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709622509721) (lf 1080981565830021206) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114800375) (lf 7305739397988488773654) (lf 17114800375) (lf 17114800375))) (node (node (lf 15033680024) (lf 125351037140999) (lf 15033680024) (lf 15033680024)) (node (lf 34638576148527) (lf 688182) (lf 34638576148527) (lf 34638576148527)) (node (lf 134705812644005) (lf 1022401787874983958) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178761) (lf 7231979452087373643814) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1384581) (lf 3211591) (lf 1802320) (lf 1384581)) (node (lf 12550758563) (lf 139646433132572) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 123158993305676) (lf 1663051) (lf 1663051)) (node (lf 1859787) (lf 14496325720) (lf 1859787) (lf 1859787))) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 16174686353) (lf 8855401012569777553438) (lf 16174686353) (lf 16174686353)) (node (lf 14430134467) (lf 9371873843126332932172) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 990896381156114446) (lf 811091) (lf 811091))) (node (node (lf 50029725442067) (lf 442373) (lf 50029725442067) (lf 50029725442067)) (node (lf 11511025036863824265240) (lf 12080037940) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15034196172) (lf 9371972933313251541088) (lf 15034196172) (lf 15034196172)) (node (lf 136905775456441) (lf 118757322850326) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 55528894275619) (lf 1080990363332509798) (lf 55528894275619) (lf 55528894275619)) (node (lf 139650796044446) (lf 1035941170838618166) (lf 139650796044446) (lf 139650796044446)) (node (lf 135805324288199) (lf 1022421579353014298) (lf 135805324288199) (lf 135805324288199)) (node (lf 3326223) (lf 855780691592855600) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 107764488110136) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 125351036895260) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926090784102505085681668) (lf 1117024657037197366) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642313) (lf 1022420481317765168) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624270987) (lf 3178841) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877562298508) (lf 1144040757645852700) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 121509793849541) (lf 15301640276) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980484301) (lf 84671790792716) (lf 16980484301) (lf 16980484301))) (node (node (lf 83417800140907063963435012) (lf 3473791) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 29140480991253) (lf 963865983540707374) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839052823) (lf 8486466157483194499150) (lf 5839052823) (lf 5839052823)) (node (lf 2007157) (lf 7231862348601457147924) (lf 2007157) (lf 2007157))) (node (node (lf 1279055281468424212) (lf 14362001413) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 94905178124558541550665754) (lf 9371873829932193398836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523571231) (lf 1022398488803180558) (lf 8523571231) (lf 8523571231)) (node (lf 14020088513050675347516) (lf 10335420442) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 172037) (lf 3309873) (lf 120958896177212) (lf 172037)) (node (lf 3825541157) (lf 15033171996) (lf 3825541157) (lf 3825541157)) (node (lf 118211393167559) (lf 8412634134196832010298) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803241) (lf 16845832248) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81605370723237347941498886) (lf 3490145) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015240155303) (lf 7600896314765679738910) (lf 105015240155303) (lf 105015240155303)) (node (lf 43435743043599) (lf 15435874394) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194319) (lf 108861046964236) (lf 16175194319) (lf 16175194319))) (node (node (lf 118207768879251) (lf 139646903238684) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702591025317) (lf 126455514972206) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348821) (lf 131948912263252) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443547829) (lf 8560262109091584475156) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671579279) (lf 1035940073407561804) (lf 10671579279) (lf 10671579279)) (node (lf 9224227823600260169882) (lf 9371972909123995729972) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876195) (lf 828743701940862996) (lf 1876195) (lf 1876195)) (node (lf 1148555360443678910) (lf 127554355527716) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 598023) (lf 3440955) (lf 1044942872669454404) (lf 598023)) (node (lf 3154468899) (lf 963883575726948380) (lf 3154468899) (lf 3154468899)) (node (lf 5436416069) (lf 1008908577555562554) (lf 5436416069) (lf 5436416069)) (node (lf 811051) (lf 16845930564) (lf 811051) (lf 811051))) (node (node (lf 1140973581) (lf 3285391) (lf 1140973581) (lf 1140973581)) (node (lf 62125695688745) (lf 138549069316126) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192781) (lf 131956831289446) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856689) (lf 6936768483318561112078) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1253527) (lf 98961684070407) (lf 1253527) (lf 1253527)) (node (lf 34638307680279) (lf 963865983809404974) (lf 34638307680279) (lf 34638307680279)) (node (lf 136904298930329) (lf 9371954913417183887446) (lf 136904298930329) (lf 136904298930329)) (node (lf 17114783959) (lf 101165136543766) (lf 17114783959) (lf 17114783959))) (node (node (lf 1335331) (lf 136347495596039) (lf 1335331) (lf 1335331)) (node (lf 69823216705583) (lf 15301640246) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074085041039229092) (lf 1022425977131155478) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293449) (lf 104464745218086) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646737) (lf 3375437) (lf 127557845188696) (lf 1646737)) (node (lf 11879669901) (lf 1117010363385823260) (lf 11879669901) (lf 11879669901)) (node (lf 5167996939) (lf 136353133035596) (lf 5167996939) (lf 5167996939)) (node (lf 1663147) (lf 1859804) (lf 1663147) (lf 1663147))) (node (node (lf 1812127763) (lf 3449251) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 1035914782559649822) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369429) (lf 9298122895628379537484) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023669) (lf 8560172033800502018062) (lf 2023669) (lf 2023669))) (node (node (lf 50031738707987) (lf 117653515976709) (lf 50031738707987) (lf 50031738707987)) (node (lf 136901614280873) (lf 102266661453876) (lf 136901614280873) (lf 136901614280873)) (node (lf 138553499295948) (lf 9371981942711529554020) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905641107641) (lf 990882088310046746) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88255274414891845003001860) (lf 927828389891653660) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4765294659) (lf 136347495596086) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 138003474497562) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277077) (lf 107763951239216) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 108863999754296) (lf 1138823)) (node (lf 127005338427555) (lf 918836583665713180) (lf 127005338427555) (lf 127005338427555)) (node (lf 125907840311491) (lf 112162668904506) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608659625) (lf 15235153968) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1155085) (lf 3293529) (lf 1155085) (lf 1155085)) (node (lf 26941189349391) (lf 1144052852273938460) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306960629901) (lf 16912449620) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211047) (lf 96766418878476) (lf 7584211047) (lf 7584211047))) (node (node (lf 810731505810817156) (lf 95666437472284) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538661720085) (lf 1135002771930923054) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415303) (lf 9371909873022863589454) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131061) (lf 7010510426915794632724) (lf 8121131061) (lf 8121131061))) (node (node (lf 1302559) (lf 15033171975) (lf 1302559) (lf 1302559)) (node (lf 105016045559987) (lf 1116991671688134708) (lf 105016045559987) (lf 105016045559987)) (node (lf 8523472927) (lf 1022420479036063758) (lf 8523472927) (lf 8523472927)) (node (lf 1711436585663037500) (lf 127553684439066) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1220741) (lf 3506485) (lf 127555966140476) (lf 1220741)) (node (lf 7046897705) (lf 16643981340) (lf 7046897705) (lf 7046897705)) (node (lf 127008023044291) (lf 8412643141396086767674) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150634525732254580904) (lf 138003474776124) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 96217938927759) (lf 3424613) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458762415) (lf 8855274911780210950174) (lf 131404458762415) (lf 131404458762415)) (node (lf 131405532684431) (lf 17046683738) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911023) (lf 127552744914956) (lf 16040911023) (lf 16040911023))) (node (node (lf 7895918115861830975622) (lf 10603446279) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 6936804533563976614036) (lf 139649654702126) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769429) (lf 1117018059967332436) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147479) (lf 127553281785876) (lf 8121147479) (lf 8121147479))) (node (node (lf 12819095695) (lf 113258623828046) (lf 12819095695) (lf 12819095695)) (node (lf 68723570860061) (lf 9150666023434607001652) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 1130507970007253012) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 96768163708966) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79791760605869320014184452) (lf 3350935) (lf 127556503011396) (lf 79791760605869320014184452)) (node (lf 3959775243) (lf 1080977167783411740) (lf 3959775243) (lf 3959775243)) (node (lf 7047094345) (lf 1144016568389943354) (lf 7047094345) (lf 7047094345)) (node (lf 1941731) (lf 15235334214) (lf 1941731) (lf 1941731))) (node (node (lf 5435957261) (lf 3457393) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914795094032) (lf 8265069173412979130398) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 101553310987325458780586000) (lf 136355548954736) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507124990128) (lf 7305739393590442262542) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 12416393365) (lf 1026919677798285319) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730989123407855654) (lf 9298122879135705120814) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1117012018962432152) (lf 9372062999808240975958) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 66528440164409) (lf 7969849206241004863510) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 11208532131) (lf 1080981567239487574) (lf 11208532131) (lf 11208532131)) (node (lf 69823216672799) (lf 16912449590) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892455) (lf 138003474464790) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 118758396592166) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7379454317793767374980) (lf 3178833) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879620749) (lf 125351037190172) (lf 11879620749) (lf 11879620749)) (node (lf 13893214411) (lf 117661569302606) (lf 13893214411) (lf 13893214411)) (node (lf 8389533805) (lf 6789041407241773760524) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161191059) (lf 3219847) (lf 14161191059) (lf 14161191059)) (node (lf 3959840803) (lf 9371954882630858309662) (lf 3959840803) (lf 3959840803)) (node (lf 12544308436063486623764) (lf 9371954907919625748556) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007219) (lf 120955809169422) (lf 2007219) (lf 2007219))) (node (node (lf 102815008776339) (lf 139647037456438) (lf 102815008776339) (lf 102815008776339)) (node (lf 136351858458776) (lf 117659824472116) (lf 136351858458776) (lf 136351858458776)) (node (lf 6510305311) (lf 9372026979807314968678) (lf 6510305311) (lf 6510305311)) (node (lf 1121531563521802424) (lf 990888685379911706) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12148056227) (lf 927837185984806940) (lf 12148056227) (lf 12148056227)) (node (lf 14161584323) (lf 1080981565829988406) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 1022418281489170468) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227927) (lf 14765391920) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 155659) (lf 3244315) (lf 8560136028093227171896) (lf 155659)) (node (lf 125906229469349) (lf 98961684070428) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 138546787336246) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 1022420480646676518) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812062219) (lf 3375445) (lf 1812062219) (lf 1812062219)) (node (lf 12684927117) (lf 1144037459110920220) (lf 12684927117) (lf 12684927117)) (node (lf 927853687049044106) (lf 131955220676686) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177957) (lf 6789068428839538032652) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161240211) (lf 3473789) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 9372062969021915398174) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587207) (lf 1035941170838667342) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056419) (lf 6936651393026784149524) (lf 2056419) (lf 2056419))) (node (node (lf 102265185853578) (lf 1080966174076698682) (lf 102265185853578) (lf 102265185853578)) (node (lf 34638710399027) (lf 136351522422836) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510207007) (lf 124807187226684) (lf 6510207007) (lf 6510207007)) (node (lf 1040507) (lf 990895282449776666) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597579) (lf 3408175) (lf 1044956072177893432) (lf 1597579)) (node (lf 1035923583015338118) (lf 1116994970222805020) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026932878448541828) (lf 123157785346106) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136904835915945) (lf 972878681226281016) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13758472331) (lf 3473755) (lf 13758472331) (lf 13758472331)) (node (lf 34637770711055) (lf 9371756724247253647390) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854107422429315212) (lf 126458199326806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927759) (lf 101164465455116) (lf 7449927759) (lf 7449927759))) (node (node (lf 1237015) (lf 113258757996572) (lf 1237015) (lf 1237015)) (node (lf 103916265447603) (lf 112161863598126) (lf 103916265447603) (lf 103916265447603)) (node (lf 1108004270019068102) (lf 9150593980134220103758) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 7852564533) (lf 103364025614356) (lf 7852564533) (lf 7852564533))) (node (node (lf 2080595983) (lf 16644087928) (lf 2080595983) (lf 2080595983)) (node (lf 103916399583387) (lf 9371909858729212428340) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305049) (lf 120955809325070) (lf 15101305049) (lf 15101305049)) (node (lf 1139548161054572732) (lf 990893084097576996) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 319495) (lf 3522871) (lf 990910678028714046) (lf 319495)) (node (lf 11879653541) (lf 1008918473160097820) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489772093574) (lf 1008908577555513402) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1007725) (lf 138003474792510) (lf 1007725) (lf 1007725))) (node (node (lf 113811198828687) (lf 3424615) (lf 113811198828687) (lf 113811198828687)) (node (lf 7010555477762724118670) (lf 117658348077086) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130855776862350) (lf 138553498501216) (lf 130855776862350) (lf 130855776862350)) (node (lf 1974385) (lf 990876589946519566) (lf 1974385) (lf 1974385))) (node (node (lf 1677910037) (lf 95666437832750) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424645268) (lf 8265069182209072152622) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103972048137830297449857048) (lf 1144050653250650196) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 7986798679) (lf 91269531746326) (lf 7986798679) (lf 7986798679))) (node (node (lf 15100797081) (lf 1144027563976278094) (lf 15100797081) (lf 15100797081)) (node (lf 16980091061) (lf 1008908577555300406) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076771388835266596) (lf 124809334915092) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3514795) (lf 101166210285606) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646727) (lf 3260741) (lf 14765572166) (lf 1646727)) (node (lf 11745452195) (lf 126450682986524) (lf 11745452195) (lf 11745452195)) (node (lf 14564270277) (lf 13690896460) (lf 14564270277) (lf 14564270277)) (node (lf 2056431) (lf 2056272) (lf 2056431) (lf 2056431))) (node (node (lf 1187981) (lf 3473779) (lf 1187981) (lf 1187981)) (node (lf 132503030849705) (lf 963857187716382750) (lf 132503030849705) (lf 132503030849705)) (node (lf 5839167571) (lf 139654889193596) (lf 5839167571) (lf 5839167571)) (node (lf 958515) (lf 103363622961166) (lf 958515) (lf 958515))) (node (node (lf 1269787) (lf 1144013269854748677) (lf 1269787) (lf 1269787)) (node (lf 66524279136309) (lf 8855473078959908634670) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696388194831515674) (lf 1135043453861691482) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 113643491687329514818043960) (lf 990900779739562006) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013887651) (lf 139646903238746) (lf 12013887651) (lf 12013887651)) (node (lf 140200551768223) (lf 113255335444534) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563297027211302) (lf 1022418280818081818) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244303) (lf 101166881374256) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548883) (lf 3473693) (lf 990896383974686776) (lf 548883)) (node (lf 56628003282983) (lf 113254932594716) (lf 56628003282983) (lf 56628003282983)) (node (lf 55530505183301) (lf 1035953265466703926) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454227529) (lf 91266109538342) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624254603) (lf 3490133) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877965000868) (lf 1144039658134208540) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 12249124497688531386436) (lf 14362001492) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16980484325) (lf 990874390789013516) (lf 16980484325) (lf 16980484325))) (node (node (lf 46731190509587) (lf 3383707) (lf 46731190509587) (lf 46731190509587)) (node (lf 1482805) (lf 837765192095285294) (lf 1482805) (lf 1482805)) (node (lf 5973401623) (lf 963883575995449422) (lf 5973401623) (lf 5973401623)) (node (lf 1859763) (lf 693635711844433940) (lf 1859763) (lf 1859763))) (node (node (lf 33537051025429) (lf 13825531982) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638576115739) (lf 7896134304032744914996) (lf 34638576115739) (lf 34638576115739)) (node (lf 6107619359) (lf 138003474382860) (lf 6107619359) (lf 6107619359)) (node (lf 2089211) (lf 990899680496353306) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7158066364012550996100) (lf 3178801) (lf 104466221613116) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 688156) (lf 3825541159) (lf 3825541159)) (node (lf 98530627489893313900199942) (lf 136351925076026) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899593) (lf 12348842040) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 43433863667727) (lf 3277151) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943849737030778894) (lf 1116979577059983390) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523106831) (lf 139652339056726) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 104463000387596) (lf 7449731119) (lf 7449731119))) (node (node (lf 84023517546404981246148614) (lf 131950321729564) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447589) (lf 11677679662) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108004270018969750) (lf 1080981565829988436) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16712114357) (lf 8560172037099036901396) (lf 16712114357) (lf 16712114357))) (node (node (lf 4228112407) (lf 17046757502) (lf 4228112407) (lf 4228112407)) (node (lf 9224227824150620029082) (lf 8486529193584326639668) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843875) (lf 1022401787740766228) (lf 843875) (lf 843875)) (node (lf 14093884496544902529086) (lf 990896382632509476) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1368199) (lf 3309881) (lf 891820483728162884) (lf 1368199)) (node (lf 15637815465) (lf 1117004865827602460) (lf 15637815465) (lf 15637815465)) (node (lf 5436416071) (lf 8265105217603160948794) (lf 5436416071) (lf 5436416071)) (node (lf 909387) (lf 124807723745348) (lf 909387) (lf 909387))) (node (node (lf 7600842271574581174406) (lf 3391851) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959783715618958) (lf 126454441230366) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192783) (lf 136354743648356) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992432) (lf 747675608838094862) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972893717) (lf 1144009971790233646) (lf 5972893717) (lf 5972893717)) (node (lf 34638441930775) (lf 9371873826633658515502) (lf 34638441930775) (lf 34638441930775)) (node (lf 136903762043081) (lf 1117010363385856086) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130791) (lf 7969822184643240591382) (lf 16712130791) (lf 16712130791))) (node (node (lf 15033680016) (lf 126452763508820) (lf 15033680016) (lf 15033680016)) (node (lf 34638576148511) (lf 14362001462) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108474179749) (lf 1130488178931875862) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211529) (lf 855775194034716710) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1646725) (lf 3227975) (lf 15570108496) (lf 1646725)) (node (lf 12550758539) (lf 117653784674332) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 125358016593996) (lf 5302231115) (lf 5302231115)) (node (lf 1859755) (lf 15235481688) (lf 1859755) (lf 1859755))) (node (node (lf 1543675923) (lf 3375481) (lf 1543675923) (lf 1543675923)) (node (lf 1080961229026295952) (lf 9150548917749667250206) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134419) (lf 1117004865827668044) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 104463134605326) (lf 811059) (lf 811059))) (node (node (lf 50029725442059) (lf 1089590) (lf 50029725442059) (lf 50029725442059)) (node (lf 94300641405253634983526424) (lf 98961684086836) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16913268957) (lf 9150621011627589025888) (lf 16913268957) (lf 16913268957)) (node (lf 136905775325369) (lf 1044956069896192022) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 55528894308389) (lf 1144040758250029158) (lf 55528894308389) (lf 55528894308389)) (node (lf 1144019321196232862) (lf 1144027563506122806) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 135805324288167) (lf 1130507970409906202) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178773) (lf 7969849220534656024624) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 891813886658396216) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 126450682740764) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 1144046255204073526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642281) (lf 1130507971886301232) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476885643) (lf 3211609) (lf 11476885643) (lf 11476885643)) (node (lf 1062952877964951692) (lf 1117024657037197340) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 121509793849485) (lf 15435874388) (lf 121509793849485) (lf 121509793849485)) (node (lf 2072813) (lf 990883186882166796) (lf 2072813) (lf 2072813))) (node (node (lf 83418980732527781374738436) (lf 3539327) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33538930286629) (lf 95663551856686) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511405016791359471638) (lf 8855401038958056620110) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389599349) (lf 990882087907393556) (lf 8389599349) (lf 8389599349))) (node (node (lf 1279055281468424204) (lf 14362001415) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 94905178124558541550600218) (lf 963869282075836468) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8523538511) (lf 1022399588314824718) (lf 8523538511) (lf 8523538511)) (node (lf 1711436586065756220) (lf 990910675612794906) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 303109) (lf 3195187) (lf 12617121852) (lf 303109)) (node (lf 7046766629) (lf 15301640220) (lf 7046766629) (lf 7046766629)) (node (lf 127007486189767) (lf 9298077849736501100602) (lf 127007486189767) (lf 127007486189767)) (node (lf 9150666052579048063176) (lf 1022421581634715708) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 81605370723245044590043142) (lf 3514795) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318524477583) (lf 837756397747126302) (lf 97318524477583) (lf 97318524477583)) (node (lf 5302181903) (lf 16107044954) (lf 5302181903) (lf 5302181903)) (node (lf 16175194287) (lf 9395896332) (lf 16175194287) (lf 16175194287))) (node (node (lf 118208171548823) (lf 139646432673799) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702591025301) (lf 131953073193006) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426882133) (lf 139646433181780) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023543) (lf 118757188632596) (lf 2023543) (lf 2023543))) (node (node (lf 12819095707) (lf 1080976069681348684) (lf 12819095707) (lf 12819095707)) (node (lf 1548349) (lf 8855473082258443518004) (lf 1548349) (lf 1548349)) (node (lf 1892579) (lf 1022418280415428628) (lf 1892579) (lf 1892579)) (node (lf 140204511772862) (lf 6789194543922755797030) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 335877) (lf 3473723) (lf 13153992772) (lf 335877)) (node (lf 3959808043) (lf 113255738097692) (lf 3959808043) (lf 3959808043)) (node (lf 5973286981) (lf 1026922976333479994) (lf 5973286981) (lf 5973286981)) (node (lf 614443) (lf 124807857963078) (lf 614443) (lf 614443))) (node (node (lf 3288473615) (lf 3375473) (lf 3288473615) (lf 3288473615)) (node (lf 62125695688721) (lf 139648580960286) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843418129) (lf 136354877866086) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507124990184) (lf 792711605111881742) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12416393367) (lf 963869285229969460) (lf 12416393367) (lf 12416393367)) (node (lf 30239992635415) (lf 8486466139891008454702) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454570696) (lf 9150611998930776129622) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16577781975) (lf 990895282181341206) (lf 16577781975) (lf 16577781975))) (node (node (lf 2617548835) (lf 139646903238740) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705567) (lf 15435874358) (lf 69823216705567) (lf 69823216705567)) (node (lf 8707908163813707907236) (lf 972859989528608790) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326217) (lf 8560172046994641551398) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384601) (lf 3457357) (lf 15571058792) (lf 1384601)) (node (lf 11476967565) (lf 1135024762163740700) (lf 11476967565) (lf 11476967565)) (node (lf 6107553867) (lf 138552156323916) (lf 6107553867) (lf 6107553867)) (node (lf 9224444023323630321834) (lf 2056412) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10134659219) (lf 3473785) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 1080950779504443422) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 1035940071327088716) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056437) (lf 107761669537806) (lf 2056437) (lf 2056437))) (node (node (lf 50031738707979) (lf 9060433974) (lf 50031738707979) (lf 50031738707979)) (node (lf 136901614280857) (lf 112162266251316) (lf 136901614280857) (lf 136901614280857)) (node (lf 6510305367) (lf 9372026978707803340900) (lf 6510305367) (lf 6510305367)) (node (lf 136904835801273) (lf 990883187821690906) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10773348927599102173188) (lf 86867458637852) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 97322144410151951708749891) (lf 139646433132598) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9076870068535266394310) (lf 1044959918455324698) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326229) (lf 108863462883376) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 120958627741752) (lf 1204359)) (node (lf 783718705347707014) (lf 927843783054671900) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 125907840344261) (lf 113262180548666) (lf 125907840344261) (lf 125907840344261)) (node (lf 136905372803303) (lf 16845766704) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 42333143965709) (lf 3342681) (lf 42333143965709) (lf 42333143965709)) (node (lf 34637904994343) (lf 783713200205316126) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062970472097464516) (lf 17046683732) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8523751535) (lf 7231952416195958210572) (lf 8523751535) (lf 8523751535))) (node (node (lf 83572884127876) (lf 95666571690012) (lf 83572884127876) (lf 83572884127876)) (node (lf 93091568025198314593337380) (lf 1144009971319881774) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441649815) (lf 1008919572671840334) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566565) (lf 96766955749396) (lf 8389566565) (lf 8389566565))) (node (node (lf 17044242358287) (lf 15033491552) (lf 17044242358287) (lf 17044242358287)) (node (lf 105016045559979) (lf 1144013269855010868) (lf 105016045559979) (lf 105016045559979)) (node (lf 12913288357932064948254) (lf 1130507969604599822) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 139104664395965) (lf 6789149506826970382372) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1351813) (lf 3359031) (lf 107764890763326) (lf 1351813)) (node (lf 11342766245) (lf 16912449564) (lf 11342766245) (lf 11342766245)) (node (lf 127008023109831) (lf 8855364999165921312826) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150666052579047833768) (lf 1044959920737026108) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113810124972175) (lf 3457381) (lf 113810124972175) (lf 113810124972175)) (node (lf 131403519221903) (lf 9371783745845017919518) (lf 131403519221903) (lf 131403519221903)) (node (lf 130855776895174) (lf 125359358771296) (lf 130855776895174) (lf 130855776895174)) (node (lf 17114718415) (lf 81373390077966) (lf 17114718415) (lf 17114718415))) (node (node (lf 963853893275631750) (lf 11678031918) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857885867424759972) (lf 9298077843139431333934) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426865689) (lf 1144040757645852756) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121147447) (lf 990876590483390486) (lf 8121147447) (lf 8121147447))) (node (node (lf 105014032031895) (lf 963883579015348302) (lf 105014032031895) (lf 105014032031895)) (node (lf 68723570810909) (lf 9372026952319524274228) (lf 68723570810909) (lf 68723570810909)) (node (lf 59930430971941) (lf 1022424877485293588) (lf 59930430971941) (lf 59930430971941)) (node (lf 3227907) (lf 7010591501604692099110) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1106053) (lf 3547567) (lf 120959567265862) (lf 1106053)) (node (lf 1433771) (lf 1117005965339246620) (lf 1433771) (lf 1433771)) (node (lf 7047159881) (lf 9371954898024021098554) (lf 7047159881) (lf 7047159881)) (node (lf 2056429) (lf 16845946950) (lf 2056429) (lf 2056429))) (node (node (lf 5436219409) (lf 3482023) (lf 5436219409) (lf 5436219409)) (node (lf 1369155862660448272) (lf 8855364983772758523934) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 101553901350691461298487312) (lf 138554572243056) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507124957360) (lf 828740402130911246) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 14563877013) (lf 1035926879268028468) (lf 14563877013) (lf 14563877013)) (node (lf 93696104730989123407855638) (lf 1008901980485795886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117015867454455960) (lf 1144037459110920282) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 66527500640313) (lf 990896381692985366) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11476967587) (lf 1117010364258517078) (lf 11476967587) (lf 11476967587)) (node (lf 69823216607263) (lf 17046683702) (lf 69823216607263) (lf 69823216607263)) (node (lf 65428391796839) (lf 15234940950) (lf 65428391796839) (lf 65428391796839)) (node (lf 3260685) (lf 14765309990) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1138699) (lf 3211601) (lf 1138699) (lf 1138699)) (node (lf 15906250917) (lf 131948912263196) (lf 15906250917) (lf 15906250917)) (node (lf 13758980291) (lf 13825163342) (lf 13758980291) (lf 13758980291)) (node (lf 7584194637) (lf 6936615359831718608908) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403111059) (lf 3375485) (lf 10403111059) (lf 10403111059)) (node (lf 3959840787) (lf 9371972897029367824414) (lf 3959840787) (lf 3959840787)) (node (lf 12544308434414017740820) (lf 9298194953222417596492) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056439) (lf 9530114062) (lf 2056439) (lf 2056439))) (node (node (lf 102815008776331) (lf 12482723845) (lf 102815008776331) (lf 102815008776331)) (node (lf 1116994424494424216) (lf 12080332852) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6510272591) (lf 9298276032309361573990) (lf 6510272591) (lf 6510272591)) (node (lf 9187586568371679461560) (lf 8560081968405024210970) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15369281699) (lf 963865983540641820) (lf 15369281699) (lf 15369281699)) (node (lf 13624729795) (lf 1117010363385823286) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 1022420480512458788) (lf 1908841) (lf 1908841)) (node (lf 3277079) (lf 127555160834096) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p33526 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x421e12b9086a35b25cc8d5c9ad0e9a44d28d4c61f0e9e45ca8d3c2730ced468e8d1820d05a60aa28d2c6b50db9468e30f90ef8d621b62857c795121b43bc486487b91be21ea428d0af10a1151e27c8546a3431464389519f861a1c4a8cec78b04ae0f341c9519b8e9a0fb28ccc03b007e0b9412f8290a32f19ac36e5195a1da215a852d0a50de520a63548749042220a41565193808241728bbc6b50dad1ed635987b49f3f00fc0208f9f1f8a17047e051738d6217e2733c7510a961de272ac5b50e5a18a42e948bf91be22fa4b9c9730076010433884a3007601044c58e671caa12346c951698f1e1e4415d83eea2cb2acc1ee8bc4a2c71a942f147d191da1f4402e4e7189c2459402e4e5f80ba45a40f84e35917a23d448249738dee1bfc8b991630c6a199c36e89731bc1384e0ab807c9bc345e44bb877c937f22543fcc8fb0ff125f62aa807c92ef05848bb49738cce19c40258051098625cc3bb8977137e25f2471c90311c61bca4dfce671cbe12bc6d6497d8e12013402886ff0a5a26fc73885111cbd25de0268de092e719c4025866700a2130c026878f12e637844bb83511c6925de0278e1292e725dc4b9859112f9464602e87d111da20cc16e45478a8e045c8c7c8970fe323f43f8454788ae151a3f5c83511621faa8c6c0ef0259344668885770af215ec68e4d119a2234a42c58d549a2316342c88d10a317347c2cb8d4aa31335442bf8d24a30f16042c28d0ea30b3324658858d194542fe3c790bea307056409d5181a2ea339a421c8f5108545fe39388e591ea2394379489991da22623f1c8fb0fc545d68ba8c30a2fb454442b517b90fe1f6e47e87daa2f3058c8bbc0eb00f945d61e88bdca2e7199c8b8c6330dad45be3ed88fd0ff545b62b78e76a2d7221c27e5169902e1f3a3e9c05d0fa6226a8b2d1650fa1459e44c916591da22028b1c6670dad458602582d0a2bf1f9c40cc8ed1031061e0b2807c830b061c0118184a2bb10fc2a681550a51456e17286b70599456611981f0a2371e3c360911a90b7216c42f88aaa2af1e3c3a986b90f69224e47a8892a2ab217c42d5153908a454646f88c8a1eb1e2c1e890f4a29f1e2c17b83cf0725453621f85f6921b243442887af8f0e1ebc3758392a297427447f5149885a39728a3c7910f4a1bf41d650f78b5e43da8a2c42d0bc5450e1268382a28311f424f513f88d201f2402c8fb100944f63e9805c909723b4425484f9162213a89dc79107c61ee289cc5f10c7944de34586d691a31adc36e465991a2196289ac6b30f6524063aa87b28f871f0c480513384d219da898c79104d20f8c36087bb0e0a0ed2897c0c7098944b63c8826907c61b041d687050f75228648788a0916b1acc3dc47c78f8e22d22adc0ff0285155e2ab80790ab514be3c883e50f7514a629787030a5144ae35687870e8a0f6c3d75129890a120c01751278f0e1e4c3e29122a24b10fc25f51238f0e1d0435287aea24316bc2f3511f8b6e1aec21f87570bf9447623e91008f3b1a14390879ca2370f8c3da5119848a08fc2ea48cd8b6e16ec11047cb8f96233432c51178f36196447f890f119922a63e388a89147240c4515115890211fc01751138056060a201c0990806041c0175111878a1a5c147510f8c021792886c8c71225442e2dc85bb005d4426483887791be21da883c5690d2a1ea2882c6cf2207240448188d8a2031a6486a50ff8d3e43f63c387aea1f7031c13483e1059920b613482cc904f16d434990d48f8b43bc48644b58b5e214c42b87c30f8a209c46288d1055e179c25a86588f931f2441648298bca20a4463c8f5118d43e612b82a886fb0df432c50f7885a179a87ac2f7072543ce12b82f7073543c645090ef921e23fa876c8df105543ae10f86bd044543a6027821f0d7a42d2873c37100ba21343e9c8d50fa543961fc84428bd7013c2f582b904410d1e01f823f03ba082a19ec33d0dfa0d1a871c0eb03a543860278241056a087a07ec0fd01f61c4a02bc05900ae020c05050df86060eb286ec03d0e5e049286dc03d02ba01f2863c5f108ca431a86cc05107fe11f422050d788c2127a86ac79104c619da869c6bb21a311f433b50c384be430a000c00b000213e420a50c7809e431a867c04f048601f208ec0f9023943361f486c107d9432e11c836c906320c416c50c980ea01cc03090c7844600b422250c582c2072a861c6bd05954306028846500f942fe3c883eca17b0cbc1bc50bb81561a6414750b981ce072a418c831102f23f440b50b5847e42d285bc16103a142d602781dd044542ce15a90b1809e0904112486b91f621aa857c7cb11fe1e6a856c263052a0a3c1d9808b01d202aa855c78d0d1e1cc43d250a9a14e1e6c47f87cb10a223841c986550de5429e322864b0de60e4c852c8e511ea2152851c0f702454286038855891a721e432c87c711a5427e36184c8a13b243c428509b8f0e0bdc3a2839b21161eba84cc43b005d425e1048290a12b1a542b6509386060d12848c5b50ba5423e3fe88ed0fcd42362338778a1172444844c90310a5421e17a8392a10b11a431f50838bfe1d8a840c7e311f621f283fc53d0ec9233e32c891106fb240c467437b86fa01dc1bd507d8e2e1a143ca507b8612088a83cc3f908c21cb421241cf921e24320e6c1cd00e2073a31cc3ff089118de31b807b0c71) (ReplayFast.packedGroup 6 0xfe422249778a6e1d8225ac6af0969243e35d912492071e4485648fd8f0a42a247dc04b23a123d62da91b291e700ec85d46478c8e429a2e9c5b50ba520a62d7882891db1d1c8a248eb87a2426a474c5af2385232638188c891cf1e2c84348e1808a463246fc5af22c52376126897691ab00dc8ac48c382ae0de245ec3cd21e5000622b80009177092485e43978f160e5a2e1c5ad0b85045601a81148bc716bc2f141f3806e07ca0fac03703e907c601b81f0882f00e420b44158072105220cc0390831029601980a4814300cc05040a38066028a097c045025d04b6022812c826701140994131808a04c2095c0450255046601a81188163010c05840b5808602d2059c043016502e602180b8816f010c05b4215808e085210bc047042d084e0238212823700d408d41f7806e07da08bc035022d10be024842e8863012421845e58b5e1792444c903111122de48188ba8fab243c3ea43f7921e0fda441c90f118520fe487883e90cf2354433482391aa208a3efc8d50fbd1fa646a87e890e32354441486f91aa21c23dfc8ed0f7d21964768864904323b441047fd91da1ff23f9c8ed0fe5217e476886e908f217c423481390be204a447c8b7111d21e645b8878902322dc408465991be1962459c8df11b922c647a88f2907723d441d488b91ea222a456c8f51179217642e88b290d32174434489f90ba227a442c85d110921ce42e8872906b22c441a48259162209240dc8b110350c0647e830090c723f443147bd91f61ef2430c8fb1159207e47d881e8de723ac379483791d21bca3ebc8e70de51f5647086f287ef21841fb4301906e0c0202ec7d700b91f3e3ea805c8f9b1f3c02e47c18f9a0172009c7c100251efe3df8012a3ab104c34187250922027414a81eb0b8d443e34e85af221d0e4e3c5839287371e2c1cd43958f160e521ccc78b07311e4e3c287928f331e143cc507d8f0a41f22b3c7890acd17162d685c48b8f16b42e351c180a247028d8c68d2361460e02691828f6b1e3c3da51738b6e45ca8e9c68b23490ab634582aca2b7097c8ad48b58f1e22d289ac78f226944ee360913a92031e3c48045eb848217aa874c23f21d143ae02790eaa23316d488c50e580a24392888c263222143ee36190fa8ab701342ad51078f1a441a86fc79121bd431e12290c6823b00f408e421f809e087a110c04f0441088e0278222844f013c113444580a21112224c0510891110e028844288830144220444780a2111a31cc0510c711ede3c787b68f731e3c3dc47b38f1e1eca3ddc78f0f7508960278224a0f7013c83d43b58f220ed23d3c78d0f4d02ae01d80aa83d316ec0f444058b721012091c03d0245047e01e811e819b012c06640d1809603422fec5b70bf9428e01e90a2827b013409e413f809a04fa0a1c04d028505060268140819f012c06740c980960322065c04b0195048601e81208277013409d4125807a04922eac5b50ba917662da85d88bf716dc2fd45f98b6e17e22fbc5b70bed082e01f820a88470104211442180821082213c041084d109602084248853010421443ad8f220eb21d7c791075d0ec63c883b087671e441d945d78b6a175a2edc5b50bb51eae3c687aa8f531e343d447a58f1a1e923d1c78d0f4546ee3c291baa3731e148dc4e558d0e39528ccc68d233141e602090788f7b1ef400951d18192024c8e7c0950ced47367ff8ffb0ebe3f9a8e5c4450b72100438951c98cde09bc1368713238f13b4277802ea38b19bc8e24547829e00e42a351c58cda026c88551c38d4a17928e0c3ff088546fe37c87010ef146f6025804f059546ee3c4878b18b546e63c487871ad545363a886b50b6e187c8a647838f0646de0288528a36b01f4860804b098d46ce2dd866f04160a428d8c2ed2349423677782a11fa9174e396908d0ba546b63a8852b0df61df23c1c7510a5214ac20084428f031e0437a8782a3571214062809aa353058c0e9497d8aa625f28b8c15902ae1df2857c7050dfa3f363bc877b02ca0de27dfc6b508fa13127d0c01d003e060a78ec6b522e121463c288509c0b16bc3548749042217926d9c785215d23360a690e691931bec28d877c90a71c7c34087958f0a1e52422c5b7235120ae131829080bf466402f47b58e9a1ed23cdcfad1e4e0c6c80442ad80760104254405f93561e140208e55007a00fc15686f90b6e1c3c415805f134224fc4c089a312a21a0438f8345068625bc1db8363079a0bdc10887490f360d744218904905720ac02fc2ad0b6e268c49f805f00da2334035803d007e0c3c4b78379042238146d9831b1bf50ab60208e55007a017c00c803f00da25cc15691ab0f5a20ac4d0893f130225442d686ad04ae0f5410f896f07d646a43a282f7134608447e68fa10b82179446288c91206237c429884521ea0d741db8363067920ae4a885e7878200f401f872f21250ab64d580411caa01ac01e805f003200fc036830f043e0de48d491ad1f7e268449f896f13460f6c1088f1d0bce25bc49f89a304220f6c3a287ad07e206f415645e7807600fc1db826305290ab634085ad134624fc39186ad0f0a00ec01f826305220b4c3cd890711be20ac46482ad0bce10ac25b898d235f1ad42634fbf8f5a01ac187806d06f2017c00c821f007a00fc1f5893f130225bc4d183d504223c767df8f1d06363e823cbc7850f2d)) (q (ReplayFast.packedGroup 6 0x1e4494953978e421e4a465ce050422232c4238360a443189c91085fca72b040408193938ee21dac38941358052008c09a92faa72303f49bc538f82060404389538d8112038405580cb01924e2e23e86c326a54e26217938790e61fb29c2c0e3036a072a9c1c4f9270303bc08c537f8cb619a425152898c764a2432044a989521984250537d893a125c33b537b861209b41d9537982b6047a9bbc6930ba94dd60ab824306fd434621284210d22434240fc7f9103e04ac109819d053203229b9c03301ba1f029b8c5e9097a110a9b7c6630cea12929b6c029004a06229b5c16101c644fa9b4c33302411726234868b0b9121a6343863c898f21cc40144c18982131a3f0c41510d21f829b3cff7096e3b6a966c07725990036095800d04254d96177824d26c7093c3c0536182c2074a9afc6c726994d762328446a6b706dc3db535980ea074a9abc6c107ce1ee29aac65b0cd212929a9c69925354d462d081d29edb14547b6534f91760a429a6c0eb05de01dc0e9534b81ce46a298bc67d262d4d2622987d0a68f01ec17753458cc219d414753438d2e1ccc3d55341846a00dc022814922794cfe128846b0eee1902082c10501160e940c4533da2a21f5a2e4c5c908454cee0828712a67303bc08b5337847e087a99ac5cf0c814cce07c811ea663173c212532f81e2063408b532d811602aa995c44326531d5c2954217842e4c9e40f8814a64b020405980a326471f6c3f253219036200205ac0810169201e07a817b025a1ff440340cb8112038406547af839e42743d7531f8f164c7432c8857122a1eba98ec6e90dde4c6e87e908ba1160e4a84cd1c725f6149c09c9098a633091c1055317a20a1e4a96dd12925b544fe020913ea62b22c43b14b9d8e4a1c9c38c8b9ca627190c87e5311a14a239a987c7d511dd4c3617b88fca61738d42e144df810e02ca26dc4db00b6137a984c6b509894c1e0ae8344a60b039415d916911f54c0e03c807b07014bd603992f4a60313ac2738d36a5ff055c1c04bc1a5fe2f043948d46a5ff1c6c38e8b9ea5fb48243cb52fba38e14aa915c72324554be638287110a554bde084802ea5eb01c41c042ab84ae0aaa979c0790701421e2309086a5e322c448952ef83ae07c2976c26325ce4afa972c12304c64b92975c15f02494ba613183b0a5cf1bf41d952e586160eca971c5350226139c27e52e182aa050296fc0e3019d4b763f887faa5b71aec33b52d98e660f0c18187a50cc60eca96bc11306414b56179927ca5a708dc89e52d18e2e1e5a967c683252d4b3603882ee86030c043e652cb88e61242964c11309fd4b1e450880aa58b059c1d952c3820e13c40138182a5831cac3bc52bf8d2e0f143d252bd8d0a1e6295dc0ff02794ae61048342a56f19ac1da52b58d2e1e92959c1eb0b894ac635d8757087e17da957c46b0c814ab617988e4a55716b447252a98776239a953c7210f2d4a9639987a4a5471cac3be52a18e76239294fc25f05254a7612f82cca537097c33b529982e60e6294bc4130b8d4a561048344a5270c0c8e490de909744a433b43739066212c1b951f58e6a47d2948d1c90765498e3db87b90e0a498a487c47d121d17ee39685faa51f17fc702528d8e9a1eda945c089005d4a263a785fc96cf1ab45b3521d8e464872943c53709f54a160a9813aa50708242ea52818e9249fe1088e0522a7454c1ae527d8b5e1d24472527b86060eba137c26f076149e62ff85f8a4ef0efc3918796a4eb1f5447f52738fa21f9a938c717238549be33a8292a4db0bdc1ca526b82b20502934c0e70945499e1218224a4cb17fc2ea52638cd60eb2930c1610701497e0b48394a4bb0c0c1a0525b8742061292cc1550275495e3f887cca4ab0824929c6930bb549463248792a49f0bd41cc524d8d8619da925c4e709f5492613183aca48f0c0c38952459222490e3e18792a4831a0438f8792a47f024c068523d84c6437a91dc1fd051d48e60b0807c8bf71d3c2fd523787fa108291ac75324671ae43d9522790be22022fdc61b0bee17ec32d86bd2232489c10f52318bfe14cc3b0522f8f8a1e52916c6bd0bed48ae08983bf09fe1e54914c88f1211489e0ee85d4a3cf104c27d848f10ee2232135c56923cd02ee13580bb05994896122821ea44705741bc522183ca087a90fc42b097d48761df8794a4371a3c39887a2a433118c2328778a42f23b490ac7612427220c47745d38c5e174a20fc691083e4242908c26905a1483e1b1833ea3d31a3c8f4520d81220322905c72b22c611ac3be52098f8623c2903c46f222d481607f8157027542ee85d92038056110a900c2510c7547fe38c86030ec547f6126837884cf0b341678267044520d641a87cea3f709a41d651f9812203428fbc603215b1a0c85651f584120cfa8f9d0f10f2947c6209853509ce1c9427d51ef8d1e42428f6c12f23d71fe43e051e98e6242428f3c6950f45479604880caa3c711f425f51e18d82477e3a687b2a3bb1b0448051db8d821ee28ecc5c323af13ec8e8c88f1181470e3428792a367095c1de879522960e5a8c6c6bf1201445e3c28257077a445a873c23921cd458e395877aa2b3093c31d514591162292892c0ff027543ce38d853d0ec142f63e7883505bd42ee294852709de04ea856c4130b8542a6127863ea14f1d3484dc6bf0f65130633484c0a10f) (q (ReplayFast.packedGroup 6 0x4a0e235863c952316d42db8a8b9522180c545491d817e13122fac3c70d2e17d4941891ca8230e64a07c6570acd503651885771465502e2da85bb0496082a8ecc68308264762a01c57716fd4dd672984f91cdd36fe08984131b7d4a0e1e3869700d2246a89cc2ed0db9247e2da85b90849247690c91388fa7247448f807c8beb17d43e9522785d6094436c45f58bea33942bd8cb892cb00f44b2521980d201ac0e9518b8b6a16dc864ca8d152e18045494ecd82ba0492627c91113ab42241ca48f58b6a16dc03380650c751f4e66288f50fa526a64d4816100d2074a47ac8f50502275434b83c70e02199433785b50b6e313c8b1920b1d9a18ec12282c923153b3633286dc989f266c4d449eb906a0b6247ac3c70e02313c4ea89eb078e1a5c86488f5133e3b3247ac99b0b6a16dc03988f505da456465f8cc119862cc430083d51c913b3686489eb13aa266c33785b70b761a5c9138ecd2432462e380916313aa27ac122918a9d9b059403e824d1d99489e38085b70b761be48df877d04a24866110918b8b6e33045988bd307aa084470451398e021be44d491a90ef943264ea83c70e0216d42db86f90d2e44e417090c8a273199433785b505220d1c16450c985ca45647e64ecd84920a42627c07900f60de490549d5878e1c04332866d13aa01ec90588c3189e36b425f8c549b5b1c0437c9218989f1c04386854f0a5527561e385b50b7627546278dab8492082a627cc4f13aa1a5c1e3866f052200ec4d44c4f93aa1be41e283c70e0209346278fcc98ab1eb4688918a989f1eb42da85b7139a48024eac6970f5a0f14380916313aa0f1c03b8a35170204946e58113192527ae1e28c2693ab19942da85b70c761b744e6c2e507d526a648d9360933b09441bc496581f2022c88549558b6a16dc03c80770c75246e03980eb01ce23d23fbc07303a51f4e66485f58e0219943d945f38d3e1ce487e45cb8e6a4a0a292c58d0af6313a20ccc4d0b023152001c04500063b1219dc7d30a85015622d85a3095a10bc91384dc80a7196c33182cc800b1a4c84840038a4a012477d85f30a3e3c042fa833b1d7e000c77b907907f2257439a85cb12363c12001c33b1d7e012477d85f30a3e3c042818525008e3b4c27c800312aa001420c85bd068e3b342e0831b1e0a3b8c3b99374800b168c77f400389f2140c002800300a60154187873302321fd43fb8867113e10542a184890b4215d4781433b8bea012477d85f30a3e3c0429280471da6428c19d83370e5e1cd47668ee312ba3bdc4b28f05048a44e24b2c75f0b8227aa4aec3f9084917d60248efb0be6147c7808503008e3b4c03d843908ca118485a82231e0a3bfc77b8ecd0052168c2e0841909f24de475f4419800a014c02a85430832219c44d45f38a4a011c76980491df6431c78285f51e02257403c807b08c204fc77b802901ee088c75f85f309f227543af83811dc525762fa8f0100923bec0238ed3218e3c144ae8155027d257629280491df600ac01480f7088a3afc2f9891b0e6a109477b84f913aa27343af85c11dc60cd4766491b8a4a011c76993751dc61d7c4ea896509f20c6c77b8ecd0ba210922f9c0491df6011c76985f30dea1cbc83c872d28063bdc76684f90b8227322fac0491df6011c76990c71e0a14940ac8463027e157407b872f20f21dd43968ebf1dee3b8c1a38ecd063617044ae4525808e3b4c0248efb1b5a36ac29281590a3e118c09f802b271e17d42224525808e3b4c2928243048a1e047718f0113523c12292cdab1b5a012477d80471da605542928ee3123604fc014938f0bea088a48dc0471da605540248efb1b5a36ac29181e5044650141c0452582aa3c040238ed300923bec6d68dab12363bfc8648525271e04ec2d181c91339432609f90c90bea4e3a48dc155008e3b4c0248efb1b5a36ac48d822300520794291813e92373c040238ed300923bec0268dad1b5617c42fa94051e0a4e3c3af813f123610e403e45238a46149438949a98ebe26a2a04c2430445501e07b8153027d50162f885f50ef1500e1058347049617e2a00c30904da0eb2912c5fd244a17da9ffc5db049642429fec69905294e9e38c93a6a7f703a425153f981c648329fbc04d009607129fac0eb23514fce20993b2a7e31d1487e53ef8052082a9f6c72b257d4fae358861f0dad4fa63f48808a7cf1a24370c3c325491b7e370865b0dbd23b62d788eca7cb43c42b353e38d7e14ba9f0c79327bf48243b053dd887e4ac49ea85310bfa460c12293db8052087a9e2d3c50d99485e35085af0c0e485a9ecc88311fd4f5e48388b30d994f5621f87570a4d4f4e3498292a7a318343b050d38b6e434a9e7c4070b854f368aa891721f94f2e3b092130bc54f2687e8651072513d641d88b111ca0c8427a8764a78f1d8c9e2c8b111b54f0e30c93c18d621b5a9dfc6b312014ef63af84faa77719643eb53b98ea2152c3bc877d04a214ac8b88378a76f48dc21083f90a4d4ed645f88a6a767170c24793b190f223029d7c2f30fa94eb61b185330ef9483e48a8913117e22c42e2876303d6483a9d5c705067d4e869d08914a7531c141d948b7916e236298ad31512254e9e30685c2a56722fc95953a5839e43f29d1c3bd0f314e8645986cea73f1c0c3bf539d877a27ea9cdc72307761e529ccc5e120ed4a0e3499282a527) (ReplayFast.packedGroup 6 0x61e1268186aa0b148409f484191c621041ae433782ba049419b946aaa071084a5c8424aa03116c06f87c0a9ff1a543d554a588d25292064c08901961b0c06454fd8a1612b421754fb80f601e410f8029027d53e6022814b0fa153de39685d4a39f1ad4177409381ca033404991cea9eb12cc0d680b6a9e71ad436d94f18cc21312a77c54b0a5153b62e7820aa9d7168c25984dca9d31a3436d54e7823e0494101946ea103420426e44c98cd619d426442c1858219daa72c65b0cd60a3aa71c3fb0841025e04c80970ced5386244948ea233446411154df860a00ba99bc1dd266d537635a847d0d1619daa6dc68508e6123a923c791248d2ef63608bbca9b30c141839128a9af1a2c23e8fbf0566535607288faa9a711bc24754d18e5609aaa67d21d05e649d2a66c6fb0e061df2464c5290ea2232429354cba9522bc4570858b15f152a6a548d1d0b263542a54c5990b1e3492a2cc15b03950b3ea2c80f529510b1e167866b058d2d2635f86c10d722d22a64c5af0d3a1f2aa63c6630f55531634c849e89431284252869112b9479607191e4a9870ee41ca52178e8e14dc90b54c18d16093c89f849ea97f029ca5ec265013523ae12b88eaa8ef11541fa84ad28ed4ce60a39338913744f444d8544a1b31304843948f21b21aec26254bb8842523c1fd84bea6770dbca40812a820f041c99d40a38102028a74cc0d51d311fde03b87f68147035405154b98d22175213bc2770ced004600881f2a96f12b4a4354b580ee01cc0e554b383ae084aa58c03908aa44f2a57c46300f95176043945ca95b1dbc3ba80fca95705841bc42978eb20dea146c28d0cc60a5aa54d08f0255529e0b19456a94b173c31e54a3836a4e32a50c5f10445527e0b28380a93b0634a45549b88d21092a4cc4650889525e002820aa92b039ca49c49b0155524607380aaa91f0fe42308420a91b037424680a2a917020c05154898eaa5152a43c44f085d52160b1948381c60742a40c84f100151fe1218378a8fb035424684b326494aee0d992baa8f7020406a80b2a8f3022407080aaa8ef1454217547584964302a39d08f28b151c635f87b891e7022c479544181f251029a4c049269151be00b801f00f951b60f0830ca8c3518408f546b81fa047a19ac33506521c4aa34c44f095a1372a33c07100ea157aa32c07100e60c9c1bc442387f6108aa31c12128c3437407e408f8652082a046c08d011e19daa2fc5cf08454cc62349330a8bb12bc059545b833e0a840585459833e137a906c1b9271944e60e0920c93ef1a3489c49f593ea27dc2c889f8a8af00ec073807c90db11341fa842f082a218c43654558d7e1eeaa29c1570702090c12682cea8a30f9c10f44bd878e4d0a25dc68722ed0afe25d84bd0ced0ace15982bf0ced513e288812ca89b03c418d8114a89701dc03c85f10c7d50c61179430a66b11a499a54498b9a0d1aa23c7cf109e0db2a22c02d0415510e01b814b008a117c969518f822e463c2a1544182be047a850c075214107d611581d703e950fe12882490ba9024e04982b3019950f601c8457227950ee19b8ecca8731ccc398820a8beb1a5c37c85f50f4950de147829501d202aaa1ac04b00c20b441775165a2ca30cc5ef83cf15ad45968b283d107ae2aa26fecc2707a22f4a6dbcdb11bfa388418e8db6a867051c077812aa8630d341b6542f8c0e332aa16c5b50b6e2ebc5d98607176150ae070942981120322a13c03f00760a52a12c08301414c662da85bb2631507e0af855ea6b301e49ac4da381be035c6d153b988ce1092983c15325e703dc08f4dff81d636e60ad81d2977b0f9c3dd4bb9977a2ee26d8cdff1b720c5c6d84dff86320c6c6ff4e5f8b6e16d412892f30c7901561fa80549c9f0dec98383809c9b075c72f4df982ba4cca08dc7cd0fe2046a6efc0e505760bba6e1c01d00c202aa6e0c28f1b570ccc6d54dbf849a0e026abc0890199344e3ff812c99d3196442b8398974701cc0388382940f01e403d83828beb1a5c37c85f517460f1c50381610e02199433685b50b7209ac2138ecd0f6639bc6898d57097e33a47278dc31cae13e42858d2d1a6616446814d578b6e16e4222807b1b5a0e0a689c70d0df24ee41bd4ce98b6a16e421386650e0219b438684bf0a4e33a472e84ad0a16340a674cd13095a142c6744d139b8213e47264ce98b6a2e3c6748a551b7e344a503c5f50df21a5c5038ba38b4e1e8a503ce310bea0f141e386f90d2e09ac7379423140e06140d98ba31bbd281e38094230b6a16e421386f90efa281a679c1550376072a503c6651ca6372c6fc84f9140e1b5ca0f8e78940f19942da85b7281618dc70186dd06360a04503818d1b212e8e2da85b9084e1be4380877d0e1a049c295850f1746504c7298dcb281613e4701831b172d2e8e2da85b9084e29d46988d57174636fc679542382b60492a0fc5b70ebe507c66b94218c023372a0fc5b5199d50760a5850f283704b44df854280ab142c02a541981f2048aa0bc60119ad2a26303860d15112ef63008bbca317035489e491b9236462aa0aca2b145e104c51b52198fc602c26f1c367141536ae2da85bb1b5536be1b38bd29523008c05549a99bce378c18d8dae923716dc5488607147117d62fa8759078e16d42db86971352486448d91a903a601e403b863d282739e4737875f1c61)))) (q (q (ReplayFast.packedGroup 6 0x16bc35384770cb14ef6856841327794a862d792a0abe714dcaeec9772bba13eaaf8c6b707e1564e47f88a12ada13a4482888b120e21dcac992caabd34274af455cb85ee1c84ae555ef88be226aaf6c1710acd57ae390878509ce5642af4c6550dde0e4aae5c4e72b95579e0b981691505579628688e4a5b70a0c96d55e38b82105a9cfc6fb273d57860898968abbf1b0c26255dd8bfe101c84855db87e248f2aecc26907c20ec2aebc30329fd57563a785f6aba7053427e55d18dfa1c143bf55cf88de1962903c6850d5e481aae6c6af0cb1572e3a588fcab9305c4ac144f38ec213cc9d355c7a13a228427481712b51571602780510bf9208e33a82908427084c41187feaae71a74ab9530d8e7e4c32ae1c42b224113d639f82f309e9570634e86070e761792adfc0f1022956f601a803909fd56ee303873b0ec556e620386910bad21862cf886110f956462d79590ab6f03f4091519f805600b48cf55b5899a534a8e8d1d10b8d56ce20987250b5a11cc33f88bf10ee196485686c9091d4ec69d892caab6313ecad7c88f106d56b642d8396ab572284ab649778e3625daad4c5670cae0e5aaa5c71b2a954a1e2739286ab1f1c6cac755a788264e9aad2c1712ad95046450909d2821568e0db81ca92ef1cf44bb55a1820e0622963c0770c810666ab692c7033122de350860d0cf6104c26693a7116e1b32a85d50b2ad9567e12182c6ab3b2154acdc5670ca62392acccf8328323c8aa1bc2092af2009ca1b559589d205c4aca559782e22be2acad5872ad9564e0c684feab231d1c4725279a1da22cc15486cf041a49e2ac7c5af0e7654e2a1ec3052879563635c87530bf1562e29b84fcab13094c32c55878f16229445588e522aa19541cd44f58e3613d2ac2c4670841560e27484770acd50f6130943cab030ff4abc43fb8b6a1a4c92a83fb2af10b0623e82c1098955fe2548461094155f601f803b051955ee10685f8a5731cd495c418b804e062aabcd2550b9611a4210418b8056062a94ac7352529407e80f848d1d494ab639f92acaaef2e8c862557584c60c0c1e083b2a47b0f0491e553f842254faab9c6070d9d55c697a90c4aadf16bc3a4821110814ed63928413276a55b62749564aad71d442955569a59a38aaab3c8bf10ee4752ab2c4730acd558e99180b4aac30234055555fa86e022c14a555d8faa22e29dad3b50b8d556e23e912e87f70fec33b55598cb619a424f55578d2a45022e1c7250cf61834274841308e6170c9da8566a98f531c1d955558c36554e3a785f8a227009c889553187c254c2aa8c05d110a13722eac5d50bb211841fc86910841553e03a954d80f2072aaa5c73d0a6e1d92838c5ff03d61752090c15f024110f6028843d005d406629b907091af220c46b413d82b204f2715c0eb039538a67158e290fa93d3e7a78515203135d63038d74aa9313a42b35547a91e424423293fe982f0bcc60b5545a30614c2aa1c3092a3a0ed2aa0c42127ff4ffc31f9090aa7f1cec34e86070bca484c3b1553d895212940209114aa77009c27855398f1213a447150a98d2609ec2ea85db08d242a2a9bc0770486047c1a152178e36485aa9ac2e521f544be361912ea9ff09a41f083b4a56715a4a7f4d358c1a1c6433d8d350be60b4c48a92b3051d54ce34686dca7571bd49d5523b84c248ea5fbcbf7079e2b92a98c26921bd54be05f84c0aa5b0bdc0b984eb214a49b2a95c65121f954a639c874517e9549e340871f0b89393e727833ea87b07f40f453159a6a17cc16a82d7122a4c54876804700860aba8a7c7952296453a98ac5f3122a22fc9d38913116234d43068739262a1d840a8943d109a432aa92d51d26f54c5630693150be54e8638c871f1a8933a612b86a90f1633a269ac69f0cf617cc30693a09893312453481711a69548e3a687baaa43180c70251a3a3462112a8fc25f0d1a19daa8ec0250052060a9e3d3c70d9d4e6e0128261286d451e34b8263228d4bc697885f2a45f48bc87e51538e9208448a9951aa5534e6c8a592a8aa371804702525f85ea0ee492f54fd86ce1cfc3b152db8b6e4b6a948c7912521233e3c388cea48b19f4922533b82924ceaa1ac065286948863829220a3931e448e451cb80a2472a9e6c745279953ae0389332a8b7116ca75524b8e42492a167c19f059d1496043945a8833149420c413580d604d2942c0f72509232e3a488caa63b193498e53f18d3e4fc2a2ec45129f951360a6944ca89f0364a2e53838296513a913c68d244d4c9606a9324a6d709449b551ff82964e0a2d8c73b23fd0fde2d883f6aa33119c2ae550582b25412a52c24b294953b612594eca97f1204a5f408f8492023a99ac24b2669517e234945ea9430914a5053c38eaa446a977c22b25dd4e9e33d93a6a6d305749b4537188ca4dc2476c6a711d94bb634393c2a4330f1497640b581aa02d2474c74111d123860a388e091bf1d0446f48bd8f1622f216ec0d705ba486441740c981c20322a8bc15b2665000e021800292bb11844ae4d5781c2355aa8ac467123d495639a925492e7197c4b950e983ba43a2872c46121c90b4636180c705a14f361e893cd21e9233e2d788cf2245491692293f0a9bf0c1ca6f518f829e463aa89c2e5253d54468aa890b0f2d543e3a69134aa1b0f1c952550b90b60e62a84c6430c964c6aa83c46b0abd) (ReplayFast.packedGroup 6 0x375c1f38b31246a095c66083930b5e215cb4491511946266c9df8cc29be3567461382f70f161cfc1d883cb0e3642ac65f85ad146a32c42748e4a9baf56742798c2707620f2c565965102d2375c42a869725b5375e56582f70f161cfc38d87590aae328c2738537025223946eb855b1be158de38187b2ab3b331c61383b107961c6c51a83bd261a13a465844f3984e0bdc39f83b107961c6c66484f3076e58dc65844f3ab3a332417b878b0e7e0ec41e590ab197e28d42798cc30d121e943998cb10eba2e02aceccc905ee1cfc1d883cb0e36331c87a8cb0ab0f542491750f589d24c4a328c8ff0ca2427487a4d1fab0e567468f567f8e3659fab49c25710a15a46361929aa0e31c6c1b3811329fa41c4191568f8f8a4902b46c3672d17044c1dc8320ad13095c17b873f0e36139c4728855117a0e4c0c7916aa74b1ad4a6b485190a20e4a989d3130c8a19349d28792aaf71ae43a9957aad0f1cd498e558b8e36562ab42c67d0f255a0e32988a12a915a062d69275248159fe1b382f3077e4b5ab3ec43b0809595e020803b094d57761ed9632a63b14dc38d95dc89eb0d9c1e882f70e721e2cb16931d09e9421692a95790b960824842802700e6093cb2b44f389e617caa43c21110aa210c1ae4181805206024cfc7d5133d099e4359486817b01cc05e8266ac5716bcb155667920e24148a888b12ccd59ee1a48762accf56ec1a695c0ac6b04dca83562b8c0e581aaf5c607117a45f470255cb877a572a921d24311e1503e0ab813ea48b1a7c9224e4b82e22394ac388551081347e0b88841a81e0e6a1d8c84107622f4c38d8759196213a468f8b8106f60d9c1798a350226392c41c8321076e451a725c3670f1238bc9d74d1f8786437c33186e0933f20e419048419962309c5e9899f19920f4417b873f0e3621046618d1f0be521064cf8cc90b1a328c2c88c810762309caf584e917a60bdc3c5873f0e361a244208cc1121e4ac463685ff0c3232fc2d6955d215921061e888412a1a2e02420c78b05ee16bc39f8367108208341088b3104be0b4268fce4b1a3d57ae4cf8cc928a72b2c2ca8cb0a3ef1c6c8fb52dba4da497c1db92a51701267e61392db133e587c651499fa2ae33042d78bd305ee1e2c39f871b09ce1f5c8a8899ea5b72b2c658858f0b26328ca448c80a4a30914112499f916a4d5c6618b3113370844ae043b1acce331caf58cc90eb21e145e9873f133e266c38d8cb109d216442ca8c81159658ac1ed8b310d86031c2b78e730762059c96d88e5114a241492852db8ade0d541a48f7128a658d21d8c26905a243ec120879129fe0ec4185830925b641eab33ccc72bd633245e9873f0e36309c17b83d11c9632c42749312871b0e3432c53138f0a238c4728911120a4c4aaf5ccc717a61c6c3ac961f0aae328c29b967b184e32c42c587b722ae32043808cc10d7e599caf589052386447463655eb916257ac1a4954aacf72f4c17b961f1946139c66387850e36455c660927d120a596c51a5679812e0622b3bd18d1901581e38d84e72c0d59d62db86371cf157ce27395f2ace7022ca4855dd8faa221c47795dcace30f7c87e566f8e7a45aa98dc3d50d5a095c98d4c4f82d20f5c62790fca2d71c6c27385370faa45aa426c871109913ce30685ad0e721e1c38d8915122622fc45884f311c959b606386c3225e19d4166566b8d5e11bc3e555cd88ee5732b34c7950c9255223aec4e902261c6c17a817107721d742b386570ca642941cc56678ade411ab32c66b0525598e3468290a6274c4c3c95661883a1012b2fc60311d148c6958923127a959763468292a2431a948904ae98b1a2ba2451c8a30f86494692895488ebb0bd438d88a5115622a4445883b22aa13f419083990eba195441b565b877a1e5aa88c3bb2a214a6684e929899d316bc67456598eaa2ef4b28565781560a32b2ad039207a1d7c80456538eaa1c4ab28d61f219a2402b27d08f0165593634487a286570cac389564b807e00f41a25649887e1d5c35d9224919f1a9446756478d5a48bab22c7050f75590e3e191c2ab131d5c94852c589d21e2448288ff11ca228417892c52ad9475643b88bf0b5a1a0cac491d4ac83031c163481585fe0bf43de881503e1352e2cd8d4aac7f104cac9563d885258ee79d907309f2416ab1cc0e726c158de27486f2ac6b15bc81446f38f0e1bcab19c6ad21f958c634f867d245d4e969d288feac5f1f0c3cb510da21a4482b16c8552c591bce98e86f311ca4554b16c9132791563e891958f12214c7632a931c9a3f54e44884add95ba58b42ce85951a3d58b66af85931a5158ae2b7904aaa2354444734add95fa2bcc2c88adca2671adc8995629a07240c427c8f26ac4f020406a80a4aa3f1adca8f562588ca14a2b11c52b0a5213b422154d7a9ae474ab10d1d305763efab0fc7550f6d4d1e03a9346ac3b13e480a561b9dce06b47ac561984c60ed2b0bc7550a5d585623e84a2ac2705ccab6526583d61cc493251eba3d604b2b08c0972b41583e97a9360a8cf519c8d4560d878a4922963d50708d64b1ab05c3e323f54ebe39f93aeac131ae42fb56078e7a4c3c4bb529b8d2e17d494d560588ce10a2469c8d329a5580e3aa8bbcac031cc4affc68f0bb557f6020803f0bb557ee3aa8526abf317fc95855f783d60c92714c2f31c51562e273958aabeb)) (q (ReplayFast.packedGroup 6 0x44dc91a8c7098e7337c8ce8c72a9a71e2c39f82f70e36238c4488583147e336456a87532c1210ac28b9157069e0f9cb448b3aa98715dc65b52db85ee1c6c3c5873f0faa221c9128839283613ec20388e311e21d842ff8d1f195a4b6c39991ef194a13d465494518d6650de34486d6a837347c29b8cad2be64b6a5d8d3571659176666886872d0d081e30386031761080639a92250ea61ae438d873f05ee1e2c47187d52c0e224444385ff09f658242fc84070856176428b8201040e04a48ab945115a94f3e398931d8d1e4c729e2c4e909ce35429cdc68f2bf94cf6036803f007a01ac1c0833ca61f18642eb52fd920e21dc97e48d388de234a97ec4cb29a543ce34e860721e5347e91293bf1a3d42268a588249a3f347c65b8d1f244a42248ee8b2ea11328cc38d82f7079a095c8448cbb077a19f442850898e3648d465a953f06ce57cc5bf4d1fa44a4efc91284e90eaa1c6c39f82f70f16477491a87b70796347c51d89fb211228e2962c6a1099e1b3292fc69d0d9948960f98cbd0e3607cc39f82f71482497c9128ce6a4bf05c4274878b2cb6241447f968311c948960f9878b14821cfc3ae95f3171546762b484bca2bb49049ec9520a1e74f148794c738e3623ac3068c72a113181c66049cd8e7e0d9c1dd92fd0ec9209617b919c89eb16b498793d083e7489427a915d0e36422441283d10f5a1cfc3ac82f7070a07cc3448215220e1e94399837b2b2a0d9c4e6901083e745740f983d10e7e17cc17b8cb71a3e28ea912d15d07a21cfc0f990fd0d560bdc63f8d1f145946d63ab92c489eb42248da8689244a07cc8ae83930b0214f42bd83d12246209465a8ca121561e944878cb30e6631ac27a8b7ea36b45741c9857b07a207cc2f98cb6a2bb42241e8873f03e643f434d95dd224617cc92f92651322325c64c8b2b19221a2410a858d22ee0ba41738c8f0c4245748da52ab998615ec65b5265aaca324a92fc3d10e7e07cc87e86ab18f548960f983d10e7e43f4355908598fe15ec6404e4b8d121ea20f9d089104a1a5c0f987150f4907ce84486972a1a07ca1d8c7590412172c92a9437210a4e6c2ff948f0cd6097c3b1922506c64eaa0f9c1f312260ec441d873f05ee1e2c9558e4b267a16b451b43b183e6499432690890d2e244c458883b111620941e8873f05ee1cc495983b124be565496d8d1f2b1e1644a7e8a392bf228b2932c1f30e7e244c458853d0eca0d9c2bd8b7e83e7422434b8a2f03e654345bd41f3922622c442183d10e7e0bdc1b381f2a4bf28cc9328b7ea1134224ac383bd0e2e0f4439f82f7145e43d4519508987a21cfc17b8a3f193a347c65d41f3a9fa0d7c1ae823103e52926342868114911b6e36d849f0bfe4f3a425c6b5109514260a5941a83e7244c45887651222422441d83b924be4c6c18f86f3064207cc284880111c116ce0b894c28acb0bdc3c595dd0b6624542b28912a6270774a7652978d0a573a2b2c8e50aca14021cdd1c32626158447f81cf213a0e6a280c78b0d5a095c32c44f588261a0c38c873f06ce13d43b288f711e222fc4449297063a1402b16c71d29f9207644f881c9a3f05c468f53d18e324f42932c68f07a21cfc17b83670e3a0ee4b16883b11620c7c93294fcac431e34b484d1f8f161c6c2748d1eabe71a5ca86559594062ddcaca8b7e913b1b0c44e55b18d864a720f9c1d703e5567612f86b705ca0b2284ac42b11bd20964129095076e3274ac3c73f2b0d566e92b8118ab0f1c5c3284c4f8c0e23b2412c3c71049227606382ca904b425444e871d16f5085634491a483e7209440d82150b6207ca44ecc4f113a4254ab2c57b1921313e1e3909516f522761db873f07a20bdc379962d1162210c41d931b212a0d9ca7e8321063e1d941af835d046203bc0a3845f0a12075c2a1918f113a225441287f9042a04b43528c4ea7a705c4ab25095a7a60edc38d90950e7e0bdc1e886f309d232ea9e9c3c727a554ae0b8959aa7a71c6c1db83d10e7e0bdc37984f509d22dfa99ec71b0e7e0bdc3c5883b11ca392c2748a32a5b728c47258b7ca58b10fc29852ab96fe2e0c27492aaa55b165c65050958e7e1942725c71b05ee5a32328c2f707a254243ca86512b0d37c612f82ca84ff198433486d884e309c413f8676873754ac1cd4dd78d9e1b34a808760998316bc99e8e048bef18843ab86b1087217da475c5ad082656c22d9c6ad11d50be62d982f90fa920a63489115105200ba4cfc26327a520a620e849e8c9b0e4c5e943b18e3657ca1c5c7c311460e2c3cb439399620ec41c9864d07ca2b2c414858f194520a6658864d231a32041d883930c9a0f942c98aca8c9b32c42748cc90f0e19341c9873f0e361d6441483b7078628d45c0837b06ce0bcc0898e2f133d20a665884e919921e1c32683930e7e0ec438d90ab0b2a32fc56585ad07c22cc4aee8913255a2e0439986e1212a1e9a326c8290c9a0edc66383930e7e0ec438d8cb10f2e165447f8acb039e0f84aee8b308c9b1934414ccc919620ec41c983e51596163c2c996771945193666383930e7e0ec41e5871b105231b48e188ff039e577487e8b310c9a09a49628cb090530ec438d8cb107961644922858d1902330c65186b523a63efc48796210d160b4c36b80ad19822cc42ff882889e705acab64393946a37c41db84f3184e0bdc3c583b10796) (q (ReplayFast.packedGroup 6 0x57de2c88cb2abbb1cd4adbd58f185120de41b8735190520deacd873519664d0c39a87150dfa165441b826923f60ed41db81670f2e23fc45095b6ab9f2b34aad8c6e906f1cd46148739268616542d787350e2a573c27487850f261e5c3248387071220dc4549548ab9f13a43c2890511fe4a84450838f2b6f5524236912f1599566e39a8b32a42b1cec90a88e898230c8c60855998e6a32caacac7351995563e1008bd4ab131cec33e860727c1561e33e95c129ab4f643c953438e6a1ccc6684a2387ca1eda509ca230402284a972c07900ee4b5e31d8780a56718a436f51cf897e45ae2318444a26f104c79850838bfe42b283fc7c30f3141c621a84c09e47044cafb4e4d898a120ca4c4e298e3619f49218976904308ac726400d8ffa20840064e27810202c2067c0e529aa473c0674db5828204ec3a8938e96ef1cac3d149039ff63c7c27c8ff491f30c2c1da4889829e03c4acd483d8fea04621d8d0ad08264ec2191c83d0762339c19193430646290464f883d299e30cc3ac837b16ee2e2c08995991e46059c97243239482327c65e87890e7e1d641918caf0a6e22241bd8b7717160bcc089916b1b6a4bac7134889997a327c1918caf107a0ec467394cf18661cfc18187331112240c1b188f902160d140f592d921561b840b38cd30cf24ed247cc5370e36562c44788f90ec9240e3998303067e0d040f5810b2b16223445f8e2891130ec467394cf2b0e30ca191c83d193e29041d88ce7299e30cc39f83230216044c5c583030e660d141a081eb06c642ac6698889259e561a444c8b9117e23dc9594323993e32f4274883d0e360ec467394cf18661cfc191888925ae44da444cc9f197a13a438d8903256623c4444913692071c6c44388ef09fe41fc2038c790826334c84191e88647327c2748a410f1220f438d83b119ce26b4a678c330e7e1d641bd8b7717160bcc34b95892a724ebc4788839110e0c8c27e84ff03d614f4664856918f2240c20986fd20e2334aac4c9af135a16b42d78db519a6336c091941901f61cc4ac452b3914232f464f907f18f255b40b392d8a0ff1ccc38d92b320fe332296bc83d0762339ca678c3306c62ddc1818733067e07ac96b958798f21a5437052d7911a22fc64f8e29a59e38a289bc4fd09fe14f4664856918f2104c714d0ab19a520f664f871b14820ec467394cf18661e4439f8759076e0f0c1bd8b7717160bcc08992d7107220f44478cbd0f1213a43ea958b1c5216bc2d58db5195e1e7c66d87572b6d434e1088cda9c531cfc3ac837b16ee38a45c543b187622902322c6b5226d0ec638b94cf18661e443ac864519c219f41d882630d321e4cac38907191a45448698cdb0c0e266ca2d938b1679561e38b864519c219f43c98c9f11fe2284482883b299e30ccb3f8b8b2aea059cac18cbca49b09a492643b18c8a338438b8c7923862414458883b120e22fca678c330e7e327cb3f95a71716334c1e08693076155962b985a88c8b533c61986452aca31e434283c12aea1a3413181672abe07ac1048cd3197a4ed464f55658d161914a678c33247a55d4ac386dd05ca5592ac3d4cf186648f4aba86b72acb06dc1f85543aa4e38d4920550d8af23232a7accc90af232f2322cb8b16ee1c5c39f8cbd05e6327c1df878525ae13a441c883b0faa2414322921ca9a70b9414854cf83e6080464f54c38d161b72a60d0890f29521e2398658a8b716d4b3a51338f2244caa0dc7212cb54f3e22c95e2a74309b4aa1536b81b2516a98ec0d929e9149606b8524826b018c09a52cf8e4a4b3a890c74122414c3639091c2a5b71a2cb0a529b8f1a4a6a856c725215949f639293a0a28f0f148a341e180964daa047c1e1011d4896860807d00961302907c719241d47be39194cea29f01cc3204d778c0635da866c82522fa266a739c2f7290e2092736c6f50cd21eca68fc3b9171657cc6734c738cb62402638c6f522692dde1b38b8a96af1d4cb044aeb894a12a49aa847f293644da32ac8a5115623948aa86550731273634586d729821b722ecc211096917563d990cd0f6d0e4e99b85d483c7078c11342019a3e080427384e91941080668f871b0e7e1d6417b82010bb22bac1c985570a7a2734736871b0f162394482965b14052bae2ec82010e361cfc17b878b16ae2414472927d0caa2baa5abd65b0f2e0eec50145d98e7e0bdc1008d1f0eb22d5c1c985570a7a39b42ec4b578402347c39f82f70bb219542d78aeb8c8a39cc57585370b4e39b2575c71b04021e4c47f909d244a347c5bb83bd261a453c41283cb22ae2bac9ab8b5696ef48d453945d98e361e2cb4088e5120a596c3c9867914625a1c51b42018402489468f875905ee17641c985570a7a39b22ecc5af0caa16b47399235147233646658569215632d463883b702e2542a100c71b0e7e0bdc3c588e30faa23c441c941b0eca0d9c96d8b7704022e249e78b8284032ddc96d82f70f161cfc1008c732be61762100cb7725b60bdc38d878b0e7e1f5444392251072506c27d840711c623c43b085ff2c5647bc1008cd0a3df1ccc8f79235199531ce66f8ccd0e664c72100c20119b12dde912878b05ee1c6c39f87d51072506c47188f10ec21d941b384f516ee17fc96d86030726534ca2894c296ef1c6c47585ff18e62e145bb94fd8d6644da639c6030e3623ac2ff8c730d66) (ReplayFast.packedGroup 6 0x1ce438a878709d25a042c886810dfa1be4a7f81672a921eec236864f21fa20dc30686cf0ec60b4c1a490fb179520de652955b106e321a652d12f18c92f865f4955b17c1320ead38c5b9c6a4c3260ccc1906fa316c356838b182a31be1e5923c98b71ccc58285910b1a322c6568bdd06fa1ce41c58733225624544899151116254843218cd8988f44ac5e84c198e6630c41be838b183230d61ed8bc498331ab460ac7392d1e43f2605c1cf22552fc65e68bf10e6a0e2cb47912a97e32fc45954c078d5a59c25f8c37d17e232446108595158a2fd61e0953097e7311c0f98bf297e307cc5e644938d861bec37a93d5087e4ac42a4854d0bfa124c122946f018213025f2c6b5097d1bde37c86f727152dae62d81f3180d2da60f98bdc96a707cc5f84b4d8a7a193258dcb4d16ba243c5b44b058e6632ea580c7c324812bee1ee8bd0955f10ec25f4a0185a6530a39ac733193911e61e9839686fb1cbc39a8ce508f21cbc1be8c890b2232e21bec72f07162804340837d0e2a1be437b86b52716447451e8b39185e0f548d98171197112467f48ee505423f2223cc72f19360e2c500849108f11aae0c2932d04c60a4a248c72f18ea28041be838b0e5e2bec45f92cf03d6104c43b86810f0a16b464486ab08de1a3494b8491155e094c04e94d316712bee45f838b215a17fc50090ed0d021e141be872f0df21ad434694e905a60b9459c8aaf08da2bea557c6ad0b5a2abc8ea4afb8d5a43542628c2f015a0f541554aaf878214046174a9788261a0496595930f2a06440c9956d228a1592420c68d2aea435440ec16708da5522403c2572b991f5e92089051116241c43b84e90826536c2d184fa8e6b31c41be456589d2104c27f45638df61bd429844d788264ec496744938df61bd4aa2852686fb0df43978cb88737135c24980db0da10e3633d8413103a4c321bec37d0e5e0e341cd857b1ae10e6e1be872f071a28041c586810f0e1c5437d85950af616442c68afb1a4e34e46a984e918de49046b789070e82449c8a89681221e0d4c605438d8e5e326c3978bdb14021c5418787330e5e0e2c1be8735071a1bf41cd83dd07b62b4c2b1955b1671158e6178b3918ea44cca7f439b86fa280438a872f248a33721c6c7870b5a0e341cd8d45183213a43a282f70faa22e42c68d5b121e4ac48418d008737158c1cd8d41182a13a43a283d105ee23f41de8a968ac7158c2ca8b00871b16b45828681071a0e6c2b1c595186a2aba1c6c7871a8230546bd84e90e8a0f4417b86a511ca1f5c47e8855114a21042b1838c87371a042d6880717ea54a41e882f70aca0e6c5a9955b19dd201e34f86810b4216b42749241120e23fc45081cf213a16343758807186a2f94aad8b1a960b1e1c2d68d451b0630646bf84e90e8a0bdc30085950faa330458288b916d642b4aad8d008dd70f5428090fd0dd6158c4204c3587a2491239ac37d0e5e1644644437d86fa1cbc644873518231bd484d437d86fa1cbc569872f144b164c65c4a018e5e1ccc671481da21256d2403c9051116241c45f84e90f0a104cad992cf215a13fc27d81d90c22183c0a781f1103a151239ac72f19c919468568e350f290df6397837d19c912d63c285ad2b9a11e6483924086fb06741c585ad0e5e1ccc38a86f5177a426c51187b7246a1ecc1e5869b193633746718b39191230bc66b8bdb0cf61e1412b860105ee1d24a8d821124fe330446588c5096a13a4273814906fa22f44128479077a201a1c5c72f0e6a0e2c667447b8e8a19421c5c38b0e6a32521c5c38b120a22c4608873908f61cd465985910b1a320c65286438e2a1bec918438ba9aa304439c93430e6a1c543218c35144a280453e86ad07aa0e2c87a4643a6861cd438a923d2aea0f2c0b387930c8643f448888a31965535639a934318225774a6a8cb30b2a563c0b387bb2b9d563e37e94ff1599535639a8c112b324f762c88c82a267059c3dd50f188ca092c3204d618cfa4e5a637d2b127aa58d48da4c11982248d423d4c118e6a3042607c6bb27b91eeeab690f126191b5636a867688f757e43dd847b26861cd438a86f90dee24346148c0f261a1e4c637867d199a098ca6e8ccbabee320a607c8ff039e44ac5ea490d8d5a095c1ea83bd121a506a23dcc0f0e6a334a133c6a90e7616bc27487850cfa181cac395890f264c5c7148047041e14fc48389050536454445995cd0cb2222c45885e30d9a11ecade82671bad315e21d853087170e2c87e4c3d8e7643d4891838b87162442607c7bb26861cd438a86fb19961cec3548c0f0d661afc6668c830c0e485c6528c3d2bf614ccac44c3d8cfa10aca6a85e2981f1bd43d94abba4124c323ddc7350f762cca41bc68b22651eee55d88370e6a304437a86c10f752aee39a88372b6e0f8c6694837ab3620dc1e593430e6a2aecac78c3d1856506c1de88ff039e571c6074c3da24624443e18c35a83630a255dc73507c22b342ca8cb2906f566c9a187350e2a1bf441b8abb186a315c8fd83b70f2e23fc0e79123199530d69a187351576303c48887c3283629f2607d1231ac12aee39c93430e6a1c5487a8abb04020e2c4889123181d2aee2ca8735186a48f455d4c35a686164439a87150dfa5654891912712221a14451816729fe30d4aad8c3c906f1cd441b8ccaabf31cd451b558fab1e289241bc735106e))))) (q (q (q (ReplayFast.packedGroup 6 0x4c5c169882090832f648ae8cd4906f18343018cd490630aac37a8a230e660aac309918d1976322c2c98ad48c271bd415591350c261cbc268837c8c2721040f8872f05560df41c587150df232a46418c691942490413388ff194e228435c86128b6316c45ec482187825392268c4d1184507c615586f5226a07c439782ab06fa1bd44108b5917fa446c1008c5090432cdc15586f5223659622d8c201185913461008bce83e31cbc155837d0e6607c459d8217278632b210bcc3104022f720f8c1f106fa1cbc15586f517a22cbc100911b184907c638a838b0cf60df43069241120e22fc2e288b30f0a16b418782170d4211dc98b86cd0cb208cc268883103e1085e15586f506fa1cbc84d838b2482241427487150f6622c43c286c116922c4c9509587069616c20ebc1d7042e4bba3ddc04710411cd612b84b48e5f20dc1c587350d021cbc2d68715184232444248b2b0f7628ba424cc910dea0aac5de8ac50b2620de63d8c110555207e8a58852903b1cf421686a7106d1cbe39782ab0dea44d464c472f8e66327440e837d0d460e2c306872f0e2a490498b890705a622fca9382632aea0f040f5828d11e64bd4a75833c903b2cac15586f522351eee3578477222d1da6346951283e308cc0ecc1d903e114fe29f95d30ed11bde340930b24811bae62d90ac8c9f0ef4520464384022fba309d575103a4402280c1370a5513d663182011835124e0da91e485570aac1be841186462f7a1c7c20117910bfe63382ff06fa2f241008c1c85ff1ccc63b82ab18f2319c1be838b22ae0f941c78c6915822f2409484e70e7a14dc9208907120a22fc44988b105fe145c2ff842b16ad0e3e35c8900813f027c0cb43878c06237a17fd0ad12ee31a217ec3d518690aae1be838b0e660bfc2ca82ab070e0bf465d42ab85fe165439982ab19750e1e17f8595165d0aae1be82ff0b2a2bec5f885890c9a16742cd82ab0e720e1c1c786a5194231fc2498cb4871f43f448887c3261a31aa1c3c2ff0b3a165437b8c7e86a72fac0f98c3a85ff0aac56482ab06fa0e2c39982ff0d5a2aa41ed8c1515a90bfe1558aa906fa2fc42bd864d0b1a164427482ab0e721e1c1c587330e2a2b545508ac3158e49042499681120a23fc56788b1039e180c44142fd8e725a3c60342ab85560df41a981f317a10aae155837d08220d4c0f9859117960df439c8bf10716490448288b105fa1c543c384e92d0207cc321955b05fe0e3c3dd8bc885ff07cc61e8bd685fb0e2c2d6868106fa2fc42749241120e23fc45081cf213a0e1c0f98b1085570df41a981f305560bf417f859117d10e1e35686ea85ff0df41a981f305562fe417ec37d06a607cc2c6859717d50aae1be841106a607cc5f8838b0556031c17e8fbf05fe14dc2c68be30693104c986922924950bfe15584ab06fa10441c5868106a607cc5f8871517c22fe4986963f14210bf61be835303e62fc417e864d0af616045fc42fd85560df42088bf10716556c17e8c69190632a217ed55b0b4212ac1be841106a62fc439c838b061e1c5429b858d05fa32dc97893d085fb1e1c39c82fd09ce0e1c4298907120a23fc45f88b3111622c40e783492a964ef467c42fd89ce5a02155c37d08220d4c5f887390f0e0e2c18787150c9e14dc2c684e705560bf45b0869f27a213d447888ef0f86073c429838721f90bf60f986ad121a095c1ea931514fd0aae1be8bf109ce14dc208838b0d020d4c0f987390f0e16b418787150d6a2134356825707aa43f448a891321da140444988b111ca11b44bb954b05fe0bf425f84c50c2610ac05680c5017e145c15782ab0292207c42490ca909b0df42c6835303e62c5a327c37d08220d4c5f8838b0c9e0f54596464f8c9e2d544868a6e8c9f3054920864f0d5a23fc450954902e227fa41bc60327951046399837d16d20d4e39984111976104460c87330b2216341a98837109a2c6c59f484d8b1a1644399884d2ab6322a426cceb19ea33fc063843f098120de20885910e66322c4268bf106a61044274838b0e6620dc66c484d88221634420c73319590d4e60c8411109a1634399835317ea2d721a9c59117e213a43998c8b10820e2c1be86030e2a23dc1a9826907c20b44106921486a723dc1c5837d0c062fc439c85ad0e661c543b0921511e223bca9c81cf22460d4c58e48f78d4a0e2c1be860317e21ce42d687330e2a1bec37a85330a4e10ac2f188c5118e4544a9c891311ee31dcaad8b1d11071ce4b3d912290830e2c1be860317e21c5437d86f5108121361be8bf10b1a1644274838b0e661c5437d86f5164a310c629955b186e20dc6158603108347dc8ec88b90a66220c84a8526906f1c5437d92b127aa17fc29991d8882330645f8837d0e721e1c1c58715082220dc27485910b1a5a049208905116221046158c1f0c86308a420c37d0716490448288b1120e454445f868117e21ce438a86fb0dea180c89391f711be597c3b0842b06a614cc2938be1161d20de612841197ea30645978591106e2ca45f8859106fa15ec1c5924111fe20dc38a830f0e721e1c2749681120e22fc45989051162073c1a48b3707162fc492088ff11421be435a884086931a0439c869f0c1a320c9d386cf0d9a4f442f995270ec6104411980df0a7e0d2426e884d06d920de1be838b17e2490447f81cf1142241445889071166) (ReplayFast.packedGroup 6 0xd440a48e070446089c16190b3216a08a41228d9d1c2a0cfc71f80d712ce2ed45dd86052321047614a8e210b6e16ec187836502a6381c1118227058642cc85a8077048a367470a8db71c7e17846e88b07023a37a2583c087033e304416e45e181ee356a0a9c2951c420d9c18785b50b760d446e885e11ab601dc0a9820b1b61178618782951c421c042da85b70b7616e437c80f701fe36c46f4940b041638fc03d85e11c76111462181390efe2c1c6b4817318c1356e0dd813a9a8301340278d4099d733ac6ad4c639ade0efc1dc8c629adf2a741dd8a289ab717d45c58ce7077e2902675cd3711ea0a54337870f0b6a197437c833f068207ac59e8cd31ab617fc2fa8ce70d0233aca9382930ed222b41698ce111b61a743674d5b852a1c3c37c83410e02104414a86f90efe057c337870f1ab630cc99983b29ab70e142fa864e9aa737946e683511bcd35169428d4091eb16dc2dd8299044e35141f588f51c11351614c85b711ea16dc2dd8299044e38241f88d45074210442db8cdb052a1c0437c877b0bfe381446287c30b6a334c2fa957519ce29045c5868124393516337870f0b7616e41d9817f02fa26bc4d6802e9a8337441a88e0689eb13d46a44c07980e39e269fc07900f60de269dc16106f201cc9b04d3989564392603cc070b6a16dc66e8d771af934de2db8cda9a4f05848714d019a0239e2652c5b70b76502214acca5052a199432e86d69a0338442f08e5c99ff2554a7f4ca5994a30446704ca5852a39e24e4c3311d9925560be817f221510462088ce491eb33fc59e429584a227244aa837911ea34dc19982948c9f30cc3278ce6852b1be432e87a51c8219bc32e8ce719d60a524f7c2cb07e11946392865091eb272447a8c1904a2255489f8e5f06f20cc43bb8d2693c3128c2b949c99cbe1ddc65287010cca19b438685b7009a012c02889ef098614b44e4914913c132962db85bb04a2088c7088d01194a34de2da8e5f0eee16e4a4d8d2798ee327a652cca51cbe18cc12890db05d22cf2680c5b719ff434c5ef4cf7837a42da67acc33079a2f7a677c2510e0216d42db86f9240237846524ceb935e19bc38789650766193c6194ca58cca197436e46518d02194263bd3751b95316e0d981ca98a73804711831b1b75310e2db85b90a3e111261ac0eb186930f60aa81ca987734fc3018d46977716d42db8bb50c022eea61bc14f067530d60dd81d09837380c718831b1b9530662da85b7182b01d4039863a980f16dc6034c118b6a16dc669860119b5302e2bb8cbc980f301c30686011b01301e2da85b71aea35e25fec6cb1c392fd6686858b1a6d2fc62d381cc97df1df4235915897c711ac31d4b49969233125f0d5e112692da654d8a8f0c062a525b0c54b25812d76331866b0db12d560f8964b25252d263268d3a967f196ca784b2588d252ea58ec6330c6a01f258dc6f50df6260a587ceff096e418a582c7172b112c06a87855e95f71ad4028804b08fa130a57aceb71f2a063479949ff88c612fa4c9c3bf0c25264601f947493070134028853092ff1a648a04913aaaa1a4c30d933729ed23f64c8899300f923de055868d011923ae259932491270144a5748838cea198cb2b484d8e4a23aa2d9c2f50b650aa635482a88dc71ab4371484986f640423d5c697078a098c97387aa908311f4aef44b58e8e12d2418c7491ce520861dc8171249d201e3c58795120e23fcaf48806903b23fc3cc47358dda1b9437486ef11f911e612b84788e6716dc2da863c8e5f302c47f4715a61a38d496746e39b661b8c373908a8dc743f43718db28def0f449f846138cfa1e522fec745279117e63948f228a7f1a0c38f879485530f344128211232a0aa2184c1f1266e087c121833e84db0c2413683b48a5f07c41a283410492498225ac6a721ed1036394811306490e4e1e0957506064a546fc91f4871707c401f803d06850df66889188866f2acc1008aa885ff07c419f833706890bee2fe90f10bf10aae11f953684b31d4c35c8b57072617e20f8c6f507160aac1be81f10e5e0bec39e853704b20bfc920890511624f442c7913515a10bfe12c81f105f61ccc2c78ad484b310342ee838b06fa1cbc0f88537160a0d2412c82ff18fe1a0439e871524861c543b093d10bfe191465b440d8e6632d465d838b0d021c541be81f10e7a1cbc29b860327c10bfe0f8859907160df439781f10a6e1c5440e82fb05561bd49198af485f70e2c1be872f03e20bec15586f5226a0bfc1f285b10c1a38a217fc37d03e21cf4397853705560e2c38a9157106e4f7c92042fb8dea1ccc1be82ab0e5e0bfc0f8853707161c5417d82170d7214ba17fd3e3042d0bee66c881d1915099e615820117ad096617f8cf684ab426c56141f190421cbc1be8733042e0954410861305564efc0f8872f06fa1c542d88259040230ac1338c2484b30df439788210c260aac9df85b104aa07c438a8bd704ce2f4212ac8210556184c9df81f10e5e0df41c587330e2a16c433d86a3042e320c41882ff05aa243c12a8bc517a21cd45e542558f0a1a8c306867b0e7e08044c1897f184a307c2749241096a1bdcb408907120a095412c840d05f622cc44588b10f7a14fc6eb48318cf618343678b0111b12086418871507160df49208907117e0aac30993bf03e21bd43d992350d3620dca9381eb1082)) (q (ReplayFast.packedGroup 6 0xf5435682570f5e22e400c806d0646088472b80310e8224b44da90ad139d00c649283d50d5a095c98f87af117200c4b19931b122a1b9c17a915112a624644ad895f08ea11c42e285e5041e205272ec92504ae0f543c6868927d617d470083b70d5a00ec020827313821ad496d86771cae11b498f4e598e82268a72bc01900da0c8c11089251cae0bd498d8741125a1a0c4da4e5792a61a0c4ad4e538d124a92724c32300d201b41e382ef2af938ee39092449c330c8c034803b007e01b434c82631bf30bbc14846e387aa1b8a4f4d42704c62602371c2570dc51f163e289e293331a1c4cc47c58f8a25ba4ccc03f00824c3a492c323127d1f163e28924925b010472a884513d124963a28721064624fc4cc895107b60bcc87a47c58f8a07c43a28721064600f401f893f13020f6cb19909312220edcb1747c585ee0f443a2872121ea266237bc2f31c311b3e496811312bd179e492811312a50c8e6fc86cf1c76179c8cc825f13c60c8c4b789a5130226ac37b87c51c9137e671d83c71bf13926724803b007e184c98683b727fa262a724c7250e42268470089aa92c31a04390963e925f2584089892e9c7f1a245bb4e3b92a21b3c1918e3f134238ec4c5869900760104251847d131a16444cc4e3f807e01047084e3b93c600f402084131246044c7984e378e9e187c3bc497b80d601b41c045d78d0e175a367d199134a097c191897b134e1c5c01d803f00821a7c33e8e370522509c16983b70c26241c45986cf0bfe18342eb89a09c6f278c4bd89a70d321a4c4d08c83131525ee4d383230e7226ac3c3806b00d201b40378e3712a223f44bd899912461d744c04e3793560f1c99e4e359c022682718c2cd21d60b1a711c95b0c1a2582710c04523d938662d6917e9c2b1a1483f49898cfa1e62191c32323c226b249ac989126a00f400b801502e206247894e118e5a494a706c6990521132606384c905a10c8e4d3832313c62604100896e93c701ac034806d00de23f2191d13b064525ee1e28df8864725ec19189f09387020406a8cff1c4d27064e189e30b0a2702704c72523b1270e2bd859113852aee55d89769c0f2d34ac44e038cfa449a700c731273537e612f8697284d00462e08011279d37de12284650be218ea6f6c17d061653fa6f4c0330086462a6f3c2a105b13796875929d043d378659e8dd987ae2c826ebd09b246a111a6eac0d92961374697581f128d537363c68791079136ee3a48cc09b6f1a0c9f94da3896e12cc8274b998b4e074a5cbcdb718ee2e642c68b969b37368c6cd80d91c31318601d85bb0b7231826d9c6d7268d36c61fa842e8427084c0954ca588a644f24d4c0e513512ee66528bb89b3b094489f4d8788b613748b38542977301240238e0c976f16dca168bb9023a18345db4d8381ea14226adce532a2a1c04332866d0e1a16d44ae8527097e39747328e6f095a356a6c0c5bb0b72012c044802f0e1a1c3c0dc81b502112ee62db8bb9285935fe04082dc9af712ac2c28adc93b734044ed4d798cca19b42624d7789ce13fa6bac6c70c7535c607394589adf039c0b181ca97fb39e45fe8e649ad3018c0e94d5b8a1631f26a9d08f11c131568c38c549a8b3514285850f1ba9351672c85151bb135060aa92ba9a6f12cc25b8e5699ff4c8c050417ba7d205ea296c7010e1a0134028852c99d703d40964c6180964a2a608c2a305b9301e0dc948297df1f6ca124bbb8a862d342a24b07836e07324d7c683276526a615d913892d3039c4aac1612b4523d607190c48c0b0584715438b8e1e1be413d83412631070e1e88b20823b180ca1040c3823a030c1e5838b167a199433781c287172f7c06183cb0cde1c3c1e683d915ae30cc4d789ad12aa0ed20e1c1c30591030e0618bde852b06f40e540c391ea2cf406181c385ca0a542da85b7038618dc60341c38e0216d42db86f917de1dea0a9cbbb009e199433783e122c22eea061c6050cca19bc06182cb023b054c58340c3823a1814675870f052a26a41c58b8b018630cc4b48c1107da19bc33291bd0386318465e8171148133ae4d4811d07822e2a5ddc70f19fd25a62ff8bba87170e2c4b440c3852a1c3c37c80c3068507060719458818719bc33291bd0e1a1c3c2db85bb0b7242d419c82cb05920fb406181c303824bda5ddc2950e02199432e86f90ef61b6460349a9861e17d408e860513522eec6758ad71482314e0b58cbc977726a40b3830f0bea0474337870f076a0f224d4c30f0cde199430291bd0bea047414a85b7135233ac16482cd1bda42d45dd8c5299d70f841e449a9861e19bc3328605237a0a542db85bb1352428c63082cb296a088a630cbbb1bda0b0c6a94bbb807a16ec2dc809101f200ba4d4c30f0c0a17d408e86650cde16dc4d490b528160b241e483a1177637da4d4c30f0bea047414a8c531352310e1d083c893f3579cacb89f89823199433782c902a639225ddc5ff160f0a5438086f90ef61042302c8f5167917860b185a721c516ae32e86f90f45054e2db85bb048a088a08ec8f51a6e33ac71b85f51b0e1d242d585b5023a054c6738cd3197a290434091ef09d2327a0a9c29517161c3c33783b31c4235042db86f907160cfc1a08955216a351208ec2950e1e1be40a98dd1023a0d040dd9284823b04745c54153823a0a54710870f0b6a16dc2dd86f9008a) (q (ReplayFast.packedGroup 6 0xd742ff957a86e30dc4320d4810261179e15182a11fa5175e76c8ed1053e3bb2292c0270056062227bd2ef22be149225cc69904ca029c14844a7802a1c1438889832cfa00ba245cafd155a0f4455c447182ae36d40f88378885b230c97f81f11b690c8e0df9204855b00dc969429d829604b2036c85922aa22a448585670c921e62035c697051a0a4c0ef820a80d3005403e8187049e1dea02fc6870c5253da020c14f0a1e06b45dd89bf11c100fe1ff9498807b00540268e1280630d3ca19401b8e4247ccaa440178c421b5a00ac017002a0c8c49f8981007a25ec00d80310646010402f89ad127e25bc17b83cd007e0d8c8a99235134500fe0208323127e005401ec96f085a006c01e803f067a0edc40f882480bf00c44d6950f1349010600b898080771c5c98b401b802a010492a89a0803320948a5907c802f00540f8803d007e0f048494015802a262c191806900da017c17780171c3201aa00ac03b131a2494156842d0cfe25443c287230f26133433f86af08de01a401d801b002a0c8c066801900da241c47f887b11661b4436685ff053a12e46d0842b2cd62d5c14d82211d9d0a76266867f06460064036829d054259ac10f8e0e86ff19d4251406f8e465a1201dc031135a00ec85389a6807710b4156847100de0b4c33e89510e3a00ec01f828d06fe0edc34987951342241430688b12c5a25ba238c2ad12a2005c19189ab127e26044b7867d062f0f3495442ad80be2692037c05f134a429c21689510646269c49f867d0e460c8c00c806d0d46087c4b783670e7e54fc9e389a30bfe5632035c3c92af9017e4a88031135a01b4035805f07060c8c034801900de10b43c28723127e269c18b85ff055a26844cc88fd0442268c4b7873b007a01041798367198208447e084f71e350ab615689a686ff00ec01f882a855b0c5c2ff82ad12de214c904962c862f11c44d0848b06460064036831706fe268a18bc323127e006403685dd04420c5a245c323127e006403687530442268c18bc96f06ce0c5a238c03f0082175a216c01713550dfe10f917280bf005c346805e862f08447cf4017802e0c5c1bf8017007a00fc216833d12a110b600b806b00da4cf41c1437f802e01ac01f806d061e10b4238848b1f5a0c6c1bf9008891710b4187806b00da1f12238c42d061e005c035803d00da1f14793442d802e0c5e39592b4855b0c5c3d74017878e005a152c6970f45005e00b801b1c020c8c00c806d00de087c15287532b1a44d432042a5878a01b400b83b700363804037863d054a1a2435986d905a60c8c49f89a3130225bc154c25705510a961e28017076e0c8c15289a7127e268c4c090cd12dd0a964c38cdd12f208044e8401780361d34395806d00d60de43be8fcd002e380403782a5160218ea152d235003700c44d64017854a534471a80170d1210b42f382ad22ee4fac00d42ad9c6a0a94a688031085a26ec4f382ad0e4a17fc85688c1111e57cc5f08564803700c41918069002a006c020806f019a271c2218da31de612b4778442d854a543c00b42ad854a005c018950f13ad005e71a82a529a23804018801b00da01bc00b89d7136227443a6909b246a26f44e784430c7613343008b6120c210b44e540178062005c4f382a51c924fb45f08934802f0a947008017003601b4037874d246a18ec5b084f10e9a458c395878d0f66196c33287a50e260c9c85742a59c6a3804191806b00d201b403782a5129a1f4c1568641091611c44a0448b86460ab44a589471286183433d803d0082170c1d88413031a3cba156c3230062253c4a38719055a4efc4a08943128a44d427485370ea647643018948854b3804018806d00de0a944f889e509161a249df89df226a1d4c31e91770b162712245c2a5126600f402089d31c92258c0898471226e26e2238c697064601a401d803f00da15a44418df8854b278c01889ad2be63804036806f08e20a9434486b3226a1d4c31e86d6854b104c341832300d200f401d801500320104036806f0c82129c8c680cd246a088449190ad1e5e39447588ef520aa3f5c45c892f0d9e122c15294c89247183430189ec894f01b40378641082601ac01e80410aba129c306892f12462772253c413232511c6700806b00da01bc4968641094e15742388e2312a6255c2b49018894f1d543d9898b0cd2196c01d80410ad2129a238c06d00de38044968641007a11c44ee89291366183408985691e7111c6037806b0aba01b4700892d0c8200ec020853708e21a5413585691cda129a238c03d136e11c43068f34925b0ab44c549238a6e3cb22f3c0311376104c4eb42ad8ad20ab2238c5e7136100c6492803108e20c8c034806d05de1ab401d803f0d2e55f48888291076e260412993cd12dd24660c68f80902b07c484947c5862e0dfc3d74317807a00fc18b83191e311ebe01e803f1f520c7479245e585ea4c6a018c7c5006226ac34489e9124a00c43e285e51356394c4a889a705ea1ce498d83b91245179601887c51356171634484758e561e92018c7c5006226aa238c7c5135500c61e38031078a0edc4c08951124a0bd498d8739134d00c61e289810d124fac1e38e01076e249435683d504ae00c4a688e57263e396498d82f512a611cc4ac40318d124fac1e38e01076e00ec01f80411cba0a445ae85ff00624b6c4e04031924a) (ReplayFast.packedGroup 6 0x17ae2c68ac88847126c996427183ba17ac02784690b9e09c44e884229c93058c2ac4a0597b20d9c66e49fd940a296c4fe8a0f0e5236ea50cc74b1431389e0128e2683cb07941114d5f879a286255ec17115792afe4fc8abe94e329c42c68a7a97f71d143a0874317f5355652d89fd1062283a54bd52f152d2ba6072807c95cf2b9c5748afd1aaa163c6af44c388fa1aec2614e35a7ee0714071807c9c4f008c1864e23809e091403e4dbb85e636ea6a5c2f509d205c4a0884fc976b1d3c3be4af38e4a1ca45da4ae995d2352c5794ae98b2a2ba2542c9f50b2a167452b4a558b1a164452a4a5989aa132c52e4a47950a291c2668a5895e30f6c4fd448b89160f5c5784e198e0a0eb2709c50f129538067c08f95181b1b2c7ce4af19c023032573cae70b12160c2be8d5095cf2b9c57c857715e12b9e2c0857b15cd383e0d78f409c030f3c62f4df98ea237e24c3ceff130e3ada6fcd6250ef1344685881e898ab13a4852437d9a2231541be8d5e925307c418183c3298d23f647e89292749379e39183bb08f517961dc85e49bb33cec97590729bab1c84b344dd180e20de2283c73d118e22c495085e30a0e1d8269ec30b02fa0eba39fc3670e7e1d925d9c4e908e6104c9678b9d1182168c43c848e973b104c8eb92ce96cf092c1288342964f19fc26a925e906703041718df0905f2e745d987291a7902c6352869f16cd002606b8833105e20643f188d5001202c2586c24d04920a3201ec241007a42c421c94fa937f0cfc182821e9297052c2a289bf0539170e06e949c85fb0bf459743b1837214a217ecb2b07622cc42bd82fd16790ec62de83b1164e2cac274860d0b5a1e248ce8b0d12962c421d8cb33165618342e190ad076223044478565031a27ea17ec5770afa15e45968aa1165252241f28b1104022c820e1c2fd03862c42046c6610cd2125c04694908fc3523424687e09b6316d4396871284271a4ca7b400d845a00343f380b1000e00241094da3830e567a6d0c3e524c53606123833e929f1d3c30d872d0ef51bc6378839489fb221c41c87290226253c9d684fc931716b418e83132aba171a064c98b12ba03226bdd5ad2b051d8e32d87b285ab1a8c4838905116649e445886cd05aa0b5c3b1876108b6347e0a894469a2711cc9f291c2900f19f44034cf7a11e51ea2f7c5ef216933be84384c299831e24a43440588fe1012607c033006e00e401a8f171d0a126c78a4bf38e9a1df25f0c6290b952eee124837897470f9445a4b5d8d1a46c4556917696af071c0e4807c96ab18a425d4479877a11e258ec03700721c9c2e3442d834205241a7812b2902432a0abc157037610b20a9c225044e01ec0168442802b00540a94b01802a33ba575c0151b012ab600a8b1c912700544494a97802a4892425c015109520a600a8828887b005421e49f1802a53624f6c01529bd061e00a818693d3005484c49e7802a4a424f2c01525f5278e00a91c693bf00548e449dd802a4712201c015080525f600a897c93af00548bc48dd802a23724e9c0152251274600a9114939f005488549cb802a433a40ac015218100be00a802e80fb005403e4373aa2e06dc1b980e301d6272c3a6874f138e0fb41f883ab0742205485a82ca939706dc4e583a1226a0fb24e5c37301ce06dc4e5876907e1272e0db89c70f650dcea8781b706e60fb44aa898086e707c40db90c5074207340e5855523361df216fc14906e60b7a4e3c6b32be1121e04c8486929758b44a588ee938b1e3cb2949c18a9616a2110c6c10d7208824ded4390f4904ae0a4812a93771c9454b47d78e4a1f5a020c45b008107460b081d0802308dc00849b986062d523ddc0370f750df62d0837c936f19345f949b5877a347a4abc71f12ad0aae0f882aa90f7012443d49b38e121b3a4d8c791249926b60218dd487bf0f7c6ec49ab81c633da4c9c723132508ae38d928683af08ac0eb49a788fa24722b2c7250ac90ec634183b089af1a0c26b49a58e2e561a418c3cd1061253e394894e91471c8445149a38d064ed24d0c44d1b61266611594b2931b1d34511498b8ad2555a4c3c0d51c4d26060f8925c92f707c4923433f83e20cfa1a2c1f106890d060f8834092f306d49fc46db8d161b6a4b7c78b2a59258e0f8920e85831b0c160495f8f0a47ba4adc73b21e525663458aea92af1e14b404953923e43424a8c757181d253e17a968a929b1c8ca88475d8f121d724a5c71d275d25263c495b2928f013ca1a49458cfe56d24a1c01508d6093c8bc43fd87fa526a4a0c1f1289110be0d6814701de14542178d128083168c020493f8b0e323249ac5890b0a2b0a499c72f238524be39492e288f305a423c492d9ee2067c7814835845a20d46f340c9a3c613040649354925319148e9868b08fa1ad42dc85b71ab6526420384c325b64fec1729428924b533c56949238566033a47ec0150c8a474c12786b508fa3efc25f94d701ca119486086f90e1a1c04399855122e214aa1a1c1f1068507465d181d09187188c8774883895635ec56e857915f121ee22982ac885f1fa443780b3001610ba421c24906664fbc9b4482b80e601eca73481f806603543e047d380ea01cc31f47c5802a1c0c3bc94cd04a248e23d7c0c70d860f8490846d98b2e167457346cf82be3742357caa91566080456246879162210c39f83672c5a)))) (q (q (ReplayFast.packedGroup 6 0x6dc0b18e2aa2c74a348f291df0cca19ac32d92350e9a1e3c363916308d61dc408391f30f4a0e84148824b0c7607fc18681071b6254ecad05163a3be19ac32d874d23e61cac3d2916302ca4d3a8f9d28d23ca477c335865b18860a4a77ec4b71df947be2d3917ea3db069c77f44cd899a28b28f2c5470b4e429c8ec9160a33315542a99198a3b33e6c79d818d1d753f6e7b58fdb06a2408a82bc9ed068939ee06e80df01b239ea34ac6cb20ad129625486952436129423f8424a3af1b2c78251d5828e05347aa51c98ade45fa17ec4a926de1a6417e829108fe4cc48bf51c7831a063c75551c58d320a4a8e1cf731e921b2c7b551bd8d9641328d9c69904c20a42006cff91fb6408c7b58eff01ae052400651b186b20d4480851a79ec23d1c1a68f54a33f15ac8bf519ba1a641ba8ccc06900ca0bba8cac72b0f4d464e77f8f95033e3daa496c92d1f3546467cd81911d75462e07480689d7b3a7475e86cb1d6d462638281089e7b3c7c79e86cb1e65461e0f883310ef545fe8368ffd0d9641da7dcce750d9d3e8636385b70b6a2f8c5fe48cd81ca01a22f3cf151455134e26988cc8baf179c2eb8fb91fe13d8ea8e8fa10306274c7b1514ba2964e8a8bccb7516f62db41008b86a2670524899437f8cc60dfa8b9c2cd00a60dfa04dc481013545c685a81e506853d9e0228f66a2db1974336849ea2c328cc516858b146109bea008d3d04dd3ee61538fb8842f085c64e515f8f1e041cb0883e5030545664f6834084cf099c64b51538e7a1cec6535149a68a13128a2d401005d44de1a0833d0e1e09da899c3510019253650d89fb1406253451f51298d820bbc523511b88ce538a887c07b221d445e1828342a22b01d4038855ca22311ac31f910f80ee1572885d347259a1572110c1dd0441442614191a6a20327cc87bcab3077a2b5287ac69327fd2ba61278ae89bc728f46f18a028bcf179c2eb50f3959e18045664b93972643261dc83bf18612e4e5c983bd16e92ebe19c829084eb09d41428676951353140554a598cc249ba523c65b2cc9290e3638a88899f1b1c5238a59099e290a544ca8921912cce231844685fb1a64252428985fa2cca13bc28904ed208e3308822975730ac3008c28840f1b1c103860d175d232e6178cd717b62ce41e688ca974b19f49eb90f297272e4c5d5858b174943ce39186129d1700d401c80331d15434e869942f199d43c611482251e7143be300860d18253dbe2608463219d3d8e04884c49e873d8c7b785c11e853f0e1a783591f85436e2dc919ea1a71834a0b4ec1808a3b02868c63f0c6e092caff50cf8d7e405e26284838982120c222481f896e405a05ac81f0fc602d2760c04700863b02866c04f048201f2860c14d029e409285bc0dd01aa3bfa08dc035023541a63fa87df29392ba60258ae886df0d441b74453a0d241bc2299062a0d3117422790689daf035406e8ed6a15f3b6c9928e9ca14b091c126833ca13f3b6ca278ff6a133274c84f509595660f4456b5093848e09341a1509195a61834566496f8e9625ba847c65f0ce21292845cf551f0a067c771508380a2118403e44d981ea068ca0e44d389a613646364cff99fe51ea83fc0ef025d32960248ca4837f06fc2ad507d81ea10b2830c3f9005d41560e18b3ca09f1a2c8a050198d261cb48484fe58b0215dc5414fe3891252727ebc8e125ba4ce27e6c1631f93038c0e94fc58f1a16848b64fc18e121bfc0aa81630a553eee2bc858519793ede3c6856e9f4f12bca27938713411eee0a887ba9f47168c8394f9f9f3e3f8c1198fa69f3f08d411c8fa282af06ec85f81569e733ce47cf823b045a3f127cfcf391f6e08c47f24f39845e08f411c8fba9e5f3f1c1168fe6898f14449c184c708613cb615b8f1b8482087a018c147069e00c4a40836c84df09bc0174f179a0e2f9c685899b16810a6e14d9572801b0a84006442f896e10ba3f0ca1b13e605cc5194547a14246a2007c1bd25bd001e2a384f9000e003c3f048bb889e12b4217405f8e9a1cac02f88bb0f66071c32d87a30b4e1df43bc95f3133922ee02f94d10e9a1cac3c68f2f0b4e44d48ef92350efa1de432d866502c243143d2807528ca305438992371176176a78ad06d1d76123482d405f8e9a1cac78d8f1702c21d3402f87b30cb619a478a81d280bf073478b8f2d1e2e05840e980e70e9a1cac3bc9235226a11a402f92009e6b12cc2568efa9e5b429c3a68bbd02c23cb439584671c92587c8d491df246a26ac0dd807300c2039c32d866b0cd243941bc92670f4a026c2988327065e07a44f14f178e9a1cac3be920b1e2e39248d480eb01ce4efc395874d0ef6477c91a865b0cd630542e782909e5f1cac3a68f1a9e5b1d34791d35b03993c5e395874d1e2e3c6e3b187a29e3308d411c8fa49e2f1cac3a6877d23be196c33491a91e2b49a42b6491992323a7202fd0ab0d1e1d34395805f0b9e458ca1f832f1f99017e3a681cd177a1a3c02f934d23be19ac1484ef5846649ca529c20114a53bce12788149de315ec5374ed98d121e92768c21113493b3e50583cd13f53ac631b846521ca4ffa742ca3d1cf308045174e738e524b22736c9d1220117f684e81cf05ee0f442fe432b83e20caa72fc6bd2535397622f823d0ebe226a72cc0f508b6360c5a6894a9caf08f401a814d2691394e5638e5195ae) (ReplayFast.packedGroup 6 0x415428c89e32512077441150558ea24e4c298839d0be2430c1f54fb588b20bf40b19507039a074c071934b0f1a1ddc4a7851b0a3e04e40dd93931f6a4ee4016830c9f9b3cac757818d1f19246648c8f1e861b4864af9830c9f6b4dfc8b992209caf395c0d2cfb5034206947624fb59d9606ac7a04e579dde3d840cf8f8c99eb496c8a3818495bb0944a4f4aab838633d482a432b8f1a4864195946c936f1d442b789b70f42128a34ac18d1c0111662b782d885fb519c16c856d2696116428f8fcd161e12243a88aab1e7a154475e86951ffe0bf4558c19d03990bf676d851f1fee387c8f98b0f215e51ec48c87e70366395c17e8fe68d2b2b7434a819d034e44947004695a8f6442c3f24459a3860b647e6875115563cf42a8854f0a06116403091a888b3051c022803508b23fe47ff8edb0966376422e81ad11c21ffc3f4913d28f608a4a2b8ebc88b3051c0228489006a2b7406b81ad1562238475e87ff08b21a548374adda3ae3bfa558c1ad22211a5624d905d296208cc1438fb488b308ec3658ca5227a418c22c86950936523a555d18725d52a1e58b857b163d29ee555858515611936662864d1925129625284a8926b24d4543859514f524d62be85891505220e4418add126a2b823d3d2670f4d3ede2d38fb6a4231e24afa520f8132062248ec6b51239482634493eaa3df19f496246d98b221b628f6c14727012a460738a90a0ff051c83f408d8ce202328e7c47f2cc130d635a91e293671c0c4d94b6182aa30d2318c75116c108163188204844308fc1104835808e20d2444c03511110e6e33f839a9c0f1c6c70351bda37a411217ec77505f90b6616c81cc927f2b7449a893ea33f27cc82fc595146537862bc8ac887bf37841ef83d318650bf62a88db485b30b640b282fd05b21ddc8bf4fb9895633da267ccc91902164465842d9a696133c16c815f20be467ca8387511cee3ee27b3c0491ecd417e16c85ab0f1a057c367875105f9133e16c815f0952119c48f855f0ea2417c97542d985b2058c17ed50722fd0b6616c82fd017e15440e942fd85b212ac0ce85030982147c67b42d985b20bf426751c98e5a18c43bd44cfa0da47642675199946a28cc2bd8a40a327130428f81c496930a44411866b098926de9dc895d09da14c216cc1b505b1134e15180b685b31b1c26982d924364b1c8bf47eb998a26dc5a442d989a6058ca8391c8816f035c05b87eb05b133de75d8f3b1e063dc467b88e089a706cc2a887592882067428181b703a64d2c06984d31ee23cec7818ebb09124442857d367215d45862f88152a22b13046bc91a09f77118c2214b639f763d125a2cb630b0a15ec5a24b6396c615e45a7511191c21fec885c7db2c4d436e5208a2d0b0a28d27a2d08519191a5682e86951fe90d361a7834d1e8910b679d90291ffa3dc48258f9b1f6603c418d842ca0d30374834505f86721b3c7f2c65f0ce60a42252d21b08ce1294b0244d38006412c79d906d20523ff47b8834f006a08e42694a559ef2295452b859714dd3de653c8a830b16298a065c0cb285651e423e96209dfb16e42db866d0cca473a778c97f28f13b265208a3319df163451842e185c60b8403e4a7194e22a1c7f28a7894e329c47f28ef08f4f4cdc1138305067d130e26187a684271214a5e4205840a084a3d3c47d26aa33bc25444539d920a847bc42ef88a61e9c3638efd05de057c88a4efda6ae442a548ca9126f11e9e22986c723dd1d8e3d387a90dea1d8a31dcefd20bd114e8ef82ef0cca1d343c786ce85df0bbc31d845302b2039c5cc4fdba3da3e52229c2ef08a606ec93544539fb6114c17781590f725464aac445385de056431d878f0e9a429c8ef813f0cb61994080938f16ee07c43ba926b131a13dc2294fdb85de18ec0738159152204fa79acb0f15850bbe31d80e702c60bbc0e54b0f9e6a2c3a5c9d193001913de1e484f1850e0d0a229d161172640ea1fec1ff0bb50bbe31d920b0c76039c9ab92350d8e0ff4887911105de45fa1fec63b2412039c9ab92350a661b1c3a690a71666151c1fe919905de093c0f8845287fb48d4278863b251a429c8ef9559166606dc1f2874d241206743c7917f02c6039c2338e230ee21ddc0068f35131e515c125863107fa4ee427b90da9c4f036445d4dd981b2037c76d400d9fb60032278c63b24164d5c91a86c709e24444885917e89e3477c94681b70cca0f9431d920901ce4d5c91a878f1b8602ac9a58027004a008c4be822709e2376412793930496389c27bc30f09ee3ff26ecd2350c76039c6e19209269625f48538b330a6645fc14090a508a737648368f031ee2419c22980d9085d482e2d3934aa4134d5c0de94711aad13de7ef8f9b1e063dc427b8fb2a40b2c141335115a22a072a8f9c0db01ba3fe231dc63b23e6481276bc0db1dad481631d8163240a48d436381cb1c561f4c8bf52058d8e4d5c31d910b23df48d488891ef0aad48060de8f6ea3e7169c2ab42a5854a0f228b1c3e5144644a63dc8705256d18ee8ef916323e618ec1ba865b0cd61b1c14980eb225118ee8f9916303e20cf4363874d0ef648d4235824b041218ea8f9d16303e24784946874d0d8e47cc9a392cd0ab20f041f481c9233147ce8b191df0cd6196c3a692350d8e151c2a981f105220cbc10182090c761dea8f2c4730035458e94691e522c6)) (q (ReplayFast.packedGroup 6 0x27568c98caf195a27546a685911a2d27564ea8c4d0b2230e24eac9d50b2234b45fc83d11c7527561de8be91a1e0f443a2817113a9475e47f85fd179d2d4e5a98d30a327464c646858b197947062c68cbaa37b322c2c58cbaa32b307c2c58c24a32716342cb8c7e93ab19f434f90ff245e244437389d4a30f1c843918b7a90a31a1442851858cfa1c5ca60517d91fe2284482878509d654aa658c1132cdd3206640864c91af235cab94c81a30a429c6404ca3a5b6421c61a468785e61a1a378c6f12b51141ea87864c869756ec1a585069903328c658858b190145ce382877ca29f34fc3c0514d8b5e257a840c0d92102137a899d0390a1e3d625e9c82517a512d68be84b48cab1e2c32a511b89d64f4a88ac2a52329442e8a8928e870f1d0c4298907120a45444588603070e142c3b051058f0a1c84273927528351cd639a9206a1a71adc1729532a15f031c36182e1253942361e4830503fa0d0a05ad38b07d5010e02180b4a10b035c899506f8cc219a436b50638cce19c4262505d83e20d0482ac7050ef5414637d87030ef5413e7f98f611dde40448998fd491a3014c4684031847a00c2803d1bd1fe51a5679e86951d793ed68258f7120523ff483e8f9a9e8b1a5c9824f33845e08e47de4ccd88ca512c7114837a1a6333441b8cdc9d1300d40198e889c7f08e411d900687072c34146833307053856316862b00f9258e70a896329e5385635a84c529e6187c2414cff87be070c56b4c5f88d2388a5e3cfc526f91dce3b9876d0e2504560a7811482570d3c0954ab9810233fa4b1c46509811896306896289871c7c92244378c4a1d3c21b922c87fb1a4c1fe448b8916317c55c83dd178d128625084c29bfb10a4213807b288936168398f710a22419a6aec075229d30066998c01040235726bfc7210e3e1c8c5cd4d7b8cc60b2a29ecd7b191e14f465544d1995613446474d7b8a7614d464d4d7387a2282a1c8c39111c926de1bb89b69ad72c849ce8b3a9acf08ec89e42ff83fa0bfa6a9c6610cd21b722d8c5b119b9302660494cf18b92e1666e8bd906ce2e12492caa9124a2aca639ca1b147a07cc5054be1882230945e881f3197116c62d88c9896f33b141508f4696d7113c22a9050930f359c5b58d6a84330864165491f97960d9c5bc44f589ea36122d5c68b17c111ee3a8847b0e1a260c6a9847b0b56354c2a7847b123e1994336865d0df215443a8856d130e35cc639498788f619944808987018535ce9fd80689aa711ec2b78e749a53012c02884c0997f1accb0b4c95a0ce4e647ef4b4982e235ea23dd3f508f50ba617382e900f9161e17582ed00f911ee23d950f0b0e07946614af987ca587a4a7ccb70af2321a2c3c47b03ca543c65b8579231a321a23dc94f08f6161c57c8afd997e32c257cc94f08f6161c426c57b1aa5161e64f83b7109a1a2471f856d23a6332457e8af90b0e325257ec57d0af22b82426ccbd0a6613a44268d7315fa1c842c98d2923a62d22426c57d09d214cc5848721254e241444584fb0af221326a9c595159532fe2c48ac8992b4694692484d880e2b8472a91d315fe1f5c56d447b909a11ec9324c6d9c2a244223dc47b078a213423d894f192a32fc6a98bd3190231b466390fb0e4224cc5984d53929e11ec4268c95197e421487d8d530e4215ec6358bd112662cba6a9c57b197532fe8e99084992b12ac4268585099d213664f894f29ea213471f8c950ad921368dc94f508f6253c299868d0782323435a914d23a6435488d8e5517be32f45c58c7919b6334c17984e90e92213264ad1d3191931ce34486dc923b247433091a497c34dfc36e4b4999fa1a143ca8905111613ec20384131caa35b24dbc37500f911ee4a7847b18e626dc71f856d1962474c5a449b7929e11ec71f856d23a62d8a36dc3d1179511ee639894f076e0f245f086db193a308464a871f08f62f324b0c43b18691b6e4a783c917c20edc2b789b7198e28d46588c27197e1c840b8868110a62584267801b120e31b435a846d117e1b6a4dbc9b718e7253c2998c731c7e332465e856d23a65432639c3b70792339c5f08cd310a624144458c9f19ce1c846648a410ade32f427489610af213ec63c8c8d080e413a5a4c591190126de1db857b19763094390847b17a1261e0f292aa929f079495581e519c123361518d7e830300940c046c598e61e8a2e7cdfd1991120602588cc88b310ec01741e583ca116417191a888b34d7c0f2432b8cfa1b8a186c67d220a2622158c2b1057a19da0f2c1e50bea116217ecb45168d0b66846829f05463b4a0f2c2d903ca15b20f3cf33130e354c7b541e583ca0bf40b195070ea21dc416c81d31f6e041c0e681b72c3e038c0f38713222a14645878f4483cf0e940c48525241e079a0ffc1af03623b120f3c69909724cc493441e5839a0b642b682d905fa058ca83856f03a6038c0ff91930ee212043638c1500e6017c3d0878d0ea211ac71a851b02724e4c0f2832b058e176c36284950cee079c18641ff85b215bc17e81632a0e120436381d3182a038c030934b0f421d440dd85cf03fe14c22e7c0e308d6173c934847d2381173e87285cf169107fea5f89e303fe46ca240c2d90ada0bf40b19507039a189c2358fb51c6a3ed422c82fd02c6541c16c81d301c601849a5805f0f1a189c3bb894f08d61b1c4db86690902) (q (ReplayFast.packedGroup 6 0xbd408984c918f215a4a6884b519c9132627581712b4a13243a58bde8bb3327c241c5d9190200641a98477090657cc37187390eba2df2371c4e902e232ac5be872b29a20ee46a58c690e6e1324ad245e5a99e2f322ecc5d9191d120e2c68477abe611da144c289167111de6508c910906139c23b4483997a145c2f29621018e169c0368483098211948a745e58e862dfc2f28b2e88ef32e4a67873d18122dcc1dc82f50e3a1bbc379435386a611dc6124627987e162c6284477983e162c611435380320d4c9ab86270dc611dc372817109d2572445591550dce16c43449135116a1bd439b83cb0f4a13241db8b4924da095caf98b0a8dcf5724455915502e2543c94691df0796196c23a83b7169249b412b8b188dcb32dca8786e917a11b8e3138c7b0dc6543c6434627a46a4d5c02f86270dca1b9c0b895c9115645543948201117a2ce2394d5c9114e45445ed91530eba57cc5eb8c4f16e11b9e37386e9840232e2373cc051806485c5fc46e5992205c45e68c970dca57ac2c58b508dcb162c698462780be48d49ab86270dc72f2c1008c888cab08045f54627968234146858be7237a341a1a9c019190257cc1a9460d8b222f8223bc477191d13261dc82f50e52195225ac5372cde37149758e6888ef162c6484437877213a425a435386a610dc6008bc117ea13245c5878b077232f40b884770dd232c467244378e5653444da84371a3a34cc6a88ba7278a12d221bcc9f17161cac4da9301086e32f425ac72905ea05c431395c8886f34945ca8ced02e2352c17a87290c1a446a1a9c353244210dc5004353886e0d4c6818b8f1a3212d46874437a9a21cac21b8c8f16fa3284634872907720bd40b884e92b4a189e6a5860d8e6e195221bc597086d17662c68c908a2f1cac88a4353991216341a944c99a3a34946958b950e7a1d7225ac7390eb910de8c98c7c84b31b94374401984b212d4853801880db1b0c3a795c500d90e5e0f8873480db1b0c21b806d16ad0e5675d903b03263cea16ac19d207240bc81b845b037a06dc77390811f11006600c89d484b30064115cce7238232b210dd0b51be101b610d86272aa500c60e38b5705c2086c6f84019990212d4036878f0d7e006489a92350e0200c42b99235116a48042d44031986a11f4a6e91d3210e09d41bf4019a14e0064018955b0dc630b46118c2f18421b9cb428e29185624142ff860d11165634614822b266e56e2018c019214e00c400c90a70dc630b46118bc50dce30bc60e8c212d0a30ac6418abb120a30a42ff883b04b259fc0f88b7480630f9c5de91570e6e30ac6168c2f183a132438b8c648033429c26880190d7e478c215955b214e0e541de819d0b6225b45e68bd11622139c0184019a6ae0ef48538019214e0e541de85b112da16c45e682d50a6e48121c7c38f18cd0e5664d8b3917b60f34ae541f398ea446c65c401999562f3c596801918d101b60368c3300da0e52018c2570a6e17640b8873d077a0e5c96888a3120a2244478888b0a2e552c4bb80312b1501b691984b5190201b40f9890d14022d4c4288b1504022d6a0f9c97103e628062c68be092e3031c59f8d29038e258c78e82e8921b34a40e38b5c90a32434647406d80da30cc0368395896a0e546574735936e1df21cac64f17be0e5459e955b18f24af447f88a1193e569465e4395879a572c64f406d80da30b46268ca880db12d4919806d077a475c33e93a280db1d0c1ca858d2ab61bbc03646e7984630bc8c28c208dc71c8438b8c4a8bf31bf417885f924a5178e2c68c2489931a7430395c10bc6083421584c88bb31c5c39e82f522fa49da1cad207077a19f4371858d165d0b46063825f05a2130410695c280db0ef42ec8cbd18f213ac0b88d1300da1b9c1ca45d9877a163465b8c6b18da43fa1cbc3bd09d605c40368396896b25c4918950f13aa22d41e591350e6e48d49ab950f0d6612d461183bd165a2f3c6538a01077a31f459685d90e6a31a225ac8b5079648d49ab950f0d6612d48ca858b077a2ca45e58c8510a2280650082a8896b30941de8c7f165e2f4425a8cb498cb590c46244b5842212d441245d98f0a2f6c63a86850bb121461de8b2917963224632825705ee1c5c4285233984a16346115231a44a1bb465e9225a44a48b62c6859118f948969568c7e8ddf0f445e846eda44a32ba374c6ed0dd21bbc32a8566a44b162c64652218b223282674c78b05ea1ca498841f3979e07cc6554cb185ea32c239ac7170e69190e69586431a192d3e5a78b4b03e62c4a39ac3bd0e6925c64b88ce8a37b05c4af54ce9a37a32b24eac21719c525c64ea897118464d5c91a8ca9077a19f46508ca718fa2cb45e7817108ee0bdc674497192e2465290ac5cb185144166278cb492e3275490a85b1242a25c4912897105ee1d2c1de9105040248b4910510599ae16bc8828c9a92db08044b645d999122ce466b8257079a17644125225877a2f2c5eb922517b548b664b8c9b244b1c5c62793d90c2548866428c8918f6461629b8b0492e30ef43a99157177a0f2c16a95cb12db326c8c28b2a85ab455c1e58753177a1ae433e8bdb12e22c444b6873d0e2e095c954861316da0b540f885ff0c1a09645ea5215a51a0f2c90a858b17a2572c648521598f6572c5e5520f8b962dd2903c58d196d464e2c68c7e989b2f6464c83d12b95) (ReplayFast.packedGroup 6 0x71410983eb10aa1b0c12f82e1043110e679f8ec71efa42147bb403180a210e435e8030884b097c411829083f70144a47846107f2420c8728425105218740fd490d9fe23bb48078f5f210a3f4a471c8e304d10dc61a7837083f707eca5c478b8e2213bc3c548ef826e0de2476c34f1c4122f628e91a08c7722f431d48e38e96164420848bd895a12cc77c48ab8ebe57ba3e9cccd0be21f4a411d29d21d20b1a25cc8230d3212e48d990610945228e1138225004a01cc0664891a9ca452242ac9e313d2462401746438c86311215ecc1f1912533c5e540e981d20af4ab048519a220a42416d33721d220b241fc45b09ba459c3a348358aa2153c03e44cf96c6133a3d7cbd1179616445ef4793a87e2572397c5f50e5d1e2e04583ad03111d9e617836717891ba63748ce28677116c19d474b923e322209ac12502464bac09a474788b6151239fc0d710691cd629487830a5611949cf472f84c61a5c5238a590ced1ca637a8a228def458c00c46f3a146056c7e481c48c5f3c947c2818d1d4d14162828f888c2701cc6e8453d82b6518a282d1c71e4d132628295e4870f1fa4a3d435f80c235a2179c2f306be14f41a98ba309910d7e31782f3070e32ac29e8353131a0d7a1c3c62f19421e246548b7d05e61c7429e8353070e13241f2923523b62f3c6538613165914f6179862f0a791bb639d875c8da306347cc462f853615fc31745e5993617946104687983e322463d8201179518be179829b0aee31fa2f1c6072d0a440c8f7453d98fa15e465045138e7a23b4909876689930bcc918435f8bc63282179c4c90d520bcca018b7c85e7132431782f319562ec45e7835f0456308a1afc367077220941e6883110aa1a1c65342f3899218bc29e86d128e2132438e86a90a761cf4317837b07961b9417983670e7e23c4477883f06be38cc717851311c51b962bb8bd08da31aa45ed8615185e0ee4368882526ae2ce2368c855111624bc64d461587ca4f8c382960c8a7b14f45be84c90d52500c29ec62f0da21344368862f09921aa486483c906f616842ab853d13aa400c93b861506411b4611584c88d5308ac00c462fa14e132230ad229125d02de15080b68bb343245ba83bd1711132614d84c90bb215ec65045d985361604264441f8e5a18bc20f45b38dee339a264c29b181632ba1c3c4eb09d2323a190cb7b19360d9c5e642cd9dae39ec751429b85360b3400c42d183721312166d147036e486214dc01905360054115c3e528e1087666f8bdd19a23364a8d8b3a80db16bc3548cc0802b005400c803fa47a06dcaba40158456005414d8019007e01b410e95350e69087600c829b00da1634372829b003201b42c68b7d00320a6c0369277120a22c441d890711661c8c2c6837b0e6a32a45e78cab132a265c06390fb0cfa1a7c179962d0e7e0d9cb3f8ee305a61b4419086170c2a053c06c833a80db1764036821d070d09a65bf8bd106ce32e210ed5350e5d01b65bf8ca1196e1d0c39185d9132658c447f83cb039e311c59782691bda43ec3d786c3128e44bc4e9821d114500fe208801599020a6c48682d1059a21440368c81053600643c884c9002a09a41f080c721f61ebc3618947048241ec8fd910905c625f40e384c123fa00fc3c0406d853632040368851099316342d9872916e10b3616884c911222dfc650899311fe073c391869f0cfa176414d82cd0796228c3c544c9996e320414d82d116fe264c47f81cf188e01b459742d19902006414d86f3121a0b443c284c9177e35646be872324ee13ac3c944c98e9632ba168c6f719c21bb41f0955b0992358c6a889070e8e1a748a882d08de7320414d806d0de61a349f546f385361bb45c58caf09d649dc48286bb0f0a244c37946ed97162cf4670899311fe073c37647358b6616345be45b3a4ee163439a43878bb254d48c38ca10b6622ac65a8cb90b6a0e1c65948ab8d6a4472451cbfb0d3e556c264890722a20b4465a4891996e21462c68ca88f27241460b95908e531ca448887c313262df23a5cbdf09d619f43a58cdb229a2e2a3c5c78b22562cba397c6bb0b6e44742d9c5b30e5e1e2e6238b168e5f2cbc65c872f25a11cd647f81cf179e1ca68958b2c8de72f7c3a586f28def0efc5c546f397161bdc66946ed988e32f214dc01924620f9491e923126ae0a6c918801907ca455c4c688b5197632b4671878909d61ba65c48b3b19be33645ee871d0c27181c6dd429ba4624d5c918801907ca455c4c68613116a0a6c37686e90b16322214dc29b19511bb62c58c86853732ac63e87172d0a241c459867d165a329c4d2829b24211ba62c5867d0e2e1e4c4839151165232144cd8bca8c2732841f29157131a31fc6d088b5076e32dc65c87170c26241c8a891048dcf1c5cb4246e5877e2df2371c2e50d6e530a2f1d22d0dd917661df8b7e8b6724443e192bd18d513264c492bd19f10b363a1922e83e71af4166401980320d4c0f984b50d7e48d461587b907964d5c85395f3184630943c484eb185e2f145908c2116ea1c6c1b382f32add12d60f98c3303e6308c0f985e288ef0374aa841f399020d4c00c8477214e07cc268438f97f234b41008d4e83e71afc3d986f504d61ee41e590a72be645e424185b310b222a488d838f03e5120e5e886e9192111de2418caf0906320400c83530bb211dcaf9878b1716)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fec585421d85e64efc2ec8bf8816337fc04dc2f305fa071c0e4809b0ea2152c5b188af11921e043be81b3037206ec8e486351bee1bf4b0f82c72c320f242ec8aab205d026e04d80b1043a428c0d991d8843b02c416a83c905e6026c57c8503033a508c0cbd02911c612ac8ec81b519ed02c616a83c905e6026c57c819d050e02c40dc81bb20523c6447184ab1ffa3c0c269904a81630b5414382f301360bf40e481c7284616a42a4902905e6140c0ce8f191f663cec7b88ffd20da00dc18d814d008a238406f88010ffe206c89e92ef08ba3f7c711907681370b541e482f305fa140c0ce80b1013606cca0c81b502fe05f40cb8ea7059a3c947aa90231dc6238404084b32c9d065e57c85a70a5201442b984b9032e238a04dc0b105aa0f2413182f315f2026c09c90a3037206ec13681f98c5e238c8d58458813702c417e85a705aa0f2413182f315f214a4028942312e218bc47191ab0876215413681bd00a215cc471809b0972065e21a845903f22d5a058c2fd0b4e0bcc16a83c915f20edc0e485a10a060274143828b284602c40b381b3036a59cc21181970a52247c60785db101e202c40991511142242c2158003043a0cec253cfe704663ea210ec41104d20c842c88dd50e9643ec21f821c88570b541e480b12ce60bcc17e85a7036614a40e39423050e303c0e48423036a06dc1458af90b42140c36f91a516a6205476088e304520cea058c2fd28460b5414385a705e60f2457c819d016204e40dc81bb2c3209b4387808d000610ac7c28fe71e4a40948118ee31f5200d4860845b1bb2021c2598ef5016510ae2b9849b014e129c471433b9e4a40948119015218213e46ec833a841b13e419d40b185fa169c16a83c905e61e2c05881c52c3209b40448bf4816337341e4826305160a1c57c94231762023433b869b0b4e25c41db8503033a0f2c0de839d07c202c47c28f5520463b8c6ec896c816346e4294842b082209a42b98321014e13a4471843f08b207a410680b10dd24a9c47f81cf21fa1ce43a28c128f170bcc17e85a70a520b5414583c915f2140c0ce95330dbe14048d286b722c200360068dd911c63e147aa896d1dc50b5616a90a303662dd416a81b303762f04851850505aa06ec0d992e905e60b540dd961f0bb23904804837fa05e0234471912f15750b5617e82d506fe07ec21e9419072910f6a118b7483f70bcc0e481c72846098c5ba81b7036a05fc0be967328020eb43c584590dfa1c144c181fb0a610dfe16a82fd05e6169c294892f13ce06dc0da817f02fa500422c843d128e4394382857306fe0eb24f3c2f305fa0b542d3826313cd24be13189e7036e386449742d585aa176481d42d58bb20bcc17e85030b4e0b54a118e890a0a06dc0da90091fd63d645b890391e4e40dc6ec823901de116c47642d58b4e0724a1182d50846402424ed0391e4e40c427c832085ab40242d394230a5201442b9849d05aa06f4575961f11c6390c06242d5838a0f2c2d385a10ae612245f384ab05a92f9e0ce88e32c0648d45f34b8999c62e241b38bdc9803279c5fdc1b702fe50041d68bf58e0a251a4f3c52900a2279a5efc8e3205118361638aaa8a0351e437191d31aad0dc630682bc85fb0bcc17e875106e211ec1e48b5f0efa06cc0dd850086e30bcc17e813506e215bc5ef8751235a1df40d981bb0dfa0eba5efd34b07290dc62ec82f305fa1d64281819d17be40247f581b3036e08e47ac8371205d140637e961885fb0bcc0ce82fd2c0648d48c6961f15f206ec0de83c917e90bf61798503033a0bf40d981b7283206d44da8fe71eaa40447928ee311c20a8c3ff87e9263a408a17ec2fd07924d643fb835f05e626d47c28fe717f61bccb0c862f0e0a1c442804bfb8a0606740dd81bd1eaa3b8c06b902312db03d425984df0fce1ff414e88e1204a4bac79242fd8fee0d7c1798bf90bb22f7c0d981b7036a05fc0be94012492379438282c712da0bf25fcc9b520112fd62ec8be79eb23b9c8048feb210a1d2c7e584b702a640ca280d34b0a02515a5efd4230ade2dd25e0d2e90bb12ede41a88af919220543c043878b3e0e1c4574bb1a8b6306c5db4b8fa092168c8224b818b462dee365907496eb3cec7cd818f207523b60a488ec96bb2d747fc405380a610925b9cf5d1dd640347e890851fdd2dc67958eaf032640ba5a7cb4f16450bf617e8b6585b23fcc7de82a71db52d16a6186b116892d8e2a591ac96bf11ec8d64b458cc62d125aecff71db63fd47d38f8096a7456c5a448c39186087a331c663232d2d4635a8b3f0db92d2636e86df0d6249425a2c6df0d1a16aca5282909187230c1134b3d9ee23f7c8148ffd210a3c0a58cc45108ae414a585c26313cf4ea44f34abb83861042500c7fd05390d367e1834d1ea10bf617e8b4516be16445b248cda00a3fa47728ea9043308e446641fb814e07ec10c49e78a56247c38889e6826b1d4409a443988723e0a4f2d0051f06064475249b584d210442bd8cc51b5e2e024cac14d1329265e9958528932b0524783437182920dc24c4c45b09b125de07a8e2092e313bc185810892db00bc4f18c5688b334a422c84c0928f14a402889e4818b10ec06282bf04c22152497c1b703661e2c295491f8dea1bec295482981b2187625984de84332744a6240b18162448c3a0910c842714a421d843500a2) (ReplayFast.packedGroup 6 0x1d440068161026a070c2a581c902a6013409c81bb036606e44ce89dd1cce1bf4b0c807e838734ec006413585e6003404d81350ea2058407393610a96054c0dd81b323fa267473386fb0dfa1cb4293961912ba17641e486df1fd640dc81e8f892c521b2c62441538ea214a448f852b00a237e43e2413793be0ed2062c26f02fe00ba05acb7b20d5026e1bd800c80ff0f242ec8e430a7a1412035d0ab00d500c62a48528801b026c1798697001a587c8a380b50506508c0e3803100fe06cc06287a31636247c2a490af026d03160da84ab038e0a0c2d091472c3e140c0ce85690b4e59cc69484c1086a523c85780c520223b8c75381c3070d01fe05a809b001a451c01881c928460bcc141961f0bea1e3403f81372c424e2c8ec8485015504de55d904a80ff4fdc0e382830d2e16848a3961f0bea1e3428185690b4e01fc0dc8003098210d4a478b57215e08a40628f251dc640548119025006a053c06c820c818b0c8455d8f2b209213e481f407fa7ee07140628528806301fc0da81b305e6026c05a82830d2e00348a3961f0a4a04dc3d18563123e118c2218031043904de04d800d228e01fc29281b5000606cc34b80b528460bcc14185a12c3e140c0ce85690b4e59cc243821d123e14a494d829922b6109435e948f08863ac40f382b911c63a2c225902b1f8e3c947718ea7202a08c48ea84b301b21234aa8407f813602d41798283001a587c5ef80b50392026ca1182f305060034b0f81fb02a602ac03f81370372000c8a3819d0b4e087414c88e31e4a3e147719023204a00d40c7814f096602e406c845b20121f9c1438281094e1f4210ec8e320223b8c81181c30966190a0a9c56917bd04de04d80b528460bcc141800d2c3e07ec0e29479220e15a41408287085902d604d800d228e0bccb0f85f50d2e1e3410e87f728ce02d40d981b5123e14a43d18137087e4db40a9856d04464e2c4da8fc703863d5477182a723622c7a09bc2f301361a5c10e800d2c3e451c0fc40b585e6026c34b821d28ce003405a835f26b21fdcb0f85f50f1a0b34a2b8137038a14a406284ce8427168c8114153936a404205ad4190de5003604d81b7243206f40dd85f50d2e1e3417980b5038e0724092800d231a0fac16086c32ac247642d38529042634a421a807c801b026c34b80b5038e04940e482f3037a06dc0dd800d0eaa580c91a8901277e19a40a9921b0f46158c48f846312ba110c24f8027015647620a9c2830b42140c2d385690a52247cb11948f02a63ac422593471e720b1416ac03500723cc2162cb931bb2000c19d874b09663b147658ed302920d444bb400d813602d40e3812503920bcc14181bd036e06ec281819d03f62f7c90c83eb0bea1a5c3c6856901d20034ab040b5813606dc90c81bb0bea1a5c3c682f3043a519c48f87a30ada0b148c680b4858b0bcc04d8697043a519c9ac81bb058a1d5491a9622858b026c34b82f303760874a33891f0f4615b43d29423036e48640de85f50a0606741f587eb03f6097c5e38281001b0b1400642838ea2152c951427386e2104210ec7510e5611d423d877c83f31fac0f4c4110b0a0af20cbd01102fb0d647e340b18dbe1b7423286b10885026e179809b016201340be81970a9623243c0824f08ca2d5a0cbc2f3032e2be405890a30272026c0d981b90376586413681e905020e8c0fc41fb91c618ba0f4c197016206ec0d992e8832f05f417980b1026e013404d80eb032e152c9b18bb6832f0bcc05881bb2c3e06cc2ec83c921463904804850506fe2dd20bec0b105e604dc871809a8163026c1798503033a508c0fd83c905022be410e8b63032e02c4179821d16c6508c04d81fb04f60f245d881c7050609cc14080eb0b4e14a402881e9036e06d41d2817d02fe0b5421a843f215e214422c42d583f60f2404d80eb28460a04179821d16c6071c57c80b104f62ec42d381e9036a140c0ce85730912238c7928f551d4e444477141e985e614a4028827b050609cc57c8dcd12e218bc47182bf086a10ec8d581c5219a00bc1ce81e8843b07ec17983c915f22d7c2b789b5205107eea1180b101360bcc10e82d503f6169c1318c0085ab4d349fa83e12bb250048fd817f17e90876a11809b0bb208740e382f30a0606748048f591e4e26544708803113e40ec2d080eb0a06169c2949039206e1d1c7799654843b026c05882f3269a4fd48ee91ad17f102c604d82f30162071c075821d05d60a0c16a91771a5220544a1852885ab026c10e828305d60bcc14080eb01622d8c9df8bdf038e169c2949083102a41bc4f0421d8162071c179809b05aa152410e8d290b0d0876058821d28460bf40fdc1fb07290bf62ec90090162071c04d82f305aa152417e81b516c61d2c58780510b0d0bf610e843c85ab08742d480b0843b0bcc05885a70a52014416a81b7043a112c219846105fa34f40bf914485fb0bcc058942316c61684281819d0bb20bf48018f4b1e42400407784f90a110bf62ec849c843b0bcc05885a70a52014410e809a85ab0bcc05894230b4e14a4028809b0b42140c0ce82d50896118458585d920723c9c7ac90311f1213e46c142d58b4e14a4028821d838e161a058c2f3013602c49fa91ac81630bcc9df809b0a060674058821d05020b340da856f20523ee447142cd936a18ba10ec35f01364fd4179821d04c6)) (q (ReplayFast.packedGroup 6 0x1cce003937c8e27001c9c9470f800e23ea07ec00701f91c3600390d48cef001c33b4707800e1c4a380c751072d1be6646859315ad1bce1de8c2e8de3164451646e995e2282a370c48318491b665918b4b162608045a046d58b222b0a09bc1f1060604da368c68b27d51af62ca8ad08d3b0f3cae5466f82d62a9a336c86109c11996abc84268b7706742dd8cbd0cbb163c65745f58246049401585f48c8335942c78d588beb01e42104387870e09be1378ab28bdb28f450d85e3a99e282a062d401018916762ce8c7c8bc31a3412f82e5175e1da22e4c595082116ee2968e528b734894a6545b782e21bc21a5c7172d0a241445887850d3a181c1a589a48b6b05ac55f45858b4200544c680188a7b14f453c858f150514f62ca859b14dd14b62ca859b1941149e1008a0a8a0b491450540e9800e03a2142c24522e103a614280e8898f28f425cca2f1416080450d44a78dfa45ca24ecad5077e2a8a243c3d5143512161f8961880cf115403344599e36230a032c07b00c9114606a8ab8838705240e1442d8772352a215c7271315109603b882a8717198436b40c98ad203221b7c725176501960328da2868b0f3c4b742d188a2131a0e1c22f06dd030e3928b9c80cf123406e948d22f6138a027ca4f08262a32003ce750186018c0308b99018614b4003806700a2013c02685b71a8a276a061c5f5018615ba09ec34506f5030e2d385f50185046e0dc9284818710ac06185730cda055433287010f66168405389cf21720b4409c84590859030e09e80e70cca1c043d980c30b421c34337870f0a56070c4b2811b075a061457580151af210b208dcd5b080e1c3c4aa834102360e2c5cb41c38e1a1c04295813d0cca1ecc2d0866d0e1e1c1c32e85b70b721be40e184251ae20054216912f097e52646d991ca885b199438087b314a91096337865d1b82046a09ec6650e021ecc2d0842d084a15cc140813d02aa039c05389cf0396116609c8014885b2724140811a884b1c34380852b01ce19943d985a10502046c216813c83871c34380852b0cca1ecc06181c30b42356c38785b70b7204246308d79089235142128d370db236946cb8d95002a03bc27c918e884b356c2038c771a0504f60038d5b0cca16d432e85b70dba18dc48d8bfd1cd6372427c8a688237001c33285b50cba16dc36e863717fa504c66e4007890a046c0038065027a199432e85e10dba3e84498411b800e14b4028804d027a1092003c4850236001c38086f90b4e121c22c89430ef51166003811b0b4e1162243cd2708b31974337934b0525046e37c87010efa1c0437c877908b219948ef866d160236b425f8486800f001c23d849c800f46fc38086f90efa046c0759361094e16841408331000d046e8df86f90e021df40e1813d0b6e16ec5808dad1772129c1878331065e502408d44a782c22672242c13d1ab6101c8b68484893b1c0433287b31dfa121a23dc54b08f5121e09e8a54890b356c2da941488eb550c56644259a8a24aa116ca3313e6164c51641c39ab6115422b8e60800f356c7378457027a1d646ad8e6f1cca372c0038d908237356c2038e6f18ee399470e8dcb029e037c116811a827b070c09e93f50cba070c09e86650b6e16ec2dc86dd090a10943bb940917fa4d648d480e319aa35e42218d00884b11d40e187010e1e16d42db86f9084a1dea242c13d001a073223ac65d038604f49fa87010cca1be436e84750ef630648d444758cca19740e1813d27ea1b7423d85b70b7245ac2dd877728122ff46808cd4884b0cfc1258be28387070c380866f0cba1be4212877f1b56121c07380eb0521109638086f90efa121c03a80611601070e09e87010cca1c340e18475036606dc0da852b2a4635e41be41c3838604f46ad84070cda1974251856d0849070e09e870f01ce121c23a84850385121e09e9360890b0d0c143834088eb04f40e644598df21c043be87790e1a14b422c8526827b39d43808665027a1ecc061854b1dfa4892215cd5b080e11d209ec70d0b421c0432e86f90ef21df41288161027a10ac00681c90dc220542938018827b356c203813d08eb19b432e89e088b336b4580442b82c2199432e842b218910f61978290827b356c203866d087a155409e811f004611d422c413d8cda11d42db85b9087a152c8b585530aaa16846ad84070e02199432e86f901ce477c5bb916d151200546e194790046462c6d48e631b8e396c09e8d9b08aa10bc6ed44758b4e10f222cc0e7151110f62d087010cca1c3437c91df0ef21df412880e702c217d440a8527085b0054862422d846608b46fd442b9c561b7460c44259be636340c68dc6884700340e5401f803e018c08f406780ce019439943db9d721b4479b43a3a66e445c10f439d8d6607ea16dc5ed0c6d002600482da870f05ac0b48c2486ff2b4c5a68ac486e34b748f6435f8e2e178a19dc6d30da905f68d3834f02f90bf62e486de85e7190486542cd9e663cba162c3db15510b060c68f088573291c1468a59104e082a153caa315a60d9c5544197832e388200ec025003a008c132884a84df05c456442318d1a1acc4fb9560843b3f548d88f60841b14d45ff41fb8dbe21a436e41e78dba1b7c358863c826b13e4436409b83ca0bba03fce171b3e389470590851ba50036179800d02c2026c03f81c3133a18c203fc2f30136) (q (ReplayFast.packedGroup 6 0x142414e87fb0ffe1f6c3f480111e3e240c00f8e9d292a126c044948f213d007e8f9818d284900467fe85a71ff6143c0058f8101ea068c14e87ff0fd216847fc815b003e004474e91f305a2038c30e8eda85a3116c0a580450a1e0a743fc937304521ffc438894b05b612347fa9083227e3fdc7ff84ad0c160b4216dc22928d2138c7fb8617102a3ffa008cffd0b4e3fec2d0800b1f0203d42878ff908b6068c70f815b024a07c43d1937900460a743ff886f10e21fec43188011036252c3ac9491292a12247fa925526d651dc76d8ff70a020b6c7ff91cd00220ccc7d2412f804e0ffc544400b9ffa545c78f800b1fea3fe42d085a71ff6143c22d812f1db637640d6842f11c23fdc3ff948f10e212249b5412faa2e3c7c7fc8e1f01c606d447d897909263a7436184ab23e604bc244954d297504be22d850f01de051c01a804509ba554441f88810ffa04bc1b490c51fcd002e20395170016240c2d38ffc8017545c78f81471ff2207c2d08e1f107a002c47d8e9d23e63ff42d386331ff5002e7fc883d103e11542d08edb1bb21374440887d10ca1f8c20a800b035a02ca41ec4ab092612cc76d481f89121234b398e9c8fdf1e2ca3c47a583e220aa332d5050cc91b461dd8a1a8ceb4c1c7a446658a361c1a003c68d000d19160779341063620f231ac16101ce3c7c31a8f8101e23ff4b1c85a10b4e072c7fc8ffb033a00340a7845b061e191408c84d90fde3d243f181b91db6376430e46459206524c24d80270cc918d67fe8e1f11f63b6c0738ff90966376404594952ce6122478f9639218a16842d381b31ff6240c7a4814f0c67143c6c345ab84a220522cbc5971dba12b476f45978966207a2b5c50f1e9d146649f888289db054472e4497801a280a176cc711db10b2e0068a4080c731a42c78ada8043152c0108e670f0205840f891fd0dbd01361f889c7059500860318633009a18d430f854b12e60bb414188dd004111c63428d7f0f290bb600a85731381008610a802080c70134319863516ad01362a5804c802b0bb431a863300c600542a5804d16ad0056031950f002a0bb4319863529a225cc2c2827509da2d5a13ac47d0d6a09d48e9406388e2018c17686330c6a1b444b988fd004111c6a87801512e611c424b87c5261216e2238c5a900c7005417686350c66529ca87854b15f616e200ac2ed0c6618d436889730a32543c00a8b5711fa16e4010c78308e2055409d920311910056176862929a21464a8785a10042018c57d804d293616ac2b580151c5515ae0268a548a330bb431485a712b113b649589270b2e24e21eeca9d14ee165c53042ed87ba1e040b083dd0f021b7c1768e6703e247f2176c6df07ba0bb43c0864529fa53444f390c489030f546af43dd8c8a152ca7e94d10b42295400a85b8879f42541ee83cf1865048628d851909da13bc384854f0ea21544240847b0a96140c25584bf0cc219d423e87a512a615ac8368ffd20ce416c7b88f6716d6037c4d0803910e62aec114805d028e052479d902906ea048255dc04b01c620d255cc00d0b42169c29486f780321bdc96c8014956f42d40ee90eb2ba912d637b84b4955f3b4c1a88ec494cf34bc8c68d0893371fac8c149298a960bba46fc2411251235e46b899a903b0f1488386aa86e30dc4470404d809a46da0a1c7eb028517ce90f88de88db1224203948f091e11b425f43c38786003225ac4b50029034631285f2812b48fc04a80d08bfb54242fe881c942f09ac883856929861cc41408958937f2a4c50b820114cd24a699b89be896b003449484b4951b1aa400a49db93b62caa4fcc9f9145216d462e45bb8b76394a510c6d5159127fe235906f13fd1bc652086f114651906510864094a732a453a8a5315ed29d62c78a6f8b323482532ca65196e16342ca8aec94cb3564581858f1ac9294e2c58ade944316542cd8d4c943f08dc7d64a0f8d6a405a32ec5950cb9279e2c28a54803b0074a5446a78d4e4eea4f0c1f11c9d27761338cd68e1b1a3438649d393a62abc01746ef8dde30924edcb211622080459c401b82e61c8417a83bb0f2a006c47f86572531273e3008dba938b1d444f18850937b42ac19796009317262c51e858b1329025604a8676936b0f0c6d049b3a46a28e2355c3c52a4a1a5c13192192abe26f403982470d5526c60b58abc933b05ac0b88ab6931b28c44c68599132b283c5298a1e931b2a042c98a5e931729d45088a65040228824c1ca3f141628e451d8ed1147925ee3a685d492ef17841e449718b162b1a2cecacf15520844550401d8b361672003c00700390cee003833a8463001c11848bd800e22f24b7c0071e891dce003877285ff001c17f4275800e09d213bc00704ed0ac600382b092db001cab04965800e457a498c0072c2124be0038e6c82af001c0ab4271800e09c2491c0072cf10236003808c88e3001c238491b800e248a47dc007294523de00389b091c7001c4e248c3800e26ca367c0070d9d22be00388f6913f001c6da40cf800e033a436c0072239025e003809690d3001c9c54861800e547a049c0070125215600394dc90a3001c4bd42b3800e0aca425c0072419041e00381069057001ca3542bf800e0afa19ac0070669209e00394ac901f001ca304523800e148a3f5c007271d1f16003938c8f47001c9c8478b800e4d4a3b4c0072729) (ReplayFast.packedGroup 6 0x215c88594e8862f0834a8782ed04564d5c22886bf0f661c148c685750d52150410b881f25a2241c8a88717062e30ac70295210bfe48522a0c451076e15048fa8d6b0c2a30ac614915d1861185610083bd193915d6106822b078d1506913926088a300341bd83c908a219d480442ed841a543c17686152be648d49ab83b7001a27ec2288a1b106228e225dca3d0de6338a228ca3d06ce280a1e3ce791435083e10686bf0b421aa43dc8a2f07ca286c1008a3c841b4d5c1e384bb08a2083413290a717b62f245e6867f041e48d44da84d512b6099a25dc20d17b111461068265078e46348ce8c810dca2f3a1e3c00d14150836a8791350e6e1d5410682ed0d7e1ee41e583e5076e48d45e289db179e2f5c5e685af09ce33a41e38b6c883b13a4674434bab02495213acbc5077a282a106cbcd04ea16f4106918d04ca22d491a950f0d7e0d2c0de85a91f7e15ca1a5d10f13fe18f43469176841b463491a82652a1e1e3c106427584ca543c3c79235231a0d2c106c557041a41cc2ba8275194508365a6820d19890d2e8c685a10d52285469484bb0c5a18ac5ab4317a1121e5a16bc1bb0a51099601d822b214e16c2130c1f113da1c1a037c69904c219da01dd0a700761afc0378a3d12022a32037c6bf12020994037820100761aa451742658076083e8c686a9141500ee037947107ce48d48c6820f17ba2c445ed803b17ad083e8c682ef246a51c41f3820f1676338c6568cd90422181c29d8fdd24a241d2107d18d28e20f9c1e5806f04560bdc91a820f19ae2cd42288982841f083c6558ed11659083e33e82f705de48d41a58b39062e08445c3820f106e18dc465850f20e9083e2e592550bfe494484388cb0a2a3f62037c22b00de48d48c68c31178a30bc615834b184501be11582d728e20f9c35f878f00de307423e86990cee09841079649184a15dc611420f84562c846188bc51856083c614871f2a3623143e19684841f1afc34c878f08fa19dc1308265134e08ac4c2874d041e107c3969255136e082420e802f13da03f41a1406f84560b5ca3883e716421a8c618867d178a0f2c26a8541185601bc36685ff1756172c006894c80df236c46c88c70f86546c702806f185217fc907454189aa2c84351867d0d7e244c6149241120e2414459888b0d9a17fc9588c2323e2308216bd0a70a820b5c1158c21045630bc41e8c2b0ea62ef450d8a8d2c92243c0168c1d2af2320c614483d8456286c1158bc5151a580c4d28211164115061158c3085af08ac107c00d143500ee30386a30cfa1c5c4d2968500762c14023829f041e241416b853b0a824aa445889751a3e56ea413cb7d179e0d9c655481f965a15dc59746d18bb219d651f85d90da21764501463596664d743bc463389d211cc8f34477891a11da30ec49b1521182e6678b8306ce2f522cfd05f1481031606383e11bda5004062843b213114264cd852124d5114633e8717077a5a4a20ac68523c904ee0aa81bb250a04ec183834086d7116c9b9417b845e0d4471040b3950a27d4541859314c5002e00580b282674e2426f40ad8ede527a030c32d0e0d002e0bd8f4908a206740058e1f082a3fec0b185091f0203d40308edb0096038c0de889300fa3fe47f98ff708ce14547fa947710e6200c09588e102663f9c78f835926f250ec7de8029104e03f4a0487570aad018620a8ffb02f63d2400580610a0614547fb84631c9101860568509082a3fec0ce806108ce118c5ae406182f63d242848f8101ea10547fd816308a206740058e1f00c201f40698ff90966137c3f387fd025a23840a48f1f1fce4de4413941e80c314240bd8f491f0203d40ce800b00a201847fb859f0ffe0dac9b08fe68b3f1fa4a278ff88a131424a8b8f1e8a1306d476d8ff90966376420a8ffb02c605ec7a48451033a002c0a380ef11763fdc02884631126529c74e947b0fce1ff409685032141105628484151f0114260bd8f49033a002c7fc85018a1e168c72c4415aa2e06d476d817b1e92002c20a8f1e88a3002c3fb441580823fe21ffc30f06e10dae0bd8f490292067428a812c85b70c3c00642d18ea21df483c88c882f7002c0bd8edb02aa02cc0e993070366067400580e71d3a24647fc88eb1ffa12242b6417b82aa301a059c00b039900460bd80b280173ff400585a71ff5002e0058f490022140c2858ff7280e002c7a48d411f023fe422d81550a66387c78f8035029e03c41688e9d01ce212c0018edb1bb212cc0d384df0fce1fcc3e8822907fe420c481811685a300d40058f491a823e047fc815523e60634168819d039206e40018edb0966137ca3e87e71fea1f44114908285a3002c9708f488023002c7a48155002206cc892401185a200447c08e9d1ff2002c7a4815505b63b6c07181b903950b6e25981a708a100467c082d100163d247fc845b0b42387c42580031db637642598087034e420405987e70fda1fcc44c888510ba13842cf867f0d3e004478f8035029e1f443a385432b7e1c6c39c861706d64f1a168c00b1e923fe422d85a11c3e0b4442580031db6376425982db1f02021c0d39081016612243f3949100464de41ffcf1f0c6a00d40a78fe7031e3fac1438f190fa10b6e07f808b0366060a168c00b1e92004448c801f81fe06cc92c40118cea002e2d08ff900163e0407a8ffd0b4e3fec0d1850f08b6)))) (q (q (ReplayFast.packedGroup 6 0x104c23984e903b21c9c131809f114e229445488bf1116242496780a109fe0c7429f80c31539027e63c847309d213cc0ec956d013e0b2c13184130d0627cc739922b111a2c24061c3c50d2e559a04fc5ff0b7a06740b58935016614f49588a9516d218040108a98810b13cc0ec809f0b82030c443808519e22944050c4e91ce50216061888710ea13cc04f85c103b207bc2df803705ea1c9c2398c9f09d24b2c739856511ba13ec24780dd063a117c49b87cd0fb6509405080852a15030e061810d03b1030e0ec84f3070a0bd404f80370b7e07bc2e080c31142569439385ad0f1213a43ea811109d211cc39385ad0f1224dc6318a9d0f3a241c48288771116123c96588dd09f611742d180dd0eb6132444d411183b20bd439385ad0f1213a43ea84f3013e030c45095a508e616fc2ff81110f96177c54a8a1914f24ac486d8a630c6212c454d875b055104460ec809f01862284ab6817702ea0bd439385ad0f1213a43ea95a504a6095c4fd8a19126e1a5c450956d09d211cc27985c103b207b42df803703d61c9c08882a909f6117444688772596027406e8291284a0b943ee8a9910be1efc300894507ed044639b85ff0a661d6c9608a9a818742744508cf114a2208432b825a813f030c32b809f114204446788a5104b713a4af64111813e030c32b864b03b20bd42798727021a22842d6878909d2104c1b789a3259e135cad287d50e4a2304286875b10f2223c24788dd01ba20c43a3410da13a2284536800d07722fdc2db409f8186096c12e864b03b20bd427987271172202c41c840d0b8e2c74967840f081629b44ec817107720c9418f8111021a08f43de809f0f81030e0ec82f509e61c9c2de80c309d213ac6338d3308e619b441c88ff08e229b46a4800d02e20ee44108ae5063e21641b188a910c60a0c2b38c3a8cdb030c27481d9213a208453640c383b20bd439385ad0f1219b406187d48cdb076445c840d259e19b45364471877611c2336d3d310b62082206c83905ea33c452883b90819030e0ec909d104229440ec909d1042228427985ad0f1211cc34187cb14da104c1b792cf09ae584c06188c108be143443c848f01ba1b24258866c87ef10c41fb45678b2605cc686856709ca14d606093d489e7327c63c81d9215a2304447841309d239cc52041d9971a2e7c0ec90ad1172228427941d9971a14d45cf81d9114e13ceab68a09001a19ba0ecc5ff0b7a2e7c5798683082611cc4b3896b117e21dc967848f259608dc06e845d10fe02140ec881710321f343ee88dd0142221c00688a109e62a9a43fcb9f08261a0c43b92cb08e6123c06e85a10b7a2bcc4b3896b0b5a33044a4869b09622efc2708e71286e21fc5e187db1376237444388a1284a552246ec4e9082615940a784fa8a6b2e7c29a8b8d175a15e45ca84e90b7a2bcc1548e0911ba17fc3eb8bbf17861a248bb4535971a2e7c5d685bd15e6104c2398533169a14d45c38ba70ea2168c3eb89af178617fc96048dd975a13545c648db8e624afa46cc3c50d2e1ea4af98a2f001a1aac2b481cc91970034517485788fa23da38cc71b0e3a1c645cd445190ae2b9a1d4c3a908a1220e9ab8882918f1a244b786dc918b41d42878f729107220c559858f1849220e8ee8c22909b220c43294d1001a2bf4006884c917715ec565488390ca5344006887d99922b5c2be8cbc90cb104443295f3001a24942ca8be090cb219495f81f1001a2b4c2ca8cb890cb1e3495f86fd2c1a07c400683f110d20f2c39883c504c61a5c69a8cca90671b0c41947258e4a474427d4207840e2e1a431c863192635b44d18cfc90c715f45728adb13462bfa42ec6011b6d20c65f788968d7b1af465b44bf906212fa42bc00d14e1005e3588016909348f442443d7870a06741eb8169030a3e3241fca131501030621f80c08f170bdcb49426185d61e2a025c04b04c1031602580c4907b012c4e9483580962712380c04b0e0104de0258136872f012c1cb4831809620d2412c04b16ad207e02590ae8f73012c70a4797809626da174c04b05d1161e025858685c3012c1704771809654f2379c04b22b11b9602590568d9b012c497467780963672330c04b294d18ce025894280d3012c034462d80962ab2315c04b1399185602589f08bb7012c4f641878096061a2bac04b28ad153602589b88a83012c89f44bf809627a2229c04b13c5114602589de8807012c20143ab809625f21c5c04b13ad0d4e02588dc85d7012c4e8402f809600ba03ec04b00f901461e08051012f1acca614051aa1e55d445a81f10d161acc3c7809700a21d4c4b2405180961e3c359868b075619dc23f80970606582c3d38393287a24bc17580f922b24c0c31e838a80970d4c02580510982263a1a9c05100962c3a18bc3e506a50bb62298f7e85531a0c31941f59fc205ee0a4817a82b341142579040824307d4993899881cb1a1497e939681831d5c35d911f25625714122846b02421534060807d235e12fc07286610db9048609091b502b24ac4a8387570d765714958846b223e091409091b502b201f43b884bf2a5e19c444f4121a5621aec0b195070df6048426040c1a56211ac88f82450eae1aecae2854b23c615349578a9700fa12fc2608b250cc203044a893370df6176a106d35705da08aca87820d0d7e0c5c25d8c2f1672335c154882505a6) (ReplayFast.packedGroup 6 0x3d6481c81152a2e40dc7c481338346140208ac1151d5618742d441158b42004448f85292072140c0ad8f591c86545ca478f89091203d40d1829d0ffe21c481b882b08b6037426e87571a71015e11d82371fd609f47d64049849e1b3a023c46304b645aa008d307002240e481b845b0b46011c0248ee70966015c0ce81b3001a3e2481d9081091257cc2b94049808e3c9c721884b0091015e0238f2702aa072c0738049a38e09c2023c011022a140c81c903708b6168c793801f1f1203c48c79629026616a472180471d56212c24d8ee7291e069c0e889f2808f004408a8503207240dc22d85a31e4e007c7c480f1231e58a40a7803501ba04fca458489291e40cc02484ad03a227cc02381a9110240bc27081570d8e40241688057014a22ac7d693352079074681b9033095a06e42608a2c827f007c7c48083002204542819039206e116c2d18f2701e2053c3ee87d9113220142a28047033a06ec0bc961f0bc5011e0089039206e116c08a85030b463c9c0a788990a8a007c7c487f32b7e03c48c79629006a05544f981a9034e40bc773815701c640243cd965506ce011c2a04133802240e481b81178b4628d2023d009207208fc123824b1f96002c81e9655008e036c22f90e6822b4b846a08011207206e40dd9407022a40dc2d18c80822b16847c48f2701e240e40a78ee7033a40dc22d80d90966137c84087e709121fcc08a800d022e28b4b14948f09810456187927b00320452008c01100bb169c81d4011803e3e24008851f2066140c81b844f00ba06740dc81391dce0364a278fa702661f9481883f30fb640ec9bc920b1e4e3aac7f1958480bb004428f9033206e12b4227801f0092146c290850302aa390c8c18509250a00ac08081f11e4e00d409f8b610016037c11e9031134221cc16b81d12012077402e42d7806a390c3b487751c7e402402ec14d00b908f623393b91b62157a09fd033206e12b47c4902f2c3e0ebc0d4848b027e5214260413f94f62b841e88ab48023055409f926b1a823e2411e8eab010603dc79391c701da06740dc8ee701aa28d4518857f0aee004211ec0e702aa074a0eed009045e08e411e8235014a3f2c7f5903d1f5a07748184271803e3e220abc15700e64312052d009046a3eb48048e43045e08e411e8fcb1fd609c481e40579e4e00dc0f590090f360cf411a944d1242495a01ec4631c92147c7ac850302c6093c721857511263aac07190371dce586c259947b0fce1ff447086cf1e4d000681b8eab01ba05840758001207a16ac33b8633206640c481c848d00a9000643390371d5603741a9816100023eb416b803d20723c9ca2192f31eb10006755903706a6093402b82ad0001015e43387df0fd240dc75580dd06a6112c0b0903300ae119c818848d07ea105c2de88431e4e52740524057a066093402b8f27055b0ccc9114057a0721fa481b8eab01ba00cc0b0814f194a015c052cf89014a0ab202bc7df1d56471c02b42ad9c5606740da947b1dcd029625584af09263b9a000c8670fbe0374793846308c240e4818848d0002029201ec86701ba0d4c22580eb046e0b5c81c814f288637a4156887b1eb23b9c02390331f960adc01e42d78896118c233903320620fd424695e2856b0c1c19f41dd83ba250420382471c8603ac3199039056a3c9cb1482d72012058487085ab205e40cc2f781070fd63e247ac851103420ffc1bc42b58c6640e4075824702b603dc07c89911eb23e249ed9033206e0adc15a85111dce395c7d342d78c6640e40a884072c5209f481b8eab1e4e2504721848d05ae3e242f7810685af41a499742a9848e0e2a138d331005609c212ec3331d99096e3a787570ab9093e2ac87510abd0906127854083df09041c541df88ce18cca76824b005a077c33091c528bd04ce25b813283db07b42838cc283db580c5988a35001a07b461383e5247907b651a81ed2be600320f6ccc7146a19f41de81ed22aa242c3cc41ed946a0ef45e941d9aac6589a054c2e104be1a648e2828f0152080c03e4177891205dc2b984cd20d905de516817703b207bc95a4195832a28f40bb8a2d04b642ac0f68591116e29f212dd0ab04b505de0bb8a2d03de076212dca8f116e29b20f7c731146e22dc517417782ee07660ca8a3c82ef13340bb90db013641ac5a68a2e82ef07643d08195145a11bc26684890d8e05dc3789235146628bc51c871b10ba28dcaa385930b1627cc51882d72c3d05de0ec87a1032a28b426681770a661a8433f86c7246a0bbc5198a2f1472587c8ee85490f121c6c15485af13f628dc2c993ff13e6101c1f288d304ae286a0f6cc910b2229b20ecca2d02ee28cc2c586c5146105de0bb8a40832b017c37841778b2228ca0bacd73143505ae07a8e128223055462d410da57e1ca440e40c38d7e21b204fc2e504be598a042c0c3148200340c285b5013e0214088864f079237aca1188fd021a3c2a088c0c3148200340c285b5013e02140888569142e1adc56b83ef07be3e2a088c085013e2904006878d11fa1462061c0c3148104360068c9f02262a9c2c98b948187027c3c8808504c6215400686f881435494105409f993e2e2c04f8ce10cf62904673800d02260efc90e8ad7121205ac4088194813f0214670884d1481021664f8c79082613a404281d9013e28a40068e7313f256ac443409f98f2)) (q (ReplayFast.packedGroup 6 0xc3c25e923d0386031c0f085a1014608dcb01850303e2067414383b7013a0d0c08581190336114c409890b00de1c1c3a8823d0822077479f8f8303a204c20eec6ef03ba05c49688c40847b45d427a406f9bea01bc70d42378e0a1c442ed81090a6107869a581d326c2056c27b908d0e0a2ef44a3837c838705ec0248031001a48f425e80e11aae07840e181d326c2056c27b870528aa2aaa0e1c5a10386028a0f0c17b2095077e9a58501208d04be2ed804b05fe114a084c3f9025d01be6ee907d1c5900c6024817b25d200c43e283871be900c6024817b25d200c4084806f0f1e2aac7234109809200c46ab817b25d21afc054caab209501bea3c8d5708fa00340f88699011203840378277015216840e3914123c6028c841883d0f260ad2054c1d326c2056c89b403183c20124a3c800d097a05ec97480e100ba02a4338878f1bea391c71e80310712193c0e38fc1083102a602e94790d3200340ef825f097a07c404480e10fde098423f83070212056c07e81d30152168403d80a30eae1d4411189e104fa0b22084c00d060e1b941a08109040605849b0838109de16120f0c04928f203843338669109600c40ad8b748063003434c81d30152168486b80310145077e91d82b72879070ea448aaa82f701240de90bf0f8904c61878363029204c4400884f21960db4a188f7d038605ec7bb41dd8b221bba0e8cf3f02b60d3c1ac8f831eee272c981854902a501260248f9a838708d411c8f7504f63df20d0c15f2a31012602491d901c6056c14a419f8dfe1c24295417b856e237a08dc11b1fa504ae3fc836a82370d347af8351201d012682591d91d760644024817b061e0ce41988fb302363dc4814812701ea06840958fb51002206c08c8f2d25de3f7a0bdc15b01c6108a0abc75108f61df209fc54b02a504660149378822b1c0c41540a5814a3a3a06ec46b1c4502960c88f5681471bdc006405d81c606e461e405b8376055a02cc18d2b7d015e2f887d31bee439470840118c26072a000c00100223b9c06c90368023000402d80d300ae40e40088f590092390c02c88fb01121f147c4819d226640eca4990372c52168c6c1405980023aac06e90368003015c81c823700ae00448998057207200447ac80491e4e03bc0a380a3014a04fc11480010a86225c3f88119061e52aa000c13f0452029402e80a300b2220402b903900223d640248f2701de58a481d8115053a252c3ff8b4d02c240dc0bd8ee701c6000484181b5157105ee02b903900923c9c0088f59085e4daca7090328003390c0f087c5207a000411d800a822b004408a8f58827f02940518057207200447ac80491e4e03bc0a38035008a1f043fc829d022b586c0d181af01c63e244aa902e814b028c02b903900223d640248f2701de051c01a8045201205ec7e580a50f8223b43fc902f053a586c0d180e3058644e47c440a5a012015c81c80111eb201247938147014a40c4b148543112a225c3fc87f120fe0d948ff40a380ae045481c405980ae40e408a805880bb015c051805d002214a451840a380ae40e40248f2700ba04fc81d962900223d64a478489093640dc755845b033e3e2402c87dd1102028c26e8ee70956124a02cc057207200447ac80491e4e051c01a87fd113253e483f80590a89067e07781a3293a45bc14e413f80ae40e40088f5900923c9c077918f022b116c81b405d80ae004489940598eb208a41b492612011015e02e803d956200447ac80491e4e00f423384632066015c28a88e080af40c481b80111eb21ffc4379476807b40dc0088f5900923c9c0778147006a01140b18e490abe140c3ac812d10021ffc42780592012015c0e18fcb03de002c06f8239227a113c81987f7007901660088f5900923c9c0a38035008a0d4c3bb800b207a037c22e8d6680af0c3c0088f5900923c9c0a38035008a40243cd82a90016037c11c913d2962117481881df2079012681b80572a2e3e2406980e31dce012481c80111eb2067c07a9133096651cc14e404980ae01d4024405780ae40ec0ad8b9880af00447ac95171f1203d402290390296116c02b80591d564dcc3fc913303460a7202cc057207640e40088f590296545c7c480f50c3a40c402c8ee7033e26b43ff91330539016681c9517022a004472187c5037a4ba48998a310b46006202bd03b2072056c1148059027e3aac30e90311522122402b903d102a0154819413f8452056c09f8489091a40c42fa80a50a820ccc50f903c827f016481c845b00223d64a8b8f8901ea04fc0e884e3226622040d18a0083a3056c9a8413f82b64d4402c903908b600447ac95171f1203d40ad9133034605ac14e86170ffe4de481e887103ba16aca349032822b545c08a9031027e40e422b80111eb2140c0ad8e431f1203d429481a3053a1ffc438823d02d607443ac903b0eaa4de4a1190370056091c0468a91091255d49b58ee70f8a06f48178aab0fde02a49b893032ca9091e09f90390a0600447ac8f8901ea068c14e814b022a40c422b823d206e4de40b587590ff2056c0228eab26e608a41c081dc847b04fc81c82378b4640da0e8c15b1c861e94092413f822a40c4281815b00223d64a8b8f8901ea012403d84630a9e40cc81b81a328ee21cc401812d02920e0480440499c86012208ace43022a119c024d03b02b6169c02441158022) (q (ReplayFast.packedGroup 6 0x39c86294b50396553c0b180ed0efa05ec34c80a70d9a126c147802f138e525c05091cf0bd243d20bdc0bf01da48642b94151a0423b847a98e27203503b613180bf07660c2c92c808f0f221f14aba87ab125a09e205fc08f01ce05940db81cb02c605140e685a112d2545c4c0954f19e6098c479879111f659cc04581bf02f6088406186b90f623b04b118dd7059a00040058183014203b408385d10b9a0b5412780bf01ae07ac39f8fdd1e8e3f1c287815083d723147b981f520550756153874b0b2609a20bdc79104c6023cb398165036e073407381cb02c606fc47990e902f506fe39985a882f7023c073967302ca06dc679869907e2215c3c888fb2186072c0b1954f2226110c29485b882cb023c07382630f224ba491e9249011623ec479830b104620b40c1800d01a32d944fd40bf9dee3b8c780817b1d7e13e418c8b6e816f084c812408f83aa07ac125808f01a2152c2c281bf1d91023e0f580d1037e023c0af81650aa22604228408f81a207ac12581bf04c60ae44cf828d0f2202dc586808f0ede1dd41568bbb07661c1c1ca81fd02fe114c53840b7801606748148239099e12ac87d93371fbe02dc78180bf23510ae613191c503aa15c2125c1bf01a207ac1258a59148e0ae4a4284c48573152c2dd424b8a32152c2dc41eb83d6098c4cf828d011e0eb41d9895501c606dc0e680d1037e184c52c8a47098a0a3419181f103fa0fc46f89409280a53bc2dc41eb81a207ac1469401247a492415c824b2ba10286a5a80a083d707ac13191c503aa559213cc9f303ae00020f5c0d104c6129c58383b281a306fc13181eb0e0a0eb41d982fb036e0f2c39b82930cf259744cf80d104f2104487f85951972189465942798d7a3382068cad7159a2b440688ad280c709e40318cfa85f7098c0f5870507660eb40db94b52a4a0ae20f5c355051a07ac131965d03aa291c4cf836f06d60d1c17d863706ca40aa1b5c38306d50e26a98933686df0dac131965d148e267c146836f05f60d1c1c1d5172ae90dbe4cf82632cba20da1b5c28d133e291c131965d06aa26041a382fb0c6e0dac41b902a86db000475381931e490dae146899f148e098cb2e835513020d1c17d81eb03aa20dc1b2cb892a86182a1acca43151633721aacb0d24c106fe14681eb04c659740ea8a59148e267c1aa83e506ca1c143a687550ea60ecc0df912d12f218dc262883714a6470c1ac81ad1e090d9e2c98cb686cb291c3d9435b82ee28aa1acc47515a90d56b229248869b02bc516432584323b1a18fcf1518cd0c5e5668ad5158a194456042c9879e2aa213ccc690b36163456c401d8042007413c80eb01c6258a13cc6b502c218b4164401d8b5200740b0862d0dbe0d4c13c95f31a7d0a5601085a10b0a0a542e2401d81d60724071801d00421b7c30f935d1e690076a87802100390bfe86f895507650b5e2a985550b0d0b2634686d682b3056477742b7ab0a16a215ac5551c56543c2aa80210dbe18b407189630b7109f62c394e8842b00842d0950f04f21714155827904fa0852155c5b914aa0a561e1801884fb09e490486890aa615540108a0f15d245da13cc0150ae509de1e882f70e8a17f2060c43f018214a2138c43f0182130402e8528841b426c3a9820c847f12f4006921b0f1a122434b87a916ee0f1413882770f8a0a0414382792ce6039caa795771ade072c2148155192226747638f7d1eea3e3c7888f831f2e3cfc06b8457047d09e613b8271091212f4006921b2a9e35bcb1e42778d2e1ea41e284bd001a06148ec8271897a508a137cac917a204a4650426187da0f5a12dc97b07d909660da81cc849f2c6482c844d20c9036e06d80d71d31036e76a80db1cfd091e37e9054825b0584096416b834605aa11fc1490c8908de093856a84631e3c118421d802a2d12035d5f300d507b61c387e0822b1bec08a40478a3a011a0f0c7ad19fd077e354831683bb08fc55b41d7801a12720eac7910e5d0746329825880cb01cc03241c383da320201dc6c70075066e38c882e82a30544455417d88fa12820aec15d070505ee5578ee282631a2c24f412d82c64b92090cfa720cd04767d1906c823705f410e4119869a046a070c6330b5102761008a1c81134044824875f209901be7c6818f1e55015e75781931e5501268248f61208a26247c64031809200c43e2817b1c8e37d40d4879104dd00c602e8049006206740bd81c300ae3e2c7af806f0146168404e406f850e3ebc7af819d01120384b01806f013b077c821406f8a060a047f882331ebe03d47238e45001a48f425e91bb03e20c3c0ce83b7013a071c11b806f0e0e1cdc3a887570232047408583310336403c40688130292242c0968801103623540fb81db24fa214c4728561130d047627b8f29281223847e9880110364bba08cc029287a047c155838109ed01be2818e47022a114c79481d511c24c8446a40578386031c0bd804928f200c4006923d097a0a0413c8287076e022407081e10b42071c0519603046e01bc1988119023a272c2a4852b09ca071c4e5800d097a46ec981802129de107c02b84610f5e460409085ad1e86214c38f835506b649d2090ccd327ba1bba08ec1f1287a0b2422986670e0d046614c830f0ea20e045b382432b3a3f7c83b8fb31ee20d640eb811d024101be02480e1011200340bd80310502) (ReplayFast.packedGroup 6 0x1abc56982830a961d442e984fd276e26f455141e182d6207456541d9914a07564f9805115822b1456484e927a61aac5594197832e2b2456385bb0b1609520cbc19715a62b1437a8aa904024afc559419780be16ea0b5c051158227cc2d0856d047d0146028819702d607548c68ac283ab2b2402885791595065e5648051159615dc563416b959222ec56b40c9a5aa2aa2061c57715910146061816b15ae03245628aa900a22acc4bd820115a5014691a8acf0e922b0c2d78ad5227616740288ad10cfa065c3a68929159227ccaa784e912be2a8c0f883970ef20e4c0f5419795aa269456940518f1e1a2c00a80510d664efca7e82a706f602549ae8596818705ac56b8ac5214e2b4c5548201156605ac0618ad682d72b140648ad50e422b242c68ac702d61a440cb87910b222b0c4878857159e2a8447e8ad1058a380a0cbc58d158e1b543d68ad50e42243c567819715a20b2470141978f5a0054492416b81922b545648ac50e4216345638acd0d0249042c889071586243c8a8847d159e449c0b581e10d8617cc879860315a20054569416b958a032456a8ac9159a1a04390859115861634563890f159e449c1e5923d01922b2413c879115aa2b341db88530b22241c47f8ac322a2073c43688690d361ad435d8aa115a22b3c879912311d20a7c18640c9958a53442b48ad301922b44725826b03e22a8c0b58ad71592065c1e28ab2832f1ce43ae89f282d71acc50b40c982d62b14a6880c915ae09ac56486f503e2426c5518ac312e22b242748789159a2b4c38d91dd246a0a2456789cf155103260b58ac901921b520b5c569243504ce91a8ace824b00743c040df876e43dc4c081d6814f116c0b5406b82aa3a440b18eb901ea058406f81330b423aec00581c700ee01e4092815b014e3a1c6c48ea308b6143c26c829d09f21ffc759887110de01ac2448499092a4dac48d8e7c814f3adc09280f50a1e0a743ff886f01be04cc2d08ebb0016071c03b815b028a116c26c8e8d09f2029c6c980351d6612640cb849512363a0a099c1551d2207640998eb681bf3adc0ec845b01be056c092815502c205140ea41d982c63ae20eace911d1a3a9c02280f5006a08e428791ea837f0dc416d8fd6832f036422d80450966143c0b582cf06d247aa092c15503463a42067d1691bbe0aec34680ce80d73a1c27c8e9f291e10840358ea0814f01e474684f91d66523c2108eb500d70fcca2e403381da0034715954f296a15d40bd80a7024a00cc03580430327003431782690b920a9a0a8c00d0d79010e0068cf480670494053817b001a072caa794b50aea03b471580e3001a002c0a8803320523c941b690231dc63a9c5f890c11886409480884b308b60a8c0ec8043091a0b3411d8233202a40ac9898fa88067054406980e3037e00cc005823900060034a5a954f03aa0f2462183a703263afc77f814d1e062fc4780845b2a0227ac85e886b05b21b1c3658f050c7e1f4c2ee8efb161e142c218419383aa0edc005800d0326411483681b104322fc456b8ad315462b5434f906b0ebe2e920c9c00b0472038c00181cd0b4212cc0c98f2b029a065c825845b17e241220cbc03301a639c423b86c7200e065c81f41938472064a0dfc00b1d6e3a0c25981bf03ab07d400041bf8472310c75781938362134a0a8c0e30c5e05440c981a71d7e06347414193801608e457a80e30006034c00681cd0b423c4c7658e95006a064c0a6800123b20f245f882631f3212cc22d8e7108ee1b1c34a8f91032f357499a8693052105660d381a31d89054600682a6814f06fc00694b52a9e072c715817b246a0e7431f80e30aea073407680a7024a0752053c17b001a38ac0e5954f296a03b407180d30aea054409280a682a305ec0068e2b2a9e52d491a839d01da04941254141a46a463486740a7a46a0e7431f800d0d2a029c79e83c9188644ecb0f947102820894878844723860544153874b035e05620a8c14701de00d42cb8151046e3454304819683ab16a491a800d0ad2092c34a80a71e7a444c92d81850f3e1e84aa0961f28e223640a081d50882044c103815084970034109824b02262814792424b99222b8c2c7859314cd084e5d48aa50b1e164c5d0918d172106fe006954f1c5605eca5a9235073a18fc5f8917f01da2e14814417b801a072caa794b50aea03b40bd805f024a084c5f881bf2519084e5f987810e5a07aea879235182905ee0bd800d0396553ca5a857501da38ac0f58781000207d439590ab0b8a1df43a78c1483eb023c2ec41eb801a073407681eb03ea0a0c2dd41f581da05ec00687810396038caa794b50aea38ac10981410b721304863883300160fc416c811b03ea2c7c2ca8b1684270f2413181cd0f02129c0ab91ad11920084168872d003e37dc2b9937f13de58620facb6502362a7a0f5c17b001a16a40e6417b801a553ca5a85751c5604940bd41bf872a310c8ec417b801a2fc41ca817b001a07342a58bf11b9a0f2415a91d9074a4b0c532871322fd05ee0068bf127da145a0b2c65b1af503b60068010814f3cf475e81930001028604780bf014205941f283e1037a03b40dd9575001a067405388910de1029e9a585a7014e4cdc59e40ed84c602840b281bb180202fcaba800d07ca3b22053c1611775028613180bf07660c2c38887050dfa55d49bd8165011e))))) (q (q (q (ReplayFast.packedGroup 6 0x20740c295f3000a01bc883856903d628cc4ac86e3142e0a04aac86df293600ac091821480df054440e81852be608fca118a330496064c3c681512be620740c29423019601bc12f8697000a16842d394912a9e52d4019808d004e00940aa8e5f2c42110c105852905560a3a037c28105c603a400081cb00da01bc0aa81a4832703b40c9424fa1a6092eaf994231922054440e8185146608561f78b7f070e33fc0898f0c83d707ac6488cb7042a08fe519823f18d50856432883e81c3354c070906e8333407c809419586b628ea0b4c161176a04b20a8d5f3001a28ca002d5f3000a42ac1e28151186616546124151800a167c002921b0ad205441278c7882a300140ce90ab078a09840028169033a42ac1e2818528460edc64f8cbd171613a4ad28113114a3c3c0cc888b091a39ca021c0ed05050016061921b0ad227cc5158043243642ac3988569032a00144fd86a30cfe0f141db8a41143628cc243825708e64c7a002c25f018e1304a47800524a60ff413d94a11139010e125804302a228ea021c8db04961e1c85583b724364bb410a80431406434c4fd84871466094c39c871d143628e451782f511ce16bc62a42539526289c53585af0e821072021c24b001a01b4021859516fd010e8558043001a236c125942321a607b40368cff07de3c3408985951921093e2ca8c6a849742ac90d824b04a60f1412742539a86351c10ac629042a0492127c7310496290465e8b8b19c23394619843716aa3232125cc9f148232f45c58ce1001a4bb440e8cdb0dda30ca042c08519a5013e0278a6a8487553ca5a863e8477043425c86e1021a003403683870b2645e491a82370f12043438e81d1110630846158b2109d2181c6dd8bc483a31c7408683b903a21d7463d918d179a0d1426842378e6e1cec84d8c84843300342f6409d941a027452741fd8a9655aa0fac27b068507ae25e851683c30c14a1e81fd067e090c4f041db801a378a0ecca3103af08dc7a7850b1e9907561f2806c839f19ac32d843d052503de07b81ce80c307c403041cf8cca501a0cbd57f291d05d6522817714fd05be1a7814905e505b62bf857714ad059e7c58ead032240b2056c0ad0e0d04ce1268d80821757cc14b401181e631bc00880e481e705d452040e58dd22902008c16100220f2ca3f91fd0c260decb2082c7037204fc52a40d1858e034206fc62d0dbd0326b1d84a9063d030e006806c817315f4036c0510172004c564857b2a1e2b5a028c01300da004c0288de115850146562816b15aa004c5688d6100a22b0426a80c30d72241c43b868508da032456687d71591032605c861b2031030e05c8ac502d62b540098ad11ac2241c459887700a22b0426a8685159e2c9c2ff90f301862b0c35f846d2031030e009805115822b140b58ad51ac2241c4598acf164e43cc2ff80b901ca101c80c40b980a22b04009816b15aa2b4c93880b9158624243e385a106fe132c2d240b98172030c8c68ac68187030c00940b9802601b656b857b1591004e0098acd00da2b4c05c85ff0c062b3c0648ad71ca22b1c9588a208193004c566806d15a602e43018132817305ac56a8013159a2b1402886eb158101b60288ac1158a004c5668413159605ac56a872100da008456384e7017217fc7048317215a14cc460801d111e35dc4f9810b01bd02e6565806d024a0b5c36f406d80a22b045628013159a05ac56a8ad100da0e34561406d80da2a8456886a300a22b045628013159a104c0b58ad50e4224f449d90a715ae4c3449986eb0e2a241c48288ff0bfe183c30890f310ee22cc44581cf25620e6c56384e70e860d246bb895721fe14e40ed80f3062a0f54180406d80da2b0c869805115822b140098acd02d62b541c68ad080db004c5668ac502d62b540288ac1214e2b5c8698ad10dd617fc87992b10bd62b1a009cac900a22b040b58ad5158a4c34009805115822b14274816b15aa1c843c28907120a21dc03686bf0d721acc5618acf15a22514203925501922a8a036c0b91542004c3c7805102ce2a8c1c983fb04a60fa40364167958a24142748ac502d62b543908785246a032456740b9802605ac56a805115822b1498688ff114202e48f08ad280db0144560816b15aa1a14483806d22ae2b3a05cc051158211cc562954902ce44c419b401380a22b140b58ad501722acc0098aa115821a1467f92a915462b5c2c68ac704ae11cc390834b02da2b447018a210a6a2b3a0b6c5cb15ae0144560816b15aa1a1430c88cf159d02e60098051158205ac56a8685158a1c844f980b9082a1e740b389052b2620ec2038393154617e4242401395ae01440b5829913e615cc0cb87911552004c05cc39303ad004e3a28ac509d20144560816b15aa1a143908785127a24ec2c684150f3a1644563816702de05b4483890511fe564c561803122a20be420487bf00261f9c43980b91342369c77c895f11ca10fc55182f1159e07c4291912106ae3b0a0cbc16b22022b140b58ad515ae014456086850b222b0c3ce8905120e1c842c68ac7082a11cc27487851566065c567843f0bf624920cbc5af0d4a1d041c8865882d701445608ac502d62b2c0cb81d9115a075456690ad0bfe18c4569909123ee2b445678689278107560f081d481db058407641d583aa2284398868f032e05ac5658051158a27cc5598ac909d2) (ReplayFast.packedGroup 6 0x416c22a88290fce1f440a3814d1ee2503c81441218a062a4407380ab004e2dd41438281001651e400185a1056e0b5482d8f3b02d63c0c7d980d7046608dc7b8812120e658ec22b8c3682433e6c281851f024241b211bc8e1028e1ffca58906c84633d040d68eca82d309ec411411782d208c43a88f71036606ecb0f8117026e41cc825906d0b46173a08bc169001a41cc08b906c82d305a47b842319ee204743268169836605a47cd422d839204fa002c00504c900ee002803a84430014368421b800a0f7210cc0051711085e0028976842b001425d4213800a16ca107c0050b0908360029100840f001484641eb800a27520ecc00509ed074600282168373001432741a5800a346a0cdc005147d06660028c30832b00146454193800a32b20c1c00519bd05fe0028d2282f700142b84177800a0f220bac0050ae505a60dc8f030a0606742d0906d0b52036425988290a3e1f9c3f6906710be221422794b71f4e13741f9905b09120ada065c00519c5003e065800f246a46343aa954f02d2588c03890bb24b105a6aa78cf32c45032e002800f120219a432d9235231a1d543c781bb07ca07240e38529123e4be4b11815310564394981810d0b5214bc2b984f70945003e2d3918d23ba003c0658175019624040b181cb1c56039c52340cb8a9224043aa878f104a0f9407e810d02d24294065417582d20e84036816b9f36069c7814169a77e11ec2d8800508f646348ee83b7079605a46178c9b19c6322465c8b390e42201a0b4c00508f614cc91a89dd160a275206ec16301b90546249803081fb508c9bc81f101f90506002823c825f152421a83b120e1048e0028c23077a32b2089c005041a0992086c005001a0f2433a8000821700142b740bd80e201d41e58aab0d6e0ba405e40ff8b22307a079c3771a4e15d494f4043aa3a060c07f8946800b57cc0218005092d03a6aba817f106900960168025025d032e10194e4813f056c98395171c69027619384a681271bbc65e408d81ca575c079405f8d6201f4311827c809f0f3417b82570f92211c15790f906ba0d8406b823905bd0016187804f00be0014006806d011a1624a29408d801a001443e405f800a4664027c005009e017c51a8a33214e01ba02fc04f061e017c006897a809f013c1878005198a32e451e800d017101e62be8cb680bf0014027805f27da331202fc05f00da013c2be93ed1971017e027830f001a4fb451e404f861e0014021800d009e017c0e18a1b045628cc037c5791459017e187804311960034293404f809e0c3c021800d000a28d42bd8a32809f0c3c1658043839a0016027800500be15a4021806f277e46340ca406f80de553c03c800500be15a4021808d02ea04344c5407980de01ec03c80750086001435988b5286e11ac40a81cb19e657cc04f406f800a01bc35f9471011a024c4638140812701bc002909b0dea017c35f92350ad2010ca5d90d123d20d64af9837b1bc640aa046c20f000901be002805f246a15a402180e921560edc03780cb02ea1e24274809326ae27ecaf9810d143628f450181db013a0bd46aa82571d9e26fc39d871b08e6191c0464093808628c402189f300be15a42c7817480df010c04989f300de2632074c00501d222d4049810b021a0fa2085c005246a03a435986890dba0b9c31e94508127001434486b30dba48d422380430f1a4d5c5d18093147a2654af981db06f6165a074c00500be48d42b48043019605d41ac878909d203a44f993572be6043450d8a3d0336076c4fe8a31137e14dc28940e980860674116405f80be16a204fc1db06f6076202fc09f04d61bd4002805f2436058c25287b30f6e039caac8cf312ba119c2b1855c813f001404f80050b5248d490d960500be12f402180e9231a3dbc1bd8de305de51e40cc8a4c81d3486c021800500be16a491a83590c6e1d8c0b184bd02ea03a44f9954f1ade38ac0e5855d01c64774b0f890113f6496c32d866b021a0a4450d822102e60bb2074c1db06f6409a065ca6902ee319a061c3592055027e638964c8087030c0068043000a1acc50b8231116a48d4463810d07d2027c172821a8187010c34480050d664efc2d093e7003222d4a879235118e021434385a100321b842c9806c810b45dc72691ae808701bc021804f0dc1010eaf9806f0086001491a800d010a030c10989b10b26032c66e8005046e074461640cb800a1cac3a690a7085a307a042c04f00de0214002800d030a508c021923501d23e6c3cf80ca81d300341c340cb9e26044c0658e011f3a42a410340cb801a090a042c005001a4ad437a85d480df04340024043993257cc0218c9b009f017c0024043800a1d6411d4005800a03a48834005819657cc037812301d2021400295f30086066c065806f0f12280c5178a2b146e28f427485ad0d06104c39c810b0002013c21583112b5e1592027c0011406066c0b4831d1f5237f480a804f0e7205420b4cf25140e042c214804f1e6105467178313063a54e47d488f11bfa58743b240e9878a01bcaf980cb008608640744123801a03a62ca816a8197010c208408d8b5e1cec3534085abe6508a021c06f000a57cc042804300de57cc2ca8ec90c620a0c12889f3039223bc09f404380de57cc006806d00861972037c06f0d2e2ddc00295f30e56093c2d3816902f628ca037cc9102a2)) (q (ReplayFast.packedGroup 6 0x14c1468aab266e0ccc02b80d081e72d945a740758eee2b72039c0732c1e00f423d90a126c101ce9b08d3b03e20edc0b1807500e607340db80f30f220c0c05683b30e060ea42ac40f38326039c0758d3b076e26ac1468a4714b208244fb84c5267e34ec1db80eb01ce0a341948a4700e601d40f889ab25ea0fac3b780f31be2197c0ee8335080222f4220419381ce03ac1db92f5148e477a0a9c3bd04ed04b6071815282271cb40f8812d296a553c1bc92d681d3021484d402581d21d44012410d853603ee51880cb8196140c76440cb819603ec51a80bf14161b0450d91df1d0903ee07d80cb81961d343db8a1b14160bdc1e58503032628ec17780cb0e9a2ef44fd810d03e22fcc3bc83630bfe4a044d940cb8326066c50d811307960f9c51d8a3d141627ec33e871701961e2a089c1930226044451a81a10afe29720d0c111146a044c0d0857f14bd06860cd867d022228d48ab81130e2e1cf429d80cb0f2a241445887610c0e15fc52d4193809e131a0c5c32f1c1906060078110809f543c3468a1b21a627ec12b87590d8e12040cd8a0b14821d1489586ad1bce245448b90ed009e468c1088a3882fb00743bb83750aa60e2c36f413386be30aa065c3c704e9030e51e80c300da2ce40998bdb07b205f4065818127e224443e189932bb62e1a0c0cce502fb04cc04280c300da426c5128c8882672ce406180cb185e19f4099806c817f0fa405f40c39672032c0be80c30cfa08546178bdb079a0bdcb498721193505f6006817d072648f41e58bdb0822032c2618cce82fb30bc10a8ce50656032a0bbc1f10a1105361f281108267452c23c4111a3b602feb0f80bf0f6e044445a81330b42006451d40bf916a0534099961f28e202fa0a6c14d010a1eda0a6c1332c3e51c40a68adf0b162bb20a6d4712c3e04cc1198133166e51c4b0f8133015e189c1e981731dde47e47c640bf817e2bda099d61f05de1684099928d0f6e044400c8a31143628f476790490a6e28ba099c06d28e2067496f91572c3e1edc946814d0222062c224956903022c3c1138b650db102fe5378d4c810b04441f283e30f6202143a9874d0eaa1c1497080bf296a553c099926102ee0e844bc81fb141e03ac2239459161e075c297874a82ef0e2c0fd40bf82220f8c09983a107ca55a405f413382660754088413382220f943aa92e1010a1d34099858f04dd04ce7a081a70b1e3b140719575218a09a47aa4111a2761d5489481330ab651c48fc811106c61d4c45a94b52ad20894005811b05b22c42099c1110e9a48f40ed4111a25204cca3880850ea61d343aa913b02ee0724088817d1eaa143c28a9025166640720bed23d06f505de2ad91f900da55c40b6d0111dc606ac7aa414da5c2395a099c74d0c9a0214099814d026603ec0424133810a030c099414d845605b2099c58300d903ee2c189f281870f9491e800c810b44ec3aa8b2d0eaa030c1f280850f1e1ec43a980fb0d1a02543868639026605347698fd9096e31f20a6cb0f1a2a08445f44133a4a242c413f40fb8eaa1d343a980fb03262f3c6538cab19521c5c33e88d72a7e0b4c41381318782028207dc755165902163aa8b2d0f1e1d543a980c30f620f943a6808503262f3c6538cab1da232a2042c68d13ee1c3c04240c38eaa030c098874d0eaa48f41bd88272021030e06187530e9a1d5491e837b104e00347e38a1113f6084453940c3a8e21d4c3a687550dea499c99b925101f62e8c91e9377104e003406140fb8ea6228c3aa80fb02632b1c59683d9179d03ee3a990b124a2499c3a687551dde03ec04482ef02660534057813115d905360988b588267345c098c6b329d103ee5778b5b015e3462012c7910782009206fc7172d0a599c922408d81d64d92034c22102ee0002031c47b0239011e02380e301ce01d40ad90a10392169c2ae81f700c5011e0a68db90b4e04c41d5804715224de4102802b277207dc4bf8a5480c716e486c817d1e2a018a023cdb90262545c1d585530b4e05340ad90dd26f2508c01580fb0f2e068415b806901c2395431680df2a1e52d43bd808d02660ba439b8047076e27ec5f28a2f04363de43908a492c8d01a66dc81310b4e4de401585530756056c86e80fb03420adc461814d047a18cc0f780690e9e011c64a8f15149508f611f917f1cee1c4a0d0c8c30952423c21287132a0504c60d08db90b4e053411e8d710262092c12086f08497118c0848445088225fc7789063167e1aec4b642419de21302098c2ef246a4d5c0898d57166604c45878a5c82631e3c07086b3026222ba11fcf15149908f66dc85a7034212a40a685e68477072c0e982378b420a6a119cd210b1e345a0a6d4592352545c0a641f78f1e1d34367414d8b42169c25a41478482317c1634121a3b2039c055802728f2000c5ba82870502002c7cd8f3b1e063ecc01a80d70466053411b812120e6053c44487cf2c76206c21385bd03ed04860b191d901ce051c09081d2846f112c210905b08aa41b20a3d1d901ce02ac0138b75050e0a0400594791f363cec0b58f031f66035c119814720e6053411b844b08ae108482d42379e7641cc0a7803528f23c0c00187c111121f8cb1d84df291e18ea0a6c30f063603b48144147a3b22dd4140800b050e039c0558fb3046651e478180d71e7600d40b58f9b0046009c001958520da) (q (ReplayFast.packedGroup 6 0xb0c7bd4151838202543e294b52a9e07340888085246a03c4067897b04ae090c34a412f839a038c0e581630b5104ae7cc800b1e823a547c28f951e26143c022907f047204aa078c085030203ea063ce0f1f1902fe7ca81db0015025685f806d012a06a40d381a31ba601746cf409580da37bc0d781b11b9e01746cc408f811e168c5b9408f9eb63f3c7748fed210a402a032c26900360dec0328095001a015c04780e52021023e05f809500ae09a40068065033a0dec00d879105323b8c4e18ea7011e03c4ad8886905c64cb2047c2690036019405f81bf06f60254006819d05323b8c4e18ea704c64ba41da826d05020a2c37e8e3103e60b1c1229119011d02fe04a805704d2003405f80e5018e03c600686f0812b019413480950432006c1bd806d035e3d5204ac26304d2006c1bd806500ba025205fc26900ca086204ac06d02da007c47c925880cb09a4a118095037a025405f806504d20dec00d819d070a3e147928ee301e2021c0bc88090fd203cc8114095839a01b405f80950b3d01960db8064817f09a4006806d06f6006c3c880650c5e04a43e2908a80cb01b4134837b0036019400f8ee3035a3d5204ac2690b421e44050816b025e44ec05f814d012a01b44fd837b02a109de70081a3238501961d087910f8a0192134c3c1007e04c609886051c56056c4c041e7829a079a10cc01b1091023e521902a80bf023c94f83ea802f053400b805e83b7303409e412982aa00ca08ac163006503fe61980ff184903a62858f6c8037076c13480e9054e04a41348115064208648bc801b0ecd04a620882690b2a04a2050c6c701410236363808c82271b1c0894005974600120bec17d0009013e027800480bf017c00240bd817a0012121c6c70485079e0f3800481c303840024275852a0012026c04d0009007600e8004824b04940024017802e0012137d6630009005600a8004804300840024217842e0012135d309000909962f0800484c3434c002425b85fa001212bc39d0009001e003800484ab0cec0024097812e0012129cb51000902c6058800484a3198c002421d843a0012127cb490009093622c8004849738dc002424991a20012120c6c70fa508fe3dc8004847b354c002423b92c20012119c91d000908ae2c38004844f32fc0024225aa660012110c6c71d61086e959800484230dcc002420d8bee0012102c62b000907ee430800483ef543c00241efa9d200120efd1a5000907763da800483af4efc00241d5908a00120e7c973000906fe8ad800483571b1c31f41a18c4600120c9c6210009061e30f800483071b4c00241738d6e00120b5c6b300090536346800482870b94002413d8dbe0012094c1db054d02160508085226903a641381db0b1e0a9a057c0eb13f5028689d80e9015e04a409780a100d904be0a681c2814302842c9858f168e06045a1412981422cba057c0a1165e02842bc8b2881430284057928d07ca04a40c090a718fa01b42c78c7e8253028494683e5015e429c14c800512524b7c0c08085246a044c31a8b0e815f028494683e50399028602b81cd022a1e4402b8085014207c40a1812f21360a6496f813d001604a42c980af04de3b12094c303053231f45e583c103c204a41848b7882a3378c1a68ee281430a6408a8057010a426c097813d00164b7c0888151074202820a8d54f06f6426c00292351bae3f6c1218b0f0d961d2c815413d80ae55a2097c05700d904560c08af9039902fe07480be814f168c05340f3834e20a2068c19d037d032e384811480f30f2c30640518ea212fa009c7510e69001664c8cb7000a33842bd8012800b004c03c8051000a253a03cc0790027032c06886410025032e07980d11a9a04bc06580f30026060c5ec869d18b104be00980e914e903ce009858f01a232a200dc17300360eec17a864b0c920e6442d954881a3004c0688cb70b2a3382068c013231a0d9c64340139986004c51d80d119c204440c081de81a332dc0688591190d0346661801314760a6c51d80d10b6203ae01f800c81a30034056c54b0ea20724097839680eb0c0c19f40659352023a02bc085144500f608d8b1f0b022c52008cb0f01e5003e01e85a700ae0194000800f11ea08340c2816a801f00f402b8065015a01d40078163039220944e5824929ca00441f581bd1be102b62d08549021a553a03ac065007a168407581870c0a1524086406580ae00f4050826301d6061c2a98a0706060bfa02bc057078203b401e80650aa6169c03a83530dbe45fc51d4057807a01942a58775001e169c2d082a501f60dd4039805722ca412a032c03d0b42058c03280eb030e450c2a483c101f60a6c30240738b4220942a4829a80cb01d401e85a706f60f0436f917f0b61004601e85a7209652d403d800f007a169c0b18aab0022207c0a88064801f01cc01e8111001e011c056824d049253948ef87b30e0a04f2056c03d0222003c3c7816301a2028407d8033047607c4073828d148e0ca43d987030159034601e80eb01a2061a039c03d00e603ac0c3824d01a30eac9814073807a0444007807301a203ec1f294b481a300f4088800f02c603ec1e0837880e700f4088800f0f1e16840b1803303be07c419394b5217202b40e7963680af03ec00c825a807b058c03985472c1e1dbc23d854f007a34ec1a9961f06ea1e5c2a6857501c6) (ReplayFast.packedGroup 6 0x4fd40f287f7269646a402981e101a62aac10f904e808707340da81b300b6010c58785290112013202dc0410c9a07340d9800d000206e42c0812325f201f2021c1cd008606dc0d9852526da110497c89970fee0274201810b013e065c06440438082583c020864d039a06d40db81b3001a0c3c021935f21c644bc0b4815b0c2a0d0a021c0b7033a59b402d824116ca046c54340418116018c640800d0082017c02183312c72003c1ed85a315e9010e021806320a253342358e4880c7022c00681f100be079408581570662018a021c043011600340f880a70ea21c1c339885100be02cc0bd9359013a055c1a9818a8167010c045800d03e2029c3a88e770e0d029e64080a7008e042c08e40a7814e010c02080b327ea1a548ec8fb70e2502ce02f80a70086022c006804101660cbc69391d90d2a1dcc0bd86731c1902ce021808b001a0d0c0f887810efa2d9c3a7820926b235d2053c0430116003402f963909e1010e045800d00be0cb4382870b0082010c085934b23b102763fb93590aea056c04a408b803601060e6808b0a8e042ca8b825903663cec8398f711e060104836404d89820132045d51700be079408580638a0606743ac80631e76045c83980ef1296116c836405f8116027405980a70116056c0e980e326b21fdc2ba81cd0066438c98380b500be00fc0b283ea816b046c1638b65162102ce045815b26b21fdc2ba90e30165029e9ac808b02b61fdc2ba90e3014e02ce12e828c814f022c0ad803321ba029c0238751101e042c73b40a7894e1df43c085ef067d02760ad90dd0f1e1d343d1408b8216073404e81b7001a0e5491e80e7011614949b086f2813b042c5ba4095ac720762037c14d04a2425c0f3405b827a002c8e19007016a143c0b7404fabae085a026cc39034a2fa40a98d1c808707c404e8706804b38040c88ebc804728cc0128cef1466008c2bd8024804728d402180230099010e0128023009e31ca012c023004a013c26340259482008c0028a35281a008c5208a33000a28d411380b88047008c07d80a11d91008e0128a330086580c52080a7004a010cb01805b0046030c034404380b2008e037802500b61d4404a854b01661b0c00d804300463d8a059c0a10de102560e6806f80b6009403780a1012a05d4aad86f0812b11ec0318117146a049c116406f81420252012c0b300de028402d819b01ca0094501872303361414520406f8166016c034806f017e030e05686f0817f02cc8cc806f946646340c0806f038502ce4fd806d0166286c0c283d3146607b42be8f8d146a06041f740b3a33e0284520405b80ca016a053c57b1469016e2f68a1b231a016a04ac0c50de102260748f690a1e4192042c3a100d5020e8498b67027901f6a8b852e80d707fc77781ad1ec1019e0fa852e80b7019c035805b00fa01b42cc838e80fb02841c7857f00f9016e02d806b0caa3242035c05b00ce0284041808500d601b4044858f1a050226100858f17d102163268085040215dc5f440858aee340a041c0670142164c036857900fb1934035c5a1003203c2033c18100d6019c2be864c80d7019c02d806d246a580c0c0864d00d615e4373890722a23c5c1008e0717d901ae05081ea80cf016c648820117a1016e02d80a100b1016e65c805b2c06030a02dc03b1912162c655400580b600140eb85a10219016e0428059830a006a025c1a1032601f2024cf83064a3df201bd04b003600dc116810a806f412c025801b038a19342d392f9033e14a40e3819d0a063e347b090490092411402280f502960a7405387fb0ffe1fe40ba87db10e2122401b8f2b09f2170c81f849b1d5d00de0ba8489208a169c8248111284603f43ab805913920ce480880891f6211945748037046a540400540598e3600041d781b904ce07445f085911c06136a025c5a10216412a010c0cb03f9006e036801b034606a4025805d1ec2006c03681a3296a00840e68067009602543e2805d0382038c0e5806b0582169caa780cf01e209dc06380b3025a09c40d5404b80da006c0d181a71d8a4b84036801b0346069c76281cd0302012c0aa81cb01a6553ca5a85751c564a140e680670b4e006c03681a9034e04040018eef1fb63c0475f800b1d060c3c02d845b006a053c02c8ee30fea08e489e406780da006c04a81cd025e019c0ac85a90a9605dc08040678042006c0e680c705de16a2010c06700da006c0d181a7004238ac0aa8ec48043019c00d806d0352069c777954f296a00840e6808300ce01b400d81a3034e0fb405f8ec4810748d412b4067804252d4aa781cd00ce044491a80cf04ad019e036801b039a040c07181cb02c6017429480950f8a01ac04181c1296a06a40d185a11ec23c24067818d1ed609440598067057e10ec12d8f648207031c00d4021803607340fb8021018d04060328068818f01b429e852d18a502fe970804d8042019200dc1cd00da031c00d818125c208c200dc0c700da006c118804b812a07340aa92e1113e152c01081f1022616a40ba8129121e02ca00dc0c7296a0254036926102564a140aa92e124b238ac01580230202040c7658f85017e06c400d8f8d02760d0c02583ed073e17bc3ab8243009904ae063823100d9031ea5a80950f8a038c02e81c111ea072c0a2816302a201b4063816d019e04aa0b6c06d1e82031c7c2835107e2)))) (q (q (ReplayFast.packedGroup 6 0x41248088f6102363f5428780ef01a208bc5a6933a801309841f84001801255d400080030016001400d8237038e0724010801704c2010402e8139002242c4a1e802f297e05d2008c00b003608dc0018005001255d4130804100ba0fac00c8001029a077c12780b10021008600580092aea000c002802104c20faa010c003001600140049575006206fc05440198006002c13a801a8003002400d9575004e000c00580050002072400c80ab04c22aac1f58fcc8033002c0e48237000609d4aba802d005600140a6823b00321dc408480310c760af200cc00b038e000c00c849b083608ac10e4019801608dc001823b0392009c13080cd2aea00141f58aab029a00b4126827508a6071c202843304563bbc5b28b4f09664112005c10b004200640e6800d007e002c001809707d602a2010c00116ea000414091d88033000402d400b8006050c005823d03f5002e001800b0286199c001822480171e3c385879100022aac1f58dbd1bde063c0c68e39012a362a004c00d003500060048001003608dc001800500164c1c020400b81d6006a004c00304c10006085800102b6039c0e98001152200242d08003000a0a6c006800101ce056c070820502e64c1c01f8040801335c4000c01b00620034187819d0006056c0008275000a08dc0e485030016008400c802501b63b947f4802906664c0c1c089cb1f5608a4248800880533e1c772819d000627944668167037602940a48ceb0ffe1fa40799034804b00340ce8003004a3a4c7638f7d010205744f280490472059c16e81bb053210e4020933700e900960c88e9b1d02021c0ae800d033a000c4f2823918220b740b3829905420fac74b838900e9008671e8df50322363a00cc00d000208dc005815b000609d46df85a903e2152415493ab0f45002e00081c9046e000c002815b006200340f8830f06720cb4198800b0032008401f800307d62aac020822b1c8e3bb48078ead1fa63ebc07b844b01aa1eec8234021801a000c02740198006433410690b3037e42c2005c00d06620ce40ad8001046e032c001800500623e7c7f280610eae0034187819d000600fc132826f07d62aac0f18faf1dda3fc42eb80d700110006005815b03a6032c87180192322000200cc00d03e2000c19688e30466133a005cc81008e0472001c00b000600d41c280590b4200640e3803300424ccc065848302e23e6c2d39329001600cc01a838500b2168400c800300d207c40e3802500424ccc020848302e23e6c0ba955b0d323d040228ab90b4e047c0158503005243942218221037a4c0c7cc8f951d963e147c88f9d01b200e427640298006002c01a838500b2168400c81c70066008403481f1004a047c0148529005616a40ba93330082556c221807b04464c0c87292550d32088401b811b01262f540b890ef1f3901061f58aab006d00d600585a100820a6c020800d03e2000c00581c7004a00cc01a841100ca06645e28c2f01fe037c06089dc8083010400140358066000c00580350083545c00d40358b4208b414d4033a60e000a012c78f0eaa20aa010c5a100b200640e380208007002c2d080250066016400c8181000606ec1f5822d02ea556c1394003801600cc02c85a10032060401280350082000c0ba85e501260504aad867d272e23fc45080ff2b921b6c3214041806a002c01980590b4200640e480250b4e071c281806903e208b438080ad1cce007c02e8175028e11942448b0f0082010c0b88c1e8087002c0c08cbd012605fc6488e3b17d501067cc8f931e2604d47c84035801600cc02c85a10032060455581c9004a169c03481f120924114001822d0e02399c046805d02ea11a42328dd9091240fc02a90408007009400585a72092411422d8f2b006a053c01980590b4200640c081c9038e140c0ce81750bca13e4087903f09363f34757801f036a42dc2948f610006420c11491ea806703ac019403b96ca02ba019c01b006625e424980250f2221a40ba40338036007c036803324b601aa019c03b006601c4005801b003e01b4050800100ca084c09f852c8077006c00f806d007601ac1d08130807723d41e08980804b002c2d481150b4200ec00f805d0036028c01281bb0302147c29084c1161e04dc15e403b801616a401d806d0082002c0e4800f022a01cc101833d06860a04082917f0062037459e404182c6002c08a91d9036e06d4088904b00e601ec01f8aab05c2014a01dc163033a016400d94b52a9e4e143308085072900962a5820e80170104021864d004a026c0508069039a4d643fb9357246a4d7c0d5800b0b962e048cd40258082010c050864d00d200ec0e6960f26b21fdc0db81bd03760f9c000923526be1e9c0d5800b172600949a58b808077010c050804100760854000403b8002010c01d80410c9a01340ca857f00860284b0f8122809b010c05083bd183e010c8ab804c807700ec0e6404d8082010c050864d077a04ca01ec2c716ca00f2021c041008619347e281cd001a583c026935f21c6056c0aa8067060e016c18282eb0d320acc15881c480b705ec090404d839a016c0de804d07d6010412f81f9008207342608841113a09040bd917e80b70104026864d039a016c555966d03d1016e020864d28ce2e3a026c04100c9010e0208065009a4d64021404d839a06d40db81b3001a06740208557001e) (ReplayFast.packedGroup 4 0x23a00cc003040e06fc6f28aab011d005e0e6806900160004001819d0216007c108825927ea1fdc1248aab07462432003c003029a001c005806903e2000400b8183039e00643b589308033002c003806906ee129c00c4017800e002c0348377002e574400cc15b068609ec1a0401780d2001c005837702be091c0fa905c800f000c005806906ee07c40098007030e1d3c0b1877e8027000c005800104ea0612008c00b000607da003c00b00d20ddc03880770002000c00f821102c6056c12c81cd03ba45c40ce807900fe50f40088013000e0142008c00b00d20ddc00181dd007a3202005c0690002000c00f800b000a3c8c12c81cd26b21fdcb07852526da1c143aa8753036e155c22282230022056c1a1852f04f606fc08581190bae361458a40118006002c00290e300023c8c3a987052c1e1fdc9ac816b0f1e01a40a681ef124618f407c92b8801701a4001800b02c600449ac87f721c64d2c0374011801600040b19385003e01a400185a700b2038429281c9046e01cc135944101061c143888531002e3eea005c0012a2e000400f8003001601640db81c7039206d400b81bf1556168414d85030a52000c79590491ec2034427c904b207e05d424a826b21c9002e000801f00d20c3c0018259039a1fdcb07819d036e06fc55583a31e56)) (q (ReplayFast.packedGroup 3 0x2c000801f000e000c0768161001e00440f88303270a015c041926102fa092c9ac90e304a61e0c1be4013801a0e8c01d4011801e000c0e694b5003a4982005d5170001001e000800b01f2001c08f400b8016000c0e78013002e01a40f880010022041c0018173000e002c10890e303a602ec0c44017803200460088013002e001c00580030eda438c09e401980d207c40008003020e062404c809104d6002c00180690022004c00b837500024db410f81d506fa007c9ac800f2c45005e00b81cd000e002c03480010006007c10882590fee438c0e98019235a320200cc19d001601a40018019068257440c38285017a) (q (ReplayFast.packedGroup 2 0x553cb39816304c6049412a94e302ea0322006c007247a00040018011001e0054b39821b001a52d41288007029a0a449d0820a801f0194003400d8022000c09e800f0016000400f8007001a071c0e48275046e0c0c025823f0686020c94189910a510046001800f0016001c0008259039a1fdc1248012801f) (ReplayFast.packedGroup 1 0x46000400381b7000607340028008800f001c00580eb0399002e0038065001a002c00080070f22000c13a80151c56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33526 : (runProg 6 (evenMask 217) (s33526,get4 s33526 0) p33526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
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
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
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
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5988 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h47 h64 h78 h80 h86 h91 h96 h104 h106 h109 h111 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u80 Z758 80)
  have u22 := (R u86 Z1076 86)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33526 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3428,Z7689,(R u1 Z4 1)⟩,⟨Z899,(R Z4778 u78 78),Z899,Z899⟩,⟨(R u65 Z1700 65),(R Z5480 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,Z6366,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z176 1),Z3691,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1116 86),(R (R Z4880 u78 78) u109 109),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u117 Z1907 117),(R (R Z5601 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2758 53),(R Z6727 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3874,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1256,Z5051,Z1256,Z1256⟩,⟨(R Z2162 u46 46),Z5705,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2936 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4370 u32 32) u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5345 u32 32) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u47 Z2407 47),Z5867,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R Z3103 u128 128),(R (R Z7342 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3501,(R Z7721 u104 104),(R u65 Z27 65)⟩,⟨Z966,(R Z4817 u78 78),Z966,Z966⟩,⟨(R Z1760 u106 106),(R (R (R Z5511 u32 32) u96 96) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2698,Z6494,Z2698,Z2698⟩⟩,⟨⟨(R Z249 u22 22),Z3733,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1135,(R (R Z4924 u32 32) u96 96),Z1135,Z1135⟩,⟨(R Z1972 u104 104),(R (R (R Z5617 u32 32) u96 96) u109 109),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2809 53),Z6832,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z3987 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1311,(R (R Z5222 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2225,(R Z5728 u109 109),Z2225,Z2225⟩,⟨(R u57 Z2952 57),Z7118,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z717,(R (R Z4446 u32 32) u96 96),Z717,Z717⟩,⟨Z1476,Z5386,Z1476,Z1476⟩,⟨Z2454,(R Z6077 u104 104),Z2454,Z2454⟩,⟨Z3204,Z7492,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3574,(R (R Z7781 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1813,Z5539,Z1813,Z1813⟩,⟨Z2718,(R (R Z6566 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨Z317,Z3782,Z317,Z317⟩,⟨Z1169,(R (R Z4979 u32 32) u96 96),Z1169,Z1169⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z5633 u32 32) u96 96),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u117 Z2847 117),Z6904,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z544 u91 91),Z4206,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1337,(R Z5258 u106 106),Z1337,Z1337⟩,⟨Z2259,(R Z5783 u106 106),Z2259,Z2259⟩,⟨(R u57 Z3010 57),(R (R Z7187 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z745,(R Z4522 u109 109),Z745,Z745⟩,⟨(R u86 Z1531 86),Z5416,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2576,Z6142,Z2576,Z2576⟩,⟨Z3327,Z7580,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3621,(R Z7821 u104 104),(R u68 Z160 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4857 u78 78),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u68 Z1848 68),Z5585,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2740 117),(R Z6654 u104 104),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3833,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u86 Z1209 86),Z5011,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2055,(R (R Z5649 u32 32) u96 96),Z2055,Z2055⟩,⟨(R (R Z2911 u104 104) u128 128),Z6990,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R u80 (R u68 Z589 68) 80),Z4298,(R u80 (R u68 Z589 68) 80),(R u80 (R u68 Z589 68) 80)⟩,⟨Z1367,(R Z5288 u109 109),Z1367,Z1367⟩,⟨(R u47 Z2308 47),(R Z5823 u109 109),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨(R Z3073 u64 64),(R (R Z7264 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4620,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1593,(R Z5445 u91 91),Z1593,Z1593⟩,⟨Z2623,(R (R Z6232 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3380,(R (R Z7632 u64 64) u128 128),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3446,(R (R Z7696 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u86 Z908 86),(R Z4798 u78 78),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1717,(R (R Z5487 u91 91) u109 109),Z1717,Z1717⟩,⟨Z2672,Z6414,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z202 65),Z3708,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1121 86),(R Z4889 u78 78),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1924,(R (R Z5605 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u117 Z2781 117),Z6738,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z436,Z3878,Z436,Z436⟩,⟨(R u121 Z1279 121),Z5056,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2193,(R Z5713 u106 106),Z2193,Z2193⟩,⟨(R u121 Z2940 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4418,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1450,(R (R Z5350 u32 32) u96 96),Z1450,Z1450⟩,⟨(R u47 Z2411 47),Z5988,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7361 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3539,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z970,(R Z4825 u78 78),Z970,Z970⟩,⟨(R Z1764 u106 106),(R (R Z5515 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2703,(R Z6517 u46 46),Z2703,Z2703⟩⟩,⟨⟨(R u86 Z270 86),Z3739,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1151,(R (R (R Z4953 u32 32) u91 91) u96 96),Z1151,Z1151⟩,⟨(R Z1976 u104 104),(R (R Z5621 u32 32) u96 96),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2819 53),(R Z6844 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z512,(R Z4014 u78 78),Z512,Z512⟩,⟨Z1316,(R (R Z5236 u32 32) u96 96),Z1316,Z1316⟩,⟨(R Z2237 u111 111),Z5737,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z2956 57),(R Z7141 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u47 Z721 47),(R (R Z4459 u32 32) u96 96),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1484,(R Z5393 u109 109),Z1484,Z1484⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z6086 u46 46),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨(R Z3208 u128 128),(R (R Z7521 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3581,(R (R Z7790 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4843 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1817,(R Z5547 u106 106),Z1817,Z1817⟩,⟨(R u53 Z2724 53),Z6594,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z328,Z3789,Z328,Z328⟩,⟨Z1177,(R (R (R Z4983 u32 32) u96 96) u109 109),Z1177,Z1177⟩,⟨(R Z2029 u111 111),(R (R Z5637 u32 32) u96 96),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2865,Z6930,Z2865,Z2865⟩⟩,⟨⟨(R u4 Z554 4),Z4234,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1342,Z5263,Z1342,Z1342⟩,⟨Z2273,(R Z5788 u106 106),Z2273,Z2273⟩,⟨(R u57 Z3014 57),(R (R Z7237 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u80 Z793 80),Z4552,(R u80 Z793 80),(R u80 Z793 80)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z5431 u32 32) u91 91) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2598,Z6162,Z2598,Z2598⟩,⟨Z3339,(R Z7593 u46 46),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3641,(R (R Z7832 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u117 Z1064 117),(R (R Z4864 u78 78) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1860 68),(R (R Z5589 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2744 117),(R Z6673 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3840,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1218,Z5022,Z1218,Z1218⟩,⟨(R u57 Z2089 57),Z5654,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2920 57),(R Z7003 u104 104),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z602,Z4310,Z602,Z602⟩,⟨Z1403,Z5305,Z1403,Z1403⟩,⟨Z2388,(R Z5836 u109 109),Z2388,Z2388⟩,⟨(R Z3078 u64 64),(R (R Z7277 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z859,Z4674,Z859,Z859⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5455 u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2645,Z6254,Z2645,Z2645⟩,⟨Z3386,(R Z7648 u46 46),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3456,(R (R Z7704 u64 64) u128 128),(R u1 Z17 1)⟩,⟨Z935,(R (R Z4804 u78 78) u91 91),Z935,Z935⟩,⟨Z1726,(R Z5498 u91 91),Z1726,Z1726⟩,⟨Z2679,(R (R Z6446 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z212 65),Z3718,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1125 86),(R Z4894 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z1949 u46 46),(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2785 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z452,Z3882,Z452,Z452⟩,⟨Z1289,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1289,Z1289⟩,⟨Z2198,Z5718,Z2198,Z2198⟩,⟨(R u121 Z2944 121),(R Z7064 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z660,(R (R (R Z4430 u32 32) u96 96) u106 106),Z660,Z660⟩,⟨Z1464,Z5369,Z1464,Z1464⟩,⟨(R u47 Z2415 47),(R (R Z6026 u64 64) u128 128),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7376 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨Z35,Z3546,(R (R Z7747 u64 64) u128 128),Z35⟩,⟨(R u4 Z980 4),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1790,(R (R Z5519 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2707,(R (R Z6530 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨Z302,Z3756,Z302,Z302⟩,⟨Z1157,(R Z4965 u91 91),Z1157,Z1157⟩,⟨(R u47 Z1985 47),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u117 Z2833 117),Z6861,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z518,(R Z4036 u78 78),Z518,Z518⟩,⟨Z1326,(R (R Z5240 u32 32) u96 96),Z1326,Z1326⟩,⟨(R Z2241 u111 111),(R Z5758 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z2977 121),(R (R Z7151 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u47 Z725 47),(R Z4474 u106 106),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1497,Z5404,Z1497,Z1497⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6114,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3255,(R (R Z7538 u64 64) u128 128),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3589,(R Z7799 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4848 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1827 4),Z5555,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2729 53),Z6623,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z333,Z3806,Z333,Z333⟩,⟨Z1181,(R (R Z4987 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2040,(R (R Z5641 u32 32) u96 96),Z2040,Z2040⟩,⟨(R Z2883 u64 64),(R Z6967 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4262 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1349,(R Z5268 u106 106),Z1349,Z1349⟩,⟨Z2278,(R Z5795 u109 109),Z2278,Z2278⟩,⟨(R u121 Z3028 121),(R Z7244 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R u80 Z809 80) u96 96),(R Z4574 u106 106),(R (R u80 Z809 80) u96 96),(R (R u80 Z809 80) u96 96)⟩,⟨Z1566,(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),Z1566,Z1566⟩,⟨Z2606,Z6194,Z2606,Z2606⟩,⟨Z3353,Z7600,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3647,(R Z7844 u46 46),(R u68 Z168 68)⟩,⟨(R u86 Z1103 86),(R Z4869 u78 78),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u53 Z1877 53),(R (R Z5593 u32 32) u96 96),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2749 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3859,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,Z5028,Z1235,Z1235⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z5671 u106 106),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2928 57),Z7009,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z609,(R (R (R Z4319 u32 32) u91 91) u96 96),Z609,Z609⟩,⟨(R Z1419 u32 32),(R Z5318 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2398 u78 78) u109 109),Z5847,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3092,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R Z885 u22 22),Z4726,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5464 u91 91) u106 106),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2649,Z6273,Z2649,Z2649⟩,⟨Z3413,(R Z7656 u46 46),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,Z7713,(R u65 Z22 65)⟩,⟨Z944,(R (R Z4812 u78 78) u91 91),Z944,Z944⟩,⟨Z1736,(R Z5506 u91 91),Z1736,Z1736⟩,⟨Z2693,(R Z6470 u104 104),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z219 65),Z3727,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1129,(R Z4900 u78 78),Z1129,Z1129⟩,⟨Z1967,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1967,Z1967⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6819,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z464,Z3911,Z464,Z464⟩,⟨Z1300,(R Z5218 u91 91),Z1300,Z1300⟩,⟨Z2217,Z5722,Z2217,Z2217⟩,⟨(R u57 Z2948 57),(R (R Z7094 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z677 u46 46),(R (R (R Z4438 u32 32) u96 96) u109 109),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1472,(R (R Z5374 u106 106) u109 109),Z1472,Z1472⟩,⟨(R u47 Z2419 47),Z6040,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7391 u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3563,(R (R Z7762 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1799,Z5533,Z1799,Z1799⟩,⟨Z2714,Z6536,Z2714,Z2714⟩⟩,⟨⟨Z307,Z3775,Z307,Z307⟩,⟨Z1162,Z4972,Z1162,Z1162⟩,⟨Z2000,(R (R (R Z5629 u32 32) u96 96) u109 109),Z2000,Z2000⟩,⟨(R u117 Z2843 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z532,(R Z4048 u78 78),Z532,Z532⟩,⟨Z1331,(R (R Z5244 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2246,(R Z5771 u106 106),Z2246,Z2246⟩,⟨(R u57 Z3000 57),(R Z7168 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u80 Z736 80),Z4502,(R u80 Z736 80),(R u80 Z736 80)⟩,⟨Z1506,Z5409,Z1506,Z1506⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6130,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z7574 u46 46),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3595,(R (R Z7811 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u53 Z1039 53),(R Z4852 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u4 Z1834 4),(R Z5562 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2736 53),Z6634,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3827,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4994 u109 109),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2047,(R (R Z5645 u32 32) u96 96),Z2047,Z2047⟩,⟨(R Z2907 u128 128),(R Z6978 u46 46),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4282 u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1358,Z5281,Z1358,Z1358⟩,⟨(R Z2290 u106 106),Z5813,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3052,(R (R Z7256 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u1 Z817 1),(R Z4587 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1570,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1570,Z1570⟩,⟨Z2610,Z6214,Z2610,Z2610⟩,⟨Z3372,(R (R Z7617 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3677,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1110 86),(R Z4875 u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u53 Z1887 53),(R (R Z5597 u32 32) u96 96),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2753,(R (R Z6710 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z418 65),Z3863,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1250 57),(R Z5035 u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2151,(R Z5683 u109 109),Z2151,Z2151⟩,⟨(R u121 Z2932 121),(R Z7018 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z620,(R Z4354 u91 91),Z620,Z620⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5341 u32 32) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u47 Z2403 47),Z5861,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R Z3099 u128 128),Z7330,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u86 Z891 86),(R Z4750 u78 78),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u65 Z1689 65),(R (R Z5473 u91 91) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2661,(R (R Z6290 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3422,(R (R (R Z7677 u64 64) u104 104) u128 128),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3430,Z7692,(R u1 Z9 1)⟩,⟨(R u86 Z901 86),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u65 Z1703 65),(R (R Z5483 u91 91) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2668,(R (R Z6398 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z180 1),Z3692,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1117 86),(R (R Z4882 u78 78) u109 109),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u117 Z1909 117),(R (R Z5602 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2759 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3875,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),Z5053,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,(R Z5708 u106 106),Z2189,Z2189⟩,⟨(R u121 Z2937 121),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4371 u32 32) u96 96),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1446 u96 96),(R (R Z5346 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u47 Z2408 47),Z5869,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨(R Z3104 u128 128),(R Z7349 u46 46),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3503,(R (R (R Z7722 u64 64) u104 104) u128 128),(R u65 Z28 65)⟩,⟨(R Z967 u91 91),(R (R Z4818 u78 78) u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1761,(R (R Z5512 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2699,Z6498,Z2699,Z2699⟩⟩,⟨⟨Z250,Z3735,Z250,Z250⟩,⟨Z1137,(R (R Z4939 u32 32) u96 96),Z1137,Z1137⟩,⟨(R Z1973 u104 104),(R (R Z5618 u32 32) u96 96),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2810 53),(R Z6833 u104 104),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z3998 u32 32) u78 78) u96 96),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1312,Z5224,Z1312,Z1312⟩,⟨Z2230,(R Z5730 u109 109),Z2230,Z2230⟩,⟨(R u57 Z2953 57),(R Z7124 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u47 Z718 47),(R (R Z4450 u32 32) u96 96),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1478,Z5387,Z1478,Z1478⟩,⟨(R u47 Z2459 47),(R Z6078 u104 104),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨(R Z3205 u128 128),(R Z7508 u46 46),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3575,(R (R Z7783 u46 46) u104 104),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4838 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1814,Z5540,Z1814,Z1814⟩,⟨(R u53 Z2721 53),(R (R Z6568 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z321,Z3784,Z321,Z321⟩,⟨Z1172,(R (R Z4980 u32 32) u96 96),Z1172,Z1172⟩,⟨(R Z2026 u104 104),(R (R Z5634 u32 32) u96 96),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2848 117),(R Z6913 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4214 u106 106),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1338,Z5259,Z1338,Z1338⟩,⟨Z2264,(R Z5785 u106 106),Z2264,Z2264⟩,⟨(R u57 Z3011 57),(R Z7211 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z748,Z4526,Z748,Z748⟩,⟨Z1533,Z5417,Z1533,Z1533⟩,⟨Z2581,(R Z6146 u104 104),Z2581,Z2581⟩,⟨Z3331,(R Z7584 u46 46),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3633,(R (R (R Z7822 u64 64) u104 104) u128 128),(R u68 Z161 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4858 u78 78),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u68 Z1853 68),Z5586,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),(R (R Z6658 u46 46) u104 104),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u80 (R u68 Z365 68) 80),Z3835,(R u80 (R u68 Z365 68) 80),(R u80 (R u68 Z365 68) 80)⟩,⟨(R u86 Z1211 86),(R Z5017 u106 106),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2056,(R (R Z5650 u32 32) u96 96),Z2056,Z2056⟩,⟨(R u57 Z2914 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u80 (R u68 Z590 68) 80),Z4302,(R u80 (R u68 Z590 68) 80),(R u80 (R u68 Z590 68) 80)⟩,⟨Z1394,(R Z5291 u109 109),Z1394,Z1394⟩,⟨(R u47 Z2310 47),(R Z5831 u109 109),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨(R Z3074 u64 64),(R Z7268 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4622 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1594,(R (R Z5446 u91 91) u109 109),Z1594,Z1594⟩,⟨Z2634,Z6238,Z2634,Z2634⟩,⟨Z3382,(R Z7639 u46 46),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3451,(R Z7699 u104 104),(R u1 Z14 1)⟩,⟨Z914,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z914,Z914⟩,⟨Z1718,(R Z5491 u91 91),Z1718,Z1718⟩,⟨Z2675,Z6416,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z206 65),Z3710,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1122 86),(R Z4890 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1928,(R (R Z5606 u32 32) u96 96),Z1928,Z1928⟩,⟨(R u117 Z2782 117),Z6740,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z440,Z3879,Z440,Z440⟩,⟨(R u121 Z1280 121),(R Z5193 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2194 47),(R Z5714 u106 106),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2941 121),Z7058,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4422 u32 32) u96 96),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1453,(R (R Z5351 u32 32) u96 96),Z1453,Z1453⟩,⟨(R u47 Z2412 47),Z5996,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7366 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R (R Z7732 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1765,(R (R Z5516 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2704,(R Z6519 u46 46),Z2704,Z2704⟩⟩,⟨⟨(R Z276 u78 78),Z3741,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1153,(R Z4955 u91 91),Z1153,Z1153⟩,⟨Z1977,(R (R Z5622 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u53 Z2820 53),(R (R Z6847 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z514,(R Z4016 u78 78),Z514,Z514⟩,⟨Z1319,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1319,Z1319⟩,⟨(R Z2238 u111 111),Z5751,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z2973 121),(R (R Z7144 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z722,(R (R Z4462 u32 32) u96 96),Z722,Z722⟩,⟨Z1487,(R Z5395 u109 109),Z1487,Z1487⟩,⟨Z2507,(R (R Z6098 u64 64) u128 128),Z2507,Z2507⟩,⟨Z3209,(R Z7527 u46 46),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3583,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4844 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1818,(R Z5548 u106 106),Z1818,Z1818⟩,⟨(R u53 Z2725 53),(R (R Z6597 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z329,Z3792,Z329,Z329⟩,⟨Z1178,(R (R Z4984 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2032,(R (R Z5638 u32 32) u96 96),Z2032,Z2032⟩,⟨Z2878,(R (R Z6931 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z555 4),Z4238,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1343,Z5265,Z1343,Z1343⟩,⟨Z2274,(R Z5789 u109 109),Z2274,Z2274⟩,⟨(R u57 Z3015 57),Z7238,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R u80 (R Z805 u78 78) 80) u96 96),(R Z4554 u106 106),(R (R u80 (R Z805 u78 78) 80) u96 96),(R (R u80 (R Z805 u78 78) 80) u96 96)⟩,⟨Z1553,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1553,Z1553⟩,⟨Z2600,(R (R Z6166 u64 64) u128 128),Z2600,Z2600⟩,⟨Z3341,(R (R Z7596 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3642,(R (R (R Z7836 u64 64) u104 104) u128 128),(R u68 Z165 68)⟩,⟨(R u117 Z1065 117),(R (R Z4865 u78 78) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1864 68),(R (R (R Z5590 u32 32) u96 96) u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2745 117),Z6682,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u80 (R u68 Z377 68) 80),Z3841,(R u80 (R u68 Z377 68) 80),(R u80 (R u68 Z377 68) 80)⟩,⟨(R u86 Z1221 86),Z5024,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u57 Z2095 57),Z5661,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2922 57),Z7004,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z603,Z4311,Z603,Z603⟩,⟨Z1409,Z5310,Z1409,Z1409⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z5837 u109 109),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3086,(R (R (R Z7282 u64 64) u104 104) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z864,Z4683,Z864,Z864⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5456 u91 91) u109 109),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2646,Z6256,Z2646,Z2646⟩,⟨Z3388,(R (R Z7651 u64 64) u128 128),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,(R Z7708 u46 46),(R u1 Z18 1)⟩,⟨Z938,(R (R (R Z4805 u78 78) u91 91) u109 109),Z938,Z938⟩,⟨Z1729,(R Z5500 u91 91),Z1729,Z1729⟩,⟨Z2681,(R (R Z6448 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z213 65),Z3719,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1126 86),(R Z4895 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z1950 u46 46),(R (R (R Z5610 u32 32) u96 96) u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6775 u46 46),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z459,Z3883,Z459,Z459⟩,⟨Z1294,(R Z5211 u91 91),Z1294,Z1294⟩,⟨(R u47 Z2202 47),Z5719,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨(R u121 Z2945 121),(R (R Z7067 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z669,(R (R (R Z4432 u32 32) u96 96) u106 106),Z669,Z669⟩,⟨Z1469,Z5371,Z1469,Z1469⟩,⟨(R u47 Z2416 47),(R (R Z6028 u64 64) u128 128),(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7382 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3547,(R (R Z7753 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1793,(R (R Z5520 u32 32) u96 96),Z1793,Z1793⟩,⟨Z2709,(R (R Z6531 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨Z303,Z3757,Z303,Z303⟩,⟨Z1158,(R (R Z4966 u32 32) u96 96),Z1158,Z1158⟩,⟨(R u47 Z1986 47),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2834 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z519,(R Z4038 u78 78),Z519,Z519⟩,⟨Z1328,(R (R Z5241 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2242,(R Z5760 u106 106),Z2242,Z2242⟩,⟨(R u121 Z2979 121),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z732 80),Z4478,(R u80 Z732 80),(R u80 Z732 80)⟩,⟨Z1498,Z5405,Z1498,Z1498⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6118,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R (R Z7563 u46 46) u64 64) u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3591,(R (R Z7802 u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z1023,(R (R Z4849 u78 78) u106 106),Z1023,Z1023⟩,⟨(R u4 Z1828 4),Z5557,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2731 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z334,Z3808,Z334,Z334⟩,⟨Z1182,(R (R Z4988 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2042,(R (R Z5642 u32 32) u96 96),Z2042,Z2042⟩,⟨Z2892,(R (R Z6970 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z574 68),Z4266,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1352,(R Z5274 u106 106),Z1352,Z1352⟩,⟨Z2285,Z5799,Z2285,Z2285⟩,⟨(R u121 Z3036 121),Z7246,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R u80 (R Z810 u78 78) 80) u96 96),(R Z4578 u106 106),(R (R u80 (R Z810 u78 78) 80) u96 96),(R (R u80 (R Z810 u78 78) 80) u96 96)⟩,⟨Z1567,(R (R (R Z5436 u32 32) u91 91) u96 96),Z1567,Z1567⟩,⟨Z2607,Z6200,Z2607,Z2607⟩,⟨Z3355,(R Z7601 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3651,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u86 Z1104 86),(R Z4871 u78 78),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u53 Z1879 53),(R (R Z5594 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2750 117),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3860,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1239 57),(R Z5029 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2138,Z5677,Z2138,Z2138⟩,⟨(R u57 Z2929 57),(R Z7010 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z615,(R Z4328 u91 91),Z615,Z615⟩,⟨(R Z1420 u32 32),(R (R Z5319 u91 91) u109 109),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z5852,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3093,(R (R Z7292 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R Z887 u22 22),(R (R (R Z4738 u32 32) u78 78) u96 96),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1659,(R (R Z5466 u91 91) u106 106),Z1659,Z1659⟩,⟨Z2658,(R Z6278 u46 46),Z2658,Z2658⟩,⟨Z3415,(R (R Z7659 u64 64) u128 128),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,Z7716,(R u65 Z23 65)⟩,⟨Z950,(R (R (R Z4813 u32 32) u78 78) u96 96),Z950,Z950⟩,⟨Z1739,(R Z5508 u91 91),Z1739,Z1739⟩,⟨Z2694,(R Z6480 u46 46),Z2694,Z2694⟩⟩,⟨⟨Z225,Z3729,Z225,Z225⟩,⟨Z1130,(R Z4902 u78 78),Z1130,Z1130⟩,⟨Z1968,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1968,Z1968⟩,⟨Z2806,(R Z6825 u46 46),Z2806,Z2806⟩⟩,⟨⟨Z466,Z3963,Z466,Z466⟩,⟨Z1302,(R Z5219 u91 91),Z1302,Z1302⟩,⟨Z2219,Z5723,Z2219,Z2219⟩,⟨(R u57 Z2949 57),Z7096,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R (R Z4442 u32 32) u96 96),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1473,(R Z5376 u106 106),Z1473,Z1473⟩,⟨(R u47 Z2420 47),Z6054,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨(R Z3183 u46 46),(R (R (R Z7394 u46 46) u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3566,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z989 4),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1802,(R Z5534 u109 109),Z1802,Z1802⟩,⟨Z2715,Z6542,Z2715,Z2715⟩⟩,⟨⟨Z310,Z3776,Z310,Z310⟩,⟨Z1163,Z4973,Z1163,Z1163⟩,⟨Z2016,(R (R (R Z5630 u32 32) u96 96) u109 109),Z2016,Z2016⟩,⟨(R u117 Z2844 117),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4069 u32 32) u96 96),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1334,(R (R Z5245 u32 32) u96 96),Z1334,Z1334⟩,⟨Z2248,(R Z5773 u106 106),Z2248,Z2248⟩,⟨(R u57 Z3001 57),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u80 Z737 80),Z4510,(R u80 Z737 80),(R u80 Z737 80)⟩,⟨Z1507,Z5411,Z1507,Z1507⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6134,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R Z3263 u111 111),Z7576,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3596,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u53 Z1041 53),(R Z4854 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1836 4),(R Z5564 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2737 117),(R Z6638 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3828,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1205 u22 22),Z5001,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2051,(R (R Z5646 u32 32) u96 96),Z2051,Z2051⟩,⟨(R Z2908 u104 104),(R (R Z6981 u64 64) u128 128),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u80 (R u68 Z583 68) 80),Z4290,(R u80 (R u68 Z583 68) 80),(R u80 (R u68 Z583 68) 80)⟩,⟨Z1360,Z5282,Z1360,Z1360⟩,⟨(R Z2291 u106 106),Z5814,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3060,(R Z7259 u104 104),Z3060,Z3060⟩⟩,⟨⟨(R u1 Z819 1),Z4604,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1571,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1571,Z1571⟩,⟨Z2611,(R Z6218 u46 46),Z2611,Z2611⟩,⟨Z3373,(R (R (R Z7622 u64 64) u104 104) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3684,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1113 86),(R (R Z4876 u78 78) u109 109),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u53 Z1888 53),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2754 53),Z6719,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3866,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1251 57),Z5039,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2157 u46 46),(R Z5686 u109 109),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2933 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z621,(R Z4366 u91 91),Z621,Z621⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R (R Z5342 u32 32) u96 96) u106 106),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u47 Z2404 47),Z5863,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R Z3100 u128 128),(R (R Z7331 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z894,(R (R (R Z4771 u32 32) u78 78) u96 96),Z894,Z894⟩,⟨(R u65 Z1692 65),(R Z5476 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2663,Z6350,Z2663,Z2663⟩,⟨Z3424,(R (R Z7681 u64 64) u128 128),Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3441,(R Z7693 u46 46),(R u1 Z11 1)⟩,⟨(R u86 Z903 86),(R Z4788 u78 78),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1706,(R (R Z5485 u91 91) u109 109),Z1706,Z1706⟩,⟨Z2669,Z6406,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z181 1),Z3696,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u86 Z1118 86),(R Z4885 u78 78),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u117 Z1913 117),(R (R Z5603 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2761 53),Z6734,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3876,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),Z5054,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u47 Z2190 47),(R (R Z5709 u106 106) u109 109),(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R u121 Z2938 121),(R (R Z7036 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4372 u32 32) u96 96),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1447,(R (R Z5348 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u47 Z2409 47),Z5872,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7352 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,(R (R Z7726 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R Z968 u91 91),(R Z4820 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1762 u106 106),(R (R (R Z5513 u32 32) u96 96) u109 109),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2700,Z6500,Z2700,Z2700⟩⟩,⟨⟨(R Z251 u22 22),Z3737,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1141,Z4948,Z1141,Z1141⟩,⟨(R Z1974 u104 104),(R (R Z5619 u32 32) u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2817 53),(R Z6835 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4002 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1313,Z5233,Z1313,Z1313⟩,⟨Z2235,(R Z5731 u109 109),Z2235,Z2235⟩,⟨(R u57 Z2954 57),(R (R Z7127 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z719,(R (R Z4454 u32 32) u96 96),Z719,Z719⟩,⟨Z1479,Z5388,Z1479,Z1479⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6082,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨(R Z3206 u128 128),(R (R Z7511 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3577,(R (R (R Z7786 u64 64) u104 104) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z4841 u78 78) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1815,Z5541,Z1815,Z1815⟩,⟨(R u53 Z2722 53),(R Z6585 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z322,Z3786,Z322,Z322⟩,⟨Z1173,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1173,Z1173⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z5635 u32 32) u96 96),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2857,(R (R Z6916 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨Z546,Z4218,Z546,Z546⟩,⟨Z1339,(R Z5260 u109 109),Z1339,Z1339⟩,⟨Z2267,(R Z5786 u106 106),Z2267,Z2267⟩,⟨(R u57 Z3012 57),(R Z7223 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z757 u111 111),Z4542,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u86 Z1535 86),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2582,(R Z6153 u46 46),Z2582,Z2582⟩,⟨Z3335,Z7586,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3635,(R (R Z7826 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4859 u78 78) u106 106),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u68 Z1854 68),(R (R Z5587 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2742 117),(R (R (R Z6670 u64 64) u104 104) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3837,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u86 Z1212 86),(R Z5020 u106 106),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2083,(R (R Z5651 u32 32) u96 96),Z2083,Z2083⟩,⟨(R u57 Z2916 57),(R Z6997 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4303,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1396,Z5297,Z1396,Z1396⟩,⟨Z2313,(R Z5834 u109 109),Z2313,Z2313⟩,⟨(R Z3075 u64 64),(R (R Z7271 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4638 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1595,(R Z5451 u91 91),Z1595,Z1595⟩,⟨Z2635,Z6242,Z2635,Z2635⟩,⟨Z3384,Z7641,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3454,Z7700,(R u1 Z15 1)⟩,⟨Z917,(R (R Z4801 u78 78) u91 91),Z917,Z917⟩,⟨Z1720,(R Z5493 u91 91),Z1720,Z1720⟩,⟨Z2677,Z6422,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z207 65),Z3712,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u86 Z1123 86),(R Z4891 u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1937,(R (R Z5607 u32 32) u96 96),Z1937,Z1937⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z6747 u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z446,Z3880,Z446,Z446⟩,⟨(R Z1282 u91 91),(R (R Z5195 u32 32) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u47 Z2195 47),(R Z5716 u106 106),(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u121 Z2942 121),Z7059,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z657,(R (R Z4426 u32 32) u96 96),Z657,Z657⟩,⟨Z1455,Z5362,Z1455,Z1455⟩,⟨(R u47 Z2413 47),(R Z6014 u46 46),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7369 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3543,(R Z7737 u46 46),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1782,(R (R Z5517 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2705,(R Z6520 u46 46),Z2705,Z2705⟩⟩,⟨⟨Z281,Z3750,Z281,Z281⟩,⟨Z1154,(R Z4959 u91 91),Z1154,Z1154⟩,⟨(R u47 Z1982 47),(R (R Z5623 u32 32) u96 96),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u53 Z2821 53),(R Z6852 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z515,(R Z4030 u78 78),Z515,Z515⟩,⟨Z1320,(R (R Z5238 u32 32) u96 96),Z1320,Z1320⟩,⟨Z2239,(R (R Z5753 u106 106) u109 109),Z2239,Z2239⟩,⟨(R u121 Z2974 121),Z7147,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u47 Z723 47),(R (R Z4466 u32 32) u96 96),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1495,Z5402,Z1495,Z1495⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6100 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3211,(R (R Z7530 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3585,(R (R Z7796 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4845 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1822 4),(R Z5551 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2726 53),Z6602,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z330,Z3801,Z330,Z330⟩,⟨Z1179,(R (R Z4985 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2033,(R (R Z5639 u32 32) u96 96),Z2033,Z2033⟩,⟨(R Z2880 u64 64),(R (R Z6958 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4242,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1346,Z5266,Z1346,Z1346⟩,⟨Z2275,(R Z5792 u109 109),Z2275,Z2275⟩,⟨(R u121 Z3026 121),Z7241,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R u80 (R Z807 u78 78) 80) u96 96),(R Z4567 u106 106),(R (R u80 (R Z807 u78 78) 80) u96 96),(R (R u80 (R Z807 u78 78) 80) u96 96)⟩,⟨Z1564,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1564,Z1564⟩,⟨Z2601,Z6170,Z2601,Z2601⟩,⟨Z3351,Z7597,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3644,(R (R (R (R Z7839 u46 46) u64 64) u104 104) u128 128),(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),(R (R Z4867 u78 78) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,(R (R Z5591 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u117 Z2747 117),(R (R Z6685 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z387,Z3854,Z387,Z387⟩,⟨(R u86 Z1224 86),Z5025,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u121 Z2123 121),Z5662,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2926 57),(R Z7005 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z606,(R (R (R Z4317 u32 32) u91 91) u96 96),Z606,Z606⟩,⟨(R Z1415 u32 32),(R (R (R Z5314 u32 32) u91 91) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z5842,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3087,(R (R Z7286 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z873,Z4694,Z873,Z873⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5459 u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2647,Z6258,Z2647,Z2647⟩,⟨Z3390,(R Z7654 u104 104),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R (R Z7711 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z940,(R (R Z4807 u78 78) u91 91),Z940,Z940⟩,⟨Z1734,(R Z5503 u91 91),Z1734,Z1734⟩,⟨Z2683,Z6454,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z214 65),Z3725,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1127 86),(R Z4897 u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1955,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1955,Z1955⟩,⟨(R u117 Z2787 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z461,Z3884,Z461,Z461⟩,⟨Z1296,(R Z5213 u91 91),Z1296,Z1296⟩,⟨(R u47 Z2207 47),Z5720,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z2946,Z7087,Z2946,Z2946⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R Z4433 u32 32) u96 96),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1470,Z5372,Z1470,Z1470⟩,⟨(R u47 Z2417 47),Z6030,(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨(R Z3180 u64 64),(R (R (R Z7387 u64 64) u104 104) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3550,(R (R Z7755 u46 46) u104 104),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1796,Z5526,Z1796,Z1796⟩,⟨Z2710,(R (R Z6532 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨Z304,Z3762,Z304,Z304⟩,⟨Z1160,Z4968,Z1160,Z1160⟩,⟨Z1990,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1990,Z1990⟩,⟨(R u117 Z2835 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z523,(R Z4046 u78 78),Z523,Z523⟩,⟨Z1329,(R (R Z5242 u32 32) u96 96),Z1329,Z1329⟩,⟨Z2243,(R (R Z5764 u106 106) u109 109),Z2243,Z2243⟩,⟨(R u121 Z2981 121),Z7165,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 Z733 80),Z4494,(R u80 Z733 80),(R u80 Z733 80)⟩,⟨Z1499,Z5407,Z1499,Z1499⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6125,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3259 u128 128),(R (R Z7566 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3593,(R Z7806 u104 104),(R u4 Z147 4)⟩,⟨(R u53 Z1036 53),(R Z4850 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1831 4),(R Z5559 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2732 53),(R (R Z6628 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3823,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1189,(R (R Z4989 u32 32) u96 96),Z1189,Z1189⟩,⟨Z2044,(R (R Z5643 u32 32) u96 96),Z2044,Z2044⟩,⟨Z2898,Z6972,Z2898,Z2898⟩⟩,⟨⟨(R u80 (R u68 Z577 68) 80),(R Z4275 u106 106),(R u80 (R u68 Z577 68) 80),(R u80 (R u68 Z577 68) 80)⟩,⟨Z1353,(R Z5277 u109 109),Z1353,Z1353⟩,⟨Z2287,Z5801,Z2287,Z2287⟩,⟨(R u121 Z3037 121),(R (R Z7247 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z811,(R Z4579 u106 106),Z811,Z811⟩,⟨Z1568,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1568,Z1568⟩,⟨Z2608,Z6206,Z2608,Z2608⟩,⟨Z3357,(R (R Z7604 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3671,(R (R Z7848 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u86 Z1105 86),(R Z4873 u78 78),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u53 Z1881 53),(R (R Z5595 u32 32) u96 96),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2751 117),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3861,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R Z5031 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2140,Z5678,Z2140,Z2140⟩,⟨(R u121 Z2930 121),Z7014,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z618,(R Z4333 u91 91),Z618,Z618⟩,⟨Z1435,(R (R Z5327 u32 32) u96 96),Z1435,Z1435⟩,⟨(R (R Z2400 u78 78) u106 106),Z5856,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3094,(R Z7316 u46 46),Z3094,Z3094⟩⟩,⟨⟨Z888,(R Z4740 u78 78),Z888,Z888⟩,⟨(R u1 Z1663 1),(R (R Z5470 u91 91) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,(R Z6280 u46 46),Z2659,Z2659⟩,⟨Z3417,(R (R Z7666 u64 64) u128 128),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R (R Z7717 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z956,(R Z4814 u78 78),Z956,Z956⟩,⟨Z1744,(R (R Z5509 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2696,(R (R Z6490 u64 64) u128 128),Z2696,Z2696⟩⟩,⟨⟨Z228,Z3730,Z228,Z228⟩,⟨Z1132,(R Z4903 u78 78),Z1132,Z1132⟩,⟨Z1970,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1970,Z1970⟩,⟨(R u53 Z2807 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z3982 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1305,(R Z5220 u91 91),Z1305,Z1305⟩,⟨Z2223,Z5724,Z2223,Z2223⟩,⟨(R u57 Z2950 57),Z7098,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z705,(R (R Z4443 u32 32) u96 96),Z705,Z705⟩,⟨Z1474,(R Z5379 u106 106),Z1474,Z1474⟩,⟨(R u47 Z2421 47),Z6062,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R Z7397 u64 64) u128 128),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3569,(R (R Z7768 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z990 4),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1805,Z5536,Z1805,Z1805⟩,⟨Z2716,(R Z6556 u46 46),Z2716,Z2716⟩⟩,⟨⟨Z315,Z3778,Z315,Z315⟩,⟨Z1164,Z4975,Z1164,Z1164⟩,⟨Z2022,(R (R (R Z5631 u32 32) u96 96) u109 109),Z2022,Z2022⟩,⟨(R u117 Z2845 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z541,(R (R Z4071 u32 32) u96 96),Z541,Z541⟩,⟨Z1335,(R (R Z5246 u32 32) u96 96),Z1335,Z1335⟩,⟨Z2254,(R Z5776 u106 106),Z2254,Z2254⟩,⟨(R u57 Z3002 57),(R (R Z7172 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u80 Z739 80),(R Z4514 u106 106),(R u80 Z739 80),(R u80 Z739 80)⟩,⟨Z1510,Z5412,Z1510,Z1510⟩,⟨Z2560,Z6136,Z2560,Z2560⟩,⟨Z3317,(R (R Z7577 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3613,(R (R Z7817 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u53 Z1043 53),(R Z4855 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1837 4),(R Z5565 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2738 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3829,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1207 u32 32),Z5005,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2052,(R (R Z5647 u32 32) u96 96),Z2052,Z2052⟩,⟨(R (R Z2909 u104 104) u128 128),Z6985,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4291,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1363,Z5283,Z1363,Z1363⟩,⟨(R Z2292 u106 106),Z5815,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3062,Z7260,Z3062,Z3062⟩⟩,⟨⟨(R u65 Z840 65),Z4606,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1572,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1572,Z1572⟩,⟨Z2613,(R Z6220 u46 46),Z2613,Z2613⟩,⟨Z3375,(R (R Z7626 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3689,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1114 86),(R (R Z4877 u78 78) u109 109),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u117 Z1900 117),(R (R Z5599 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2755 53),Z6720,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3868,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1253 57),Z5041,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2159 u46 46),Z5692,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2934 121),(R (R Z7023 u46 46) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z637,(R Z4368 u91 91),Z637,Z637⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R Z5343 u32 32) u96 96),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u47 Z2405 47),Z5865,(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨(R Z3101 u128 128),(R Z7339 u46 46),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u86 Z895 86),(R Z4773 u78 78),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u65 Z1694 65),(R Z5477 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,Z6358,Z2665,Z2665⟩,⟨Z3425,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3445,Z7695,(R u1 Z12 1)⟩,⟨Z905,(R (R Z4789 u78 78) u106 106),Z905,Z905⟩,⟨Z1712,(R (R Z5486 u91 91) u109 109),Z1712,Z1712⟩,⟨Z2671,Z6410,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z186 1),Z3707,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u86 Z1119 86),(R Z4888 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z1919 u109 109),(R (R Z5604 u32 32) u96 96),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2780 117),Z6737,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3877,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),Z5055,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2191,(R Z5712 u106 106),Z2191,Z2191⟩,⟨(R u121 Z2939 121),Z7043,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4406,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1448,(R (R Z5349 u32 32) u96 96),Z1448,Z1448⟩,⟨(R u47 Z2410 47),Z5915,(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7358 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3538,(R Z7728 u46 46),(R u65 Z30 65)⟩,⟨(R Z969 u91 91),(R Z4823 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1763 u106 106),(R (R Z5514 u32 32) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2701,Z6513,Z2701,Z2701⟩⟩,⟨⟨(R u86 Z264 86),Z3738,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1146,Z4951,Z1146,Z1146⟩,⟨Z1975,(R (R Z5620 u32 32) u96 96),Z1975,Z1975⟩,⟨(R u53 Z2818 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z493,(R Z4008 u78 78),Z493,Z493⟩,⟨Z1315,(R (R Z5235 u32 32) u96 96),Z1315,Z1315⟩,⟨(R Z2236 u111 111),Z5735,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z2955 57),(R (R Z7136 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u47 Z720 47),(R (R Z4458 u32 32) u96 96),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1481,Z5389,Z1481,Z1481⟩,⟨(R u80 Z2493 80),(R Z6085 u46 46),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨(R Z3207 u128 128),(R Z7518 u46 46),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3579,(R Z7787 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4842 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1816,(R Z5544 u106 106),Z1816,Z1816⟩,⟨(R u53 Z2723 53),(R Z6588 u46 46),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z327,Z3787,Z327,Z327⟩,⟨Z1176,(R (R Z4982 u32 32) u96 96),Z1176,Z1176⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z5636 u32 32) u96 96),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2859,(R Z6928 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z548 4),(R Z4222 u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1340,Z5261,Z1340,Z1340⟩,⟨Z2268,(R Z5787 u106 106),Z2268,Z2268⟩,⟨(R u57 Z3013 57),(R (R Z7226 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u80 Z791 80),Z4550,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u86 Z1544 86),(R Z5424 u91 91),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2585,(R Z6154 u46 46),Z2585,Z2585⟩,⟨Z3337,(R (R Z7587 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3637,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),(R (R Z4863 u78 78) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1859 68),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2743 117),(R (R (R Z6672 u64 64) u104 104) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u80 (R u68 Z371 68) 80),Z3839,(R u80 (R u68 Z371 68) 80),(R u80 (R u68 Z371 68) 80)⟩,⟨Z1215,(R Z5021 u109 109),Z1215,Z1215⟩,⟨(R u57 Z2086 57),(R (R Z5652 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2918 57),(R (R Z7000 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z599,Z4309,Z599,Z599⟩,⟨Z1398,Z5303,Z1398,Z1398⟩,⟨(R Z2320 u46 46),(R Z5835 u109 109),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3076,(R Z7274 u46 46),Z3076,Z3076⟩⟩,⟨⟨(R u65 Z854 65),(R Z4646 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1599,(R (R Z5454 u91 91) u106 106),Z1599,Z1599⟩,⟨Z2639,Z6250,Z2639,Z2639⟩,⟨Z3385,(R (R Z7642 u64 64) u128 128),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3455,(R Z7701 u46 46),(R u1 Z16 1)⟩,⟨Z924,(R (R Z4802 u78 78) u91 91),Z924,Z924⟩,⟨Z1724,(R Z5494 u91 91),Z1724,Z1724⟩,⟨Z2678,(R Z6425 u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z208 65),Z3713,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u86 Z1124 86),(R Z4893 u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z1945 u46 46),(R (R (R Z5608 u32 32) u96 96) u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2784 117),(R Z6760 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z447,Z3881,Z447,Z447⟩,⟨Z1288,(R Z5208 u91 91),Z1288,Z1288⟩,⟨(R u47 Z2196 47),(R Z5717 u109 109),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z2943 121),(R Z7062 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z658,(R (R Z4428 u32 32) u96 96),Z658,Z658⟩,⟨Z1459,Z5364,Z1459,Z1459⟩,⟨(R u47 Z2414 47),(R Z6016 u46 46),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7373 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3545,(R (R Z7740 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1787,(R (R Z5518 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2706,(R (R Z6529 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨Z301,Z3754,Z301,Z301⟩,⟨Z1155,(R Z4963 u91 91),Z1155,Z1155⟩,⟨Z1984,(R (R Z5624 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u53 Z2822 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z517,(R Z4034 u78 78),Z517,Z517⟩,⟨Z1325,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1325,Z1325⟩,⟨(R Z2240 u111 111),(R Z5757 u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z2976 121),Z7150,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u47 Z724 47),(R (R Z4468 u32 32) u96 96),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1496,Z5403,Z1496,Z1496⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6106,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3233 u64 64),(R Z7535 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3586,(R Z7797 u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4846 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1825 4),Z5552,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2728 53),(R Z6606 u104 104),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z332,Z3803,Z332,Z332⟩,⟨Z1180,(R (R Z4986 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2038,(R (R Z5640 u32 32) u96 96),Z2038,Z2038⟩,⟨(R Z2881 u64 64),(R Z6965 u104 104),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4250,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1347,Z5267,Z1347,Z1347⟩,⟨Z2276,(R Z5793 u109 109),Z2276,Z2276⟩,⟨(R u121 Z3027 121),Z7243,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R u80 (R Z808 u78 78) 80) u96 96),(R Z4570 u106 106),(R (R u80 (R Z808 u78 78) 80) u96 96),(R (R u80 (R Z808 u78 78) 80) u96 96)⟩,⟨Z1565,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1565,Z1565⟩,⟨Z2602,Z6172,Z2602,Z2602⟩,⟨Z3352,(R Z7599 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3645,(R (R (R Z7842 u64 64) u104 104) u128 128),(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),(R (R Z4868 u78 78) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),(R (R Z5592 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2748 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3858,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1233 u96 96),Z5026,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2125 121),(R Z5669 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2927 57),(R (R Z7008 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z608,(R (R (R Z4318 u32 32) u91 91) u96 96),Z608,Z608⟩,⟨Z1418,(R (R Z5317 u91 91) u106 106),Z1418,Z1418⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z5844,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3088,(R Z7288 u46 46),Z3088,Z3088⟩⟩,⟨⟨Z879,Z4708,Z879,Z879⟩,⟨(R Z1603 u96 96),(R Z5463 u91 91),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2648,Z6260,Z2648,Z2648⟩,⟨Z3412,Z7655,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R Z7712 u104 104),(R u65 Z21 65)⟩,⟨Z941,(R (R Z4808 u78 78) u91 91),Z941,Z941⟩,⟨Z1735,(R Z5505 u91 91),Z1735,Z1735⟩,⟨Z2684,Z6460,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z218 65),Z3726,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u86 Z1128 86),(R Z4898 u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1959,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1959,Z1959⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6814 u46 46),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z462,Z3886,Z462,Z462⟩,⟨Z1299,(R (R Z5214 u91 91) u109 109),Z1299,Z1299⟩,⟨Z2213,Z5721,Z2213,Z2213⟩,⟨(R u57 Z2947 57),(R Z7091 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R (R Z4435 u32 32) u96 96),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1471,(R Z5373 u106 106),Z1471,Z1471⟩,⟨(R u47 Z2418 47),Z6034,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7388 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3555,(R (R (R Z7758 u64 64) u104 104) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1797,Z5530,Z1797,Z1797⟩,⟨Z2713,Z6534,Z2713,Z2713⟩⟩,⟨⟨Z306,Z3763,Z306,Z306⟩,⟨Z1161,(R Z4969 u106 106),Z1161,Z1161⟩,⟨(R u47 Z1995 47),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2836 117),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z526,(R Z4047 u78 78),Z526,Z526⟩,⟨Z1330,(R (R Z5243 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2245,(R (R Z5767 u106 106) u109 109),Z2245,Z2245⟩,⟨Z2999,(R (R Z7166 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z734 80),Z4498,(R u80 Z734 80),(R u80 Z734 80)⟩,⟨Z1500,Z5408,Z1500,Z1500⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6126,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R (R Z3260 u111 111) u128 128),Z7567,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3594,(R (R (R Z7807 u64 64) u104 104) u128 128),(R u4 Z150 4)⟩,⟨(R u53 Z1038 53),(R (R Z4851 u78 78) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1833 4),(R Z5560 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2735 53),(R Z6630 u104 104),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3826,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1192,(R (R Z4990 u32 32) u96 96),Z1192,Z1192⟩,⟨Z2046,(R (R Z5644 u32 32) u96 96),Z2046,Z2046⟩,⟨(R (R Z2906 u104 104) u128 128),(R Z6976 u104 104),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4278,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1355,Z5280,Z1355,Z1355⟩,⟨(R Z2289 u106 106),Z5804,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3039 121),(R Z7253 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4586 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1569,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1569,Z1569⟩,⟨Z2609,Z6213,Z2609,Z2609⟩,⟨Z3359,Z7610,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3675,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u86 Z1108 86),(R Z4874 u78 78),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u53 Z1885 53),(R (R Z5596 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2752 117),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3862,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R Z5032 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,(R Z5682 u109 109),Z2145,Z2145⟩,⟨(R u121 Z2931 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z619,(R (R Z4340 u91 91) u109 109),Z619,Z619⟩,⟨Z1436,(R (R Z5340 u32 32) u96 96),Z1436,Z1436⟩,⟨(R u47 Z2402 47),Z5859,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3098,(R Z7328 u46 46),Z3098,Z3098⟩⟩,⟨⟨(R Z890 u22 22),(R (R Z4743 u78 78) u109 109),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1680,(R (R Z5472 u91 91) u106 106),Z1680,Z1680⟩,⟨Z2660,Z6286,Z2660,Z2660⟩,⟨Z3420,(R (R Z7672 u64 64) u128 128),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R (R Z7719 u46 46) u104 104),(R u65 Z25 65)⟩,⟨(R Z964 u91 91),(R Z4815 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1750,(R (R Z5510 u32 32) u96 96),Z1750,Z1750⟩,⟨Z2697,(R (R Z6492 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨Z243,Z3732,Z243,Z243⟩,⟨Z1134,(R Z4922 u91 91),Z1134,Z1134⟩,⟨(R Z1971 u104 104),(R (R (R Z5616 u32 32) u96 96) u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2808 53),Z6831,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z3984 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1310,(R Z5221 u91 91),Z1310,Z1310⟩,⟨Z2224,(R Z5725 u109 109),Z2224,Z2224⟩,⟨(R u57 Z2951 57),(R (R Z7117 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z716,(R (R Z4444 u32 32) u96 96),Z716,Z716⟩,⟨Z1475,(R Z5381 u106 106),Z1475,Z1475⟩,⟨(R u47 Z2426 47),Z6068,(R u47 Z2426 47),(R u47 Z2426 47)⟩,⟨Z3203,Z7490,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3572,(R (R Z7775 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1808,Z5538,Z1808,Z1808⟩,⟨Z2717,Z6562,Z2717,Z2717⟩⟩,⟨⟨Z316,Z3780,Z316,Z316⟩,⟨Z1165,Z4978,Z1165,Z1165⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z5632 u32 32) u96 96),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u117 Z2846 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4202 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1336,Z5256,Z1336,Z1336⟩,⟨Z2258,(R Z5782 u106 106),Z2258,Z2258⟩,⟨(R u57 Z3003 57),(R Z7184 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z743,Z4520,Z743,Z743⟩,⟨Z1519,Z5414,Z1519,Z1519⟩,⟨Z2573,Z6138,Z2573,Z2573⟩,⟨Z3321,Z7579,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3620,(R (R Z7819 u46 46) u104 104),(R u68 Z159 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4856 u78 78),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u4 Z1838 4),Z5571,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2739 117),(R (R Z6652 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3830,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5008,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2054,(R (R Z5648 u32 32) u96 96),Z2054,Z2054⟩,⟨(R (R Z2910 u104 104) u128 128),(R Z6986 u104 104),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4294,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1364,(R Z5285 u109 109),Z1364,Z1364⟩,⟨(R Z2294 u106 106),(R Z5822 u109 109),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3072,(R Z7261 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z843 65),Z4610,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1573,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1573,Z1573⟩,⟨Z2618,(R (R Z6230 u64 64) u128 128),Z2618,Z2618⟩,⟨Z3376,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z175,Z3690,Z175,Z175⟩,⟨(R u86 Z1115 86),(R (R Z4879 u78 78) u109 109),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u117 Z1903 117),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2756 53),Z6721,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3873,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1254 57),Z5046,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2161 u46 46),Z5700,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2935 121),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z639,(R (R Z4369 u32 32) u96 96),Z639,Z639⟩,⟨(R Z1444 u91 91),(R (R (R Z5344 u32 32) u96 96) u109 109),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u47 Z2406 47),Z5866,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3102,Z7341,Z3102,Z3102⟩⟩,⟨⟨(R u86 Z897 86),(R Z4775 u78 78),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u65 Z1698 65),(R Z5478 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,Z6362,Z2666,Z2666⟩,⟨Z3427,(R (R Z7687 u64 64) u128 128),Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33526 ok33526)
