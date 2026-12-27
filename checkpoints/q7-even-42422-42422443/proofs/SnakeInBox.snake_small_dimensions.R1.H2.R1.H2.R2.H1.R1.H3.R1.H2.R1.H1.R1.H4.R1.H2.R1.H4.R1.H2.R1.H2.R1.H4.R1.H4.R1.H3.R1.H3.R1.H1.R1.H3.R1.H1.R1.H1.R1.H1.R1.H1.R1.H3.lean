import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s31233 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 18144022470681) (lf 927828389891653660) (lf 18144022470681) (lf 18144022470681)) (node (lf 140200551866527) (lf 113263388508236) (lf 140200551866527) (lf 140200551866527)) (node (lf 1099008066820014244) (lf 8560136008302017871892) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 7379454317793767374980) (lf 3285391) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12416524455) (lf 1135024762163740700) (lf 12416524455) (lf 12416524455)) (node (lf 14027399365) (lf 9372081008709192351820) (lf 14027399365) (lf 14027399365)) (node (lf 16980517101) (lf 108861986488346) (lf 16980517101) (lf 16980517101))) (node (node (lf 14026940557) (lf 139647037456412) (lf 14026940557) (lf 14026940557)) (node (lf 131404458745999) (lf 9298239963929923944478) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843434513) (lf 6493920523659648335884) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121131109) (lf 114361021104176) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416393365) (lf 14362001413) (lf 12416393365) (lf 12416393365)) (node (lf 12416606359) (lf 117659824472116) (lf 12416606359) (lf 12416606359)) (node (lf 1777753) (lf 84671925010446) (lf 1777753) (lf 1777753)) (lf 3514795))) (node (node (node (lf 1204363) (lf 3260753) (lf 1204363) (lf 1204363)) (node (lf 123156108083344) (lf 1026919677798285340) (lf 123156108083344) (lf 123156108083344)) (node (lf 46734412161093) (lf 138552290541646) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642343) (lf 127553281785876) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1155085) (lf 3473785) (lf 1155085) (lf 1155085)) (node (lf 1532075) (lf 1144052852273938460) (lf 1532075) (lf 1532075)) (node (lf 13758980291) (lf 9150666037728258162766) (lf 13758980291) (lf 13758980291)) (node (lf 7449927727) (lf 7010609512704666730528) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013723795) (lf 1144001175697211422) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849681) (lf 11677630510) (lf 132503030849681) (lf 132503030849681)) (node (lf 132506252353743) (lf 84671790792716) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523817079) (lf 118759872987196) (lf 8523817079) (lf 8523817079))) (node (node (lf 86871821664394) (lf 16912449543) (lf 86871821664394) (lf 86871821664394)) (node (lf 1405154423310975000) (lf 1080962874132299828) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 103972048137830297449857048) (lf 103363622961166) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3326223))) (node (node (node (lf 122887) (lf 3227993) (lf 122887) (lf 122887)) (node (lf 15369281699) (lf 688156) (lf 15369281699) (lf 15369281699)) (node (lf 56630687899719) (lf 139652339056726) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789388489) (lf 104463671476246) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 87420906365067) (lf 3506559) (lf 87420906365067) (lf 87420906365067)) (node (lf 12684927117) (lf 113260301500446) (lf 12684927117) (lf 12684927117)) (node (lf 14027432133) (lf 1144040757645852756) (lf 14027432133) (lf 14027432133)) (node (lf 62129856913489) (lf 127554087092256) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 98966046916740) (lf 918833288956182580) (lf 98966046916740) (lf 98966046916740)) (node (lf 1466531) (lf 8855364992568851546158) (lf 1466531) (lf 1466531)) (node (lf 5839167571) (lf 96766418878476) (lf 5839167571) (lf 5839167571)) (node (lf 136904835801273) (lf 114362363281476) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10478020867438799962132) (lf 1144027563506122759) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11584834533905444192282) (lf 123157785346106) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 23220273178) (lf 82473304375316) (lf 23220273178) (lf 23220273178)) (lf 3244321))) (node (node (node (lf 79791760605869320014184452) (lf 3375461) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15503515811) (lf 963883575726948380) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489704943750) (lf 136355548954736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 614443) (lf 8560009910810986151962) (lf 614443) (lf 614443))) (node (node (lf 1140973581) (lf 1105948) (lf 1140973581) (lf 1140973581)) (node (lf 25841409253391) (lf 8855364983772758523934) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967751) (lf 9298240002412830916708) (lf 131405666967751) (lf 131405666967751)) (node (lf 1085498367919390896) (lf 104464745218086) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1253401) (lf 102260219002885) (lf 1253401) (lf 1253401)) (node (lf 103915996995749) (lf 8855473078959908634670) (lf 103915996995749) (lf 103915996995749)) (node (lf 1761367) (lf 1146892) (lf 1761367) (lf 1761367)) (node (lf 2089087) (lf 127557308317776) (lf 2089087) (lf 2089087))) (node (node (lf 88521357615255) (lf 1144039658604183652) (lf 88521357615255) (lf 88521357615255)) (node (lf 12685107381) (lf 9371873833230728282170) (lf 12685107381) (lf 12685107381)) (node (lf 15101206689) (lf 7674566191972782178324) (lf 15101206689) (lf 15101206689)) (lf 3424565)))) (node (node (node (node (lf 548875) (lf 3211591) (lf 548875) (lf 548875)) (node (lf 53328528777241) (lf 1035914782559158300) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200551768223) (lf 126457528238156) (lf 140200551768223) (lf 140200551768223)) (node (lf 13208400242012120989734) (lf 8560145015501272629268) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 2885787659) (lf 3457393) (lf 2885787659) (lf 2885787659)) (node (lf 15637749925) (lf 1117018059967332380) (lf 15637749925) (lf 15637749925)) (node (lf 15638077641) (lf 1117005965339295822) (lf 15638077641) (lf 15638077641)) (node (lf 15906676941) (lf 1261594) (lf 15906676941) (lf 15906676941))) (node (node (lf 7674638256168252850316) (lf 10603446277) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8781505959783715651726) (lf 98967723868206) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192721) (lf 7674512144379207122956) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389566549) (lf 107764488110136) (lf 8389566549) (lf 8389566549))) (node (node (lf 14564139161) (lf 15033475168) (lf 14564139161) (lf 14564139161)) (node (lf 12819259559) (lf 131953475846196) (lf 12819259559) (lf 12819259559)) (node (lf 66526963769431) (lf 7010483402019495477262) (lf 66526963769431) (lf 66526963769431)) (lf 3227913))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 2886000675) (lf 918836583665713180) (lf 2886000675) (lf 2886000675)) (node (lf 97926090784102505085681668) (lf 15301640276) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500738633) (lf 6789122477532624715798) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452171) (lf 9297942726354516951070) (lf 11745452171) (lf 11745452171)) (node (lf 927853687049044106) (lf 9372062995410194464846) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175194343) (lf 8560136014899087638560) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 918829990421299246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 126455514972206) (lf 1466419) (lf 1466419)) (node (lf 132506252353741) (lf 6493974566855176880140) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523800663) (lf 108864402407486) (lf 8523800663) (lf 8523800663))) (node (node (lf 837756402512576650) (lf 17046683655) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16711622837) (lf 9371909858729212428340) (lf 16711622837) (lf 16711622837)) (node (lf 136903762043081) (lf 8560172033800502018062) (lf 136903762043081) (lf 136903762043081)) (lf 3211543))) (node (node (node (lf 1171591) (lf 3391835) (lf 1171591) (lf 1171591)) (node (lf 15369412773) (lf 15435874332) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821732469624815622) (lf 136354475212896) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803241) (lf 108861718052886) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113810124972175) (lf 1089543) (lf 113810124972175) (lf 113810124972175)) (node (lf 1062952877965000868) (lf 125354929586206) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 13758931085) (lf 1144050653250650196) (lf 13758931085) (lf 13758931085)) (node (lf 13577312605488510992432) (lf 96768029491236) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 84023517438318590189256710) (lf 1026919680013271092) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 963865983540953134) (lf 1482805) (lf 1482805)) (node (lf 712787) (lf 8560136003903971360780) (lf 712787) (lf 712787)) (node (lf 1121530463204868280) (lf 127556503011396) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 18144022454295) (lf 131950321729620) (lf 18144022454295) (lf 18144022454295)) (node (lf 103916399648923) (lf 136351925076026) (lf 103916399648923) (lf 103916399648923)) (node (lf 16913268940) (lf 6789095454835348815892) (lf 16913268940) (lf 16913268940)) (lf 3227941))) (node (node (node (lf 1384583) (lf 3506533) (lf 1384583) (lf 1384583)) (node (lf 2751782949) (lf 1135020364117164060) (lf 2751782949) (lf 2751782949)) (node (lf 5973286983) (lf 139654620758136) (lf 5973286983) (lf 5973286983)) (node (lf 1941675) (lf 6936804518712649908250) (lf 1941675) (lf 1941675))) (node (node (lf 2214731789) (lf 9060384796) (lf 2214731789) (lf 2214731789)) (node (lf 91277957943849737030778894) (lf 1008893184392724510) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405532684431) (lf 9372063008604333998182) (lf 131405532684431) (lf 131405532684431)) (node (lf 958547) (lf 114360350015526) (lf 958547) (lf 958547))) (node (node (lf 5972893719) (lf 1080966172666970117) (lf 5972893719) (lf 5972893719)) (node (lf 101716973625493) (lf 9372026949020989390894) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788950) (lf 81373390077966) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 210015244632126)) (node (node (lf 105014166282391) (lf 1135033558995271782) (lf 105014166282391) (lf 105014166282391)) (node (lf 138551150198964) (lf 1144016568389894202) (lf 138551150198964) (lf 138551150198964)) (node (lf 59930430971941) (lf 87970862596116) (lf 59930430971941) (lf 59930430971941)) (lf 3227961)))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 1138821) (lf 1138821)) (node (lf 10625756950164750401552) (lf 1144001175226662940) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13624713411) (lf 139651667968076) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 107762072190996) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11476770955) (lf 3424627) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 1117019159478976540) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 8855401038958056620110) (lf 5302231115) (lf 5302231115)) (node (lf 1941709) (lf 6789149504627947126816) (lf 1941709) (lf 1941709))) (node (node (lf 3422724115) (lf 927828393717252126) (lf 3422724115) (lf 3422724115)) (node (lf 62125695688745) (lf 837765193840148526) (lf 62125695688745) (lf 62125695688745)) (node (lf 101553901350691461298487312) (lf 5903633720499123699724) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7852433461) (lf 1507384) (lf 7852433461) (lf 7852433461))) (node (node (lf 1946378259) (lf 15436128358) (lf 1946378259) (lf 1946378259)) (node (lf 104465954128038) (lf 918833285667848244) (lf 104465954128038) (lf 104465954128038)) (node (lf 66526426865689) (lf 90169483231246) (lf 66526426865689) (lf 66526426865689)) (lf 3178765))) (node (node (node (lf 106501) (lf 3539285) (lf 106501) (lf 106501)) (node (lf 11476983971) (lf 1008908577555300380) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 16912449620) (lf 125907840311491) (lf 125907840311491)) (node (lf 108807751488355205353373736) (lf 87970996813846) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13758472331) (lf 3473789) (lf 13758472331) (lf 13758472331)) (node (lf 11879669901) (lf 102265185058846) (lf 11879669901) (lf 11879669901)) (node (lf 12249124497688531386436) (lf 1135024762163740756) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718439) (lf 8560145022098342395936) (lf 17114718439) (lf 17114718439))) (node (node (lf 46731190542357) (lf 1116988374025961518) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959840803) (lf 139649654702126) (lf 3959840803) (lf 3959840803)) (node (lf 132506252353681) (lf 87970325725196) (lf 132506252353681) (lf 132506252353681)) (node (lf 66527500640313) (lf 1556542) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15944730714125) (lf 1035940073407561804) (lf 15944730714125) (lf 15944730714125)) (node (lf 136901614280857) (lf 9298239976024551850036) (lf 136901614280857) (lf 136901614280857)) (node (lf 1117015867454570696) (lf 114358739402766) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3326231))) (node (node (node (lf 204807) (lf 3539291) (lf 204807) (lf 204807)) (node (lf 10846892702916925472774) (lf 17046683676) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 118211393151171) (lf 131956697071716) (lf 118211393151171) (lf 118211393151171)) (node (lf 9150634525732254580904) (lf 127553416003606) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113811198697611) (lf 95666437472284) (lf 113811198697611) (lf 113811198697611)) (node (lf 1062952877964951692) (lf 138549069316126) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 44535523139655) (lf 9371981935014948159574) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507192074417) (lf 104464611000356) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10671562903) (lf 1144013269854748677) (lf 10671562903) (lf 10671562903)) (node (lf 33538930286629) (lf 1135002771931168814) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134419) (lf 104463000387596) (lf 14430134419) (lf 14430134419)) (node (lf 1711436585663037500) (lf 118760544075846) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 34636831121431) (lf 139646433132549) (lf 34636831121431) (lf 34636831121431)) (node (lf 855787295844221098) (lf 918836584202731578) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16913268940) (lf 84672327663636) (lf 16913268940) (lf 16913268940)) (lf 3260711))) (node (node (node (lf 1384581) (lf 3457383) (lf 1384581) (lf 1384581)) (node (lf 3288670245) (lf 131948912214044) (lf 3288670245) (lf 3288670245)) (node (lf 7047028805) (lf 1135019264605585484) (lf 7047028805) (lf 7047028805)) (node (lf 130857723052202) (lf 103364428267546) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 5436088337) (lf 126452897726492) (lf 5436088337) (lf 5436088337)) (node (lf 97318524477583) (lf 1144001175227105310) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071971074416656526) (lf 6051171644292049518604) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 679987) (lf 101166881374256) (lf 679987) (lf 679987))) (node (node (lf 3825475609) (lf 13691314252) (lf 3825475609) (lf 3825475609)) (node (lf 134702859460757) (lf 102266661453876) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748119) (lf 7010438366023221690382) (lf 119311441748119) (lf 119311441748119)) (lf 2089150)) (node (node (lf 105014032031887) (lf 1144046255204073479) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705567) (lf 9298122885732774887482) (lf 69823216705567) (lf 69823216705567)) (node (lf 13134604257418382180388) (lf 91269397528596) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3391803)))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 1138823) (lf 1138823)) (node (lf 1008894837821472912) (lf 1135002771930857500) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 945866985711370435) (lf 125358150811726) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 130857387475110) (lf 114359142055956) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 13624270987) (lf 3375481) (lf 13624270987) (lf 13624270987)) (node (lf 3959775267) (lf 1135039055815114780) (lf 3959775267) (lf 3959775267)) (node (lf 647243) (lf 9371954909019137376334) (lf 647243) (lf 647243)) (node (lf 7584211023) (lf 7674638256163890004000) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 1026907585385365534) (lf 10403094675) (lf 10403094675)) (node (lf 11879702697) (lf 9297996778346138517550) (lf 11879702697) (lf 11879702697)) (node (lf 132505178595533) (lf 6493947545257412608012) (lf 132505178595533) (lf 132505178595533)) (node (lf 16980549861) (lf 8560172059089269456956) (lf 16980549861) (lf 16980549861))) (node (node (lf 3959676955) (lf 16643981317) (lf 3959676955) (lf 3959676955)) (node (lf 104465551376534) (lf 7896134304032744914996) (lf 104465551376534) (lf 104465551376534)) (node (lf 103971162662587912732344344) (lf 91268994875406) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3162383))) (node (node (node (lf 1155205) (lf 3473751) (lf 1155205) (lf 1155205)) (node (lf 55528894308389) (lf 1135009369000722460) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026932878448541828) (lf 126458199326806) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789404873) (lf 96767089967126) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 43433863553039) (lf 3383707) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879620749) (lf 9150422816960100646942) (lf 11879620749) (lf 11879620749)) (node (lf 12249124497688531337228) (lf 1144037459110920276) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17114718383) (lf 114359947362336) (lf 17114718383) (lf 17114718383))) (node (node (lf 83418980840616371656237060) (lf 1144009971924451374) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12550840499) (lf 9371864819434403758126) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609906966672) (lf 90169349013516) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13872496542763149099064) (lf 108864805060676) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 33537319477269) (lf 1026933973664432206) (lf 33537319477269) (lf 33537319477269)) (node (lf 11584834534455804051498) (lf 112162668904506) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 9150593986187843141784) (lf 127552879132686) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3522845))) (node (node (node (lf 598033) (lf 3440993) (lf 598033) (lf 598033)) (node (lf 127005338443943) (lf 1117004865827602460) (lf 127005338443943) (lf 127005338443943)) (node (lf 7896134315035445444742) (lf 131956831289446) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893003) (lf 6936696432321592819738) (lf 893003) (lf 893003))) (node (node (lf 7600842263877932630150) (lf 102263507337244) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34637904994343) (lf 8265060166213724373022) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920481182758551566) (lf 9298276023513268551766) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 132506789224625) (lf 6789194543922755797030) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118208171532435) (lf 12483338298) (lf 118208171532435) (lf 118208171532435)) (node (lf 93091568025198314593337380) (lf 9298122879135705120814) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308436063486623812) (lf 108861046964236) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1711436585663037500) (lf 118761215164496) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 34636696870927) (lf 1144031961552699399) (lf 34636696870927) (lf 34636696870927)) (node (lf 33539064504349) (lf 7896134307331279798330) (lf 33539064504349) (lf 33539064504349)) (node (lf 193520556769312) (lf 6789122476433113088020) (lf 193520556769312) (lf 193520556769312)) (lf 3211569))) (node (node (node (lf 1646737) (lf 3391851) (lf 1646737) (lf 1646737)) (node (lf 7046832169) (lf 1026938369496236060) (lf 7046832169) (lf 7046832169)) (node (lf 13490512069) (lf 9150621000632472748108) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 7674701303260138422298) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879456911) (lf 136348368306204) (lf 11879456911) (lf 11879456911)) (node (lf 131403519221903) (lf 9150611968144450551838) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750412365) (lf 78074720927756) (lf 53331750412365) (lf 53331750412365)) (node (lf 1728691) (lf 107763951239216) (lf 1728691) (lf 1728691))) (node (node (lf 10805780631) (lf 13825531982) (lf 10805780631) (lf 10805780631)) (node (lf 9002839869819446395028) (lf 9371783757939645825076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118761685926038) (lf 5903651735997144842254) (lf 118761685926038) (lf 118761685926038)) (lf 3195139)) (node (node (lf 855771900802187406) (lf 1144052852273938439) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12819325103) (lf 9298239979323086733370) (lf 12819325103) (lf 12819325103)) (node (lf 134705543946405) (lf 7010609506107596963860) (lf 134705543946405) (lf 134705543946405)) (lf 3522875))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 90119) (lf 90119)) (node (lf 18144022470673) (lf 86867055984668) (lf 18144022470673) (lf 18144022470673)) (node (lf 12819226783) (lf 13690896460) (lf 12819226783) (lf 12819226783)) (node (lf 57731273252903) (lf 103364025614356) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1138699) (lf 3375473) (lf 1138699) (lf 1138699)) (node (lf 15637749927) (lf 1144031961552699420) (lf 15637749927) (lf 15637749927)) (node (lf 14564270277) (lf 963883575726997582) (lf 14564270277) (lf 14564270277)) (node (lf 16175177933) (lf 114359544709146) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879587985) (lf 783713205641134110) (lf 11879587985) (lf 11879587985)) (node (lf 7010555477762724118670) (lf 9372026940224896368670) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843418185) (lf 6936642381429482881036) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121131093) (lf 1441840) (lf 8121131093) (lf 8121131093))) (node (node (lf 14563877013) (lf 14362386518) (lf 14563877013) (lf 14563877013)) (node (lf 12819308711) (lf 123157382692916) (lf 12819308711) (lf 12819308711)) (node (lf 53332287348821) (lf 6051252710184853962766) (lf 53332287348821) (lf 53332287348821)) (lf 3383707))) (node (node (node (lf 1335435) (lf 3293521) (lf 1335435) (lf 1335435)) (node (lf 2617548835) (lf 1080962874132037660) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 139651802185806) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243881) (lf 5903651740395191353366) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 42333143932939) (lf 3506553) (lf 42333143932939) (lf 42333143932939)) (node (lf 1400971) (lf 95668115193886) (lf 1400971) (lf 1400971)) (node (lf 13758980235) (lf 9298239990318203011150) (lf 13758980235) (lf 13758980235)) (node (lf 8523735119) (lf 7674692299359418548256) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161207443) (lf 1144001175831429150) (lf 14161207443) (lf 14161207443)) (node (lf 16174686377) (lf 117659421818926) (lf 16174686377) (lf 16174686377)) (node (lf 123709085573265) (lf 8559982881516640485388) (lf 123709085573265) (lf 123709085573265)) (node (lf 8121147495) (lf 118759872987196) (lf 8121147495) (lf 8121147495))) (node (node (lf 102265185853586) (lf 16912539772) (lf 102265185853586) (lf 102265185853586)) (node (lf 1405189058262794264) (lf 1116991671688134708) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 123709622509769) (lf 104463134605326) (lf 123709622509769) (lf 123709622509769)) (lf 3195157))) (node (node (node (lf 188423) (lf 3277145) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 14362001436) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687948871) (lf 125359358771296) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835899593) (lf 104463671476246) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 96216999387275) (lf 3539327) (lf 96216999387275) (lf 96216999387275)) (node (lf 15906349221) (lf 10603888670) (lf 15906349221) (lf 15906349221)) (node (lf 15906513101) (lf 1117024657037197396) (lf 15906513101) (lf 15906513101)) (node (lf 62129722695761) (lf 91270471270436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 98966248267908) (lf 927840488210939956) (lf 98966248267908) (lf 98966248267908)) (node (lf 1466515) (lf 9150512897748741242926) (lf 1466515) (lf 1466515)) (node (lf 696403) (lf 101164465455116) (lf 696403) (lf 696403)) (node (lf 136905574121688) (lf 8560262135479863541828) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10478020867438799962124) (lf 117656670355540) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 105016045559987) (lf 125356808634426) (lf 105016045559987) (lf 105016045559987)) (node (lf 190221015138330) (lf 82473304375316) (lf 190221015138330) (lf 190221015138330)) (lf 3277089))) (node (node (node (lf 1106053) (lf 3391845) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 1026933971449659420) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 138554572243056) (lf 1646665) (lf 1646665)) (node (lf 1630363545496010794) (lf 87971265249306) (lf 1630363545496010794) (lf 1630363545496010794))) (node (node (lf 2214731791) (lf 113258757996572) (lf 2214731791) (lf 2214731791)) (node (lf 34637770711055) (lf 9150512888952648220702) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858267791) (lf 9372026978707803340900) (lf 114912858267791) (lf 114912858267791)) (node (lf 1085498367650955440) (lf 104464745218086) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1677910037) (lf 102263507550266) (lf 1677910037) (lf 1677910037)) (node (lf 103916265447589) (lf 9150620984139798331438) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106587207) (lf 127552744914956) (lf 48934106587207) (lf 48934106587207)) (node (lf 210015244697710) (lf 1769560) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 88521357615247) (lf 1144039658738401380) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100906021045) (lf 963872580610719802) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709622460577) (lf 7969714097152671875092) (lf 123709622460577) (lf 123709622460577)) (lf 3506485)))) (node (node (node (node (lf 286739) (lf 3260743) (lf 286739) (lf 286739)) (node (lf 10625473221738958618640) (lf 1080950779503951900) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1144019321196232862) (lf 131955086458956) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 131407277777095) (lf 104463537258516) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1812062219) (lf 3482023) (lf 1812062219) (lf 1812062219)) (node (lf 12416589993) (lf 1135032458745249820) (lf 12416589993) (lf 12416589993)) (node (lf 15638143177) (lf 1135020364117213262) (lf 15638143177) (lf 15638143177)) (node (lf 1941733) (lf 127553684439066) (lf 1941733) (lf 1941733))) (node (node (lf 1204243) (lf 10604290078) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715618958) (lf 9371756733043346669614) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 101553901350691461298487368) (lf 81373255860236) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8389566517) (lf 114361557975096) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269787) (lf 15033491552) (lf 1269787) (lf 1269787)) (node (lf 12819259543) (lf 136351522422836) (lf 12819259543) (lf 12819259543)) (node (lf 66526426882073) (lf 7674566188674247294990) (lf 66526426882073) (lf 66526426882073)) (lf 3260681))) (node (node (node (lf 1597603) (lf 3424597) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 927843783054671900) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 15435874388) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738601) (lf 7010483406417541988374) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9887797105876965343236) (lf 3391869) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550758563) (lf 98966650126366) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 9372081009808703979598) (lf 1679437) (lf 1679437)) (node (lf 17114734831) (lf 103364830920736) (lf 17114734831) (lf 17114734831))) (node (node (lf 1220629) (lf 95666437783598) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 131953073193006) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556881) (lf 6936696424625011425292) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798679) (lf 114361960628286) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888236565) (lf 17046757502) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622825) (lf 9150611980239078457396) (lf 16711622825) (lf 16711622825)) (node (lf 136903762043033) (lf 107761669537806) (lf 136903762043033) (lf 136903762043033)) (lf 3227927))) (node (node (node (lf 1237127) (lf 3440987) (lf 1237127) (lf 1237127)) (node (lf 8412526037914533249156) (lf 16107044892) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118211393167559) (lf 138553498501216) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150666052579048063176) (lf 114359276273686) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113811198713999) (lf 86870344319004) (lf 113811198713999) (lf 113811198713999)) (node (lf 1062946280492531852) (lf 126454441230366) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 15906480269) (lf 1144052852273938516) (lf 15906480269) (lf 15906480269)) (node (lf 111225344864161882050265136) (lf 8560118002699601379364) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10256777027746147745798) (lf 1035926879268028468) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 33538930286643) (lf 1008901980485746734) (lf 33538930286643) (lf 33538930286643)) (node (lf 680003) (lf 103363488743436) (lf 680003) (lf 680003)) (node (lf 136904768684216) (lf 114362497499206) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 18144022454287) (lf 136348368306260) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916399583387) (lf 138550948364346) (lf 103916399583387) (lf 103916399583387)) (node (lf 1835212) (lf 6936669407425293664276) (lf 1835212) (lf 1835212)) (lf 3309861))) (node (node (node (lf 1646727) (lf 3359079) (lf 1646727) (lf 1646727)) (node (lf 3288670247) (lf 1144027563506122780) (lf 3288670247) (lf 3288670247)) (node (lf 7047028807) (lf 139654889193596) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 101165404979226) (lf 1958091) (lf 1958091))) (node (node (lf 3288473613) (lf 117656804573212) (lf 3288473613) (lf 3288473613)) (node (lf 105015240155307) (lf 1035914782559600670) (lf 105015240155307) (lf 105015240155307)) (node (lf 1071971074416656582) (lf 9372081023002843512934) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 958515) (lf 114360350015526) (lf 958515) (lf 958515))) (node (node (lf 2214797333) (lf 1144016568860000314) (lf 2214797333) (lf 2214797333)) (node (lf 134702591025301) (lf 9298276001523035996206) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511405016791359471638) (lf 5682272792713718054926) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1720444884563640382)) (node (node (lf 105014166282383) (lf 1144040758115811430) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 8412679170193105797178) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 7010501419716539875348) (lf 57731139018789) (lf 57731139018789)) (lf 3277113)))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 1204357) (lf 1204357)) (node (lf 123705863954585) (lf 11677319196) (lf 123705863954585) (lf 123705863954585)) (node (lf 14161584323) (lf 13825114190) (lf 14161584323) (lf 14161584323)) (node (lf 130857454854342) (lf 108861583835156) (lf 130857454854342) (lf 130857454854342))) (node (node (lf 13624254603) (lf 3473779) (lf 13624254603) (lf 13624254603)) (node (lf 3154468899) (lf 1135033558256893980) (lf 3154468899) (lf 3154468899)) (node (lf 5167996995) (lf 9150548944137946316878) (lf 5167996995) (lf 5167996995)) (node (lf 1957999) (lf 91270202834976) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 86870478979102) (lf 1812127763) (lf 1812127763)) (node (lf 62125695688721) (lf 7896044228741662457902) (lf 62125695688721) (lf 62125695688721)) (node (lf 101553901350691461298454544) (lf 82472767504396) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16980582645) (lf 104466221613116) (lf 16980582645) (lf 16980582645))) (node (node (lf 3959660571) (lf 15435874311) (lf 3959660571) (lf 3959660571)) (node (lf 104465954128022) (lf 8855355988668131672116) (lf 104465954128022) (lf 104465954128022)) (node (lf 66526963769417) (lf 7305658328797149446158) (lf 66526963769417) (lf 66526963769417)) (lf 3195149))) (node (node (node (lf 172037) (lf 3359063) (lf 172037) (lf 172037)) (node (lf 801734203301724323) (lf 1026922976333217820) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 125907840344261) (lf 17046683732) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789404901) (lf 90170020102166) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13758505101) (lf 3506557) (lf 13758505101) (lf 13758505101)) (node (lf 12684976293) (lf 837756397747126302) (lf 12684976293) (lf 12684976293)) (node (lf 12248998395249496195084) (lf 1144031961552699476) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040911055) (lf 104464342564896) (lf 16040911055) (lf 16040911055))) (node (node (lf 46732801187861) (lf 1116988373152940039) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959840787) (lf 918829987132964910) (lf 3959840787) (lf 3959840787)) (node (lf 8855446076609906966728) (lf 8560009903114404757516) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13872496543863466164312) (lf 7674737355146901635140) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 33537051025429) (lf 1117004866700378188) (lf 33537051025429) (lf 33537051025429)) (node (lf 1116994424494424216) (lf 9372026952319524274228) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1008925627905540248) (lf 118756785979406) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3375389))) (node (node (node (lf 204805) (lf 3318163) (lf 204805) (lf 204805)) (node (lf 10847144904496058220550) (lf 927853678659469340) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127007486173379) (lf 136354743648356) (lf 127007486173379) (lf 127007486173379)) (node (lf 9150666052579047833768) (lf 6051252716781923729434) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113811198828687) (lf 95666571690012) (lf 113811198828687) (lf 113811198828687)) (node (lf 1433647) (lf 139648580960286) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 9150666042126304673878) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507191877809) (lf 114360215797796) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118208171548823) (lf 1144013270325116980) (lf 118208171548823) (lf 118208171548823)) (node (lf 33538930286613) (lf 1144009971320127534) (lf 33538930286613) (lf 33538930286613)) (node (lf 117661905731730) (lf 8560172032700990390284) (lf 117661905731730) (lf 117661905731730)) (node (lf 208915598835772) (lf 118760544075846) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 34636831121423) (lf 139646903238740) (lf 34636831121423) (lf 34636831121423)) (node (lf 846779546229620890) (lf 7896125300132025040954) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1843297) (lf 8559982885914686996500) (lf 1843297) (lf 1843297)) (lf 3309863))) (node (node (node (lf 1646725) (lf 3506535) (lf 1646725) (lf 1646725)) (node (lf 3825541157) (lf 136347495596060) (lf 3825541157) (lf 3825541157)) (node (lf 5973352521) (lf 1144026463994544204) (lf 5973352521) (lf 5973352521)) (node (lf 7584194661) (lf 8560136011600552755226) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436219409) (lf 131948911755269) (lf 5436219409) (lf 5436219409)) (node (lf 131403519221927) (lf 8855401012569777553438) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071971074416623758) (lf 6493893502061884063756) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1666396741098422322) (lf 103365904662576) (lf 1666396741098422322) (lf 1666396741098422322))) (node (node (lf 5972959257) (lf 13825064965) (lf 5972959257) (lf 5972959257)) (node (lf 6936804533563976614036) (lf 7527109350565335220276) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 7305586271203111387150) (lf 119311441649815) (lf 119311441649815)) (lf 17114710206)) (node (node (lf 105014031999119) (lf 1144050653250650117) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216607263) (lf 9371909862027747311674) (lf 69823216607263) (lf 69823216607263)) (node (lf 130307766132901) (lf 96766955749396) (lf 130307766132901) (lf 130307766132901)) (lf 3440955)))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 1204359) (lf 1204359)) (node (lf 123156108132504) (lf 12080021532) (lf 123156108132504) (lf 123156108132504)) (node (lf 1613893) (lf 126457662455886) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 118757188632596) (lf 1908841) (lf 1908841))) (node (node (lf 11476885643) (lf 3408249) (lf 11476885643) (lf 11476885643)) (node (lf 3959775243) (lf 1144046255204073500) (lf 3959775243) (lf 3959775243)) (node (lf 614467) (lf 9150621001731984375886) (lf 614467) (lf 614467)) (node (lf 7584210991) (lf 96767761055776) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013707411) (lf 1035914784774340638) (lf 12013707411) (lf 12013707411)) (node (lf 11879702673) (lf 9371783754641110941742) (lf 11879702673) (lf 11879702673)) (node (lf 114912858316945) (lf 6936669403027247153164) (lf 114912858316945) (lf 114912858316945)) (node (lf 16980549813) (lf 107764756545596) (lf 16980549813) (lf 16980549813))) (node (node (lf 102815008776339) (lf 16644087928) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515577) (lf 8855364995867386429492) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297584173080) (lf 7674638246268285353998) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 3211535))) (node (node (node (lf 1220741) (lf 3490135) (lf 1220741) (lf 1220741)) (node (lf 10773132748219717271556) (lf 1144016568389681180) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1026932878649892996) (lf 131955757547606) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136904835915977) (lf 101165136543766) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 43433863667727) (lf 3408255) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685025421) (lf 9297996769550045495326) (lf 12685025421) (lf 12685025421)) (node (lf 14027432139) (lf 1117018059967332436) (lf 14027432139) (lf 14027432139)) (node (lf 16040714415) (lf 118757993938976) (lf 16040714415) (lf 16040714415))) (node (node (lf 810731505810817156) (lf 837768490630152197) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170915) (lf 927837186387722286) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609906933904) (lf 7231916387398939181068) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 136905641238745) (lf 7969930296323065118788) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 33537319477261) (lf 1135020364855738446) (lf 33537319477261) (lf 33537319477261)) (node (lf 11584834534455804051482) (lf 113262180548666) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1117015867454455960) (lf 5903633724897170210836) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3490079))) (node (node (node (lf 335897) (lf 3473761) (lf 335897) (lf 335897)) (node (lf 15503532199) (lf 1135019264605519900) (lf 15503532199) (lf 15503532199)) (node (lf 8486430125394151096454) (lf 136354877866086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 892971) (lf 7010483408616565243930) (lf 892971) (lf 892971))) (node (node (lf 7600842271574581174406) (lf 229381) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 26941189316623) (lf 9298077834343338311710) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920480632667160590) (lf 9372062999808240975958) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1085498367919587536) (lf 8560081975002093977638) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14429642899) (lf 12483354682) (lf 14429642899) (lf 14429642899)) (node (lf 93091568025198314593337364) (lf 9371909855430677545006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308436063486623764) (lf 114358605185036) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980549821) (lf 8560262142076933308496) (lf 16980549821) (lf 16980549821))) (node (node (lf 34636696838159) (lf 1035953267547095140) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570860085) (lf 8855364999165921312826) (lf 68723570860085) (lf 68723570860085)) (node (lf 193520556703776) (lf 6936696429023057936404) (lf 193520556703776) (lf 193520556703776)) (lf 3309873))) (node (node (node (lf 1384601) (lf 3457387) (lf 1384601) (lf 1384601)) (node (lf 7046897705) (lf 1035945568885194780) (lf 7046897705) (lf 7046897705)) (node (lf 14027399367) (lf 9371981929517390020684) (lf 14027399367) (lf 14027399367)) (node (lf 7315693645) (lf 104463939911706) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940559) (lf 138547525812252) (lf 14026940559) (lf 14026940559)) (node (lf 96218744414351) (lf 9371972897029367824414) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434573) (lf 5682263784414951669772) (lf 62127843434573) (lf 62127843434573)) (node (lf 16376283314) (lf 108863462883376) (lf 16376283314) (lf 16376283314))) (node (node (lf 12416393367) (lf 688133) (lf 12416393367) (lf 12416393367)) (node (lf 9002857884217955877012) (lf 112162266251316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 972895731106496662) (lf 6936669404126758780942) (lf 972895731106496662) (lf 972895731106496662)) (lf 3227907)) (node (node (lf 855771900802154638) (lf 783713199668314140) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819325087) (lf 9372026955618059157562) (lf 12819325087) (lf 12819325087)) (node (lf 1099008067021611204) (lf 7674692292762348781588) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3277119))))) (node (node (node (node (node (lf 155659) (lf 3260741) (lf 155659) (lf 155659)) (node (lf 53328528793629) (lf 963857187447488540) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114325167) (lf 117661435084876) (lf 17114325167) (lf 17114325167)) (node (lf 13208400242012188368966) (lf 7231979442191768993812) (lf 13208400242012188368966) (lf 13208400242012188368966))) (node (node (lf 1006739467) (lf 3408241) (lf 1006739467) (lf 1006739467)) (node (lf 11879653541) (lf 1035953265466703900) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 1008919572671791182) (lf 15638012101) (lf 15638012101)) (node (lf 1974509) (lf 118757591285786) (lf 1974509) (lf 1974509))) (node (node (lf 14027071633) (lf 837756401035460638) (lf 14027071633) (lf 14027071633)) (node (lf 8781505959783715651750) (lf 9298275992726942973982) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192781) (lf 7010429357724455305228) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121131061) (lf 127555160834096) (lf 8121131061) (lf 8121131061))) (node (node (lf 12416458905) (lf 14362001415) (lf 12416458905) (lf 12416458905)) (node (lf 12819308695) (lf 125356405981236) (lf 12819308695) (lf 12819308695)) (node (lf 66526426882133) (lf 6493974567954688507918) (lf 66526426882133) (lf 66526426882133)) (lf 3178761))) (node (node (node (lf 1597579) (lf 3342673) (lf 1597579) (lf 1597579)) (node (lf 2885984291) (lf 1144013269854748700) (lf 2885984291) (lf 2885984291)) (node (lf 55531042054213) (lf 14362001492) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755017) (lf 7010456384819777716246) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 42333143965709) (lf 3187075) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745452195) (lf 783713202218582046) (lf 11745452195) (lf 11745452195)) (node (lf 13893198019) (lf 9372026966613175435342) (lf 13893198019) (lf 13893198019)) (node (lf 8523735087) (lf 7969840204539308245024) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013756563) (lf 11678031918) (lf 12013756563) (lf 12013756563)) (node (lf 16174686353) (lf 123156980039726) (lf 16174686353) (lf 16174686353)) (node (lf 132505178595473) (lf 84671790792716) (lf 132505178595473) (lf 132505178595473)) (node (lf 8121147479) (lf 1540156) (lf 8121147479) (lf 8121147479))) (node (node (lf 102265185853578) (lf 17046683653) (lf 102265185853578) (lf 102265185853578)) (node (lf 12416622761) (lf 1144013269855010868) (lf 12416622761) (lf 12416622761)) (node (lf 136904298930391) (lf 104463134605326) (lf 136904298930391) (lf 136904298930391)) (lf 3227925))) (node (node (node (lf 319495) (lf 3342681) (lf 319495) (lf 319495)) (node (lf 12148088997) (lf 15033171996) (lf 12148088997) (lf 12148088997)) (node (lf 98530627489893313900199942) (lf 126458870415456) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899561) (lf 107762206408726) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113809185431691) (lf 98964972404743) (lf 113809185431691) (lf 113809185431691)) (node (lf 15906349197) (lf 117658348077086) (lf 15906349197) (lf 15906349197)) (node (lf 14027432077) (lf 1135039055815114836) (lf 14027432077) (lf 14027432077)) (node (lf 62129454063665) (lf 6789194542823244169252) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 98961684070405) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 9298086850338686091310) (lf 12550824099) (lf 12550824099)) (node (lf 5704933443) (lf 7010609501709550452748) (lf 5704933443) (lf 5704933443)) (node (lf 136905574121656) (lf 118760409858116) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10478020865789331144716) (lf 125353251864660) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 105016045559963) (lf 126456320278586) (lf 105016045559963) (lf 105016045559963)) (node (lf 190221015138330) (lf 5903651739295679725588) (lf 190221015138330) (lf 190221015138330)) (lf 3178789))) (node (node (node (lf 1187975) (lf 3424613) (lf 1187975) (lf 1187975)) (node (lf 8486285992611741450374) (lf 1080977167783411740) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528773) (lf 139654083887216) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 90170288537626) (lf 1958125) (lf 1958125))) (node (node (lf 3288473615) (lf 5637373957) (lf 3288473615) (lf 3288473615)) (node (lf 91277957943850287122169894) (lf 9298086841542593069086) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967695) (lf 9372026979807314968678) (lf 131405666967695) (lf 131405666967695)) (node (lf 1085497268139327664) (lf 8560172046994641551398) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2214797335) (lf 1008908580038639674) (lf 2214797335) (lf 2214797335)) (node (lf 103916265447573) (lf 9371981913024715604014) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 6936642382528994508814) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884563640382) (lf 1900648) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 105014166282395) (lf 1080990363332509798) (lf 105014166282395) (lf 105014166282395)) (node (lf 16980091067) (lf 1080966172667183162) (lf 16980091067) (lf 16980091067)) (node (lf 123709555343520) (lf 87970862596116) (lf 123709555343520) (lf 123709555343520)) (lf 3178809)))) (node (node (node (node (lf 548899) (lf 3342663) (lf 548899) (lf 548899)) (node (lf 87046200935750735069642768) (lf 1116979577059786780) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4765294659) (lf 136353133035596) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777063) (lf 107762072190996) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9597722763) (lf 3359091) (lf 9597722763) (lf 9597722763)) (node (lf 15637815465) (lf 1144039658134208540) (lf 15637815465) (lf 15637815465)) (node (lf 8560262142083443769540) (lf 1144027563506171982) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16980484301) (lf 7010501426313609642016) (lf 16980484301) (lf 16980484301))) (node (node (lf 1543675923) (lf 10603446279) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 102266258800686) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553310987325458780586000) (lf 8559955859918876213260) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7852564565) (lf 118759604551736) (lf 7852564565) (lf 7852564565))) (node (node (lf 32437673631771) (lf 15301640197) (lf 32437673631771) (lf 32437673631771)) (node (lf 12013854871) (lf 138550545711156) (lf 12013854871) (lf 12013854871)) (node (lf 66526963769429) (lf 87970459942926) (lf 66526963769429) (lf 66526963769429)) (lf 3293449))) (node (node (node (lf 7158066364012550996100) (lf 3473749) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 102260219002908) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115941660810297348) (lf 16107044948) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642281) (lf 7969714098252183502870) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9887797112474236461060) (lf 3416479) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12550758539) (lf 8264952079822667284510) (lf 12550758539) (lf 12550758539)) (node (lf 44535388921869) (lf 1080981565829988436) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194319) (lf 7231979448788838760480) (lf 16175194319) (lf 16175194319))) (node (node (lf 29139004465171) (lf 1026916381478387758) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187619) (lf 136351119769646) (lf 3557187619) (lf 3557187619)) (node (lf 132505178579089) (lf 7010483400919983849484) (lf 132505178579089) (lf 132505178579089)) (node (lf 2039929) (lf 118760007204926) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236557) (lf 112159112200268) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622809) (lf 9371972909123995729972) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930377) (lf 108861181181966) (lf 136904298930377) (lf 136904298930377)) (lf 3277079))) (node (node (node (lf 1368199) (lf 3473755) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 16643981340) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 139653010145376) (lf 127007486189767) (lf 127007486189767)) (node (lf 9150666052579048063144) (lf 114359276273686) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 96217938911371) (lf 86863432089607) (lf 96217938911371) (lf 96217938911371)) (node (lf 1062952877965000844) (lf 131951999451166) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 8707800064226900869260) (lf 9150621006130030886998) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510795824) (lf 101166076067876) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10256777031044749778950) (lf 1080962875541815348) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 31339638579221) (lf 1080959575597416494) (lf 31339638579221) (lf 31339638579221)) (node (lf 679955) (lf 7231979437793722482700) (lf 679955) (lf 679955)) (node (lf 2072701) (lf 8560226107782356140102) (lf 2072701) (lf 2072701))) (node (node (lf 34636831121435) (lf 138546787287045) (lf 34636831121435) (lf 34636831121435)) (node (lf 105015911276699) (lf 139650460008506) (lf 105015911276699) (lf 105015911276699)) (node (lf 2064608) (lf 7231817312605183361044) (lf 2064608) (lf 2064608)) (lf 3162407))) (node (node (node (lf 1187973) (lf 3408231) (lf 1187973) (lf 1187973)) (node (lf 3825541159) (lf 117653516222492) (lf 3825541159) (lf 3825541159)) (node (lf 5436416069) (lf 927853679062138956) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 7674692296060883664922) (lf 1958059) (lf 1958059))) (node (node (lf 5435957261) (lf 125353386082332) (lf 5435957261) (lf 5435957261)) (node (lf 97318524510351) (lf 1116979577060229150) (lf 97318524510351) (lf 97318524510351)) (node (lf 936862535504150670) (lf 9372081028500401651824) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 974931) (lf 1359910) (lf 974931) (lf 974931))) (node (node (lf 3825410069) (lf 13690830853) (lf 3825410069) (lf 3825410069)) (node (lf 103915996881045) (lf 9372062977818008420398) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104419007622332438) (lf 5903633721598635327502) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2089198)) (node (node (lf 87421577519247) (lf 1144040757645852679) (lf 87421577519247) (lf 87421577519247)) (node (lf 34638576082975) (lf 8855401027962940342330) (lf 34638576082975) (lf 34638576082975)) (node (lf 13134604257418583777348) (lf 7231862348601457147924) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3309881)))) (node (node (node (node (lf 1335429) (lf 3539277) (lf 1335429) (lf 1335429)) (node (lf 123705863954577) (lf 1080959575597105180) (lf 123705863954577) (lf 123705863954577)) (node (lf 13624729795) (lf 117661569302606) (lf 13624729795) (lf 13624729795)) (node (lf 130857454854310) (lf 108861583835156) (lf 130857454854310) (lf 130857454854310))) (node (node (lf 10403045515) (lf 3506547) (lf 10403045515) (lf 10403045515)) (node (lf 3959808043) (lf 1144040757645852700) (lf 3959808043) (lf 3959808043)) (node (lf 630859) (lf 9298122896727891165262) (lf 630859) (lf 630859)) (node (lf 7584211047) (lf 7231916398394055458848) (lf 7584211047) (lf 7584211047))) (node (node (lf 3422740499) (lf 963857190736281630) (lf 3422740499) (lf 3422740499)) (node (lf 1369121227842846736) (lf 8855274920576303972398) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 101553901350691461164236816) (lf 82472767504396) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16712114405) (lf 104466221613116) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080595987) (lf 16107044869) (lf 2080595987) (lf 2080595987)) (node (lf 101167016493206) (lf 9371864822732938641460) (lf 101167016493206) (lf 101167016493206)) (node (lf 66526963769369) (lf 7674593210272011567118) (lf 66526963769369) (lf 66526963769369)) (lf 3244301))) (node (node (node (lf 303109) (lf 3408215) (lf 303109) (lf 303109)) (node (lf 1351717) (lf 1080966172666970140) (lf 1351717) (lf 1351717)) (node (lf 918844288368394372) (lf 123159664394326) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136904835916005) (lf 6789149499130388987926) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 918813498284261508) (lf 3539325) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12684976269) (lf 8264979101420431556638) (lf 12684976269) (lf 12684976269)) (node (lf 12249124497688531386380) (lf 1080987063388209236) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040911023) (lf 107762877497376) (lf 16040911023) (lf 16040911023))) (node (node (lf 83417800140907063963435012) (lf 1135002772669693998) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11289668610479358230546) (lf 7896125293534955274286) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 8265082710607389065360) (lf 87970325725196) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13872496543863466164280) (lf 108864805060676) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 33537051025421) (lf 1144026464464650316) (lf 33537051025421) (lf 33537051025421)) (node (lf 1531963) (lf 9372062981116543303732) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570648) (lf 127552879132686) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3440925))) (node (node (node (lf 204817) (lf 3375457) (lf 204817) (lf 204817)) (node (lf 11342766243) (lf 1026932871938015260) (lf 11342766243) (lf 11342766243)) (node (lf 127008023044291) (lf 138553766936676) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150666052578913616040) (lf 6493974574551758274586) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 6420178585566483398790) (lf 98959536390149) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189349415) (lf 7600977379558972555294) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920481182758551622) (lf 9298239994716249522262) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507057856721) (lf 118758262374436) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14429659287) (lf 1144013269854748679) (lf 14429659287) (lf 14429659287)) (node (lf 31339638464533) (lf 8855401021365870575662) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972369477) (lf 107761535320076) (lf 48933972369477) (lf 48933972369477)) (node (lf 208915598770236) (lf 1622086) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 17044242358287) (lf 139646433132551) (lf 17044242358287) (lf 17044242358287)) (node (lf 855786745484361882) (lf 9371864826031473524794) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332287299617) (lf 84672327663636) (lf 53332287299617) (lf 53332287299617)) (lf 3408175))) (node (node (node (lf 1253521) (lf 3309929) (lf 1253521) (lf 1253521)) (node (lf 7046766629) (lf 138546787287068) (lf 7046766629) (lf 7046766629)) (node (lf 7047094345) (lf 8486529206778466173004) (lf 7047094345) (lf 7047094345)) (node (lf 8389533805) (lf 103364428267546) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731956877) (lf 131950321729564) (lf 9731956877) (lf 9731956877)) (node (lf 105015240155279) (lf 9150548917749667250206) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071970524325265550) (lf 7674485122781442850828) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007251) (lf 104465416306736) (lf 2007251) (lf 2007251))) (node (node (lf 5973155865) (lf 13825515598) (lf 5973155865) (lf 5973155865)) (node (lf 9002857885867424759972) (lf 7600896326860307644468) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 82472901722126) (lf 118211661586583) (lf 118211661586583)) (lf 17114710206)) (node (node (lf 720663361889681550) (lf 1144050653720461432) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1432179320012783646) (lf 9371954898024021098554) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 134705812644005) (lf 6936804515414115024916) (lf 134705812644005) (lf 134705812644005)) (lf 3473723)))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 1335431) (lf 1335431)) (node (lf 123156108132496) (lf 98961684070428) (lf 123156108132496) (lf 123156108132496)) (node (lf 55530505150531) (lf 131955220676686) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454243941) (lf 118757188632596) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13624369291) (lf 3424633) (lf 13624369291) (lf 13624369291)) (node (lf 1433771) (lf 1135043453861691420) (lf 1433771) (lf 1433771)) (node (lf 614411) (lf 9298194954321929224270) (lf 614411) (lf 614411)) (node (lf 8523735143) (lf 6936804522011184791584) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161191059) (lf 1080950781048127518) (lf 14161191059) (lf 14161191059)) (node (lf 16174686383) (lf 112161863598126) (lf 16174686383) (lf 16174686383)) (node (lf 123709085573321) (lf 7010456379322219577356) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443547829) (lf 108864268189756) (lf 16443547829) (lf 16443547829))) (node (node (lf 102815008776331) (lf 16912449541) (lf 102815008776331) (lf 102815008776331)) (node (lf 66524279119913) (lf 9371873829932193398836) (lf 66524279119913) (lf 66524279119913)) (node (lf 103972048106303450790821912) (lf 96766553096206) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3244303))) (node (node (node (lf 1351813) (lf 3178841) (lf 1351813) (lf 1351813)) (node (lf 11342749859) (lf 13690830876) (lf 11342749859) (lf 11342749859)) (node (lf 1630279) (lf 136353804124246) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 103364159832086) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 81604190059559036492267526) (lf 3441023) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 15906349233) (lf 9371783745845017919518) (lf 15906349233) (lf 15906349233)) (node (lf 13758980293) (lf 1117019159478976596) (lf 13758980293) (lf 13758980293)) (node (lf 9372026984762097385646) (lf 118757993938976) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 83572884127876) (lf 12080021509) (lf 83572884127876) (lf 83572884127876)) (node (lf 12148170899) (lf 7896134300734210031662) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609772716176) (lf 7305703363693911605260) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 136905641238713) (lf 114362363281476) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537050976269) (lf 1144027563506122757) (lf 33537050976269) (lf 33537050976269)) (node (lf 11584834534455803985946) (lf 12482936890) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 23220338762) (lf 6789077440436839301140) (lf 23220338762) (lf 23220338762)) (lf 3178785))) (node (node (node (lf 598041) (lf 3490145) (lf 598041) (lf 598041)) (node (lf 11745419427) (lf 1144026463994478620) (lf 11745419427) (lf 11745419427)) (node (lf 8486466154191170060422) (lf 138553901154406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 7674566195271317061658) (lf 909387) (lf 909387))) (node (node (lf 7600842271574514024582) (lf 1089564) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34637904994319) (lf 8265069173412979130398) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300615) (lf 9372081014206750490710) (lf 114912858300615) (lf 114912858300615)) (node (lf 1085498367919587504) (lf 96768163708966) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14429708439) (lf 918836583665713157) (lf 14429708439) (lf 14429708439)) (node (lf 93091568025196665124454420) (lf 9150611976940543574062) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308434414017740820) (lf 118756651761676) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980484285) (lf 118761215164496) (lf 16980484285) (lf 16980484285))) (node (node (lf 10551816850933027127310) (lf 1080989263820882020) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 68723570860061) (lf 9150512904345811009594) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101272273) (lf 7010483405318030360596) (lf 15101272273) (lf 15101272273)) (lf 3309875))) (node (node (node (lf 1646745) (lf 3506539) (lf 1646745) (lf 1646745)) (node (lf 11342766245) (lf 1080981565829988380) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 9298239989218691383372) (lf 14564270279) (lf 14564270279)) (node (lf 8389501005) (lf 104463939911706) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805715085) (lf 139646903238684) (lf 10805715085) (lf 10805715085)) (node (lf 105015105904783) (lf 8855473070163815612446) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843434569) (lf 5903624713299868942348) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007157) (lf 108863462883376) (lf 2007157) (lf 2007157))) (node (node (lf 14563877015) (lf 1089620) (lf 14563877015) (lf 14563877015)) (node (lf 9002857885867424645268) (lf 113261777895476) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118761685827734) (lf 7010456380421731205134) (lf 118761685827734) (lf 118761685827734)) (lf 3293443)) (node (node (lf 855771350710796430) (lf 10603446300) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325179) (lf 9372062984415078187066) (lf 17114325179) (lf 17114325179)) (node (lf 1099008067021611172) (lf 7969840197942238478356) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3309887))))) (node (node (node (node (node (lf 286731) (lf 3162439) (lf 286731) (lf 286731)) (node (lf 53328528793625) (lf 1008893184392282140) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325151) (lf 123158993305676) (lf 17114325151) (lf 17114325151)) (node (lf 13208400242012188368934) (lf 104463537258516) (lf 13208400242012188368934) (lf 13208400242012188368934))) (node (node (lf 1812045835) (lf 3441009) (lf 1812045835) (lf 1812045835)) (node (lf 12416524453) (lf 1080989262411497500) (lf 12416524453) (lf 12416524453)) (node (lf 14564335817) (lf 1080977167783460942) (lf 14564335817) (lf 14564335817)) (node (lf 16980484325) (lf 127553684439066) (lf 16980484325) (lf 16980484325))) (node (node (lf 14027202705) (lf 837756401169678366) (lf 14027202705) (lf 14027202705)) (node (lf 8781442908838841073806) (lf 9372080983420424912926) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192777) (lf 7231790286609372577804) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389566565) (lf 103366441533496) (lf 8389566565) (lf 8389566565))) (node (node (lf 14563942553) (lf 14362402902) (lf 14563942553) (lf 14563942553)) (node (lf 12416508055) (lf 126455917625396) (lf 12416508055) (lf 12416508055)) (node (lf 48934106603545) (lf 6936696425724523053070) (lf 48934106603545) (lf 48934106603545)) (lf 3211529))) (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 3422855203) (lf 12482723868) (lf 3422855203) (lf 3422855203)) (node (lf 55531042086981) (lf 15033172052) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642341) (lf 84672461881366) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9887580933094851559428) (lf 3219847) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550791339) (lf 8855220868584682405918) (lf 12550791339) (lf 12550791339)) (node (lf 13893197963) (lf 9298276019115222040654) (lf 13893197963) (lf 13893197963)) (node (lf 7449731119) (lf 103364830920736) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161240211) (lf 11677319175) (lf 14161240211) (lf 14161240211)) (node (lf 1080961229026295952) (lf 125356003328046) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085556937) (lf 6051252709085342334988) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800679) (lf 107764890763326) (lf 8523800679) (lf 8523800679))) (node (node (lf 102264984453258) (lf 17046741118) (lf 102264984453258) (lf 102264984453258)) (node (lf 12416622745) (lf 9150548929844295155764) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509721) (lf 107761669537806) (lf 123709622509721) (lf 123709622509721)) (lf 3162391))) (node (node (node (lf 581639) (lf 3359067) (lf 581639) (lf 581639)) (node (lf 15369314469) (lf 15301640220) (lf 15369314469) (lf 15369314469)) (node (lf 98531217785703672605851654) (lf 131956428636256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803273) (lf 108861718052886) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 96217938927759) (lf 1105925) (lf 96217938927759) (lf 96217938927759)) (node (lf 846773498378748044) (lf 123155906297886) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 15906480325) (lf 1144046255204073556) (lf 15906480325) (lf 15906480325)) (node (lf 13577312605488510992464) (lf 8560081973902582349860) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10256524826167014998022) (lf 98964972666932) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12550824083) (lf 9371873826633658515502) (lf 12550824083) (lf 12550824083)) (node (lf 5704933395) (lf 103363488743436) (lf 5704933395) (lf 5704933395)) (node (lf 136905573990584) (lf 1605700) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1302559) (lf 126452763508820) (lf 1302559) (lf 1302559)) (node (lf 103916399648939) (lf 131953878499386) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980385997) (lf 6493947549655459119124) (lf 16980385997) (lf 16980385997)) (lf 3195173))) (node (node (node (lf 1253511) (lf 3457381) (lf 1253511) (lf 1253511)) (node (lf 1384489) (lf 1117005965339246620) (lf 1384489) (lf 1384489)) (node (lf 5436416071) (lf 138555109113976) (lf 5436416071) (lf 5436416071)) (node (lf 1941707) (lf 96767358402586) (lf 1941707) (lf 1941707))) (node (node (lf 5435957263) (lf 8926167068) (lf 5435957263) (lf 5435957263)) (node (lf 91277957943850287122169870) (lf 9371873817837565493278) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 113813078204559) (lf 9298276032309361573990) (lf 113813078204559) (lf 113813078204559)) (node (lf 974965) (lf 108862791794726) (lf 974965) (lf 974965))) (node (node (lf 3825410071) (lf 1026922976333217797) (lf 3825410071) (lf 3825410071)) (node (lf 134702859493557) (lf 9298239972726016966702) (lf 134702859493557) (lf 134702859493557)) (node (lf 12618104419557713788998) (lf 81373390077966) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 210015244697662)) (node (node (lf 88521357582479) (lf 1117019160485757030) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980091061) (lf 1135009369000935482) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 8560009907512451268628) (lf 1876069) (lf 1876069)) (lf 3211577)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756950164884619280) (lf 1134993975837704220) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13356277955) (lf 138552156323916) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 8560172037099036901396) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403029131) (lf 3391859) (lf 10403029131) (lf 10403029131)) (node (lf 15637881001) (lf 1080990361923141660) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 8486466157483194499150) (lf 1663051) (lf 1663051)) (node (lf 2072813) (lf 90170691190816) (lf 2072813) (lf 2072813))) (node (node (lf 1812111379) (lf 10604306462) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 7600896323561772761134) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 81373255860236) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7852564533) (lf 127555697705016) (lf 7852564533) (lf 7852564533))) (node (node (lf 2080612379) (lf 15301910628) (lf 2080612379) (lf 2080612379)) (node (lf 12819161239) (lf 139650057355316) (lf 12819161239) (lf 12819161239)) (node (lf 66526426865737) (lf 87970459942926) (lf 66526426865737) (lf 66526426865737)) (lf 3326217))) (node (node (node (lf 1089541) (lf 3490133) (lf 1089541) (lf 1089541)) (node (lf 12013838499) (lf 963872580610506780) (lf 12013838499) (lf 12013838499)) (node (lf 112713432342723) (lf 16643981396) (lf 112713432342723) (lf 112713432342723)) (node (lf 108807751488355205487591464) (lf 87970996813846) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9731940491) (lf 3441021) (lf 9731940491) (lf 9731940491)) (node (lf 12685025451) (lf 9371756724247253647390) (lf 12685025451) (lf 12685025451)) (node (lf 44535388872717) (lf 1117010363385823316) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194287) (lf 104464342564896) (lf 16175194287) (lf 16175194287))) (node (node (lf 29139004497941) (lf 1080959577006932014) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557187603) (lf 138550143057966) (lf 3557187603) (lf 3557187603)) (node (lf 132506252353737) (lf 7674566187574735667212) (lf 132506252353737) (lf 132506252353737)) (node (lf 66528440164409) (lf 127556100358206) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 33537319477275) (lf 1026932874152804428) (lf 33537319477275) (lf 33537319477275)) (node (lf 136901614280873) (lf 9371981916323250487348) (lf 136901614280873) (lf 136901614280873)) (node (lf 136904298930329) (lf 108861181181966) (lf 136904298930329) (lf 136904298930329)) (lf 3293463))) (node (node (node (lf 1630343) (lf 3490139) (lf 1630343) (lf 1630343)) (node (lf 56628003282983) (lf 16912449564) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023060679) (lf 126459138850916) (lf 127008023060679) (lf 127008023060679)) (node (lf 8855486620552901755048) (lf 1228822) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113810124955787) (lf 86870478536732) (lf 113810124955787) (lf 113810124955787)) (node (lf 1062952877562298508) (lf 136350046027806) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1695823) (lf 9298194958719975735382) (lf 1695823) (lf 1695823)) (node (lf 132507192074449) (lf 103365099356196) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118207768879251) (lf 1116991672560844852) (lf 118207768879251) (lf 118207768879251)) (node (lf 33538661834773) (lf 1116988373153251374) (lf 33538661834773) (lf 33538661834773)) (node (lf 14430134467) (lf 8560145011103226118156) (lf 14430134467) (lf 14430134467)) (node (lf 208915598835820) (lf 114362497499206) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 18144022421519) (lf 138546787287047) (lf 18144022421519) (lf 18144022421519)) (node (lf 105015911211163) (lf 7600977394952135344186) (lf 105015911211163) (lf 105015911211163)) (node (lf 2064588) (lf 7674539170375017906196) (lf 2064588) (lf 2064588)) (lf 3227943))) (node (node (node (lf 1253509) (lf 3424615) (lf 1253509) (lf 1253509)) (node (lf 7046766631) (lf 125351037141020) (lf 7046766631) (lf 7046766631)) (node (lf 5973286981) (lf 9298086866831360507980) (lf 5973286981) (lf 5973286981)) (node (lf 1663147) (lf 7969840201240773361690) (lf 1663147) (lf 1663147))) (node (node (lf 3288604689) (lf 126452763508764) (lf 3288604689) (lf 3288604689)) (node (lf 105015240155303) (lf 1134993975838146590) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781587041621250719886) (lf 5903597691702104670220) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974899) (lf 8560118009296671146032) (lf 974899) (lf 974899))) (node (node (lf 5972893717) (lf 13691297868) (lf 5972893717) (lf 5972893717)) (node (lf 134702859460773) (lf 9372080992216517935150) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441748167) (lf 6124994650483552600078) (lf 119311441748167) (lf 119311441748167)) (lf 17114710206)) (node (node (lf 105014032031895) (lf 1144040758250029158) (lf 105014032031895) (lf 105014032031895)) (node (lf 69823216705583) (lf 9150548933142830039098) (lf 69823216705583) (lf 69823216705583)) (node (lf 13134604257418583777316) (lf 90169885884436) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3359035)))) (node (node (node (node (lf 1597573) (lf 3440975) (lf 1597573) (lf 1597573)) (node (lf 88521290481808) (lf 1116988373152940060) (lf 88521290481808) (lf 88521290481808)) (node (lf 14161600707) (lf 123159127523406) (lf 14161600707) (lf 14161600707)) (node (lf 127558852591782) (lf 114359142055956) (lf 127558852591782) (lf 127558852591782))) (node (node (lf 11476787339) (lf 3252619) (lf 11476787339) (lf 11476787339)) (node (lf 3154468875) (lf 1117024657037197340) (lf 3154468875) (lf 3154468875)) (node (lf 5167996939) (lf 9371909873022863589454) (lf 5167996939) (lf 5167996939)) (node (lf 8523751535) (lf 7305703374689027883040) (lf 8523751535) (lf 8523751535))) (node (node (lf 10134659219) (lf 1008893187010068510) (lf 10134659219) (lf 10134659219)) (node (lf 1369155862660448272) (lf 9150422825756193669166) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 123709085573325) (lf 5903651734897633214476) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712114357) (lf 107764756545596) (lf 16712114357) (lf 16712114357))) (node (node (lf 2080595979) (lf 16107217008) (lf 2080595979) (lf 2080595979)) (node (lf 104465954029718) (lf 927840484922605620) (lf 104465954029718) (lf 104465954029718)) (node (lf 103972048137830297584173128) (lf 91268994875406) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3260685))) (node (node (node (lf 565253) (lf 3424599) (lf 565253) (lf 565253)) (node (lf 55528894275619) (lf 1116994970222805020) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026930679425286276) (lf 125358687682646) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803303) (lf 91269531746326) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1171471) (lf 3359103) (lf 1171471) (lf 1171471)) (node (lf 12685025445) (lf 8855274911780210950174) (lf 12685025445) (lf 12685025445)) (node (lf 12249124496039062568972) (lf 1135030259721961556) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718415) (lf 108862389141536) (lf 17114718415) (lf 17114718415))) (node (node (lf 83418980732527781374738436) (lf 1144009971790233646) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482931) (lf 9150503890549486485550) (lf 1482931) (lf 1482931)) (node (lf 8855378520966094717072) (lf 7010501415318493364236) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13872496543863466033208) (lf 8560181070686570725444) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 18143888187405) (lf 113258623828046) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638710399003) (lf 9372080995515052818484) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117012018962432152) (lf 1163278) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3490077))) (node (node (node (lf 335889) (lf 3408225) (lf 335889) (lf 335889)) (node (lf 11745435815) (lf 1080976068271767580) (lf 11745435815) (lf 11745435815)) (node (lf 127008023109831) (lf 139653278580836) (lf 127008023109831) (lf 127008023109831)) (node (lf 909421) (lf 6789122479731647971354) (lf 909421) (lf 909421))) (node (node (lf 7600770206283894702214) (lf 102258473926661) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 26941189349391) (lf 918821191039942686) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364581849158054887438) (lf 9372026971011221946454) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132507057660081) (lf 1343524) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671546515) (lf 12482723845) (lf 10671546515) (lf 10671546515)) (node (lf 33538661720085) (lf 9150548926545760272430) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972254741) (lf 108861046964236) (lf 48933972254741) (lf 48933972254741)) (node (lf 1711436585663037500) (lf 127556637229126) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 34636696870935) (lf 1135024762902249558) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548349) (lf 927843783457488954) (lf 1548349) (lf 1548349)) (node (lf 193520556769360) (lf 6493974571253223391252) (lf 193520556769360) (lf 193520556769360)) (lf 3457327))) (node (node (node (lf 1384593) (lf 3359083) (lf 1384593) (lf 1384593)) (node (lf 3825606697) (lf 139646433132572) (lf 3825606697) (lf 3825606697)) (node (lf 7047159881) (lf 9150611993433217990732) (lf 7047159881) (lf 7047159881)) (node (lf 7584194637) (lf 7231979445490303877146) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715087) (lf 131948911755271) (lf 10805715087) (lf 10805715087)) (node (lf 131404458762415) (lf 8486529181489698734110) (lf 131404458762415) (lf 131404458762415)) (node (lf 1712209) (lf 78074720927756) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 104465416306736) (lf 2007219) (lf 2007219))) (node (node (lf 10268893333) (lf 13825064967) (lf 10268893333) (lf 10268893333)) (node (lf 9002857885867424759956) (lf 8855274923874838855732) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118761685926086) (lf 82472901722126) (lf 118761685926086) (lf 118761685926086)) (lf 3162371)) (node (node (lf 855771900802187414) (lf 1144052852273938437) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 11732696719070832476190) (lf 9371972912422530613306) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 128108474179749) (lf 101165002326036) (lf 128108474179749) (lf 128108474179749)) (lf 3506491)))) (node (node (node (node (lf 1597575) (lf 3244369) (lf 1597575) (lf 1597575)) (node (lf 1008894837821472912) (lf 963869282075574300) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 55531042021443) (lf 136353267253326) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500755045) (lf 1212436) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400995) (lf 1144050653250650140) (lf 1400995) (lf 1400995)) (node (lf 13893214411) (lf 9371981930616901648462) (lf 13893214411) (lf 13893214411)) (node (lf 7449927759) (lf 101165807632416) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403111059) (lf 1134993976576671774) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849705) (lf 113261375242286) (lf 132503030849705) (lf 132503030849705)) (node (lf 132505178595529) (lf 7674539165976971395084) (lf 132505178595529) (lf 132505178595529)) (node (lf 1135043461982748852) (lf 114361826410556) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 837756402512576650) (lf 16912523388) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 66524279119897) (lf 1026919677798547508) (lf 66524279119897) (lf 66524279119897)) (node (lf 103972048137830297584074776) (lf 96766553096206) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3260687))) (node (node (node (lf 1613957) (lf 3211609) (lf 1613957) (lf 1613957)) (node (lf 12148056227) (lf 13825064988) (lf 12148056227) (lf 12148056227)) (node (lf 56630151028807) (lf 138552827412566) (lf 56630151028807) (lf 56630151028807)) (node (lf 136905372803301) (lf 103364159832086) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 81605370651179753903570950) (lf 3473791) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 15906250893) (lf 112160789856286) (lf 15906250893) (lf 15906250893)) (node (lf 13758980237) (lf 1135033558256894036) (lf 13758980237) (lf 13758980237)) (node (lf 1974385) (lf 1310752) (lf 1974385) (lf 1974385))) (node (node (lf 810731505810817156) (lf 12080685108) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1532083) (lf 8486430111093989425198) (lf 1532083) (lf 1532083)) (node (lf 1728595) (lf 7674638245168773726220) (lf 1728595) (lf 1728595)) (node (lf 136905641107641) (lf 8560226106682844512324) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10477894764999764770828) (lf 1144027563976278094) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11584825526706189451290) (lf 117660227125306) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 23220338714) (lf 7969669061156398088212) (lf 23220338714) (lf 23220338714)) (lf 3211553))) (node (node (node (lf 598057) (lf 3514795) (lf 598057) (lf 598057)) (node (lf 127005338427555) (lf 113255335444508) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466157489772093574) (lf 139653412798566) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909355) (lf 87971265249306) (lf 909355) (lf 909355))) (node (node (lf 1187857) (lf 229383) (lf 1187857) (lf 1187857)) (node (lf 34637770743847) (lf 8486430102297896402974) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858300559) (lf 9372026976508780085344) (lf 114912858300559) (lf 114912858300559)) (node (lf 8892402629997261095088) (lf 8560118003799113007142) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7895918115861830975622) (lf 918836587491065914) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973740197) (lf 9371972905825460846638) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308436063486509076) (lf 118756651761676) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 139104597409980) (lf 1704016) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 10551816850382935736334) (lf 1080989262411497479) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 68723570810909) (lf 9298086856935755857978) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101272225) (lf 7231844334202947633172) (lf 15101272225) (lf 15101272225)) (lf 3375413))) (node (node (node (lf 1646761) (lf 3539307) (lf 1646761) (lf 1646761)) (node (lf 11879653543) (lf 1117010363385823260) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 9372026965513663807564) (lf 15638012103) (lf 15638012103)) (node (lf 16175177957) (lf 107762474844186) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456909) (lf 139646432673799) (lf 11879456909) (lf 11879456909)) (node (lf 105015105872015) (lf 9150620975343705309214) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192783) (lf 6051198665889813790732) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389599349) (lf 114361021104176) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805780629) (lf 1106004) (lf 10805780629) (lf 10805780629)) (node (lf 12819308723) (lf 12080283700) (lf 12819308723) (lf 12819308723)) (node (lf 118211594469526) (lf 84671925010446) (lf 118211594469526) (lf 118211594469526)) (lf 3416479)) (node (node (lf 1318945) (lf 918821190502694940) (lf 1318945) (lf 1318945)) (node (lf 105015911243935) (lf 9372080998813587701818) (lf 105015911243935) (lf 105015911243935)) (node (lf 1099005867796758692) (lf 103364025614356) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p31233 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43de01c803d0dba43d633682caa1e700ec01c803f1a1a17ac6834d2781c6038469350f18d521852877c847117221542eb50ed8b4a1d0a875c7150c7e17ea874c88b10cd439e34e86048f13225c3c480608a27144c4f1c9e300c1439655183ef156142e603090b90475438e432889f115d43861778264a1bf15cc0fd4841841e21042cf483d907a1e9e45287a6a1bb16bc04050db90e2213285fc185217d223e456888f0de5436610690c9a1921eaa3d1c8a70f4508464208210a1af018405390d5a18a1e1a869c7c1042143460b883a29fc304340a447939fc21e4a867c53101014336025804d0731224644f88910de5432e3de8799914a1e62420c8412193225c3e04ffd8e56159c7fe8604a18f2074862c8a70f25430e0ae8394a183061c85fc103010142f63c988a70f5142ee413855aa1731f1c3c345a18b421e2e030878b1085278e4f18788a16f21044f1c897103d1f2644b87c893c327844f18080a16b03ec04050b383120202427c7290a9216fc427885f0fee23041de81a58cbe1daa0d1c1a50042068a858c31d0d5e0c222b4c16702ea15a2857cf6b0e1242b632c874ea1570ef485385c4a1530e641c8811f02f6057a853c7f9100221423b7c6b10edd3e7e7cf8846a14b040c10f4837913e20da40dc85f1035428e08380809f6f064c7db50a190021fe2438c88b10e1427e22b8612a13b22dc3f7909b8eca426637783b8a12f3e8445450958d920c3c18250938a9216f2848c8ad10ad423e393869d0ec5423607c80d6a117110c302501b90ba406a844c28b0765421e28c84eea10b121404050838f8642063c580608fd3225c3f4507f817636da3f6c8530fd941f62a48568a0f7183c32850798d061b6a831c69720c51e0e3c18762a0ef1a5c3b1487b90f6198a83ac6ab0ed941ce2218daca0e3110c7aa477f8efe22aa7fac33f20091e0e45b88bb0f061dfc45488491fea41be32c8754a01b125433e900ca0db0a9c338506ba05219c2834c6b90ee9419e06984f0a0c72174831901aa0cb0a847fb5063908e1d8c3c186e711521d3a830c8b9108d406e2e085bf0cba406a82fc457043941763518768a0b7086c75f47738d561dca42ec8b711761e0c3bf88a91092416a3c0c78110b9416e2e085bf0cb21ba43a75059855a067482bc3fb20313fde19f8ff68b6b160c2b445b18b6201f42da505588021dd2829c15d03ed41461fe8774a09f05741cc504d82ba15f2825c6ad0ce1412625384a50059411e3a790032085411622b861909ea13ac17f80fb01a9410e393869d0ec9410635984570c3140fe24f9010a07b1c245d147598e121d6281dd0030ea921de3c188770cc540e63ab8663115222e443b4fd18d0a3f44164831d04c940de3c0884ea06b19f4819d02f0e9e40c64548783108e22dc7c6502f89321a8c37386e90ec640b629c85bca05722b442450298946128401650278ec614e629c8848a04b00a40d0502387ca1a3c164502185de0c9a80fc61d0c0d407643788bca0371bb43b15019867e0f5280bc7290ec520464458810a02b1b24809c8ab115a2212441c64d110540463488fcea01f1254806c8bb0efe212445b878311521d3c37485bca0171a5c3b250098e321a1c2fe500781a60a9c1ff8308a00b05741c950039fda22da800c6f90afd21be44f886e85cb0a54172487990f2198a7ffc4430c113ff6438888b10713fee07f83269fd71dac7f582e49ff3198c426888b10f53fde1fd83d09f2f3e5c3b54f9983263e627fac5bd0dd21d4a7f9c5410acd12d62de84b5108e22e44074ff183120eca7f7c8471fdb22e445447d791161f5a174c29507de0ba43b58feb8fae222c45f43a3874601843f5878b91021e2a7f4c3430df6048c1c94fe7881e116a7f2c04d0c1a0bcc132437d807a09f4115824a86e70dcc37b837c9fc7040c1104fe1914e1efa08ec0e90415046e08e811b0df53f7e19c83d09fbb0cdc1c94fdb80761c5c0a14fd988f6138429b4fd7807606040404fd58c2219c27e9c04d053a0a7c1324fd184fe09f41644fcf854219c27e6c6b3093e19c27e5c04d0502020209dc11902753f2613b83a09f8f04640c0813a9f8b061410b4fc3809e11fc0404fc19d821b1475c4fbf816a1a4416447c7914e1f1a000c0090006000403084450f0a201e45288069f7b3ee42e083bb108e1bac7ddc78311521d5a7dcc7ef0fee1e0c3c088a9109e16fc2e086e90cb21d5a7dbc3bf1f6b1bc42e14fb38d0e1c643af4fb1891202027d7c8a9111b1e0c44686f29f5b224444f87f29f57045c0a04fa99ef61daa7d3c0750b6521f640986630f0221f27d2c5410b06159a7d1c6bb09e93e8645c87ee9f0b3e142eb4f9f9172215229cc77f117514ce29980790a713e760ae81fc9f3711440164f9987de1a9414a87691f2f3dec1de4f9582ba15e27c9c33906f53e460fb82f503e93e3e2c185d69f1b1a8c24c87630dda16f27c5c4830e853e260cc83c09f0f0cfc37d4f858c9a21527c1c65b07713e06218802c9eff0cfc1e84f7d87763dee45d87f1915a1fc27bcc32b07713dde19f8f75854e0f427b9c65b0ea13dc624286529edf211c42487830efe22a445d874f0cae1d8a7b6c199052a16fc37883c090f322b443c4f6b8a8616f27b4c40f08f21c5421b4f6783320ef2326c8b9116d087635a82630c31086e10d80750439192e325807f0c99) (ReplayFast.packedGroup 6 0x52e021814a8293010c0a4414d808605320a3c043028d02f602080bc817f010405f4253808a094a128c04504a104e60198138826f00cc09b4447808e111a224c047089111160238444905322b4414485f915a218a419c8b910d5208645c8832900b220440247d191021f423cbc8810f2d1e7e440879e9017220441048019102202a3bdc8970ef51f3e44b87ce8f57225c3d547a5912e1e923dcc8010f7120ee42f883a905f217c417481390be204a3ddc85f0f751ede42f87b690cb222c43d485391162222422c89f11391f8644f87e09057227c4154825913e21923ffc7ff108920363ff882490071ffc406433590a60cd23fec85310e91f7642987fc8fb7214c3ed47d390a61f4a3e5c8530f951de645387788f9b229c4014777914a1dda3c7c8a50f991bce44a86f28f1b224c379466390fe198a19ac7dd066901863c780608f0f1e3403047858f0e01823bec78500c1003e3be800e8ef71dec00747798ef2003a89fc4270cf61c3425b80a1059e08d42f84f9787de1a940c982951f2d407e34a901e90930fc40cc83bb0de20ef433086ef0cbe1dac45d88ad10921712894c04f2251449e0249126a2331a1488c508d80924232883c519220d42463419090a1630a748584fe584fe3f927f3c04f1fcd408e1509022a00f1aec803513d8d46405a7e3c03b1f8d04ee01d813a84cb0134132445d809e1172230c04f08c1116e027845a88b3013c22c445f809e117a05ac0390169050601d8140827b00ec09e40d98092036206ec04901b93eae01d8faa82bf012c0af40db8092036a06ac04901a9035e02480d6827f00ec09f41438076050a125c03d049510d601f8434887300fc21c4437807e10da21dc03f087544ae024912aa1fb00f487e50eb8cfe43aa87dc68521f53da601f8f68a27706647dc8f668eef1ddc007513981aa44de04b9135813219c2899c45d082e1bea688cd111b7606c47115131855a0aac37d912f8a9e1544016512d8d3a181a895c0fb09be449a894c41508b5449e04c80d6a24b098c3ab51238e2a18fc3a15121879e19c288fc33f07f6413a88ec6ad0c6e427a887d10f2237013c2be5119864a3fb2881c7270e52333a771cda505b63b8a1d6c3ad22053e2e38a8f8b0bf5445e0aa9104a22b37dc0d58e6aa2271bd43a3511182a616ac888510f8afa443c2bc51118afa15e423d910f882e116a886c187044143762d690dca21705f40bd8746a21316bc2f251078d5a127c27851058b5615f2881c3ab010143f6034801d04953cae70b8d6709a6384a794cda31e56134c7944cf79afe359c0d88cf6a1e7006400d81a0a13b2b446258205149d424635685190dc13fb635685250dc13de61d681510725147e35686470a3e1b6a3fcc7f9100243f2758c29507de3ac2455d09111553ac63528dde9d5b1bd42b887469d1b1c1c33c875080c743ec0314deb89323daa031c0631bd539661cd83729c1339546eb81b11a5137ae86a893e9b9b1ab429084f29b230a547bc48479bd206c469a47578c6e43c2031c03f21d63534031898f108e267a031c0630ead353683a89a69a730abc338406380de01b40088063002a005c0388deb1d1a099411086370d521b6c7e785290a4212a23abc03f21d61d5c4c74d379bd233c669a81b11cc5232e35685210dc1219e31b86a90db91fbe1fe87728eaf267c6a687570fde211e423892507de2562423c6790e16441a3f7cd39133e35343ab86790e1601b4017801100c61cb41f588c9124a269c4ac840707b60a5419580d5077233c43f788b910c21f7c2f885ef06b20d74238816d04f60e8a3abc6790e1600e40318015007a01c419f82a1059e0f5c46583d5031634e449288dd1a6e0fcc4858757116222bc454888b113e22e443387e1108e17bc702861b1306413c802826507361aa43098fd506b2123c7da4d398ee6269a69bc03b007200f469b48cb80da004403183fb078a035401d8039007a3a3c6f78d911a72232c7324d4d933e19e43858dcd0ee6269c4928d4d12b20f6c14a832b07de440a6a6c6790072018c00a803d00e20cfc15083d507a20b2c0c583d711ba353431b86d104ca3f3c1c8848f0eae1cf445486fb117214fc42385c29a9b0cfc1e883d707aa062c492867900c600540388d4d07e6242c3ab88a91172211c7028983209e099435486131faa123c2e04e058a9216fa6efc7511a9f3fb484e4819911620626a6c03b007235342f58e091a9e06dc7584d4d807600e401f8e051d5a06dc6a64dcd9b9a18dc4c883eb133e19e438589251bbe249435083eb0cf200e401e82a107fa0b3c4d383d70e4e22de3ab88a9117222dc3b54d2b9a3634ac0d88e589a3706ac0db8d1a9bbf44144ac48cb8362072c4654dcd87d6267c33c870b1b9a441c01c803d05420b3c1e288dd1bbe00ec8798de7035a374a6e6c3eb133e19e43858dcd220f2564492910587b60a54195910387723eee7dd87eea20315bc37d4dcd8bd600e401e82a1059e0f1446e8dcd1bbf04cc4be4dcd807600fc8798ddf035a373287fc5df1fc543f646190429d1b0cfc150839907aa0e440f08fc49bd701bc03683fb042d34de6f58e8d036e34da87dc039007a0c7414e82caa1ab1c5c86a50f98cda1b827d6cfad0de5435601d803d066e0ea41bc4d83a1aa0182693c6ad0a421b6a678cd27007200f467880e91b05349e01c803d1a4d)) (q (ReplayFast.packedGroup 6 0x22fc84d52e98eca4b9e7bd83b89f3744bc964857702b23e6a972c28504954b8e80a874ea55f412495752e1839e059496981130f3a1eac0a45085807e421296fc8450e692e8e386870f0e022e8a96ecfad1b214b6e4468898a5b3438c2f652d781ca038c74c52d583020d941d952d3811602fa968c0f101ce3612967c7ab028d14460198037006a37b2285c50b00b21442411c7fd10451f2e3e58786a59b160c2c48c2ea5974b2c5da871119914b2e381870517494b268978578a3931c2c8e452c78df215e2173c29505cd346e23c8d1aa58b1c9c821918b2587211445e52bf85424afc94952c18306050a95fc6f707a54a8e19f92a2a57b0d1c1e952bb8b0604cc95cc5410ab54ade07b80daa56b1acc959c2610c314ac63d187a8a55f1acc33852ad811e0682955c6a50ed536260ea8d88a4671c6c1f183390ebe19a41e945b58b0615042da8711026648ca954c27521014a9e37f8752a5030cfc1fe928120a1492633d9248a54b01d419352a387f20a9c1ea52a1892a12da94fc1330ab9167641e859ca53b41843d9529b8e421d9a94cc1270aa600940d052978e261d0a94ad13107a14a4e34783e50ebd4a463948766a51f098c1cc528d8cfa1d52945c11f02bd4a2637692878cba16f28b9c3a922e54a1646088b30ed21d9c32b92838dce1d3a940c66d07a949fe14a8f66a4fb0fc45e3527b8d1e1d7a8eac58123a9496e38b925aa4e7214481b90a1118249ca93cc3d910913fae3528feaa13f1acc84f527782662a6a93ac3f30ecd49ce1f8876924e31d9c32f86ef078149be1f9926aa4db0f6c6c8526b8d4a1da28b9c33722e549a682e8bdaa4cf1c243a952658e361d7a931c7130e8d49863918890a4bf0d04132525d87da0a547c4525b87521d1a92cc3ed052a21448508f88a4af0cdc1d48374a4ab0a7418452538e3a1bea928c29d0ce1493e0cc83bea49b063c925c5430b7d492621385f0a48f09241bd5245867244c47ef524389321a9c26d524187921bea91fc5390b8148f68248670a2f71c748bd523b8e9e400c3b35239905222ea91bc517246b127c8f3c6b323cd48ce2ad9231905220d2917c5890e6d2d863528b60909f064c42751ad8e1646b2916c3dd1f722122915c5850ab148a633e9176a44f1c2c7b7901aa44b09242fe522390ba1d9a910c3df0e161d4a90fc0bb0d4e0b9a90ec6ff0e12330a841d0830415486e03f807b0b7516d62a085b4a43319bc1665217893202ec35384d8a42b0814731521381fa13325d8d21317620f645fc521387be0f745bb52119fde1702907c0750a7948360c683baa4170ce41bb5209878a068a161c2c30ce1469e2a091a6a40f1e8c3c252058492480e3458600a4030cac1df51ff8d7619c28fec82b108a22442ad834d0e6d47ee23a827b23f3278c28751f78e421bfc8f051f58efe1d3a8f9c67923e31c1c3a751ef812e03728f6c2a11fbd475e2a191d6a3d7061404051e9826638328f3c45709d547962098434a3c71ac43b651e19ede16f432c865d0e9e477e8018762a3bb1c4444851d78e1242bc7b785bd1176475a8edc58d0e061ccc44d88992056476632685bd23af19743b151d58c361d0a8e9c61b087a184a8e8d0370b7d473e30d85810e6547368018750a3971ad430951c982660f7c2ae91c78ea220bc45951c5881e11628a4d1491165470e408882ca38306348ab51bf8e0215242c29194a37b186430982830ca946ee2d6863b0e8546e633c9032a36f072472151b5a14e21228d9c8b30e9d46c62ab8e1ea35f10f427551ad87be1d428d5c70922c146a61028ebea34f16142b351a58e0217b28d1c88123431ccc8cfc833113146762458f529f17190c7c544338d1210cc2fd519b911e22ea8ccc39b06e9465e81b86f2a2db1a1c8b65195884e45f28c9c09501a946463bf889aa31f148c2f2518d831216ea8c5c7010c3e1cd28c4c28f0ca521ce422884a903712642a4886d10e640ac40d883b0b8a136c0ea856ca30f159c41b884a8fb71f6c3c35185830204fa8c1c3f11f5221228c0c09501b945fe30f908b8cf6422a8bed0e1114d45ee1248374a2f322ec81588a69edb3db47b251779fde1d428b3c205031e459a857d02b0efe42ba8bac02501a945ce38b8376a2e3052c8b7c7a70ef945b638c85faa2d7025406b51698d721db28b3c5bf1f3e17628b2c55922c720bc43451618cfa1d3a8afcfef0ea5455e14a9156a2bb1bfc8adc67d228e45667f7874ea2af0f743a89155a12e0ef28a9c0fb01b5454640c884ca29f1a343af514d8b123d8a8a5c58d0bad08660828218a2931e042eb51478a92451624a85bca0730a541ee9038a287363c0e88d76a2831c4c3a25139851a193a888c4990b7943862ac90bf9056212a854c7030b1a1cca18bc7870fb60c5a845c4270bd9411614a83c0a01f0a343294fe18d6e1db27e8c8171f7f20dc2b34fb781f2036a276c66b09d93db678887311ec5346e207845c91731ddc3be48ad8b0a1cca453c4951ed522963599044913f0fb47b6489d809244e244bc0672221225624a8fb691274334854488b809a3f42444c0391f7d2206395908a90ff19d480742e98d4a0ba243dc1b91a3521d60218fe090d701348704863851642fa09ac033026908ee01a823a885700dc2154429806e10a2216c037085902ae01880aa814f00c405340a9806202a2056c0310159) (ReplayFast.packedGroup 6 0x514e0f0928aa8a3021407080bea89f4d340af544d87161beaa25c08d01ea02d2491c37f0df5248649189210101512614783b2a88f023c44452b182324ac2a22c01300360202a21c011003202027edcfdb0279510608d813ca87f01d403c85baa87b0014054543b827e3f6e7ed811aa873132421a5437853a4a921afc35f049550d604880930ce14bee24292faa867134c05f4a8b83aa4b4a519ca3314420f6c545543183e2464a9eac68527a950be0be928aa85b00e407e808089bf137c272867089d3104c21c44e789ce13a433842ed85da0be4338542b895602d2a14c10f06aa04d2a13c045284b1e1c3f6c7ed0741508e0158027086e01f409f542180f201dc21b941f8056092aa0ec27307414ac60c1813c9f4f01e47d34137a56204daa0dc4c30daa14daa0cc09705da03627d8c1071f61505e1788265004603621b5c36b27a121ee43d8cfb035e340aa0ac71b0e32092aa09c2c9059e03fc05a421181d20842970c0e325c1452e2a1914aa823058ca07c10d028d31e630e8c788017002c11d540d81ea023406a53e1a7c2082aa05c03d00720b3aa04c087014d501e0c185baa64b01f4992540586ee0e4c98ec1772639500e03d82450285500626280b4a173088c85c53ff83024bfa09cc7850f4604e29fec0f905ea0c9a9fdc38324a94fe600c806501694fde04680d8a7eb062423e85baa7e701dc03a83b2a7e301f403f83b2a7df188462748838ce6220a9f6c17903d2085a9f5c17f02854fa630e8c60a7cf052441e8598a7cb187462d4a858c42189c54253e3823205029f0c7bd0f4e051a9efc1650291201640287aca7bb2a3c30f8a86a7b7032427853d9877e19842e153d7a17e156a9eac3250dc11ff63fe878691a7431405348d191a2234c04053d385060e4254bca89152e187454853d18302050a9e7c20515851fe61f787f91b214cc624184368fb7040499843158fb60c529e6c18901020a2c14382caa79709941ca53c9850e092a9e3c31d0db94f1603e807b0c9d4f0e03b8220a783214485083baa77f12642e053bd820e14ea912c6970e421d9283dc71d2449167623f907a82970ecc396859d02951e2e3c585989f931e1c3f68fc8a77719943348308a7731a2c2fd53b782fa15cc23e85b6a0f70a0c83d53b5881e10da9d9c7a302694ec619f839287a30d1415583d0a75f1a44167413b830604ea9b2c70126c9484e0829212a75b03dc8c946d78dae1b4c33853ab809601240fe53a9820644329d3c5490b894e9624f851923cd4e8e3899292a7431aa431b86daa73f1a049cec3e324c94e6e44c8736a7331ca42a491e0a72f1714914d037118244f28e6d229228d1b968e687628dc71b9433286e2a72b1a0c29486daa72705e40af53919fde170a9c7cfef2221415635b9054a29743bc8884f9f9f3e452a8c8c74f23221cca9c6c6050e6610f42c08576a71710f427b84eaa3471a6431091a2a7131adc3ba4833906622a29c3c8b110a61b1a9c2c4570aed434e3c490d2a707189c399538187fa1dba9bfcf4723623d8a9bec64d211d1f660758315014e43143ec5363a6c61cca9bdc73326f3467c30253778e6a211444353758c661aa436d5373a5861d928c7c215231d4dc68f28435081e15da9b7d0e910994db625b8813902621a29b5c485087546168c28746a67b0e6c2c08746a3e3186c18786c891071a5c390862711061d92588c67523e22c428ccc8bf117a43a442285ef0e6a08d48cc4b118cea4cf43aa874f07ba1c245885361a6c222fa99ec675267a0f5c3aa4f9386723e4c1ba818102794cf633a874f24421bf43738b090cea1a5c1508fdf07d61d9445f8853267a186c364830f164e092434582c8a67b4cf41248b26a67b4cf45935369a5be22f29b3d3630e694d9631385eca6c7217c44d4219830e08629b0c8530d914d7e1d48fdca6bb1c2c1ed8750a44b1a2c912488391061b1a9adc7090e9d4d669a9817d02be15c41c59350a6af101c0af53558c92018c04053538242048c9a8c73b0df5053e0138021029e4b229a7c11b267d4d3609181210df54c8e04680f5016a4bb406a8803893e1aec99147a190061e829a5c25f26931ad418253478cca19ac26653458c32193a9a1c4cb097e19c29a0c34505560f4a99fc17f02794cf634585fc8d9f182c274845a842306dc056405f891214f436a86cf0ce1016e0db813680af017c02d80570422166299dc5dd0dc113ce40187b089db13b427953398baa3d8a99bd169064d4be604292f901794cd62038770a667041c29e5331898a14f2997c07f00f616ca952c07b25494cb60a3800b04a14cae193828b051a1d2a994c18504414c9e23f845ea64b01e411044098d7210243ba53238d224942990c6c51ec94c7e03f80770a7510ae30e842aa63b045c09e531b82060c9c03d8220a63303f48865317880e086a971c67525c54c5619b8390a0030574800904ea6271ad41318614a623199c33782c8a61f0a3c24587410ca94c360b7810d0aca052a985c4e301b14c26438878ca60f049437d53058d661852981c3370df54c06117824a8beb17d412552ff823204f297ec3810df50e361c686faa5f717dc21b52f98f3602aa97bc08f01694bd604280bf01521e6e862879aa5e704d49588148a5e30d0c01652ef88ae146432952cfa59e1e72976c08d01ea035a84dc64d1f42426a975c8650fea))) (q (q (ReplayFast.packedGroup 6 0x48aaabac661077d55ce2139364aae3023c0d3556f84c60e42ab6c1932a6555ae1318394aa0b4c4ca82821ca7b341847d093d8aad31ee40e0556783ca085a456c7251159559609381a6aac701f4ab0c07b0ca94a76a99929d03891f763ee87aeaabf531ca99555d85020c0aaadc72b11215566126955787360e42a7ac33b29e9487e34d82950cee487aaaac24d0736543aaa9c5850ab555461488864aa6f1adca9b554f890610d240dc44310362202aa6c199243f125490f54f5853e53d2a9bc49f2a6d552e01e8039058d55262c88060a4a7481483d92530826121421a52478e3a491aaa3c3e11eed551635686deaa874fcc7e2521f9ff254ca3ead21f2a7a40ac3ea4da19c7a073c6d055418366395aa9fc2a106720f841e951ed87c247b2a9ec5432a7712642e255398c421b22a9bc51709e1090e38e8242aa6b1adc82855338a8654aaa98d2a52a2d54be8748811227d54b60dc81bb1a1954ae24a85c2aa5350d405a5413a826023c167552787ca4192a92c88d10c1548e24f9066a04b02dc0fd45fd8e1a19cc3138543084e12542f6936f0b85090e34485fb048617f27bbc3f91eed2036012902480c30184406850c8bff17f42ff8479081e1a2421a552180f201f410b551f8e4a161439b551d809e1154016551b850209929bcd3790e6954660be815eaa2f040c10b534984c64d22a8ac5430b85544e025804903f549de93b8bb2a11b0c14846830caa230d14a6f83d4aa1f1c8c34a86210c0e467c39a53d3804a154a447c543111d3dc62fe8f710c0146262fe8601090a3dc48c493d2a34701ec140813d06f13e0638191a28487090c7c0550d90e21822a85c31d200d54263908729195d419e35d9066912b0a9c1ff83d48cc7125433188652142213444a502da02e15248165507a06e1702a82c28f2a0711fc32a55018d0a1b82a7fc26326260e4430d839b0e6947c635a830523e21852a7ed18101ba025c1e94117822e057aa7dc2a504ba08caa7cc6790e0e17baa7bc2610465484624a921123e553d611f8232a9e7057422b91e70afe4ad42a89048a9e3063c80d5341a9be4d029b4c62726d24892a77c28f0ca94d8634b8673244a189c9b054ed97ca064c538549ba0a219b4a4d50958d6a4c4c131861b212953ae357829d063a1a14182837d059153a61508f7ea9cf0a743428670a9cb06643b487670cbe197437690aaa9c70874989845988fe11620eec6a5017607743b554e1867e0f4a972c691275e4b9416654df8046009c0d05377a6ee1b225c8c495172153763a585e30dc5433e29790cea9b74d7484b926ca41b0cac1ec920ca6ab191c9aa54d984e61fb2977c47f25dd44ce0279132896b125425a430b83aa0c2a86cc11321b150760b2941c885b11a4216547b8e4251ea0a7c06f029d45f62a1917ca32b1c348ca542982da50a2045c0e70115535e07580aaa8371224a0d541781f2505a02dc16b00b54bd607092f4a3171c8c8c554d5890616daa5ac47f2969527623f949c8beb0a242fa5479894651e21afc28706bd50e62419438a6cb19cc9b246cf88fe1b3a98ac3a92629220634f8880a6eb19fc9ba52bf87ca4afa96bc0e725ad4b4607992d0a25b1c9c896487582c621d2873c72721cd21ae13f886aa97f03d4a5f52ff82fe4bfaa69c0411b6d4ed623c93b4a7ef03d49fb54d1880e4e22902c71d2409471623c91c49fcf11e47f354cf8d76034c186549b87fa3dfa19ec33d2935533685088b50ea519063208432a997064c2e0526587ce4992a64d45d0c25531e85383bea98b14e43b554c3891616ea859c28b216551d6146865486d706041b5459b886a51d421b45978b2e01742cd54c188e603cc3be436b86d65102a5fc08d25da1aec06a54bd8d76464aa5dc07f00f20c9aa5cc04302d21e22a5bc7150bf950663568326a26b03e406c9419226952d6307845aa9671ab436f94b18cce13c2a57c5a50af952b634286dea95719b433784f4a953040426292f6a94f1efc1055433830650cc09e54a58cca19b416454a3820a44327d8c28d1f61528604e809b0ce1527e255945ca93b182c270845aa9370cec016549981f614d2a4bc6ad093e1a0c33854958cfa125425854938d06127c883949185da523e07c889ca91b1244258548ba0261b32a44c47b08b5521e35c8670a59f05fc10b430b9516044c9674303861619b418154858d2a21daa41c635262552064618768a8ff02ec6ba8db30aca36b2a3ec8b121d217c20eec1dd0f7623028d1c72b0b0a468aa3dc6ff0dc951e60588f598546027a7a8cdb31eb2134c7a853078886187c7fe4137821a04da421d0811086167a208c43528ba10442754127824e4c1aa3bc08528ed4f0e03d93c2a8ef038405454758d1217f2a39c40d28a951c623890808447088c128546f806e11b484054338036004c0c184870101022e0459432a8b3071c10b5401a1021f0c106530d820250026c1c1b1010e03b46c194588dab1b5432a480586aa5072168c5df030e16ea163c2c70cd20b42216c557081a4c34402842ca8db078c991546ba192083aa34c1892891519e0d89456a8cb121421b546388fe1172a30c1890e82122c2db545f81fa02d29d9d3b31011494e19b9252a8bb103c23c8434a8b7120c2d9545981da12bc0545457810e02a2a2ac467088943660b281c921b20522a07c28f010104de0b18137281d) (ReplayFast.packedGroup 6 0x1812abdc15d0dea1bdcb28519b8e4241da3eaca450faa150c5e0919b07d60fe41fd9639164a2b1c62686a5031e1c84b27876aaaab3814922c539202d466e3ea8bc1233357942e651638e360f8c9224e878d2e405a621d4a1034d22968cd87628fab1f542a185cd131629145c1819302660f64b1b96170e421c8c392953d2ada170c6268c45186a305c603848f18861ac422b94d10d1a229433847d58faa30d42c28a4503260cdc2a185cd0e063814425882b108a156c09583e70e3657241bb4c43aa7a4e2460b47d5988655541f587d5189a56b46238721148a064c2e6871b066e150c381960f158e100c59286a50eca22ec815957b2a7a55b42e183d7182e301c32c93a52332187c62247d58b9a310c52281932aaa0fac2028b25080e2b1c3ea8c470c4e0ed40d185e70e360cdc2a1872d07ce458c2c08e870c9657642be844f0c1e53bc1ca55d9866e4c741c28376aaab310c2f383370a861734381872d2cb63134b2e8c472b5a583c1f78ac7164a0574aec9555188959763408c4d148a064c4c58989066e583c563815d200a413c1cd824d233e3114354928f04c205dc592912f07de528473e565b948a064c3b99389188e305c339953d0d3212644268865052a578e8b48b249887173419b8c4307ce578a96dc7030a824b6ab2cce0327c639d2adbc5412b6d595e047945eacab44bc2bd51d38d52474a85dc7252175594e195872125d30fbc352829525d13df60c683f11efa1d9285dc7030a82161444690baaca34fd4802564f8a7216fab26c6a5204d56b631387210e0648949b49361110622fc45e88bb2b5a09dc07990e9108a40ac19593652ae61ccc2378175074237ac3f5880b0a19592e4489649909616f2b23c55b217e16f2ad6c6270e421c0c45f88bd21d22114ad68890ac8b419c3378308ac87056c0165555866e3f74aaa8398ab273eb492e47d583320a5435586811fc2305cac987d5109a0c3c40c86e109ee485ab20d5592b3558fe27b86e2a8d703bca35563d8c661b7243bc6a7092221dab1cc3fd17813d9e0cc8f670fee428481b88b52c7156c624c95b0ac77063c0e256398ea21964a8a56378a8604cc381832b03260f64b0b85c30cc23eb41df4fbf9f7e22f2b1ac66d0599136627b84d8ac6719fc2fd56318d0a0b2ab17c8af1056156ab16d51d086310c420c420f81d2083ab15c6a30ec558a630f912ca39f427c8e79384ac4f1a1416656258d3a1822856d02b0efe42b4a8a562387de4aaab10cf7707a20992b0fc3fd0ee158764599220ac3745543a953f58af24fd42bf5619852a0efa7e4c2771f91585e1958703109640dc41587e10ab60d6c39786f2ac2b0f743a951d38e4a16142a08837108a159c8e988aca99b0f6ca66561386563ebc9ae56119fde492a927cfa1249d505e13f9416a4ff0fb493f52f186824bc21b0c3610df537f60d58dfcaaa300f401d837a82ef1c6c981411782ee045aa64c6a9299144fe40890e90cf6554489f5027a04e229a7cec4031f39532631994c90bf51f1619983310eee1f1411d560f833249cc2df54eb880653aa9b5d36b0876120436d560d81a6441a45bc6970cea22dab05c5392221582680e8608a33f187c8c5919f2259581e29c924aac0b06649399592ac0707ec0fb809501b1580602686830d5e4a8c153825d033641aaa66d4cd1b2141b6357906cabff021407080aaa9cf1abca7355fd88fe15f2afdd3f703e9524ea499090ab1b5284ac655f98aae3c22accd0612b3157de8ac8deaa157064c85555f5880e1dcaaf9c2a107a957c61e58670a457106c91555ef8a3257b624f84ccabd7101c3ba55e9833254caaf3c4bd0ce157961f294e886eb0dd41b5837aabc7491c1b5917aabc35284ab24d17837a345aaefc41b240957762039004abb750fc88648a5914a025c27a4f9f89fe3e7c6f555d9aa0a55baab0d4c309165582aebc6b10c254b6e39292db115949463479250a2c71c0c31386732bae1ce41cd837522c60ddaaebc8a1113643a441485ef0ab608d4095837a9cb3156c39c812b1cb15236241843a90fb21f4a46485b90a6216aaeac7192ba71a1c30055d1807e00f43005163825608d42ad91630bdd4596381842722ca55caae7c4070edd46562a19194ab9b101cae5c15d03f546369f8918cab930e6ca8f55538a82554aae3c69f09322192094c15b0aa204a2adbc585115a56dc2ac417b82f64222ae2c2a120ad570e0c985c2ab831acc30955bf8c361d228f8c25f23e11d2638b83a90e9156f623a8788ab77109ca4649538266254aadcc6bb09e156de30d841b0bf5548e28b9522ab6b05b42ad55b389222192ad8c6a710c956be0c9953cab5b1ccc2aa9364ab5701340278618ab5319bc16555a784a21f443d655398d2a54e2accd5992a7956960c592a2a18f431c28655a38d2a18843918606ab43145c27550cba1960832acfc6890bf5567601980370ab9566e31087230e6956660c59280ab2f07141ae87e10f69565620992faab270664a9e559182360502a7dc34129f51f8e41787e2ab1f13eca46558d824e067a360c4270e1a125433b90e91022219484586c10961495e38b9256ab17100c947558990e22202ac3c15d03e9561635494ac9027204c95055838ab2560641786f2aaff429c1de557da0c254ca456c703115955ee81587f12af3170c33083bcaa3f1c0ca8f55778a82)) (q (ReplayFast.packedGroup 6 0xa54ad8570da0ea3282b85d1771bd53ef61ee8fbcae1320a442b5707a76a53dab82c2a107c23fdab81c6510dc55bc620d96f09f1306349258851206e42844608f890dde49d2b78c5412de15c062a184270ab9529634294a50dc15bfe37a857eadef441c2e856f18b061562b74c6a309224baa317c4950a8619ec21396d9114e4654426884b21d22044432882b211612dc258869d0aba09d423a80ed02de18ba409c4271026492241cc145049a20e42b64cd38c3a2bfa661d1f310653286b7888330e3a1c5c37a96f50cf25ba466196fb23ae40cc669872719425bdc62c56e9adea20ccb7f91f32dd222c2b7fd6f10e2e5bd441986790e3a1bf437a9399195e47cc81988a9191219348478cbd2def1acc84f8457237a122c9c256e98e2e5bd441986790dfa214c38d96f72dd213dcb7a96f10e2e20cc8f988a920c23dac24791d70e4e5bec61e91e718b55bf69378aceadef5bc438b96f50d2e475c39388330cf25bec363861b2dee30f484f8c5aadf71ca48eb56f98d661c7438b86f5270a115c2d191bcadef5bd441986792de21c5c8198c1eade71a5c3b456f1ade61c5c60f8fe12de15bce41996f50cf21bf4afb96f29f1f187444048ab89fe4d6c4558f8eadeb1c5c38d8c6690371cac40d56e3adc6229ab79c717185d5846b08935aade31c5c63456eda116438c3a856eb916247cab74cc2f18ce57dc60f48338e2e1c744198c52913f41847d0889e90671c744198c28a39f1bf437a91ceadcf0fe47bb836786ce55ba419d6e910655b7633a935a90675b9c38e8bc30e3a5b74b7588330ede5bb41f586fd159245a4593829522aa291ab76c8332b9e5baab73d6eb270220cab34d5331fde46aaab7c6f72add353e352829507de0f746a79614a8ab1bd47ca483390665b9a85cc6a10e46150c33a86212dca46443a792e3217201141278591116222bc16a887110a656c4432882b108a1814363849b2b3a5154b344c3788a215fa419d6ed2dba1c7437e86f5189e1c8c350876d0d561adc6288c190c423e0461b88330aee16048c848338cea10f44198604addf17642eb817101e25092b76c71d164e45a4b7496eaa0db1a0c83656e98e42475cb6e56e7adce5ba4b75c71d18ad5ba6b6e872323ad5b9e38e8c4ea3231c8c33a862123215b9633a95a3106720cc3a756e3a2a2485aa62d4c51c095b8624c96ccadbf10043b856dd8e361c7462a4b478d321a6c5a34fc981e63f22b6dcbc3177a46545dc47fd8c7e1b8a317c7fd0c5d5b66453936f24915b5e23e845ca2b319f437686e722b24512942d00d250a1d9c81b86ed228946ce42e901b24461da481b86e70cae46cab6ac6ff2da71c8433a923aada3063c72f540f8912503ab67cdb7039e393ab66c6a320595b2e34b902cad931c843b156c7884e3842b22cdeb0266150c9eb50018ed242bc45d425782ba1aec06984031f3a07ecb22900104ba095cb6392c9209a15e404d844b0df20c244318392ad8f061c040847d2d8b121c27650018806400482794cf08a20aa4978564581a61aec08281032c895b0e22584eca65b008c01381a6a3eb13c42529462a1731c0c33a91f511591f3e13490b88f571eac3e7932ca91f021405e541981f2523ca0c80daad831cfc2b886faad7f422c2138812827f008403a813ead7b14643569078a3ff0a9c8ff56bb8a924442b5cd49718455adea7c90e323e55ad618e82caad531a0cb545625892a2192a72c3f129c958563849614aa230aaca88414f80ce053a924c70d249157be3939624a9ef1a0caf7508b8e1a422a1afc34129ed08be117835ead673f0c040804909d9052e0b4814aa3fb1c148fe5427806a509ab58c6830db95abe1ec8b8f24ca31aab56cb8724ca3172b55c5431f5e1d4432c889110963daab54c5290dc15a9e28c84eaad4b06dc97a56a38326492a849d02b212556de38c95b6ad43011c021856aad3f20ac42295b6ad3b1c6434395b6ad371a1cae8569981a63e8a43ec49110f95a5e20d861b22d95a5662b862718c94bce08692f2ad270a541dc53c78d0a1abc9e3569181920422638d68b18e15a3e64e8633194548f6356923ca7cf05a49f3568d8a021352ad9c67d2b655a2e33d96758d4a0a544325651aca21fca9c1c701270545e68bc876aac17582cb3a56898096054c8675687914e1a94a6252658d1e4992b42c193149d5a0e35d9254ad0316242eb54e590923deca72567f853a1abc18e8304acfb428446187f7206e15243b5865d0b8959ee34088caacf3064ca95567788ae15fa5cdc6a3173559d6351876aacd71a94b3556739c0637a40d781bb1baa4bdc6875671853a0c1ab37c6b50c2959b60da8d34acd71a8c5a256698d921b1ca608732accf14a43715583884e560ab16d12f205258b40165665887a15aa1b9c373263a15e2b31c0bb1b4556de38195b6a2ab0f74b0a818d22a9598605d9242acbf04ac1b9565d8d764942b2dd00323e50d6e09983d906b5524e3569492a6cb1aa49b256518fc20d62b1ed51d0c31581e0c796070ec5554e3819552ac7319d43a74fd785163f5a7c9c33906f604647c956179f5e47caaecc4510831543645e876aa8ab201ca2a54c98d021c64a644839aa1a20e28f8c2a523e10f067d483c09ee71fc43bf8f73077147d68fa889aa6cb19fcb1e53638c4e4d8c9b255c987c63f7c334939ca2ff1c0c8bf55ad8c42) (ReplayFast.packedGroup 6 0x3f746388403166131c65a588af02ba00347ee83fb179a0a54287815d1fba0fac173859d0dea0edc00686fd108a1ccc3778b4b11523e841dc8be787ba29425a5ccc30b39220e419871b05ce003428788ad11361dfc441867326b631aa441d1f319d91fb61f691c08a6b1b6c36e81070a69143e419859d0c3600343f68c3323e6143c4548c4120c2427c6f58c22901737ac65247ed90660b9c30f800d18bd18ae39291a68b3b1c6c0068c6a8a1f003417388330e3a47cc4578845115a474cb4a4203801a304410186b12bd62afa101c8330a1e19e410186fd0ede0fac5dc9169163a470451e450f8e36303a101c00d270230420e1c203014a070a1d0c959124a353c46e43678dea5be42909710828b187c9bd405d88520e82029d0e32355014635684ea801b20cc173814506ce16743f6800d0e42220c35186a51826548c590400d85ce16744198721001a1a8c441400d85ce1674419800d2cb6466a006c59d106647cc17387210b3a22a432687630d4a22cc3c088af108a22c487487ed06ce12ac0a288330e360d2437e8051001a32d45a596b519090036006922e80a30b9c39087630d4a1fb40a28b21182625f44bf825718490036214800d00ba014402985952ddd10a6315827329f1003633c83a10fce1fac3e387cd1016143c39994f90bda164c214800d0475143e31487310bae1764078850e8fdb0b9c39091d70b391ebe3f687ae939b41848ec459d8e360b9c1b38c310b3a30fc2a088330b0a4b0c63189cd028a2f9c6109523292e2cbc15086a517965a14aaa4be78b0a4b0c63185410e421a8cb15930718e222f25a8c5290d061c7424f88cb292e1ab427582b12e0d27363908c4b154a3084b5e861b23b5167638d8c3106ce051417387211066273419a92c318c616746108aa59bd614e4b15459d82ba1c7438b86f70dea146424f86ad2d7a13ac9fa859d072927360a2815d06ce0b9c419871d0e361bd47ca96ff0b024ed49618c630d062734a4b94f70d5a0ac499d49cd8e360b9c37a81451f2a0574b7f843d0b4e11f46188543133e1c8437b8c2109321a8c0ae960b0b7a0fac4269005209e20647e584db042a40921b3c14505ce20cc38d86f506ce303c6189195237e16047ca8c3e876f16047ca436785ce20cc33c81450e421bf41b38b51180625f44bf8bbd206a48448ae8c1324760edc612825715490d9e173872123ae0b9c0a2872118060fec80689cd06ce1d8c3528b20866b16343ea414597ce1c6c0a28ad085d30cd40074145828a0ba445d902b24961c6c5f3818f149d0ba61748be705ce1c8438d908f0ec61a9462e96e7165d31c68e98c5c85d32f9c174871b1795273684789cd11792c3e35186a5161d2f9e0a28b5185ce273e39091d69107596c3b142e985ce1c8441986fd0dee0ba444186791d1a3ac4a3d88af11521a74422864d0ece0fac1f88aa329fe2b2a441c71b05ce0ba444187210ece22ec3f8884915a12736422886f05ce20cc37b96292ab2462a441c3f115a10ba6173814510661c6c1a486fd05d227343908ad1133a268463183f125864d849b488830b1e16447e449cd8e360ba41eb82e7028a1c844198a4f139a303c4e7964d165d273e213867b0d0a539c18e829d091e4c44166823501424db492449cd95a2273440196051841273656883f1165e0a547c442e985ce1c8441986fd0cf20f7491d83f113f905161738721106605144e682e9028a273c4e64aa58cf23ac459049cf87ba29024e6caa517790ba674688a90c9a1d9c1f88ac2828b1c6c5778aa517ce0fc417389cd139e1c8441983490dfa051466292c326c24da4441817508e63f220a2c71b05ce2a945f38aef2dea32dc39088330e3a1c5c342814516a249d445e884505d23dd465f861f18e20b9a7bac71b0e2e1c7441982e72dea32dc5778aa517ce1a140a28b5105d21c8493a88bd108a43c430d8c718e421d8437e86f70816555c39a42e98e4249d445f8871052a0fc4126962905d23fac65f80b701760c3c3548c8b0a421b7c2ce84ef091e127c63841458e360b9c5528be715de0fc43908833028a098c7ba8cbf10de1a74a864145853a1c6c1738aa517ce0c74a7386af0d0a2bbc1f887210dfa1bdc18380b722561b7c94d861b117a230442287bb0e6a0e6c1ca81452e26077a7bac24d04c658a465f4aa58e3630c4173872110663dd48f988a90c9a423c3b186a515495c5634b86a516993dd6173872110661bf433c91f3247622a41f583f30c9a423c59083678dee3dd41b38c2aa5871c848cd92c327055c4e0c68a74ae1b1c6c6184aeba6262d62552caeb2dce2a92b7bd08f18b50b9e17396f58ba65bae38d85ccad6b034cb7b54ad8e5229fa95cd0030ed144fe2c192b899430fb41de42e78e2e5c3463482e70e2e328460f883323725bd2650c71710665bd433c8ca10dfa1ab4401903f149a2cb45e483ef0326455a173c71718921c5c61788332dea0b9cb7544b783464bdc15082cc85cf1c5c60696f5194220cc38b82e721d2492411a8427102219e460f86a309221a14ad984b7227e0a4405096b516590b9e87488332116186cb7a87d70cf2328438b86ad0a421a14a56830f063a2cb489f848f05cd44fe3529713227d0b9e3528fcf09e22f2405b83ef05cd5c4e1f0967517915c4622b967723ce4ad40ad9048a1331da43b3865f21315c3e213887cab63)))) (q (q (q (ReplayFast.packedGroup 6 0x6fc37e8bbd044a2c8402e8a40844b06fc5de800d08122b0c0cc88332e1a081c35c84990cf21dd41f58fbd1481081e103800d182653445614207840e00341129169167508967f0800c840f20ccb8686790dfa081c1f6819922ae2902103c1bf1779080e84b8e8c8403066424c95b10fea21347da925c837f587c00641958fde30b202ec6a7093240e2006c00d1866143c00682e710661c6c1a486fd06de017467689f913ee19cc0df858f0b22065434c84991bd62134874885310ca17bc36486c7040609c411241958e36017400682e7037e161466e85910b1e16040ca85d310660dbc676867313ee27e428786fd0dea32ac9c2857719d610f439186950c0a21b4437887110be221c45095730bde1b24363918b04e603cc03041bf832a174c006805d0e36150c1db8b0713ee27e41b78ced0a1e0b9c41983490dfa2a840c791651902081c6558201037e2284456938319ba1c8c91b8cea837f19cc87485ed0bde10940df42018a86197434a85c319d6212c91b8845115a33720dfc853031e150c36486c704e203cc286881f103a1f243c490c50406080409888650ab6127441894d70f7206fa103c5430ce627dc4fc83490d3212646f58207109a212c39c90e910a6219441585ed0bde1b24363820304a6109413982258a021f2a103c89b205637aa0cac00d00ba1c6c1b841358a86459c33988a11136228c8748853205620a43c085ed0bde16f42df855b0bae1764212865d021e142410386c9026a09c4903405d906647cc419867906de143c00682e706921bf445888af115222cc874884520c21e04a7c85ed115a00d4212819500ba27c41b98cdf066a1ce421496ee80bb22a4830805d0cba3daa02eccc300b9080e13880d1844a08ea02ec2e701a21bb40ca850f115e2114456882b1162214c874836f001a20cc1a486fd04a6014c4f689d91382080cb7c833480a719e436486c701e653e413885ed084a00d40298789103e14342c6805d0e71094e2c895b50e71080e006871d0e2e011c4f689d91382115c84f86b3233a46f202ec6790d921b1c07994f904e201742f640d1832a080c41986790a1e1bf445890e90bda1094a7c803505ce22bc42288ad10a622a4029800d0e661cd485483350b2210a412980d125c61b1c0798cb70a1a155440f89d90f110176a3787eb00b915562868555103e48dc4f687888aab14344e089e284a70b9c45788450a1e065445688a920c20dbc0068cd719ca473c40540d186de22c487488330cf2143c37e85ed032a0b9c45788450e6a1ccc2c885552c2e094c1cd8557066a160410194f9046a22b4454906106e61a6c1b783b7001a1bdc0688cd116b655ac13181171be1034634d86990d260edc00680d10b3a2b9a068c00d0dea5be424f851713de27ac5b284eb09e215e4a7d845101a2590a2cec6990cba00345a38b512dce170c0cc8be086e7003466b8ce52df2202a129c8330a1e53e411382e708520d24129878f0fca01720cac8330cf2143c37e88b121d217b420f94f9006a0b9c4578845115241841b783b7001a0d2439187330aaa585c11383730cba1a544f88b030b86065c0cc819505d10dce37e883305ce22bc422850f116243a433c87230bda1ccc2c88581084a22b4429887106de003437a8605087a167436383728b3b0b9c391850f116221c4302843d0c0e22bc42286fd0e66160441990e9231610a4a7c800d06921bd4a1380f325c60dce2bb8cd6840720cc33c850f0dfa22c487485ed084a53e4457884510a621c4029836f001a0b9c1a48c7f040631ec3918695203e462c39986c90d8e09a42c880f3284d0dbe2ce8883001a20cc37e837307ae0dbc2ce86792e16308a1b9ccc506e60dbe28c836f0cde1a0c1db850f10661bf42ce867923e622c487485ed08361334991910686e30edc583854306e20b9a652c6792bed0dce2a1836f0cde1a0c1db850f001a0b9c419871b0dfa32ac5738679194a47cc29488b1115e22cc874882b108a1edca7c85ed115a08d420d8c97099a02840488a6b031e0dcc3918c9f1cb229ac4df86f50b02155c2bc8577038a056ca8e83dd26822f821b9c2e70dfa1bd439987350b020e6c1b9436f8d060edc287800d05ce20cc37e86f70dea525c1b7859d198a2b9c8f988b1115e22a4438884520c222b464b8eb12a2a123c32e86710d522d447bac72327193ac60c5819907a62f82662c8330b3a47cc661c8a9196f41846f54ca5866a1f5433c935b116222bc874882b108a53e48548739046a1bb41cd965f0ab50dc63ea833522ce2a821b7c71b001a31ac1eb94970d060edc287800d05ce20cc37e86791d1a22c445788a9116643a442290610f6e17b420d96eb0a520dc41b78671099a1aa40508b510e461ccc2ab8ca515ce58ec5354371ae1626fa1b7c6fd10660b9c287867907ae3a3445890e90bda525c1b788af108a1ccc2aa848f115241842de436f8cd60b9c287883307ae3a344578845115a22a4830867906e20dbc00686f70dda1c8c5a895ab194a123c64b835f0b8640a40c58128994b1bf4afb4c85834631c61e293b096a337ac64f43b78e3617342ce8883106619e41db800d0dfa2d446388c231bd640dc459875107ba5c145e64c71801a29425a5c0a1268d220e0068c110a1e20cc029c05321150ede441800d1882057437a82e7076e143c00686fd169622bc42287390736) (ReplayFast.packedGroup 6 0x31f2650c727116222bc43888450e6e16046504eb1989e1c9c34e911f07f63fd4140962107ae27e43c18c669cb3313c72c872713f230bc8eb8c6699bf10f466f4e59989e1c9c19f83fb223e3fd4140836f033a58841eb897d07360934866815d233e396462ac7370e6a186c2c0824d194221b496485790afa1dfc11586f50bfe1d4c62a4e59989e0cfc1fd911f1fea0a044fc897d049a43340ae88a110e244b4650861b0312396437191ed2111396624390cf0b7537c624390b4989f3174627833f07f6447c7fa828106de062cb1083cb07ae27e41cd815d18b61c843a988af115221148308737277e160460d8579292e14fca958c08989f447c1fd8ff5050258841eb89f9073605746f8836318b6317462c87211cb2313a6f8cc591be20cfc1fd911f1fea0a041b7819d2c420f5c4fc897d073643340ae8c5b18ba0ecc72c818904564b2272cc721076e22bc42287370e6a160430d85790afa1bd42ff4df193f2316462d83fb1fea447c140962107ae0e6c3908c4f98ba313c6efc3b70c4e4b7c4574d458cea40ca66fd08f203a57ba662c3fb1fea06040c4897d223e0a0419f90cd02ba0f541b78129055a32da661c7d5189132de130951d2ca93286af7843d0af927e61fd897d067e3de47fa911f050227e46504ca581420712650c3fb233132063d6814c86df22541b7826498f700ac130845a96a31994a5849f982ba52bc2d28f950dea153c3a18fc3231e52d24bec0a31eee01bc88f83fb1fea0a041f083b301463ddc87d952702ba0fec19f928f054e01b4039911f1fea0a044be93290b4a3e5488786f5200e1d0c15e95d10c9d25f601c803d0b9e1a4416582f103f52326238916e81470fec88f8ff5050201bc05191ed0765028e1fd94e907ae5794150815d26be005488f8ff5050209944fc818b12fa237449f899f16a21bd4051898f0d165742051c8c9005e028c33c896f235a1a444548fcd20c24efc4ba4b5187f605747fa8f870e7e15e24fcc06d002a447c1fd8ff505020cfc0ae889507aa09940fb866f265207dc036801103fa036422b91e70bc615f2242c87122591046242841093ef1c843818335139a4e6a4f7c3350e6d27b697886fa93d715248fb49e38c8e192404049d98bba13b24d0c6ff2321264e7af8f5509a636da45cc6b7110f127c27a4883a11e2f1243cc06b00ce16ca42fc6ad009e012424f9086906718d45e248318d465b222c8c4992059157e83385912d310dce35a826306e649422a3c6370c2515161ef83b689b31a1418e90b10dc202dc26c42378e263e1a051c13304fa22cc3db81c5014602940e088af105622c487487090cfa109cb7692492392157c13a8477046e15142a38173117120a61a086fa83bb0fcc0ee48218aca393a40ec97d12fe0202405c0b50d0a50d23f5c47b1fb214dc26e86708f9f0ab480c47cba7e64ca23e4d0db06611dae1ec94e48ecb12542e044058d4a101239cc7292cf91c769be88a88e370e440f783948e2f1264b5d915109b51bf60db8d448d73072c6d145ed8a9254ea2cec49f2b71164623d845c8aab1ca43b5450f861e0c0a198c72b066114262a191dc8973129c06784f489670f6422cc1932401111e7dd83be88530a54650441f8972196425944059bbe101437592e6880b1d943738dde876f19d43a843758cf61c1c3a843738c32185420a845886e30cac93683db0e1659421b7c34505560f521b3c4a120d90cce830864d0b8216fc32e86ed0ed50cc634f8ffe85d31c44099835c85cf05049f192bc84fb19f48d6425387c254fc19c924727fe45ea11dc6f10dda0fbc7d49044826b07dc04a81fa822b003401e803b06f1044628d93da80bb00341ba400f84fa468a006c3490dfa20cc00682e7001e017412987250a82161408a867923e6585c45888af115243a44158837108a418411d85590ab61cdc3999383083e04440b6861f026a089e83a8acc832f159c83e844709e6051a09acdeb0a82159c9258447031e4eca08ac2e710661c6c19881150c4e318a08ac33105ce01740078253001a20cc38d86fd069215042c287250e66226441096a1114243a4845889b20564b6c4ce8ad1181e318c3399363026a41f42b385ef083e1f5408a843d044e065ca9e85c51842123c35b95a0832f065c0cc82e8866341d40064253a66a00320dfc49f2d4d014e313861f18b1003e029800f00ba20cc37e8ca4828b01143e740539066003c33c800d037e101420383fd05ce0174b7a87d50dfa014c5df8ac516461fb4521405385ce017441983490dfa0514313833112ee2c7c34d854323e622c445790e910a620ac422825300a50cc641982e700ba003483a83490dfa5be4313854323e622c445790e910a620ac422825306622ca4493869500a50cc631391f3115e21142a1882b04a622c442990e90d3642e44c98052828b003483a8fe11839003e00681bf080a101c1fe82e700ba5bd43ea88330e36003c4d18bcb133e30fc5688b2f18ba41d41b38c63184219cc100400f90660b9c00681bf080a101c1fe805d2dea1f5438d83490dfa2f2c5688b2f20ea318c33986a1052a26744d0861f0e465534607820118421adc28b849f09d610f40a286050b2221b4438885f111e21e445085ef06620ccc24d849d23165364007423b884a18a42f642258d5641e2103cfe1158106fe3b8800c80bb081c419970d0cf2)) (q (ReplayFast.packedGroup 6 0xbe1f3802f07ca0f5c4ac893f12be0cac97487211335093e1aa8df2805f0f944ac80730d021c4c13e83e723b20f5c01c803d007e151c1658cb70c3600bca7b84dc805f257c1f786a5052a426c430801500e220741328535005e1c9c4ed89b12116271a017c95f07de1a9414a92eb2136218401792ab25d222fc375832b10e2250446289491296125c24985ef0c0e093c3e2454792be0a541f780730d021c4c13e91d907ae1a9401c803f055e137435694f70ce214d424792ea8a6b0054038881d04ca257c29a832b25d21c9c4ed867b136114d64a0867b129113764af83ef0d4a1da445d902b0fe236444a38deb128509f6354863710ce1d5c2a393a1055e1d0c7ea85dd09ba12ec29a40a3903a01b403883e7064e552a031c0a300c61afc473827c92fb0f6c20248e7903a01b401c803d00e21a4415083a1864e0b2a13ec95f04fa0fcc48583a1240225f44c1427d80c609f447391ab2da6272a8d5c96f00c646ac454864d2de5239e37f8709139509f64b790d524da22ec3bf91ab128e09f4473526dade6018a4afc81d12490e8640e892500c619d493a83a107de49b21d0c3a112bd258e09995528743258c8d588a91f420e8493ac0630cea474c1eb8959080b0fbc202495f80c619d44af83ef080a536c1eb92da8147028c0318675103a24ac4b183ef080a536c1eb91d3128d49b6a6d893ea3d3502c1508958a39f1aa42a34405852a1012031c06324014706384970a80c7265c03180a2874325648e0893e814720741d0406380c6266c05186850542502c1eb926681471c8440e89251152193493a890b0146260a031c81d00c622a432691cf1249018e8d5806312dd473e8e78983adf6260a8e7c81d014649bc48551c187de49b2031c74d00c5276e01f90eb0eae276a87dc7090cfa45dc45349cfa0ee2536801963891df23bc099894a8bab379470b85d51c35018e3418062903b207486a89ce91eb253409988f4939f24fc900881d238201b401d80390026004400a803d00e60a7487d899723d2263c4e7896f0d224b9416583d7061e49dc4cf91cf0b8e23744ac81a71006262409989750a76064c27f8dcea4ef19cc34b8039007e3a3445888530d9a13dc266849f206625d28f4c03d007e49da4e7d201007600fc21391e911b9207690091c1103a273c4cd481d93364704390899f00de01b4038807325ce24fc40e91cf11ba58dc4ac52e7933e4b7e1f391d2a5b7474c4a052cf892a40b28b8c04322e14af601c803f1ac63d242578f60a52f0a9c951833f20be098ca6788929c5f19d43aa4e2b83aa38ba6c4ce5b1b1238aa4b5d3c10b7d22ae33a88aa920b064c0c7890491fb25ac47e803b002600440c981a71ba949de38a9202a4771a44165522f9a06376c0d68dcaa423034ca5594ce9fe7110c7f95207a3b2263a900c06f00da01c4039881c822b0cdc08a51cf87ca473a8eec15d0af2443c37c958aa3b719d482351d98e325a6a8e9c00d066e55428e7c29d0d1e502a8e0d169134d46f602680490cde19ac18650c7a8ee134c863434783360d1c44a51a79662468e1f88b0ca3433f848f1845ea1934b0400694409e7b07240b293e09e6b432410547a39e7a134c79a40598aae04da02ac05500b21e8a0f9c1f305ea03523d1c7a3029146762068444a333569c0a347a38f5a2004222405ba18a1e8c02d80a8a323119c840518988d6420287fc0f921fd45ee0d690d8a2df06b4a2b47938f2602b2842c28f2109022e0e5808aa2cf044c9f3516582c64bca8aec0670441455e2f194a2900b05e4a29479b8f36029a2bdc04b009e15ea3f4c7c10fd205b4402511f810a029a87fc2f52861438e07e90db830a559a866c0f71f8942e60c29516a16b187c9f450978092013418650138d92404c1db508780f6085a83cc0f7259d41560cc8193142141160c390fea07340e41ef83d917fd40e655083db147540960c28fe2a03b19e4383947d23e53ffe2b288429feb0d949e84be7979a2f9c6354feb840a2b4a108d0c504213f6614182649f9305e410b4fc38d2a1a6464f4fbb80f201dc3274fb58bbe086a02dc00500b53ea639187010c3e46843034f898916193a7b5d43f1d63121c29d49f993f2312226cc6af09b1254e4a988fc9cb349dc6634ce182662e3a662c5a5252d32e65db8aa10266332a65bc6690cda1b72650d46b10e9313e074816b036e082a4fcc7d519710dbe82c89f912fa447c1fd8ff505020cfc866836f04c2313c89783b318fb00347c34c559c1637cc16e8d68989f25f419f83fb219a3fd488f815d031233140ce819b196d0dbe4fc911f07f63fd4140833f02ba58841b783cb189e0f8c1d98189030a31540fd857d0eba139a62ac07d1941313e1fd877118fa3154627833f07f6447c7fa828106de062cb1083cb07ae0e6c1268c5f18d6543c3a98c651152418461996692a7a5ae46084c7d93f231f46334ca18312443a63ecc55189e447c1fd8ff5050258841eb89f9185e31a43a990551152566460f4c5593f2315463e8709185d31f66338c558e061bfc6184c4f867e0fec88f8ff505020dbc0ce962107ae25f41cd824d219a057462787271d62467c62a815d223e09341fd8ff50736313c7588ca12a1e467c72c833f05020dbc0ce818b2c420f5c4fc897d219a228444d8871205657bc21e857f0dea14fc897822b0ea63384a9591890d12) (ReplayFast.packedGroup 6 0x26b633d95ba934f1ca4a62499f87ba5aba3f6c7090fd9003e006800e895b13ec256499b87e6468a2a2c70b0a8908ee352823a932f1c0cabb4111893e04424c8c70d2e01206e34f881a931f19ecb5f48138cf6204a4c4c6ff2dc90d6e388835a93071c24856492f8e0224ba43bc0fb10ed25d6232919c83e703e40f9426987f24a5a111c269044525be2a795d892cb1a5c5a3495f81c2523a094c34302512566006920a86f700341bd4377801a0dda38fc00d0e3d254e0218e4e929f078c9d645f5801a17d24a5c18103061d2a4a4c70d2b05251e19b940492871c247b349418d325a3249fc00d1f2524de1f9966286b70cac1ad49318e165332497c72126d124b633b958e9257104ca32492981e24642492cebf1e62074c6db491987ba586a485cc490faa309a482c77f0fe20cac7c1935c91fb1a347e645098cc2150c284964891f31c4495d4429831a10a247ac17302e21cda477ce4709a6392a473c0bb20e52376453936f21152366b6e88d1a0063a1a1bcc00d06f1231600892f1209d230e0088fe920d522d6008940e90fb0c9c16992f880131e7c40080bf0012111243bc4e301ad21ae0a387dd07e92076008874322260a3c8f547c5872e497c1c9425f80221aec22b86192d3212e412f9049225e05642bf47758dfe1dbe385903c8eaf03a48b746d788da11d479b46cd806600c467e46558306432226bc3e122e512b6248869909a91056282914720c22154b404351804a00a40d342d781f64c2a101c691054602c41654115806a4aa2051c169029101ce3fb90a1206e22d483785c280e31a3c16382cd045a092a037c011010242cc146874480db00440838fb121661d1201fc67f0c7e52da01ec41528c500ee1c9886b072900be0d89428802b1c248bb95148027485c8a8953c8023004408a802f134e004c4cd80150dde1c8c01f899107d61dba00ac39b002600448e983d7133600ec00a8707007a377c4cb403f8022474c1eb865512b2207449282950076005410183b8802b004401f9205131d004e86a8011802225bc40e806d00e200f4193801311ce01ba008c0a312ea257c1a8803b0cee24fc385874f09f619dc353849100da01cc01e80a3095614dc2568011103a036400a8071116222a440c88530d9a1b1c30d82d709ae10f443b95d705aa09946ca42d78cee0b5c43b44dd8cde13321d0c70b2c71028e05184ac86a300f44cb40a3807a265c01d9389127e2074492867507d6536c1fe895880df0fa4aa5403d805e353201dc99f00274b7c49f801300de00f4038834906a200ec0518ecf06aa0ecc78340a386a20d240378071014500ee1a88349002601bc01d80711c06028e1d980a286a3004c10fc71324f5028e1a884dc80270f9c0094039a68e172a00bc1b703563462009c75712b2005c039821f095a01b401c803f0026101ca6895f50eea14ec9a380a3132d004e3ad875d095a1d5c1eb8013002206a41d0877512161b5c49f43a1903a01b401c803d00e219b435583a0814747644cd898f014625ba3abc07100de087c1d984ad103a0054038833f07fa0e443b78264843f087c32ac4ad07fa19522f7c33f0731087e256881d00da00e401e8071043e101cafa85ee843f0f5c32a890b0022004c0cf806f00da005c10f8713127e1b5c4b288d9040a241473146d780de01b400b821f13122374102832b07d600ec01e81991ca60eec6e283550fee395c81b89230a7e16fa32ac071103a01b42568039007a1dcc2f7c775064e199487a45358b1a3872256c02f134d028e255801723b201b403880730d7e189c32a853d2579005e017881d0022005c25685c70bde028c34087c5126e26d429a867b0eae349c4df84a90d4e230c27b887d05221b5c87b48c3a742230a3abc5ef0b8e00bc3e289b50eae1c3430d908b10d220bc93289532e01230e017881d00da004400b803f00e603644df845b0f471e8c6d347c5a0ea028a3abc0a3005e41d44e940a38bde12b42e391d9005e01b400b807100e6028c4e989ad13923f848f189b70a6e271c22d864f09f618746628f4d0886270a051c02f0eae12b405193a312a623f23abc4ad23b2004c00b807100e6478c3278cc50aa6450438989230ee117be2e391d9005e2074037806d00e201cc4f0892d138a26bc7f089b90bde277427d96e3266a24622f7d1d9005e01c4037806d00e641d44f04547801a4c0a256d20723b22074037806d00e201cc256893111a2151c32a85ef0b8e24a22f7c81d0a8e24bc49586270ce600ec01f85fd2d7e109c0d88e0e8a8f20740179075126d12b601784ad13ea41d425688f9007600fc4e580a3129e04cc2e396c7136512b6900802f134e49948ec854720ea109c33d84ab103a01b401d80390022005401f807100e619547f080d90a6e478c13285ef2116383c6a98da91e7e3b9443088f511de12b417094848bdf189c30f89e48a8f171c4b74535805e26d421389d284fb0fbc14a90aa805f2074036803d00e2257c017827d064e14d41f7902312b114d64af802f04fa265c40e806d00e20c9c01e80a32a96408c49f83d712b2364485088c32de50d4601d803d06a20d4c6f744dd807600f476683571bed018e19592e8805f018c017899f0d0247a44af802f09ba474c49f899b06561c8497483d911b913760178063133e125e34084938e261d7a017c063005e267a13ec063133d))) (q (q (ReplayFast.packedGroup 6 0x2bfe0769466920b0f6c482485b83ce15f22fec6270ce62c842fe8b25066a4b0c5988fe110b62c7a2fec5e70bfa171c58e45fd964e2c8431385fd2116263c434882f132206c45094aeb892a5b2a47ac0f10e6e1ccc47a91fa90b71a6427f885a942f1974b2549e78cce19ac25f943528bd271638a86fa933b1c9c4ce836f159526763948727187126568e882aa931b1b9c37689c492db0aac3b38769206e4a224b4c8dd23aa46523d5c68b296d001e13587ab0f3a02f400280072331257e07090cb12bd0a96359861908a6034c201830d05520a94729802d02ae562a499c6350c5f1c543a2433388f6138ca4c42ad903213620d2c19303490aae156833312661d7431782ab0d52259a155c2ab1182410c61549678e2618dc43393a12b5645043a18487031201b2317c8c1055618ba499c333055a0aac46084970c5f410cb798c5920ba1d9c3b48c870e525c5482f8cac834b23043fb81a5077516f637883ba866718bc15588c12536410c6578cbd20ba1da464486a520be2d3a156c8c12522230494d82ad1166410c82e87670ed21b9c32b86a50e9e259a156c8c12de622cc199862f20ba1d9c3b486e70cae1a943a785bd055a328c82f8cd48c5f230494845bd96ce2d1488e8b58866723043b488c11166195c19992830ecd0cce4609043197e0aae2e982ab0b990ab6352863715d64474892966a8557150c46087670dce1da432e85bd109620acace86a50e52417431782ad06665bcc94d849705564a6c821896919362d8c4f38ccd0332095c57f42ab855624cc0c98a6714fe417c50b4967931a339a317c8c10ece230439496f32086316482e87690d4a307461d905f16550ab631783d711825bcc94d90430fee42643b387690e520ab44b38bc512da44944ca49678ba6172c349903e855b1a9426796f3208631644ce82ad162918be1eb88c12de61fdc317899d213249a2317c3d711824a6c82187f7213241743b4899d178a2f748928b0e8667174c2e6833312ce0f94317499d8ba626661f285cc8c5f230494d9043178a5bcc82e87670ed21ca44b682ad224a18ba4cad05f17dd25b63528b0f16262c5c88e8b148667259c460929b12da0ccc413854325365bcc82e87670ed21b9c39486570d4a5674b0882ab12662fc458c905f17bd24ce4998b17092e2c52499c2ad092e18be5f7905f17b90ab65ed905f17d90aae34986a50cbe174c2e68f7705562d0424b8b42855756ac317868d1f9a0aac24b93a516ad0aae15582ad18c22d5438989f71f0d18be2e9862f00be2d52317c497299224cc59b862f16b9263666c8b6b20be329a4b6c8c12086259c2e9896d0ed21a5c62c84970b9925b6460926b12d3410c5e28f7716c5259e46087f724e223043b441a5877a1bbc0d24961904e1f7c388813306b64cf42ad495d86ae0d3ca9285f092af55fca9e4945a3c62b2a49dc175284924660c9891891cb12549c891608dab1aa434086708a4b04d472944b98a4a4f6a02fc6b32b56410422b909f04c20a0c25c857713ee129c8f384f5091203ec04b8081113a017c88b86890da915de84f90410506098422b86b32b563e0c2bb967702b605f44ee801109e912e60ae84b913ee15fa42dc5d710b61b1a46bd1470326531a46ac031006a00dc0198cff099237b2320c8f90e221902463c67520763a1a320c5412b01107e20f8641133120562d291228c8300c401988db203a263446a864112da19f446b881510221ee445881c5235a062c0c9893d2a7e255a320d01d131a2354320897b0e12471c7de46418e2a231c01880330cea265401f863f0c82091cb33906b05720adc040894b1a05235e33e902891ab236c1ef83dd127a094c4ab482d8c7e41ea409c1010a6d1f8e047819e8f6b00d40198f92883f26744cc87130b8e2394347926527461d7c1eb80350066107c46b87e311a9107e1eb8031006a00dc3da895d1276204c3888967207a3ef433b882d12d2204401f863f083e0adcb1f47b5806200cc0c98fcb0f6a0712472c713006200d4019868f24ca4e8c3af894512c20f5c19588e503263f2cacb506b8a620c9437150498d0a44644f18d26a07b00c401b92a123863ef2109c213042a02027fec69d08863ff2747c5f71d1d407601a8037203940a6018803725411f8e19585430e2256743f1835c9fdf00d401b870f0be13f4637883be8f6b1ed42a1882b2b393f2e37586e9006200cc0c981c527b21eca7dec5432b393ec6394960a9f371d547f796ba9f2720ac3f0959d0de20d726f8c72b08861a7c24c85491fa21352008c0111be1278e00889e293db00444f64f8380225c427b3c0112d653cf6008923c9e6f0044b164ee580225a2272bc0112c79394e00892f09c1f00448b14def80225802121c0110485377e00894f29b530044867433d80220cf26d3c0112799365600892ae9aa700447cd4d4d80224b225a3c011252927de008912e93eb004489843ad80220eb24f2c01121b9278600890c090c7004443149dd802241224edc0112051274e0088fca805b00440164081802202024e5c6a5134d27264eb89bb103627a24e3c3c507d112a604e84a884af004412b49c5a2be16fa4e1c213221126fea0a875e9373004424390a2936f450c0ed81d31c6126d62e989f69367064c7de49b18e1245524a3c00d128d24a6023892880b703a402d49af82263cf20a2c0350289) (ReplayFast.packedGroup 6 0x461e0849442a30b0cdc1bc45fd8bfa2c9a7e1c6971f8545de33395a8a2df11c42358f32a2c719d49c38e078e160eda6c9c047008a01046c94d07806600dc0188d0699eb33d47034f4d9e9a119479f4d73808e35ca714ce291b76059c6ec4ad995aa2b628afd15f27de314a8b0c9dd09d533d60778cf49c0f33d407980eb1a5d366e0e88e069adb13b423e8d9a99a702542784af989fe14146004af799a62be43108af68daf119c36b4d6b9ad635b2669c62719a53a4613b826b1d21457e31393e4a1ef45a47e894d128193f4607a808d21ee4bb26b7c0431add388e329864b0512574a6cdc6b709e224a627684a508b91f06078820d0f821f0c3c489290dad362601b80f11fa135e60778d9a9adb36246b68d7903b6388a889d1131b3545460b59150a22703cc88948d3810a073c08e88d30f7d451e042803121ad447e06f853d19e93b1e139827b1d8d3f4623690d29adf01140208d6e9e9f013413f80809c873a6c6cf81cf1c71369674d81c91c7126de4db8da51d66073c7214137826e393a0b6c16d02de3c3209cc03302713a6607891469c5305b40b581631c51362e6ad911f1b6135c60248fd092bf257c27f850525e935ae6b68d7103a607446b54d3f9a7e3d842358f4e9a7f11d42338f5699eb33d407480f11a7d33d669480ed1d3133ce6798d8501c234a2677ccf519de362a56ac50509fe2b52677c0ed01ce33ba6c5cd2f01c2362a67ac0e901e2038c67a408b9c4e39346bb808b1c9145566d881cf1c9945460b881651b79451e0718db09b374b5c9688d9a99e703a40718cf2a2872b3c3138ac89393272448f50138cea1bfc80951339d1a1c1c96c40cb81960422898c1671b8544be35a95aaa2333a0c75c81c91c9938b60b58e2ca22f13ec60b511381ca362a886c16b041535ce0208d72a21303940758cee8f371e6ca2850f78812036287ac31121053b7e72881cf1b7138b60b781631c591f6616e87d89b7f05940b98dbe9db7011c8c4440f881e00b276cc68b1cb71c542fd4e25808600cc3be87a70b66158443a4d83830e516a640d46f19011f9e2368d828fcb1f943f3827904d63b7a3f3c7e51db209bc77747e584da09ec13b8eda828f09ecade4055881a0152005c273283a1f943f387a70f8e002c0a347af82c61ebca084d7d867e27d24dac543136926562a1899490f734ac0dd887a99fb48fcb6441b5836606d467e4d2b9a5648ba6b8ce251cb6073c6be4d6d9ae207640e681d71ad935c66c481cb039235c2003c2db000d43be2b8944ca1ab06b40d58d0e9c6b07246ba4e2b944e06644fe4957852a255a6c6ce5f1c5636325accaab1706081450d4b579f4e4432216c1eb256d0dfe13582771c690c2e99a90d50b8e3f8438985e10bbe41d43b6877123c61d1c3a186651f8a0dac3af807901be03f407b837f1f760e14904910f0df644cc2f391e51326300487a90ef06162d645ab84af085a356287acf411eba3864726842d1e9d0c2e6d58e7f1c2239140b7830aa1df357c2578f44a1bb08cc4fb50d5a62e1dc2867c27304ee3b22865c58921de5aea50bca17114943262a491872d7543062d285e4a16719dc429881109625a5c36350ad8e224a7a808c9db202142ae0c281051169406e80d8543215e499c45d88a90ed24184943501b87e20fcc8eb96fb24ce1c9c454906129e2406c6f5818b14264a8c5e28bbb20be2efa1b0c00d06c1428e35a925080230124008509b855e0af427350998042055c06a509789924bda117c5f7045e24ac37d508da69a4e4a715c1cb1c551426394832b0a1240f2839ce87247244fa837c5831f0a3a1a7bdd20d1ef61552386c70d0e22288281ec193077e429c702503b8c365622814c1ab1c3d407624a81a49cf3064c55b4e77a0aa2af246bc29511ad347673b8e79095e34727e8c0f901012c5e6f48dd51a1e2c5c6e14ab5826a069a518ca31140e064c55a4a318332063c5184b9b8d2e2e6a7e5c04b009a0e5a0fed3ab03fa07dc07b80809f7b21542ec4fad809a0a0c0404f939c3e06ac75f4f83840a49340c7956910a13cbe195854303264f644b04f27997a22ec8474ea1a58246120d2c19307b2541c0d24ddda29e172a59fc69b0d321a5459f4d2d837a06ec6f245238a46147404044f58cce1994024804f09e92d9e386871117591bf637e8d2d1d4206f46ee46fd8dfa06e45b34ea7a6723d7a6a3cd471bfe06dc7534ed1884e2134425881110564a840de89909c37399c74186c51d1537e6afe87429bdb19a433290969a0b064caaa4d038a863eb267fc88d12c1339e0c9899499b3510ca2281a699ab05b40ba8e1a999b3c9c79785eb1da132f63f8902b0326532c2df86611fa132ee1ec8062995f1c44b2246fd8dfa37e2653c3f1033246ca64dc00d07521d12644c4fb2dc5321e29085e497b70a541f783bc97571c4c8a74ba3866e0ea41bc45638e4a21bc42292610c0a158c3994b6b837234d24f7c70313dd2d9e6ee81bb1a092d8e09993d684d31ad415383f904c64a8c134908d012a0c325b0c07d241d2d6672684af1a292d5e68784af1c310a3e144828f06f12d3e8758c568abf157c201866f13ba0974a674b4581960c6cb384b41849a44b2319c6332c650a9613182a4966f2e8c5d5871119752c6634e869716c12c5e0d689ae96270a2c14382c6907b00c40759080814705a42cf883d0145)) (q (ReplayFast.packedGroup 6 0x3a6a691c12101fa061c99a82169a1345a42d68d091e9e2e8e37b839482cf49340b3487d87d20b041bc40619326018407880e71b1d18be07380f31b3d16e697b81f482431afc0908ba30b7205f43b68fe10b6e120c6c145b98d7e048490c85b881c71afc57b8ec11b72358c071887c8b7316e499a86bf0242478c8d985b100f239fc2ee862f1fc2348c8b5923c8c5f04842d885dd266a1afc8f18ba3236654dc3174e7f8bba048a5d1c6bf024248647f086bf02422e8c24380790a6d2e8e7f093351746048403c922e974716e467a812123c61afc6b682c3174605f4a6a8771070a341c1c78d930b6246cc2db85d31b8e483c09187e508c605ac8694ba3a3c6048435f91b323c635b42dc9335024218be0918e431a4516e699a8121030e01e410b4361890e17742dc41239dbe371a090c12122e61db40908fe10d7e048c6c183a917460d84209862e9ae3150c4b54d2b9a2a06dc6e1424582fa0912091c12102460adc5d1437f84e609b476141238eda04842e586bf23c6199433685ad024509169a69356824700341658363048a092432787448243048c3b886bf1fc21db41bf8d830242120c20d8d2b0cda45a42c092a50b66171c73f93af050a35c4203949b034606d49434e7f9fc2048c1bf86bf0eda360c2419169254a16cc2e3961f07d118be99892fb0c5d0f0e0f8918082471db43368665059a1afc7f0876d06fe360c09191691fc21dc41e18e7f1f4e171c1f44e7f9fc245a499a80da87870f0c20080dd004a008488b93309b0719ac33284cd0bba360a091c37f09821dc409086bf1fc21db41bf8d2b024639fc6c64cf3a21233ca6c1cfa71d61048e3b881211cfe360a090c17d26ae00a40918121253d39fe3b883c507d21c4c8c483511cfe4cc26c1c6bf1fc21db41bf8d2b03ea120c336866523c64a041f485c7059627f42d98fc10bee4f12695c66b0cca177c7d38d831a550dfe1bf933524bf587c0d151d38372343a748c5dd0a6539fe09389c527a655926dac16b02ca370a6d2c47108d63ce26c4c1cb1b6934be0b58ad582e237da1bfc37f0e26173a4ffca4f1436284ca6d8a2686ff2b542ef91691fc2478c2c086bf1a5e0dfc68480f9266a21ec6c689fe9a6f13ec51f437fa2d22b5469785dd0bbe478c396841f0ba63f842c08cf5266a21ec4ff923d1b1a36943a080dd004a008c46f91d32a9e3f641bf4d2f95aa177c68fcd37162f435469081b71ba90dfe5428b171d220dfc7358e7f04ee3622684c5af0b5a497a56acfe10d7e14cc7d391690ba20c2c99a887b01b6363456a89fd1a12373c68f8e5c9a1334bc68f81ad1a1134be6978de0a3130f348c44da19b423aaa76fd239036e483a721cdc71dbe390c3629154a53f27149985297a4123eca94ac1b71a81001e74d8d8f1c62001c7495291833a0d161a2802ca2ab455475c516f9d723d366ad81b71c311f063e0940122de3d32944c6c51e814a1e6c68a0f1406280438490e19bd6150c87052838f7a1efc3cc90c525a61d5c67c527795562b0c7978ab0a4eb06ac0dc8e74a3d33aac73181b31bd1382634882b50ce1005e00b8e089f83371c70d8fc1035647a2938c7092d553a4675a8d351d36398c74887e6a22f154c4e2510981de4422678cb17222e33c2936c1b10366352a935c6910599445e58b81ab036e3492889ce511c721b147264eeb8d220a7c1654d799af2444a0b3cf011dd63c2c7268db101ca059a603d117180d49a64918744a4c303fc7fd806900dd497e0378069064d49366d88e8303aa393291fc2f51f6d48f66e38e1b039244646d286c51ca138060d781ab1c0146de8db8e631c62075c75952399a82358c3628d5aa36f46dc73e81d11c4d46de0e691b6a45f45a406d520fa41e37ca90cc07923564cda2dccb610b71483e71086c51c3127fe50089ff140a37c4504520b958643ec5684365801a0d943a252079b8e386c0e58db09c6b386c0e58d9e9b1b363471a8d81039e389a900c4870a790dfe68381c906fe370c68a87e71c8947ee6c08d2511a6389a71ac1cb1c6947ae07c806ea3d337cc3628e209b4b369473351d9875a394c3a28fad0729475675c8e1903563a0a7e0ce1b1b8e06ac70c4f819be606ac7334dc79f823a6a17dc2fb1139334ea6f90f3034227746694d498df20e52691ca09140a280c5008f811419059e0b3800683df07bca1744dd8cd21372686c3092776137217fcfad05fe042263acd4918e934066868d231ba5005e6e38017035a3402691c1b71a4527fe50084fb13fd347e0d581b71a3d474e5248a3f1be2290a8e8ca45238f13fc51f4ad9866e0dda56acad515b213ec56e4931944e284c50d8931149d35ce0218d72a38745a49e5516f8f8245bca0051ab80fe46aa03cc07900ea16da8d9c48b0ca646ae03d85b69b8b52ec95285b69a73120c209859a9a573ac42664d17857a34e243dc17d289d06d643d8d2b036a345c6e24dc7802e371a8d1cab107ba2b428cecab1040a2f026a4d52d1a9206dc7004d0d835606b468647938f2604728cccacb0c3a2b228c8c3d907be2f2a736c127078a310a6fdcdfb035639b28a8c667243138a633296349a6710040fd4c759d52379c0de8d32952f189c3108c7488bf1afc22f4a85a2a238a223ecde71a6606c4730445f950a2a5a161c47d08bd0ace15982c29a5f06c4697414586aa05128c4c4070345) (q (ReplayFast.packedGroup 6 0xe0018ebe808f09d413d87e506fa3b12002cc4f04221efa001c003008e0012000c11d0002350477e8ef906ca367a08ecd631eae3d241b28db88003341c6d28279023a00040b58d0f1c2235a41b2c975010a1e8405f4001a9a61e24000877d0f3a201c05f89751b550476a698e151ab204546d7816b228d01566b18e212d4a36e2023c6bf0b521eac3ed80030ae60d942b084ab09823d5402a8f651e06369413c80ef008e341c3be8785100e1f3408e8f4688571d5c199d0c50f7e313a0e4cd55036e384208ec40d0856112208ace15036e356202ac5711a5e1cfc97e40058ba244348a0400386ca16a435f856100aa000c6e38e310fb6172c260800501531b340218d351bd23b0474d8eb502c621d413c80eb1191000e02a86bf0f56172c0018005838e47ec2618d0909ca025426f8877079615fc37a958c80071eac35f85cb0986130472d85a90fb60d942d58561000600140b280431be635047828ef910ea03a40db84710f5a348c08a8e2506923b24137837d1db900162d483650b561584077816509561afc3ed80051ac638840db9286800b03bc0b280430d7e1f6c2608d07095609e4054811d1a1e384423887850efa43143d38149000a02aa08ec165008621d40db87ad28e23552054c0ef02ca1afc3ed84ab098202a49438d0e815309e4077816510ea38943d384710f7a04746aa400386ca36d468a8e3901d20d9435f8e511a5609e400187c30239000e018879f1db6392400185330666133ca288d7680071e5c01884ab098202a4722800328e101561b285ab0b52158402a8e31048a1afc6e387db039234a472a8dd710ea1ea43d690c50f3e200454580df19e6447c75884c1099e138c74a89751d2d2a2ea3384ab240214cc07d84cf151636120e4ce631a6a03ac3668d351bd23b0443a816304f21ea43d68e251db643142388eb728ce527c75a405583921afc2d487ab0fb615848bd80df01d203bc6798eb10a7a345468c84cf09c613040898d3d00aa34ea8bdc3650d7e16a43d587db162e1584920917b095649328bdd22f22f60594943c20b25071ef43df87a7218a50f40a4524da40203ec0fa436586ca4b02920cb1713f945ee7138db522f548be68a8f351a4945ee3ab90c5294d3cd60b281131e6a05226b6d17b10ea14146b650bd90ea42f4a3346178c2e1af290cc5710ae610648415207a2d647eeb678ebea3d33b5c1aa8e1ea367047c95651a79ca60e4a8c4c6ff25c53a4e2338e92a043066c948427f84fe4082899c679226545ee074917aa2cb02740d344b98d5a12e24b3c68112cd1ed638887b480b706dc02d4ec784ee3b1a8aac74128d136fe0b58dbe8863128421841bf8d5a06fa123c645048d25be252896e832f1bc40cb48c39f96230a036c48700d9431e0c18fda9d2703b486341cf9d2638dc0e78d98a21b0e04b605109a482068a778c727204d093e7648d23049e3bc286ec2550729266e8d3899b07da2f32841c04b0ae227b2834c6f9072505de2b88176a01f07e41c281f49f0313f4841415382a607d23f4ce191e163b4c3f4910c9ed31d54384962e9b1313b42b981f49adb42f43ab47459ada1d14322892b1b113b7e16591770cda13c2721d331276a153c2bf4e35a3ca51742bf4dc58092138c26f857f1b270a7c4fb43059f5a0c120a9c1530ae65b142dd4d89a76a15fa6bcc19d07960f2486e93509adb1bd47b4857e9a4738e48b28df29a1303ec7584c7987ca559263bd10109d92be657c8874980f21d43d387bd22192be63d490c52bfd2b567a492891df12a5e8fd92830415257e6c792f51a6924c609387c1811e0f940d347ab9ebe4c8478146c58cde08cc4ee44cb9b6e4bd46b044a782d6257a090ca9702410e3e33a947a85fb2be460342bf894e3d62123c2470f5508c601182311111091675f81c99d120724727412198f231da071cd8d01c5018632a8fe122d21afc1228dc50d7e478c090806102fa348c3b89357048a46cc014943903de45a49fb8f81058635e415f920f1b8e0bf4019816b070a0e3c3f28d930f82174c2d842bf848a01840908d230ee207bc35f8f8123c646cc7e04245824201840be8d230ee24d5c0149439004207bc1f5916927ee1afc7c091e305864d4c122800d0e261cfc99a961f071e364c26580ff05760ae4193851104ce4cbc2e9893128560afa265ce7f05fb371c70d92071c6a1b146c442bf9a7e47a476f927515a9018672186bf02420bf415f84cb097e34248f184c5266a50346b682c3095603fc69182b9064e2354133828d05162a1499785d31ae6455469f80609dbf01848ea4e4382420afc26582fd097e34248f184c5266a50346b6910886c3122c80742bf82420bf41b086bf01fe02d415f82b10126521c6e2436185fa1afc09083610eda199409082fd0576124c2e84d09a0d20baca4343618b5e45a407f83270516342217ecd23266a048435f8edf23120d848f186bf1c864bb4a5f80f5281a4e2417e934325ee46cc91e4e43a3c61afc8d98e42a3133b7c99a812123c61afc8c493231ada0d862628360a3131afc0908f81266a4bb48f19109858639fa76fcfe102423f4469193350d7e3e0476f91891c8644228c4c08f0e76445e09381a0a213048499a86bf1fc23e048f18fe105863f4473f4f81898a3a4276fcfe102423f4469191e305864cd4761cd8d1cff264c5604d839f02) (ReplayFast.packedGroup 6 0x1afc00080030916530c03d86532ac250fc0028f6b240241043598689000e0bec7e6400780061afc7b5943f2402000424594c300f6194c35992ef110d001600080030d7e001c00240179b6a1e643d3808b029221d40898dd4800f122ca6185cb00f605f425f86531c121ad435995fa800b0574000848b0006501ca618005031205840e386bf0ac2398c74d8de91d3e34d4718884710ea09dc02180a90f5a12ac41e8b610a06001a002c5cb000a03bc00180010916530c0ae8189280e12ac67880a8800b000c35f80010916530c0c4956102ba071ca038561002e38e41278e671a8237cc2f980cb1ada3c02001c00302ba00120a9d0291d1105165e08f2f184d03160c9899481873a0470a94671ab100466e18e3b1c8a38cc71b846d0289001600280c300021cec49885cc800b172c35f80010006030c062801109564ac40e38561000a054a008c0111a1105de2bf86f90e35004624585ab0a363eb4261873b0092004427282891af25782062c0c50b9505ae0db8d42818b000424585ab0e82000c06192b1018a33d454281c70ac200143668eb91d3637a474f8e3110ea09dc02187ad2102141c27e8c16800b030c95880030956071c002410ba52a37ca062c49f2d223d9c3a286910999030e00180c3018a512c0fa40c58002122c061873b000616ac06240c3a18e030c00186bf0b9a1d740b580cb83ea34240678dc48187172c000873b218e000c3a085ab0916030c062c4c9097e07dc0fa804901ea0234704830127ee25bc8ec40c3895602a654281c70ac202a474d8d3501d60472054c0a91c72350473380e91e6902a607780c30152082a061c0ef1b86389c68a833328cd02a63de87a710ea0524941811319f5027e3de87bf0f4e431404f9477250635da04fcd0f10ea345204eccf5000e047410587bd0f7e1e9c862809d1b864a0c687409d90ea389c57f8d1480ab24945588aab15a62b2c3fc8aa28007000c2e5400799ea393475c8f351d05000e000873b0e82122c35f8003000e130c02a864f013e445ca50860d0c1602742b89108813f001c2d580550022130425d80010e76027c2b885730832031204fc245000e000402a90c70ac212ac35f848b0fb616ac0088cf3023a027c67b8d2b1ac22be470f405580021cec14480550406445a04ecd490afd015600384c10d7e4c7c00084cf00ee1cec86384bb0986122c3ed84ab0e8202741b28cf3150a33c402a409f8b5600441228741150a33cc2b0810b023902762b99219013a52ac04f409d89be025c90c400780021cec2d5848b000e030c00180010d7e122c003864f0e7616ac04e804b0ae215cc04085cd246a05dc37d9301043a02cc10180dd02110276122809c800f000439d80070ae24424000873b000e15cc2b8828900ee01a4863800309564d4c87786fb0682080c4ed92190992032c06b89250151001e000873b000e0b449918d8d01390b460479116813b000439d85cd13fa0f5c93283e524ed001e000873b218e1d0414488d50506099c00184ab05a2001c88b8e43013a13343ae85cc800f33d45428cf1000d0b46001807702ce08462e68e430eba13320b3c49f224d04766f48d351cc642f471840cb819613b2054c0a91d7d032e24f84eb268e1aec8ba9464800f35bc6c68cf502ce001c7c080548187445c0478210804b06646b840038d12000439d800309920b0430040038d12000431a86450e761d042d5848b0d7e009402585710ae6000c04084310186004428d80c5222e43bca50838d06061af2062d4792105030e2d5804b0102042484180c50185009600086450b56047400891fb000219142d5811d002233cc39d84f7091618d406586550e8216041688cf1222e009422d85cd0afe4a5c83442d19406281c8a58a00823b000424580cb0caa1914255873b0e8216ac2b08cf50422047488c8cf123a104760b5811c8423445c04a9186823b2a1467a8a07140213fc75c8e191ab6047472640cb800219142d5848b0196004428d808123f6243a065c0010c8a1d042d5848b0422195412284ab005e127c34484cd0bee2354322856102d6032a108c73b0b56122c7b38127021203140d0416b99ea33c2065ca8519ea23344678a07049e1fa40408507019643d44fd41539bd234d47188af91b1d042e6798d611c9e234c6db40c38ae243bc84188290186025c35e88c28153387c6b0842b1d1100be54286cd1d723a6c6f48e9f1a6a398c7188aff04ee010c3ca87e70f4a3ad40178e8e800b387c0028d6080ab36341084003a1de1dc2000c0030f56121ca0386bf0fb61584a1f8f6b05a216ec29e84cf02fa130c2608055038e042c0a98cf303f60f1405485cd0eb6000427095e08217000c3d580550d7e3dac0e38487287e14f426084c30b7605f484f84cf05a2501c3ed856109ca138cb7f959f02d6112426f83cb1886042c0548d2b022a4f7c3d688011c3e25d40db8d54815302a47184449962e02a4688416b88be05aa02ac7ab0d7e121c001943f0a7a130425585bb02fa3dac84f84cf05a2501c3ed84490ba217348b69209136e01522e8c6bf0f56121c3ed800305a2501ca1f8f6b0b7605f4224853d098212ac84f84cf0b9a45b46c6805595ee01547604449890e14f41b2c4e50986200c44e421199e62a5c4af416b9e0a39447608e2101de301a08ed283189d000e00191570f55002643a80090f59)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3141b0811d06060f5c20c836520360ebc1c6911d2122317417d8c0e875f37ac81b88c105560fcc5978269211e31721b2cad1075e093c848838c860730cc1eb836507c6172c8488c4d0b0210ac1818a6b01562e72181c581060510ae5088aaf195e2b9a1b2c58118d60d9438491c121c219e420d8b4e85131a04560890f05111066625901b158d0ebe9058abe871b308480d8ac086cb31ac61190fb212230421b0c36f02390d561278c3086671abc83691bd00dd0c665098caf16110c0e5288caf171d0c060fd83c503e9031e35780c724a901be340806e85f71a7477842f189761b82176d00d211d0bae9a386e085a33a3433c95b11161097e1d78080823b03142d583d704be1734340811d177a219c6158727148225fc2e58f9716421abc037411d8b9a0b44522871307ae0f9c08e42d1818a1734389825f07ae172c84882d1147e2eec79783e716f90b4638983d70b020f9c16886a31bd61264426903710320aac1f583ef09b2284c7978b0885a32dc46578a2684bf2f3412f85cc85131ab47f689e30db9097e3898c3314a20f5c79783e7171d093e81790310ea509063268f8c841b04cc70f40c582ee173400083d7041a03141f18211985a292c6238acd01562e22062c001185a2f1c5258c47159a0fc4062420d8b9a0dbc0fec71324ca07f2105c9cd10a907f600083d7185a2f1c5258f2f171105de0008c6482d7097c62c415398c631945e38ca7159903be616854301de30720a4cbc707de2caa0a2d0af117625b2077d38f24cd02fe33c91c0815704cc7c1406fad621b8429689e280ab4524933403987e62c52017cbfb16060fb45b44007865649c2000c0071fc2001c00086bf005e00e440185ca805f00042d585a90b9a1d6c089875d2752001c01786bf07ae03bc63b84ed056e1be422b845107ce0f9403784350c0244e493490df00a901be2e685a90b561d6c000802f0226001c276804f00de01dc35f875d01de0f9422884570ae60adc930849f099a166c3a080ab08161f12055c001275217342d58655005e16a43ad8113000e13b42b986bf0eba03bc15b845124c2127c266859b0e822a142558cef099e15840e38d8918f2020c26580ab029a34ac71840ab8f521eb4862879f015602fc67c411d828a2e0a077c5cb01c7127c176859c813f0a54331401782d637da004c67326ed001e00385cd0d7e00041f3918d25820adc15d875d0eb64ea40178009002e4024a4682fd1e823ae470c8f0b1da63d842f58f4d06aa288200bc48b298651d40be8e350c01002600386bf000200e418c82d30b9a0f9c96082b707ca0aeca1f875d0eb64ea401784ab0012402404f81a301c6005c89382ec802f249468f801681c748fc17790ef2cde038a04fc6bf000217343ae800700724ea404f95132b960bc417680cd0291027e2e6875b00021d749d482f505ee39b4ac34039a54a52ec2dd4009851a122c1b09475064e180425e90a2800f17343ad802f0002001c15d80090eda1dc415b92691a7200e2004c5cb0b9a001c8a086bf005e00049d485ab0b521d6c08982bb01de44342558cef0caa1d742b082b720120f9472181a3099a51e46c6811d0942027c7448d61035a0022077c75b22821d74ae5838524d20e0c20181f50ade185c73640078b96173493285cd0eb600042d585a902264ea401780070eda478c3b882bb268e3f9c077920921de3b0a077d335000f1d0400385cd00024ea43ad85ab0b52044cae58655056e3afc78891e916b1001e2e6875b0e8200042d585a902261d749d486bf02a6001c89c817701de12f415b920282ef0adc35e8601055e579a0a9c0010b5616a42e6875b022619549d4802f0ac248248778e891ebe393c70f8ebf1b6e4b8474c81ab09fe4362003c15d000e07d20a4c4a11189044e02491ea8187061c852409f809e15bc4f640179d7e3d7c6db8d61094e387a004cd8d19de04746da8017013e1e441068009018502b633a84048013362c056846709fe343c68a800919f1032e33a90151c5d01b633a9062805f000435f848726664ef424f802f09ca345a017c6bf0002121c9de9333093e173406581070226121c017806d0b75044e034804f1f460c9a077c2eb05ee19c2065d65d254902a62d58713024e01bc00c81a680db16ac036408b8cea522c717402f8e2616ea001cee305b20b746cc40018b9600bc0008003030e530c39d8221024e086c0f28741200a0f240d3835122ca022a04ec4670011022e348820325f6484a017c0030436172c0018001030e08840178077091605740fe402f800617340008187005e1afc1108fbb01ee019498c91570eba07a404e808b0afd027607b848b013a484c24f9128813b3f9c2fb8ede811751e44fb82411dd500be2e5802f0002000c0c394c30442019498c91570c7a1d04499848b0d7e084433584a10946022c2b789f7268a08ac8bb408b8e7627b2017c00302ba086a002ce0b1aa206c473e4003800a00bc0008003298605f40c48c84805f172c00186bf0002122ca61807b0ca605f40c480672ac250fc00286890b9a1d6c09380070d1204d40d38f3707963f349a59602800f39b4305860d02ed00162e586bf0002000c24594c300f6194c003800502fa4c8c3ed8d8d097e382430586b31cfd001e0008003000e172c35f848b298605f40c481612ac2501c255802f048a15840a9809c800f) (ReplayFast.packedGroup 6 0x1f3440083dd07d60fbc403913d11761dfc3fc87090e0e2c84411d4831851201e58f826326292006394819324451fe6b0a83b718591fa6384870b16fd1f9e384870b172d1f96457854911211e262a487890bd91f6eb7d8bd68fab04cc85d47cd8e52064c682922717351f0e1ef83dd16e91efe395931510724d7a0f7d33503dd16f62de95788f4b15243d291108f4f062caf944478ea222a483081930b8216fc33086f1088d07be0f78a448f4b40dcb0e47a189323fe4b5d479f87ca125a3cdc3e51fed1e66a8d839883df1734a9381ee8f2f1c2c9cc41ef978231340f7890b186a496c3948c271706064c19587110f251e561d483e7128d1e4e2a491971c091e460c9903d0cbe55523c4c32b0e0a465a2f6c1930bd905162a49678818f100c18e80c702891d6612683308eaf1f5465a47458cea1bfc34b86e48dbb150498446cd8e16584a35cc7090a823ebcb0a41ef83de16c2175c2eb0dc1199e33381af0366379a333cdd30372398231dce731c023aa2318d0d5108d180e0de8b6a8b6711d431888230a29120e357831d2a010be67018eab035639d217bc3dd0cea1d620f7c1ef00c241d462341ef948a180c5ab85cd1f4e4cbc0f782f7092e499415d92c11a3d0bde1938f91053a4c742e58d1f26860bdc17c81f883df180c2e681ef16ae18ec24b41efa65e21e42e687130c061a3c333817d03de047c2d989b92bca120caf081a70cd6023c26685ca8ccf3e9c301932f064e0a749588b570cce172c30b934305ee0be40fd46678c062d5c31dc2bb25620c6219dc3e9067608fc1bc4603948a18ec2e687130b962d5c2e6914f0c06122c2d9817d03ee0fac1eb8c35189a4a4c4278bc08c074cbc7d38b570c8a50cc30146459f263a2231dca450b9a4ac45ab87130b96453c18c87131261185e30b8d468217042c74d46299c3e06e475f46179a5a474c69840c5aa260312301c6e30f56311a300c92920cd17de333866b0db517ce89e90032c2917be22190c884e309ec3d740479d8e011c76582711ddd17467e591a68b9336fc7168de289f309b413b8edc85fb0bf460e84f91815011e13c80468b77457c628805318c101f603e80750a7516ae61f8bbf07b62e021b4cb13058e0da41d9408583b602122d4cea71d7d16764cd859c884b18a42129132890312048f244f19826160c60a44e589e21394a5944f18d5a13c4a598637125116766d18e7b03aa39022cdc6371fb113ae27594bd09d915be37c90dc8a5b2e8c3a3452582d205bc0ba8dbc8a370fc45dc45198a32073435c45199cf6074c6bf45079cc6363c0ec8eb28a072aac56883db156113be79881d11c9d0216042879a89cb11fc276444d8c7611348e54439887610e403f941e89bf160c53f44cb94e6162453644bf81e226ba25ec499272d129e0748792894740e45bc83dd176d0e5e5d88a2315320f6c51a410182024bda01cc263072d00be01c802e89431c24383870b173d121e380873488931a5c81344318d2e49142e2442b86560a2220cc6972aa90f8e9668c250b1a30f21e3c3d916f90ec6b8485d6875f0f7c5c1438d8e121b9212fc3b104bd0d964f1874286c30a7c016405d847e01721aad02f27310cce6258bc107b62e0a190c68520950c7e333866b0dc106a635685190352424218cce1f1ac206dc75f4305a68e5782181d31d1a3d0bee0c98bc683633a246b081b11c3d0bb65928b83189a594c5e040e3816614b4037403981c60fc401c42eb8d5202a4b8140d9804653ec06c42898a86285a108c33f04220e4a130c189211108460c493f327e2274c2f741539eaa3d943018eec828b0a749e386af0609044e6cd8dc0818709e413b8f0e8153122c24386e280df1a0c175405580aa01bc2d585a90002160405485cd0e260f8c9d480c3028a311c08985cb02a608448fd8ae8842347ec14441a9a92213ba061c36f015102ae85094808153015403785ab0b5202ac05480c3035203ba054c0ab00de16ac2d480a88353012c02480190036245c0d48d8c83fb012402784ec82ef098401640ab815601564cc805482d7150cb234153a92e217c1e389f4828b15c47c3405580aa41d402a85cd000201bc0a283d707ce08420a2c5ab0b521c4c089830b2b99015603785ab0b5201542e68713022641140a28323063a0c94077840b2886012c88b8d6b121d05162d485ab00de0154054c0ef009617343898325208a044c05481f4823b0c7c190808081df0c8c192808080ab07f4000805502a5038e55b83ef154d01560008c2d07ae0004077854300de160408e8c630e1205dc0a291e100aa052439384f70b92038c6f6816a823b00041f5811d028a05da08ec3eb0a8633b45fc8ce7153103be0778c62818b14941c940ab8002311a037c0ab2c3e01ba055c06f20ea02ac0008c2c815701bc83a806f00024cd47f083d722d21dc41f58bc7159a3074595819912ad01be1b080c50b56047418180ab05da172c8488c270d02219c561897f148230ac609806f040a063c39386af03ba2c82176c3d718620d54609911d212230ac1768c02815716ac0628361023a0c0c1eb82fb07c6172c84885810a8602ac144868110ce262c6228c1700de1c9c357960b07e62c92144c54315ba2ab450391110e222d8a055d0910b020a2418c8a3f01562df218ccdeb206e0aac1f583f306660c62144c581051227f46578aaa85f7)) (q (ReplayFast.packedGroup 6 0x226c415856b2a3e22b41389552828b0f7463486ff182219f43a888a920c2051205cc00703de01cc05c811105c22efa088c1110b9d02e6039800703de02e4b0685ce817302e45918d4f184902e61bc811108820a541f780b882231ab408886830a4207f44e193552d790de61bc83bd088327ac59643bd87ba10146a7867d18050de629081fd1386412212fc25f0e8d055e4f2874280e701cc0ab430d8e421ca45f74157979a2f1c34b867502ae22ec3bf874f0e122ef2170c9eb1791055e80b8bbe80e701cc0ab830d05c2339466b8cc718c21cacb0a82f70d7222bc5d9832910562114aa9951f115a04ac1cd90b506f2092467142e198d21104457884510560b84620430d861a48749cc8c3a861b0f7418687210e890c363fc8c3c85f722c443886950c42568c302824d087a48420abc00700e6055c6208c65088231a4457882b108a0b8661988ad2aa6186cb4a813320f62e3a0abc2430d660b840ab8b2b0d4a3412170c3dd038e19d42028b2307ba19d42028b11115e211441b882b0e522c8459685410b0a22b4a8f95530c3618b409986130f5e5992148c351023e157a136c6ff0e4a0cac3f2922080e7001c03981ee82af0b845aa407387ba09b4039952318224a344548c3320c255b2039c07304da310462f8c6516621a6c14a867507ba031c2a48157017109b61ee826d0522548c602867d092a064c00a8c2485230a4461d42e19a9e32b2148c3dd052109b613682a5aa46173a039c3dd048601cc6208c3b052302b4591407384861acc1ee826d18ca2cc414a8549032602e4717807307d622a4b0c906106520cacb3c8f79171e30440068c9b262a04448dd8fac84db0f743fc8b2b05f6052439c8bda848f093498a4243a25e0a920abc7550d9a198c4588b8f182221c41f5851713564d7c98a8157049a1824303901f087a186c62b84ed019e090a063c7290e56317a05cc3dd0a92064c03983bc800f09b4afa826d03de001c05c8c6b018e091c5ef426f8886152488887170f42213405b829110e21d64186424789321a8c8168bf0818f30fc61092290bd902e635780c701722fcc5f096bb109a40dc40888b317ce3a342b18bf717fa19fc31f90eb272a1b6c20d8bd509ee525205ccbbf13d62f2489280b9178a1a742c887290f861e0a063c2471882100c1ee8c2309325aec4269037103222cc0638c690dfe136432b8750818f02e41f480c729d5091e1ee883d03260f744f58e05206e22cc746824f183e3064063c63f278d02e619b840319363de432380c6800f001c5e5800718d630fc3948c210bda40dc4609623165d001e00380b9048e2fcc5f08bfd17ce158a123c24717de1c848eb8be2848f2c3c4f5859117b902e605c8c4107ba152461196bb109640dc41588b31d1a31a439286ff0f122e3c62b9205245630ca05cc3dd049e02e46498b3d0dfe0a541f7891881730f7439489eb1f2e2d0a003c1ef04da1afc3968007048e2c6c5f98be10d4e1264b5d884d206e206443888b317ce3a345fb90eb238a473c5e2844311020cc492184d504de0b8405c95b30b65091e0038bbf000e2c3c3ed4007800e310461183dd032617b47dc903711663a34268893916be091c31f912320d62792268c1932c32315c195882d171d001e1ee8007049e134213ecb23184a12642a1827c89a3134459e40078c461ca41ee85cf0d0614a49d0800724b6160436185ef16511b0e3948f96800f0f747cb8b09000e2c82311c3dd0ad9162e7cb8b1c8adb1ca47cb8b1e8a030cac38892dc89fb20c480192a689b71c8495544d19a9e320a17bc32b0fa909b699a826d05ee310221fc6750dfe188439183b7202622c4457887110a62114ad186050d8e566c399826b087e140426881750f0e21943e982950532094217bc26d187e09b43e682f6871b1bfc38e83b685ef2efc61c8c3b07ba1c9c33a869d071a309205ec4430d3e1cac2a484990bda2134425881910e220dc26d84d5128222042b3856d0d8613f431194b92b62571c3ce829b017909b617b826d18d5158eb5d903711664a9a136c7cd05ee31945e683dd0f7e20e4136444187ba58541db86ff199109b633a8fc3193e27044de8ca90e561bfc31090130ea222c4457887110a621142b195a30c0a1b1cacd8733065609b422080f30b1650923dfcc2318be110c39583dd0cea30cc2a096150d9a22c44388f8f1102186c3df8c9b0e2a2eb23dfcc9b0e860fa41618f1c85ef0bdc3df8c62900f49142f648018a72466a3dfc7cd05ee2f2c7e18729105117ce92d865522e50bde3e682f70be627ac63045f39f86201c33a872907ba200217bc8070f9a17cc7e183dd0cea101439482f7227a1b9445d877f1622100c38486e90fd230ac22187be85ef1ca4423840318261c242a082f7116222bc60d88712ab60ca41958f7916fa00341d49315288209341bc901f04923062423c3dd0cea101458f47cd8f9a211c5f98193192e126466e83dd19ae19d400a8cb2908f30fc4238bed192221de1ee824e908f19d4423903317b1211e1ee883d849e30523e6c7cd18d62f9c6328c23107319d47cd47cd8f9a2f2c3948c630d2e20a63b188bb205617b461047cd8f9a201e4038bc68fb7405c3ed88bb20565aea403cbbb177a44f4384894c8f9b1f341ee87290be619d434b8801a8f61b9461786eb0d7117ce61685f318391fe634b8d048f9b) (ReplayFast.packedGroup 6 0x308c5c787a51881051612780bd96fa1e5c60a4007817a53440f78007017a07e40a24149826605aa0a2cbbf028a2f340c8868f0292148469385c70d5a202c2088f5f1ac22ee42578f4682931a3c5e38bc9177a466c2c288bd258620ac42295b717850516347827d24ca171c38981452b22083424a837306f22fec58a872902925a1a1bcc5c70d1e09f40a292650e265644106849506e62f34394844886e72fa4b8a902c841b2dcc1068bd084fb09f4b3d41458e2605120fcc0bd29a207e462081f903de001c05e8373133e49945c783790b8e30421bcc32b0a92064cab6955f078e0a54063824316610dce61981f983de001c05e81f906e61a04b3d827d06f249941f38c3c86f359ec2a181930e52381481b83c71182588c932831d16110dce0fc8007017a0dcc932837907cf1c84b1b8b8086f3105c61e43738326381481b88c10e52555484787670d2e3164121814883f307bc00380bd03f21a04b3d827d2a12499418e830c83f307bc0038c250b8e07e2186cb2119762dfa12cc259165507e66168aeb18050516b2e81f9028909f629081fd0a3e270c07742598bfa2cb20fcc0d30bbe178412c892909da11fc3a1419180f2463a0a2c24303f102f699a80bd000e07bc0a2819117c22fec5f98be90a8237ac425882b106e09f45fe9553132e18ac099841b08862de45e2800d0b8e18cc5ea91bf17ed09f62e3849717aa09f45fb90eb083642b49328b7884fb109c85683e716f109be6f58197a06e2304418419183de001c05e8bbf0b8e09bcb668bba828b02f45e681ef000e02f40a281c703222f645f18bef100237aa0c8c30d0d2e405c45d902b032237ac5de41918d2e405c45d902b117a211441b882b0a922f5c5ee87030b0a547c31588ad1c0a265c452856908d610343108191032d09be24c8495179d05162e3814517c22f545f98be909f637ac4268811103224b44d684ad083609f45fb414584de051213ec443106645b2137c6970b8e1c4c24c902d17c62f4c6f5884d06f225a45f541458d2e171c5ec92cf179d02f699a800703de49940a280bd04de0dcc965827d192e32cc66d8ba90a8658dcad78133109620ac3f084918ab61106397835a84fb157c13e95af109620dc2208bb50c5610f4221821d175d110617b8c6886e7051405e826f06e6142461285432b5e40dc460844110622e9a220c3c70e4230f21e3c32b0e22465a1b9c145017a09bc1b98b7f032638141e3884b106e2e2c315843d088608745c34373828a02f4137832b06e61c4439481930f250dce3948c130f1230ba137c71304de0dcc65984d117510dce1378373174a2ecc5ce86af12ce56bc5d7884d20764f1a1b9c26f133e1c4c1958f2f0a92267c6468cc70bda064c24c86af12ce21344b58cc110320fac34f84d884df09bc1b9841797021c4c268437384de1ca42a08373078e1a8c5c495af0932582c42683eb05590dce1378713092109be6128b7f07b20cac60986a3185a1abc4b3884f207a30ac1f5865b04dd02f60a281c7088202f420b8cb319b62ea4b1b872306e6334220bc1c70abe09f45c782f7082d157e5d28cc9054a323205ec713133e02f46598f2f175102f64cf87130abe158c2b58951017a0dcc5d7456b8e26267c79745639e5e2e722afcc8d13a202f41b98cc0888305140e384410abe1fe461295af206e23048cd8c3c8abf071c0a284410d2e3414284cc83173208ec64944418e2611046128b8109a30f647974441878e1d34220893d017a0dccb5644418e261104248c7110a820cac3948cfe88830cac394897b03261e4c05e870f104630aa1e3c3c718262df42848c14882f27cc05e837319d10ef610e94e3082e151a1bcc4fb216505160a28b31163e1a8c1bc4145828a171c1de427d84fa325a1decc33052a267c60881932abe0cac1dbd265171d09f665482f7173908ee3909636828b0edc11d83d707b209f40a283bd24ca2e021dec3ef09a105166168497028909f69328b7c84770ef4361827c828b0fbca848145032608ecb05414587de051464143b78b8e11041db849116b62ce45b68b530e4a1c0c2c29637237e45f458595df16bd12464b2855f09221254ab6884d206e2044460856309f626b48cd90b316b9158e7438b3c89232cec5a4849120590ede4b282950ac6304433b8c2318660edc24884fb2b5e42cc42645638ac615b433b83ef2a12304c80584910ad515b60c9921e8ad759d445f456387de300c6008c0509a3150c7d8444192ca1c4c220899f09a22d6c59c8b530a9255b4830926512c22c2a268c295182219dc3314441888213422afcd05166913463898b1d1642150cab6906112c2499458444418e261104226c3d724f511061f78295077a09f4394858b0cee5ba21dec56d18290ede6088c231866315c27d970e86f32c7c4038b22854b1c943c44073852a0fbc975400780e62f2c00394d105490bee7558d4b035a39d212cc6bb2b560962170d6730c06351a12fc00d04bd096635d844d04b2084a152c1ef000e0a94039826c85231ab4405427193ca17920fcc40301a6544c0fc829103f5096612c863d0c2909b6b428c6b187e2cbc1f789ca828b064c4e54073800e5344039403d807a373205cc6ff187630e417d83b680e702e45e6800700e602e462081ef0222051463481bf087a15240e38c330b0a09b40c9872507ba4a9c4c188af106a))) (q (q (ReplayFast.packedGroup 6 0xf40bb8b7d038e308c39484f11826150438888f902660b7c2da8827105620bc839843d0c9a216460e87630ece0a4c2ec91cf0d4a082460f86f305ee0cbc43543bfadbe001a0bbc17701790ec627f90ca865b160c1964145852a116205ed335028a2e040a28b8d028a00f405e8b8f16fa44f445e88bb118220ac3bf878123e62e141d88b89077e2e2c37f858909fa2dfc2ec81b9227d0efe8758b7f0fd25bc21d8c8ab16fd0d7e24c8cfc81570fbc0559692865b0ec447c42df91f248c47d24293a11e44f460d4145807a051414987972dc230820a2c28d028a31aa149cc151882105c61f403da9a200f2136cc3d0e0a0f8c0a48c24818f47f445e403d818e00f42e985b107c63d8a063c3bf04da031c16f845305262e045df8c3f0b56064c4c6922685bf1ab424f8497055b345c848429385262dc45c683dd0f221bac9cc4293a3220d7a136c26d077e031c61d8b81093e1a44156965d23fe30fc5df85ab0cea0a4a156cb81038e2c8c1568c3f2a4e0cb45df42ad96461a4434b8b81082219d44be8783177e26741508fcc84db00f406383bf04da127cb2e87292a4e0ab416f8b890e5215244e68827093e597434b8d0516e223e4156426d84da0f5c1ff8b8d20ca46421ffc3d707be0f748328b7084db00f406383bf081a200c1ff826d179510363488729093e0a848ff8fcd16321d8c45e882b07fe2e3447c8c3087ff231c22443bf807a0ef62e985ca86f346445b883dd17190d7e3cb8bcb06561e42196c3d91f310c3643f915920ed0b7e394813311f21c4441390730c9a2f1cb118b2a855b0c345de423d847a2dc45c683dd1e4908f61f491911e49083638a86430865031e01e820d047a2f345c78c4106560ab43568967018e190461942ad841a2f345c7832b07b2310401e8c650a92064c4b58cbd1c0a0fac442884d10a2204485083bf2c32196c32f86611662034c401968318220c3c28284b10d96106c30d8ed918ae18741218c5e85271c2c223423d971e00f46358c41244222bc41588f918650836150879b047a0a84106428d855a31aa11ec2a118d62e3c620870b239a3044a4b8c650a8a22a4830905703163812107c549086107e61f5960a83df15242a18c24832305440bbd527000d00f60a88007007a0fecae4403d83de001c0a881770322148435686810db6579495f8fcf03e200f20c8c17707ca0a849d195e5257e171c7d982e703ca064432585bb25ee31d20bbc6b3274605dc29086812cf607f436d8191051a18e415082130102525c2f281832a520f941704177a7461acc1f282a10d1e4afc2e38fb30ce2066c0ce941321fa0df4252802d260a186411e950282a302e4a6880bc8173001cb8280b903de02f40038151067e0fecaf9819b031630fc4d1854902ee1ab43428d271196186c7e7848f0cde27742e28ff7109a0adc438835f0d8a2d0462e41778832318a0a8c0b918d50446015845c817304440f780bd099e001c0fc80b90a421ab40fe8379077a10443a988a920c2542c1fd833f0d0a57cc465818b03363f3c247866f093e27742e18ff70dda0adc1af8292817307bc00380bd07fe0ef42088753116222bc45483fb067e21c442988450c9a57cc0cd905907f630ec61e89870cea4894390820f0736054461c95a32a720b6405c8b2282a3066c82c833f07f605dc9d883910c1e05440f6825b0a4613b2107c9870e6a566c30d8177187107e605e81f90d5a001c08886851f9e127c23541f9971e04440fc88af105631a46208963186504460f780bd0222083c22483ff000e071c1fd833f2be6062c2064297915e22cc41587b7215a071420d8b4a841f07bc00380bd052e0444396841f099e0a841078bb319ae27c4672870b2442152439588af115222448308329065e0cb41fd8f7920ae50ec0c593a711ca127424d8c7f0ef6145c40f8e590a163862107c007054207bc0e390570316083a14bc0bd0d66001c81f85ce852712143859221273222c44548981187a2c8c61c8985180a21c432686a109b619f447296250a96153414b829305be1de430395ef101218942224485971627ac5c0446b98d2310460886ff0a920fec19f87a711c9114e356903e889330ec3cb8b88881b19d43968b810a8a22cc3db8c2507be150c09991c91ed207040e2817308de03a4420420f98820ab471788b30f6e22a483088af0cea15242e1849d09360ab4396841f18be2e3c4d4870b2ab60cbc19687770f7a30cc0998f69038207142c3820e87ff1fa49cc43bd8dfe1c2c5d34379a73227ac3b742ad87be2e3a13ec52322c105deae0930508a605da05ed335017a31ac13e8007017a0ab41bc83bd19290de619c88950316152425e8339112a062c1bc42ad817a001c13e83ff03de10341568c9509321a8c1f3967f278e0c7485894e709b2093430d944b22ee205c1be886f26ca44b466742ad8a920ffc22484990d465aec156884c88930ffc35f83e72cfe4f1c18e90b129ce31bc126861b289645dc8a2837d109a1214b47440d817a30fc05e800704fa5b8465186972b4a555213ec0bd18d630fcb358591184107e69108bb3176a1bfcb1c40bd84fa07e420680bd082f093c208c3df17011036b7087e727310f9e18e86af2d510ef61f3962b077a440a1f3c8bb205637ac6584379992a555434e83bd19390dce42e905c84fb5c14003420d87ae3fda0a2c14503f3) (ReplayFast.packedGroup 6 0x4008823d0bbe085499a815d09b615f422285790b8e100c37c854f016a430c049868f24f612b416285e10576176c35e4011807a057400082fd047a18141b78561038e2a140238351265a031420181f129a602742e3810b0b46553c0808617002e1774046875d0eb607f48b78c7719de377caf0838901921ab40088e23022904061b7932d2ae24fe497b8101024a01dc6ef82652185042e2e3815d0bca41348c784f102021484170809b0eba1faa04ec047007a0574000836f06a203140f894d305fa2a1411e8561038e042c30b80170eba171c3ad95e10276168c2ee954f22de33bc046809d2202116c1c480c90c16004408ac2b702450276677916f013a264c6958115029a13cca39413b82ba17942be857908f6116c37c86112185042e000803d06de011c99683510316057417e8a850ba615840e3808f2ae213c409285510b46169c861857f08b6184412d944501fe02cc25482c50c52111a023c03d02ba000411e81f50c12184a000c03d0002011c0f28445047a180caed4047807a057400093c304824c9499a823d0ac2180c085825700be1f141f581eb27d6576c82684db0af210f42288ddd0df21d7486185cb049a09947e9822b093e441c3388f7111aa4c6c32984e1086e3bac02382f1285a058409d920f222604340e4d1710c5e15ac780413b98c231643ab84bd1cb214d4663410b80024fac01e823d03620574992931909b615f42bc910f1bba1be43ae82b52186279c7ea40c9811a11b468380170c2e2a140e381f10712534c00882b7021613e418b401186fe3204008408d83923ad2000c03d02ba00040468319007a08f4301823d0002023c01e815d011a2a141b78561038e4cb4ab884f1024e486ca1f8719049618a43ad85c91e0d0236171813b0af1000601e815d047a07dc0fa84030092184c21980f52896133c34784ab093e180c02f82fd02522a142cf808d098a0d0414f80c923aa430c27386710466093411582550afa5bfc3498d830592433c46a8f710b0200040798f8918c2316469f8fa913be47e2309c03d05fa347a304c5c7289518162d2926289271c4c24980550e8d180e389874700aa37722fecb8b07b22f222f7c5ef2cda398a2f7c1af037634922f6ce9f1cd606b46a145db8dc61b8423f86a908b5172630b82f91d5638fc7018ecf2952425c021887504e63c7c78d87ad01e251ba2e2cf231c0638fc78d8e750aae459a1f1cdf71e1a3c2c784816d0aae18bc1f145bb8aae53b200bc0171d3d02360fa808d0a0916d63248ee48b570de417c44479d563bcc71f8ca12cb108f601e8447007a0dbc11e459fa22a3a7a2ccc58b1d551646a548616826b544c09a41b3a4ea06cc731458b9c3e161e0dc8f24836f06dc70e456d835e37522b5c0e51b6115a690788752225027675c8de91d6e363c7188993013911f6680847c85c71bd4ac8400380063bdc76e82e31b3d158e33490f888df11a42378f388abf3a140d68d5e8a9b136c284454b863a44d22a2c0ff101503260ae843303ea525c06482908a3f183c7ec42ed85da3122286c6a90a11103620681b92a81142e23b846f1e3114261b795e088e336fc23842c5856a0b143384505805a27dc61b44f18afa013c6a640cf819e139c14f8d5289b71bd42bc44bd9632410c3939608895b013c227825b04251296ac3803c893b1f443fd4475aa26057409a44719c5a17240b48dba85e311d41788f5b08e23cea24dc5f90e3d10c62ab859888031004218447588e611d2207d1770d22080c775840f099905662e782031dd627da09ac13502b1105e20b8ea4890b4d1c686447588da11d47a1446b88d211bc79942f188de11dc79f427f88e6143485b82f084670ae413f8232806f00cc01b8e0c88bb483c0dc8dc688b3023c0d3801b02b34cb46a68159034d114e31a8e5a889306d4223c36f07d110ce0ae843303ed11160ae92c7200910ce0ae84032bf510c66fd8ea2882f37f4737441182e62102206cdc9035e3762118c22b0461101e1a8845b08f63f9c1824401880206bc0dc8dce880339740d98de087ff199c31d43e388e61e2a197ce691bea06ac74e432d9aca06ac6bd42fd82860504960814e85e311cc2cf42b185421a3c71491510ce10a96158934284db09b473a429382fe50ea136d26d1c050906032915c83df1abc928831d03dd05de0bb8bd083df1a04178419189fe176c42b8855205609020a2c72b1fe502f64e68fbc807b051401e8c15017a064461e8713170230940f78caf1bd61604425882b215a106cac8937e83230644396803d028a305424c826d17010826391963682ef31cc65d8b32828b05dc1048293028a1264b5d884d1032102458486a72bea2e2427f84d50886573c5c34145852605dc10480bd007a0a9438982fd17560f5c94984092d76212c428882b214223e4590814517790bf6389929308121c4c2e995f505fa5aec4268871065e16043a1861b1102573c196432f9be2478c196cbc518122ca41ec832b11ad0a96149817704124b341f182a508021dccb5d8caf20c230b442a84ff2d010a9696683e3080e1dcc19784ff065a0a921f1ccaf185d0a961528bbc865f2f1c1528c608527082414996e1171d0bde27f906e85bf1aa44b3429382ee0824b5d884b206e20ac46088f9227a30ca104c209007a2df40bb8c1311f2209c8308e052d46062c9408bba8413)) (q (ReplayFast.packedGroup 6 0x3164595948318a105462e98150853f296c9678a80811b068c04642918d2a56b2119c6970466477c12d427f866e512c6c6838510fa2b6209ad44b026a368420b83ff070a1cc4008426d985e04cc5c5426793fa36349fe923c84cb0f745e3425bac721c24561425587d200f211ed6390e121bfc539423b8e4252b209ad44b026a3682089c1131bc908ce390872915e9041e08385191d5d08c65678585158908be4fe83f1144d086627d8ac0840758e41d08709143907ee37b874683e32b441ef8aaa83db284c0f5c3ef144d05961f88bbc81c3109c3d140738d4a01ca055c6a50155021607080848017059400541d38c0a124a071c32501c507462f18218839f0bbc17f41c98e1e2572005c1d1001506de37a881c836719ec76841ab87e23dea0d4ca59084e2a220d3c17b073106268d189fc82db5bec53840558b4a01520acca4913fa290c40d8a3e829f0fcc4fe414d991632fc658881b15dd04fe16d81ce827701ac032853c826b047c3f141298036019c09e412381fe0a94405411d959e0cd456141159cfa3acc0d68d50821f11cc235410b8abe3af2083c50703a607346c041018f320e4a07dc4c3097657c207cc2f9036615b46f440dd865a361a06cceb31c1606ac73e40c9898a14ca062c0dd027e036a04ec6e30d52194204ccd631d8206b47454047a9ee127c68d81a8807b17bc17d4001807a0264023809d00020264994803d01fa011c082823d0e260dbc06280550b961d743a1815d0af2154412090250afa103c117830505fa06c2062c23d043e011a04ec5a5042a05742be84db0af2013c6fc881c808f027401e809900021f2c0c293f1211205749f989d307660a1c02385df1f2a136c37c904f21b607ac93d875d059645dc7ac829f09e1027601e809900021f2c0c293f127e6274c9e8836f008e0fa41bc85df1f2a1be413690db209d011e04c80010f9617840c294490bbe00f49f8815d013a171c71a82f127a20ecc14385112896099c2e990890ac2071c023920f15aa444c2b48163021a1ec48b887ff0c5e10c47ae4047807a000404c87cb030a42242f094490dc64cd41b78046813b00f400080990f9606141d9828727a20dbca2483e906f20dbc0ae85d30ac2071c2ef84db0afa11642ff93b51e46142c2e2409b8e424dcc39b40998136000404c8189007a03142d285a30b8e4fcc1d9815d00d20274064875d0eb6369c336829f054614244fb892303ed032601e8001013203142d2809b2582171c9f9815d013a185a062c0990136000401e80c50002463404c40c580aa1cfc6ee409da89616e204dc03d06de0de41f480992582166204cc001007a0264145815d09b615f402780c50bca041c23d8081013a171c04d87430d1e1b64a1b87ea813705742be847b020e026c271910f0a6e1a04354854a81370574807809b03f50276000803d013205742be804f018a1794083847b1fae03241b7809c818b00f4000809902ba15f402784db018a03e406c8df9075903662e68099018a03e401e8001051605742be804f09b64fc4844814f1bba0adc157909b0b96036488791dd13b61b5419340c5807a000404c815d0afa136c0648561201e07ec7e3847101f6026c3968df90e8615e42a78ddd057a0c04af085cb293a182c25585a919de443c267916f04fe357c0db8ebc813705742be804f09b64fc4844836f018a100c952814f265a026c342850d1e7a443a07dc001201e3f1c01e815d03f6032408a4099800200f404c81010bca042c02480fb021e171c6628489116a057488284e3112e14dca0d8866821f042c08085e5007a0264064811d03e202540f684f1026a043c1e8411d807a0bf40648448821f012426d857d0af243b42e7854f02b212ec36782b2821704042f2803d000202640858713198a0574807857d0af2153ca4e836f0d1e5782085c101007a0264252815d0bca136c2be857903f643b42e7854f293a130c25d91212bc1040601e810b02020324309410b807a02640648001094a1734389874302ba15f42bc81fb0a9e15446ee83c5034e1a3c2e582032bc208bca4e934681330324000803d27e24fcc0ae836f0afa15e4171810f0bca042c27191dd221e0b5c04a8097013206d41f4875d0b8e1b543f5410b821e00f4000815d0af20b8c9f993f1019207d40fd811d0b9e0dbc99685e502ba185c085875d221e14dc354854c823b171c08ac9c70c2d043e01e815d0af20b8c1b780c9021e347c0f88474821f00f4000815d0af2136c1b782e301924cd404e8ddd0b961d741eb854f0afa07d40fd80c5265a153420182032792043c2d482ec821f1304a4e85fa8203025406240c9807a0324067c08f018b05741b780c4819300f40ae843303ea15f4024944b0d22033a062d32d09e102761f4861680e33ecc038409384620992046c3e90b55011e5c48c6118ca2f1c11d8c2c802f1abc08e933a802310341974001807a0004008801703ca177c2224017800200442ef803d047a00040ae82fd0022005c0238129209a11142bc804f089607ac10982bf0ade1412023c5df0d1e133c10a85d306de05742b0904d09b615e4027844b019e171c93d85e10df2479410994d305760b0414890c304ce0a0c28883e305e2011c0468e1b241e444c08781c8811b023470c8f411d0616ec7ae408da9a618bc2894017807a0bf400b81b0808f05b48984017807a) (q (ReplayFast.packedGroup 6 0x2b4c5618ab1157e49942e9956d10a21ee4425882b0326150c04b41658b8e063c0b28177249621448509265034a146c5dc920d16f506960c7924b10a2428424a828507e2069442483d703663ecc5c24285831e492c81b88c1109620ac2a18b71026642b44c8841b17861c64319888282ef063c2e39265050a0f442e086ed091e12545c894e702ed0a1642890a116fe49e45de41658b8e30449328c330a86063ca99884b10561f8414292cb171e04cc2ad8bcd02ca31a2142cc3324ca1c4c24b83d7179a3cbc5c7416588820f1a06bd12312d22a3203dc00b04b6035c03d822f0016171c4fe8a4b147a2904513869722f21bbc3908025149a03a61eb821e80f7035c2e385d300f62ac45618abf032655b42a1884b10a2499441587b9012f2aac85683d902661c441e384210ab61c8439480e880f7063c2e38097180601ec5dc4097831e12542e08851206e42844608165050a025c5e34285a3362f2442492650bf905960d18495031e17040b2871310a24284932927b07ae21245b881332b2237420b2cbbd02ca069492d8b7e81af29442e38c11050a2b4c6198c69179a150c38195e9109620ac3f0926501ae2e3a142c71315a630cc5e685432bd241849328961171d09fe1f2813484b7002c11ec3e50b8e04d69a0868f05424afca0989bf00ee0a1425b410b831e39e206bd6370266124204cc59101f1025e0c9927280f749cc9254013852a5892005c00b266a002c83a829f007a179400591e309ee01ec0098a0f1412282c5068695012d004e03d8fe122d21db434991e309ee293404c8a1914d229d451c8199002502665248a4b012f19d43109387047901ee3b8916907d6496c5278a4b0cea27fa01ec25b0016179404c807b20ea478c92f80d7098214ac25d84c3098a025cb0f82af007a2c1206bd25f23c6587c8b480d716022b6c5548abb23462cfc33b809e81af454c0838d8d18ce4c741c2838b1a3e204c13f887d09120de409a409984b6179400591e300f60a7c0d185cf098214ac25d85290986131404b82af234600f46308ae315da2ae433a84990326005201ec1ad021600f42f683e90e6248143258098812f454c06b8097290d0abe1818d8c80f7179400591e320ea0a7c0d1925b07d2173c29384c500f606d214fd61f001501eeac881430e2a01ec327894a84b73f840054255908a3dd2129d19323f506b668f8ff50079016e1d6874a80171794129800b035a2a842f285d315321a5c12d85610b9e12ac26085170a56149c2628a7514d209bc02d82551539096e540829f2dc2145c53441ad8bca06b4129c5290b9d06b600585e50b9e145c0cbc44514a1016e75f8f631ac2387c9bf859700b620fa07dca5f2df62982005c5e50ba6002c2e785170a4e131407d8197017231ac7ca91dd081a14fcb3583eb1d7e35843b481ad2c9d065e0d182531d1103ee2f285cf0a52149c29585170016174c22884c504b631ac07d81970632063c98e92071d1103ee262925b075a0bf43a5874701f6347a12dc4f7055e096a07dc33f098a130ca6f93e30bea185c1e280fb07960e447f282ca84b72c1c66e8ccb195633b40c784310026126434c884d16de206413484d5088633aa129c18f03262aea005c5e50ba6173c28b852b0a4e14a4262800b04a6096c00080b904be104212dc1a31a3e096c197841684b7096c12ac25f05f9094e00585e50b9e14a4293852b0a2e174c2288253065e2b3c560826f1585094e262825b04be0bf418c400b8bca173c26285290a4e14ac28b84f70ba6094c5f3800b000202e412f82ff0ea622c442982550316064c31882fb02162f845fd8bfd1fea1a6433a85ed0e621b1a12ac2ff0ea622a483082552a7a308a12acc8d09320d42005cbe703460acc22d82ff04aa1d4c17d8e631a3e0d24454836d263a3fd48308fa11cca091471385ed001616f455e445b8566068c5f3925b08b30fa4738425384a611461b780b884a730cc1298ad288930254492420391a2080a223d6fb23ae1c9c5219235149111165258d45147d03ce52f96e114d9011642286750e121a54a9c89891342566c310826b008a163c07986c6886745a4828928107fa0cfc35894df1126546c21942538e12063c9259037116647cc91096391712094c6284197960a11140cb8ae4888b2bbc6f58ae488673f643a54431a77e492c645441982b613c2208c4110e42106412791d707ba2ef220ccbbb1826353c2068403163d105e8d1824f1581104660f887717910b860e3818f05c210441d0885d2dfa2cb41348bc88823063c170885d2ded03ce079893a838b3294af640e9838a07040748410848f22a432688b110e256fc123440f8806103623a905287c70e840368bc6848f410c89683eb048d0f460c785be8743063c91643898d064e821bfd64113110d462e1853f1f290d0644c88f4865f0b840368c60865b1c84b03430198c227ac57942ff8dfe1c2466442af98c602e417f425b855e01b412d88a90c9a3a1c562406d831e01b217cc2f9159a09940c78fb910922f94b7d8bec85f30be4036818f15890bfe568818f083230fa17cc69700da5bec682818f15650bc63b1908f0e5229ea177c6e72c710bb60c782e383262ac2170c7210dfe3dbca7842c595822b4427e8ace846308c456142bf8d2e4ae471742b3831e39da157cacd031e53c442e9037211e49bc45991f3054b) (ReplayFast.packedGroup 6 0x2b848388afc80f345a403c8ebf011a50bca8c8e892132072c6db40a98152002c2ee802f00f203ec073808d028e2b4a073c079276e045ca1795190262191484c80e681f73afc07d814702164a8c1fc942f09dd042e0a38ebf0346042c744414784660c02085c3e3039a0c0cb6a8a4c81f70b4c07c83b525460fe4958942f1e62387c72784ef07ee1f74a0840f983463a2406ed055056628ea054c0a90015036e2b183068153051c19f802f0e9a173ca4980a901f63afc06d8f25054206e41e992b11c3d036e1eb82c515a502a60a3874d067e00bc03c80f901520a8408583d28153173ca49807901b646ac1f08ff1015205f46388d8c815316dc06e82bb015103e63a685cf00f217741fc92a306ce03e44924147805e01e42ee81a302ce120c0a3416783461d342e780fb031219140c185b701ba02a415d8f24828f102c8db810721325462098c079276e546484c84ec821750bc04640fb942228344f58a0481f3059c8c9916b04d20bea073c99301f629aa06ec5dd29aa16dc9a3848b2729023612982448083090c0698600805f1d34157800b0b4a00440a893350bba173c5288a41088e065a008c2af001616bc2d285dd011a004419f961f0caa00bc3a0873f07563e1ca2792992be601041338fc1035a0aec07c40418c8a0c0a017c5a50b5e195426b961f005e0374528865509ae587c3a6828d00823c9206ec5a50b5e195426b869701ba284c101814f200229b206ec65509ae1d3402080f90c2e4a2ca0693b123f60fac0f882be8083195426b82ff0c8900beb0f831f06050046157800b0b4a1d340d1801107520fa4960802f00c20be2017c2af001600441d492c10e9a0fa439f81a3011a16bc2d28397021600bc7f08771289e0fac02081b51fa20cba008c74d055e002c04685af0b4a0a3c960801100c219d40e78c33179a2b4c52887ed16610046157800b0e9a17742d285ad0b5e02342e781a3051e4b041f4872d0ba60e5c085802f1fc21dc48d083eb083e0044020ca0b142a05b451a40118ee20fac255872d002206d42008fd10992037402080e706a20ffc36b827b0a2a16cc40f8679028e05c46ed813103f10d469ac832f9b1a2b32147c655051d042e3b0810a863f1d343228ebf1c3e161c17fd28b138e4ec2147c00d066e326c17f85f3289e0a3c205833b23c6470a046c2af001616bc2d685a50bba02341fc8f7725464a2c18f82d6811b45a43a681a3011a0ea41f492c105f30be40e7c74d07d2068c19780f906a22902046c1a30e9a45a404681cf07d24b0417cc0f914a1023604682f9148102368b4874d039e4b04197808d06a308bc03d432f8e9a023418141cf8e9a19540e7431f8e7e4ec20e7c00d066e326c17f85f3289e21f40e7416d852a44ea017cbfb005e331c5818a9b16d20f7414a8942821700bc18f810b02d90c7e53e8af307422fb2085c10b134e272c32b865d13662c52181ca9b02da29f217dd6d709d5016e298852f00b50abe15786a90c6e4e5417d42af801616b42d780ef055d0bee3a685ce855f1d3400585a505f6054483a85af0bba1604371831f0c36278c25c82ae85ff0034a27935e839f073c1ca42fb801641d42d785ad0b4a17743a685cf0d06005c07780e38dc61ff4324873b0e82278ca2787c508163e1c49580e285af4a6488442af9482290c5248a51147e0a7e2a18ffc850b1a147e742738e4e593212dc4830403539c89590b083f32d345d094db17c906ce35991e7270a115c959855113b9035e06b88a6834b0664384832b07b61d4400a88a90cc2493a079c3f31639035e81b88c12de502964fb8c7c812f47f4457407b8d2e4002039cfb306c65752005c013266a025c009800b0b8e06940398681190e02942f2852f1f2a057420786f500f5029606b80a501e6321c0d981f914b209bc52941f98476321c24a88a7109a40dc40c88c12c46284c2018a3f0d4613620d9ca2f2dc228aa079cc8714e6297c39080f31f2a103429f81f8814b1c4c0528a4124b608043a140d7990e28ec52e8a7714d6035c54f81b31f2a057420785e50dea153c2be8a1309ee1204a4482950d4e18cc546867b2e1d06ce3818a6b15061c948df8585151a45f486487190836110c3198a9481af1c4c06b4073834a025c0d98a4b0016171c04b8a3d0d2e002c0098097092a19dc8168a431f2a103c37a8a13144e113403942018a8628f45138a431436229c4b487110656212c523955b0c6a29220d9c09714a106960099527001505de5208969148d029616f90c1198a14bc29085b5221d027e9bf8a40812f004c0009265001501ee2be910f0d5214340fa913705ad004e005807b04b641d42e38097147a025c4fe80971482027c52595e9109a19dc8b480131425027e51a8fe122d228ac6448a12812f171c93280971772300c55f8b7b07b20cac8b48b1d07da009204bd2651fc245a404b8aab159a2ac45608aa307b219dc34c809e812f063c0bb85432a66212c428882b0fc21ee48508097034a04cc38883d906561ed4856835b078e156c93f835d253a070421082730e5e249c05290d0834b2e245be8c891611025e5dd80972dc62c320bbcbbd185a304c59086770401025e5dd84fb178d004e34d801280f7002c03d825b012e49944fe8165944e06645288a410a86492c42890a110920f5c24b8fb314361c3419591970e42293204bc5c702ca))))) (q (q (q (ReplayFast.packedGroup 6 0x3bfa107ca4d18ce0f745e441f7956a07da106ca3d149a105452142038a8614020f4c49f03d107f6006833d0df507ee024804f03fa22e409d41e98d2219c20e7c6910ce20a8c6c941bb866a137a0dcc37901c3293c1bc80e106f2286a0dbc3d7043e0cca0b2c51b1821056e3fa87f310e209520acc27704f61b220a9d19d16b20f645658f2715a502366c6931d0119054672f8e71037206ec6e88d21263a4c8c6c6405fa0be017a0a6d09504c6087435a91f10552115472b8e5302b64a3a0a3c803064d0516a1f80551f4d04460008a1281ff11fc28f860f022103ce0f08fc881c7001c05c95c9000103861ed8a26814723bc6ba40858002286a037c19319ce0aac37686f1206e532c330865d0781016e29893d4805f0004528401f914e212c41596d906ae264200ec01f0b4a0074a2a90ec803f169400e874b0076061400f95170dc5007e2d2801d21da1bd42bd805a803b01bc0178013102a191c21d801d0c6e169404280470e261a04302800b06d6218c7e285e12cf603dc370801f221e1abc2ba8385014631b456b80f31e51028e09e8c00810b004c83a8c1100df00bc00988150c8e10ec00e86490c6e41d42d280470e261a04302800b030a218c7e285e1285a59ec07b86e1003e443c3578575070a01bc0428af115ce038457d408584fe068c4cd80dd1a3901be3248647003a011c389860520ea1694005801f005e18dc431967b221e0e1429f925b0d02178437086af030a50b40098815087601bc04283f3164e25a45904085802641d440a86370c8e10ec0178047003a169400587130bc219243028185285a218c2b1967b24b6007c29f86f9221e0e14037808507aa08bc5558ab109a22b0a042c27f034501be13f81a31a3a01bc393960b1582063c0b2406f978a064c0cc8a08808f004c2e7403b803a1694005402f803a191c32486370b4a084c64385e5112e36a200fc5a50df60e042bc401d8b4a072a009c0130c8e192429485c7003e007410990c102a200bc527401da0ea007c00e80130c8e192430d852907121a0c2e3803b04e2179403a85810b4a1cec3a08655008e513c0178017029a1f1402c8aa1150229a414f8a9280b3347c90486168077007c00e80130c8e192431f861b0a520e242ef949324b60a4c02c8081075a06dc0bc852d03f615e4037803b29be06c40ac406f8a525aa403786af28ca00ac7ec40598bbe496c00e80130c7e14a434181030ac601bca1082ca803f007c0338065009e012c2e38217295e41d40a8805911f5007e033804d003e012c00e80130c7e14a434180e3010a0e54a3285a50e760cfc19b8143060a347c05140e38a52004c3a085e48147217c026804b002618fc30d85290712171c1ca832901c5007600e85290bca028c42f804d00360124025801d002618fc30d85290712171c2c085a528c23f2c1ca83eb06520cfc19b957112b6038c0a889c909420f747b98d8d106a244448d8913028a2452071c8fb11d623c447688e911c61c1c0a340a38026171c294801d0c9209c42f285a500ea03fcb5486ab0d5e0e2401780e302a2293a00ec0130c8e192431f8529071203f41f380a321224fdc00e89e501020eb412f829302f214b47ec802b18f651949bf8993182504f63d18f2b0aae3d4200ec5df009e006c00c801d003e012c29480a30ac603f4009863f0b8e496c04293c90e7a2224a5783e90aa63e1a051c0130da2048a042c04b009a14b2014c233149d004e0e7874b0026019c0c2800a8027073cb338325005243b437a8f95042e15ec0094029acce073c2948325044a171c2e98029149e02e410b85e480b323ac48096fb11d100a6b3381cf0a520c943a586830db61abc33685f72d7a08941c485c70956174c39685e51f8a071c0a8815301de118c1068029091a083c264951b282e0e0c64d83872846028c09e80591e5a36cc6ae8f51010904f66ba8d131c8e3a4c72540a39c26342c70b8e931acd0166086941101461ea42b290c51b5a57fc6ab40299a361184266802905760ae409e8ff71426071c10181e91936289c1198f171bfe38f402c8f2084670f6c50d42039936289c1018ccd14663c4a107c20d02a6284c3a58fc5091a13242178233041d08ee0f58203147508ce7e2880521b608cc8108398846708cc5f38a6b151a0b4451d423383d63cc2107ca130e960e6c64d905707d20b3c513823504060dc450e8a252df6287a101c3ef14a1054e026804f02a5073e2d685af0b4a160429486830db61abcb3396bd044a0e242e385d3040603fc7a7820f149e02e407789d7123e24d44dd81cf13d1083e2ef85a50586174c017812902a602e487986448407177cb5e85290712169416185ad0d061b6cb339347040600bc00f804d025210dc01f82b70c2e054e0a988f0840716bc1018c9b0285080e29482250b4a171c2e98a4f0172177c2d685af2cce347c87980ee83f300042e985df0afa001c1df92330171073e26780bb08863edc6d982c31b5901862d280608237046c75041cda216513a0e5c04b223506d68d790e6835b19541bb41838dfe1c8445b417183ca54fa0b6c5430179059e0308432828f1cac36e8880826340dc3c0883b1c0a17642eb84bf20f9042e39490170a923efa07dc499041d039e11d8a830e4a2a7a054c2a306c102366f28d670396374203cc0a91fc200bc005806123c641d4161807915e6) (ReplayFast.packedGroup 6 0x57940d192650002086c32292650002086c03e95e51f5646dc1718e8880fb1afc255800504ae09549328001043600040d1807d1d123afc3228a3125823a9a03ec001019201f40a1805884ab12ac00282550155095e1f584ab000a02ac1f282a1067e0f4c7bb906524f6062c1e1821b0e26242c12b91a91b6e284c05d8a3e84ab0facb7988bb2056074e5208deb147d06ee0d18e2b1cf506be34b8a4501ce036483b8255117a13fc4228a672706298a0d5c1331ba902ae0028a510156499400085c70436054c1f282a12bca0cfc1e98f7729fa2b4c9f180590162068408f91fa82a7086c8ce81a30566397a055c3b714a20d240554121876a03e620582511cf502ae00083b501f1001600280ab14a2048493280008243171c6268a5115a6171c102821b10061afc932812107ca0a849d18fb311fa0b9c32586170132371c2d4921b1ff50486205899b1d6504564f787370e0a287206cc90b0376132a055c0050b8e02ac1f282a12bca0cfc7fb83d307d6086c0c593a3121649947d9934125ca02c499181a1023e47ec12b40ab800a171c401868f022a1c4c055840b04a21e5406c8a1313fa49bc09083d70ebd036610d87130236068c06c40ab800a04544019265043e00041eb8a13144e286c19580aa822b171c9328115000204d65268a271436290439087030855045693288030d1e086c205825112163acc0d181351cfa3f3408a8f15035e38aa08ac1a31cfa0ad408a8e2a826b086c75981a31cfa04d41028e2a826b054c4fe412191761fc45138d911435026e19a809a800b499400283e505423fdc09a4005947a06ac35f868f00024f4400287130e324fc49f994ef1f8a074c13895050242068c23e4271881609443ad86fc83a700049f98fc526464bdc0e9840b020e2afa002c00103561a3c002932303a6102c55f827125ee3f140834271a64603f408381270fc5074e35d952906364fec1384005835600049e880050d76068c0e98d1e84e31aec5a241d3830a3f14a8b80f727f659c2002c001081609440d18004835706ac9328b7a8357304434b81ab07ca0a849d18ff7180628f4606832d157d06ae0d58a3d07b22ee20d5cc110d2e09c41a4868f147a2ee4606800103a62afc0d58c0484e30d2434b8721147a2ee4000832b1efa2afa133d24b0b8212546014257932a2b0a128c99b21ca2b4a120cabf1592263c56142298a86174c390833504de1c0c4e680bd041625cc4bb8340844b24bc5374221a9ea01aa109c563042632da0d9c457044206cc2be4197832e293a110c457044904960c49266800f001c09241fd800e07f20e7c007039d0536003814c8153001c05440a5800e029200bc007002d01e60038078807b001c01e400b800e002a008c0070021084e00390aa82af001c0ab41fb800e084a0fcc00706c903be00380ee83eb001c80841cb800e42120cfc00713c505d6003825682b3001c7074147800e35f209fc0071b5104ee003833c8253001ca16408b800e3652040c007168d01ae00389f680d3001c4fa4067800e0eb2032c00713c9013e00389e0809b001c431404b800e2772024c00713b500b6003802c8037001c04040198dfe19d43a788af108a22c442988710d2a18844c489a10e4654e4acd801902b21b1c0ba848f298221943c782d50452094200cc6950c420a449c586c6800f013c003804909da0a3a003c06700ca001c110804b00360064a89804c800f072c003404d834204a2003c271121e013402588e100ce019409f80010ba65724003404d84fa013402585e12a250136138819f00ce0194034806b0276013448e8cd901150136032804d0096019c09fc2212a25022e02593aa809b067c032806b0a7604ec09f804b09ee09c44708067009a0124034891f1242241c33a869707ba1014045850f120504fe0cf81fa8277012c8f6819f00ca01ac29d88e1048204ec1388001100640fc0a3813f1205012e02585cd00ca01a40cf804b00d614ec0fa81f900ce238466c84f5273a00020fcd0f303e9012e13e85d3052607d40cf88e100ce0194034806b19b207e41e2804b0a6e171c0e580b880972384000800d0ba6013c02584f50bba1d7c13341cb8bba072a149c1f500ce0194ab341f583ea178412081f485071a6421f412991c20064986812884fb243c138c27d00ce0194a2c419f84e2019c0329459033d099e2be80b8833f0a0c2e9827120ea067c3a688e1009e012c14985e30afa02e4133891485270a0c02780491b9a0a3e4c9897885070904138c19f003600640fa827103420a0c42f951307d64a144b8428383ea006400d81a12a2607d41f582710316067c1b9897884fb012402591fa84e341d44d541f58092012c0fa827c83f3019c032801b00320124025806900d606846998cd8833f268c00d8271003207e40cf806500ce085c13ec0490096363448741298252347a0fcc06500ce01a4138806b19b207e4025804903e907e6470806700ca013c02581f9044109c69cf93a300ce0134025806907660cfc1ca420b8416175a133c04f0096097e7b188211ea909567c28762828f0194034806b0da614f40a3853a827f0134024804b1b6e3c0c09f890e81b71abc06d42539b2e134c77442338d460d7a092c125068a067a112d09f20820a0c35995ab256a15dc02f85510b4e09f20d9d09f20820a0c0e581550a4606ca10ecd9d09a6)) (q (ReplayFast.packedGroup 6 0x1b6a00bc5ad0b5e004c00e80470d020b7c00b803f00c630146128c3904e62c8a031c5af0b5a011c340801705be125c38990750bba177c2c08013003a174c01f80ef0ffa59ec37186e1033e1a4c03182d7024e1f0408483c301c6291c51e91951481018e2d78fdb0e5202dc07a93a30142186c1eb871324ca07bc00080851426018c51341ef881607342ce8240816f042468f80b7147e00d438b40ef8b5e16b4077403fa0ea1604009803f038b315c6199195182100fe02384970bba00fc15b87fc804f00840138418838705747ee80008217160c3948fa5021620d432e9092805300a479241658ec22ee46018abf02ca460c3778024838311bc7a284651ea506de7708ef505b6368a020c175008101c69328070834b0bb471541958ec209420c0c00103e105be12a8b36802b177400a41018686009c08f8100827706041b4405d827607f402e806a82c703dc0f38fc882bf01dc843415380162912019c1630066010c2348ffe825f04bc4854141875e312a097d5e3025e2b1c52285cd1fc205040a99265036e305c9df8bc110a242842144153a74617320a0c12f158e063c522412f948a000419b95dd184e0ea4661412d9b6e0f5ca7e412380022dfc3b58ac2824322c445f82ef20ed037669b84ab0d7e03747af40ed9f3e290206ec5331d220052068c061001502fe53483311525029eb6f823c80b31adc81f4035947e110c52440158bc2002a008c49f0d5a0ab2003c00714a200040d182b3002200d402c8be707d2173429480152926029c6e54059806a171c01a8011000e29446198001056602fc02c8ad2817f00040d180130b9a07bc0908152800f001c52840a7986604cc65c80bf173901660c78001043627e41028e5f27c633846f240078002004401a85e70542525c02c832301a2086c05383e527464afc9a082e70c2e27e4406808f2952092c091802d000e1aa408f888b0b5246341ca40d1802200d41509497000208f4053c0a71865016600880350542525c0008c3300b208f4053c28d18d602fc611405980b2408c2e640598002086c2f380a70496009c9a0951102820b0402c40a78002086c01a8c33280617341f293a3056227e490d84c5171e04cc2ea4015a5824fac2f2401198662e3c0538c6501a219cc00a8a5118d6000409983df235a2b4c459818f0f6e07040ff801081a3029c2e6401598ca00d42558c33171e005405386730a862cc463589a914a231a44d2828d0d3604cc313918901a210948b18f6906260c442e991c12a91029e0768034802b00540538b8f186600d42e38f7707ae03465288c4d000204cc7c18ad280734c4ca82803920be090cab1956f1fd2057a053c0a7179900565c780a71866150c01a80d117f62ffc33980dd0d2228ec81c8001026646b48e48015157a3e0c459841b09322fd43db8be10a2e071206eca3b00020372068cb8f1866179c5b380d118d619e4ad28543025a29ac0008133235a0f7c5738f83115e22cc64c882b0f6e156c0e0858103fe002a096c49925463ddc0c583d7002903464018034814f30cc01a80d114a200040c98aaf16060cac1ec80a711523a3403e8b0681a30ed40e381a3033200d406880ed09461162076c07d18c903466198035144a2a6c339807d034a2a82053d0611f4255d40e14035986630442138543006a03440538a3b000242b406e957d104d029e6088427092a150c068870f054203b4426884b206e43a441588b3249202242ae835706ea029c55040ed914e3042053c3e50d1e54ba01ac19501a204b42f5812f104e00d46398a5d0113150c8564035825e209c4078195025a17ac06882390bd200d4195870f092a30cc2a192a1215a26440b78559096203b41ab847711fe1e148629409014e0224aaf412f986603440979061114d04be7d0906118e629742598661038504b612b8661025a41840978c7314ba070e2a195c2825f5b64619412d84ae0a6414d865b01a20cac0ca870f10c21ecc3ef82710be23fbc9248423083a29dc4ea800103260f64578835d06b204bc096827b0eee070c3be425781a2095c2a18c0314ee064c25987f7206e1d9212bc25701a22184138924914ee59e485384b284e31f7c1958c7314ba0f64174425781a23e842598a5d01a23e8425996d914ed06566198c1101a2422c434882f084e150c8568a5081a303445ca416f8a86109c4c8816f0ab1034633d8ba5084e12544a88955114e23748ca96d9109a212c81b861b04ea11dc408882b116612c4950899109ee03b40b787850f8e0344b1286c10d262ecc0ca91f3176d065634086da800b05b49cf8005185905b60028c2d046629049d18195047a309c10d93cf0b96095c5618b2102da5b441f99497079e3aba12bc2a7292e05b66178ac302da304a0cacc33032a00161f2949b24ca0014119823c800b00142e54233800229020b6c18f046503266308a7111ee23cc390858d154a1c0c2a180c902d9095638187050e022e7a0ddd2c127d6002a0d7c18f0ec906460c78e04828b547c43988a6819327341a0820a81570fac1cc407d8b8e001625580ab000a095403e80c903fe29140c88a3e80fb12ac00280ab00fa579412a81bb24f61c4c38c957b035d032612a84ab0156001403e95e5148a1afc0dd81c70192051475891c71ebd032675f84ab1d4e3d8c0648173094e35820ddc22f03750956932800100fa) (ReplayFast.packedGroup 6 0x2f65588ac30a8601bc0228ad30e420f1c9298aaa8143018411e8ac68103212c037c9fd008a2afc56185432cf209fc55840698e324a4a031cac300c62b3c1188ac5008a2afc453919510962b2441588452d39018e0308ac713fa1c4c031858100161d1c0c2925b0185018e7b18061158e011455f89fd0e262b0c5628541002e177c32a8acd01a219dc5698729114e46544258ac9106e3ecc2b382d7087a347c050944b096a276410c4061808a0ef202cc5b1229901461e28f24808b01440228ac300b2018c037806115860114028805900c601bc6f590371166020456896dd00d1020602893a300c501be5638ad300de2b046f58499109640dc41582ab07d60204568815913fa0bf45558711011246c40a440819bd640dc15583eb049e0f5ca74406f95a6150c0378ad123ae1c9c56586b3207d01be569871300de1c9c565814711f901be3cf8acd15a641dc45d902b0b7e062c95f40639586150c0228ac700a212ac4868909159e0474381806315a647dc39080bd041627345688aa5104e22642ac88f52152106c30d916d2285018e5638acf00c601a63f78acc80c73e7c030d53515810166561804500a201845668ac500b22b4c34b95550e52475c0c592bf15a1016603180591581018e5638ac50b0613fc17b8df1128a2b4a030c045158601443f7806080a301441138051159a01145638ac315a6018c0348ad10a86475c85791f70e4e22ec5678acb12da44940ca406995a62b1c2558543159a2ac44fe81a500de16fc0ca90371182423c56582df20be08a45674063958601140288acd00c32b145698ac702165b8421e81bf158101460288ad30d2e01845628ad3034a5552030c05115862b4c030807d15a1018634b8675024240048eb885307d60654393814d15950146561805115a25b7445490610a8644441034051958601145638051159e3e7c1034051958627f4558871309a2499455540458b8e0114569805115822b448f18acb22d21dc4b0f8aa320ea0fac5588acd0cea018c030925b29b62aaa031cad1156224344848acf03120a0a028c0451fc22b4a022cac30b8e2b44384854327322b140318689008a0144560849f0a2e48dc565872729262b34b1c91db115e0fac422889106520dfc56785a50e2a091c034808115560f5433883d7031627f4099829680a3351413780ca808b2b443849399158a150c0228ac1049e35141378503159a20b4567404595622b443848909246e2b2c3938051159a19d4b1c86cd116222bc5558853008a2b3c2d2824680a348dc5658517093e1a2456886ad00a2441c21e81270c36439c436877f0249049ea4886de80c7171c5688ac30e124e645628ac90cf247cc8dc88b1158248dc438849f0a2e2b2c8238063032a1aec0da91990c3e032e5668013159d018e56185c715a22b2433c870923722b049cc8ac5246e2b2c82383eb23da2b0c2e3806315a22b2433c83d71d1a470445888a9158221c4326903f10061a4c35686b315462b345659199208644b416c80ca821f00cc3a5410d8bc2133207dd3fd05ea1a14a0c40e38002545ca90815f0252038c03880e302860004a90815f025206c407ac001241257940d140e38286000410b952102be04a406d95171e2206c478180f729a6041406f800104ee35840188db71f6a3d8c0718f5f19aa11cc4e380f51e61038e0718f2481eb0b7418a40efa58e0e4a072c0011f69038e05183788187000406d80c30e260392061c1430002085ca90815f0252036ca8b80e30b9e0004061871501cb3ed43a340c3800204140af95210002030ca6f824b2475038e000952102be04a40d840db800254840af812901b64f440d840db8002057c1d980db007e5484094951701ca000440680e307920f2ca908435086e131c38a89c5059656543a140e58002537c06d815f0766038c1e283cb2a2e085c08280f72a4204a40728485268e07d4348923b0202114c12540e5800209fc2e7403f80aa1cfc01f40e38002068a06dc00103460004a8b815f2a4204a405140c389ba203421b40b7806645543714093a41e48e40de8f24806f0a84a7082a10146595ca7481e501fa085c0c3816121c64bfc0af93ed079a51b41ca8f7726862564a23808f06fa024c11586110c1a13c46b9803f1e0617e47888db7006e030c7b680e503820e8a051c2a124d60ac42e7407794ba294c07d8a5680c727f40c08f24808f117c9ee8c60807f068c94c8f868067002c00e80330a4200fc08180f709c900fe3568521030a067c01f40338016061400980330b9e1c4c0fc40338016040c10a80f70066007400585e10dc618dc9938e7e8067018c005810301ee178402380db0dc61cf410a801d039a1cb431b841f264e037c83a836b00ee35cc30d85d31ea2028c7958169016e038c077821d006609ac12940ef9df63d2c773826b08e6210a071c69f088622046d6886f03b622f42aa40b79882239c59840778016040c2f086e30e7a085400e81cd0c6e4c9c12f8c1480c7002c08180f70bc2011c06d86e30e7a085400e81cd0e5a18dc20f93270ffa037c03b9075030a0dac00985d300c602dc12f8c8e816f02dc5b2947f19a102de6b9872d1ea2028c795810d02d202dc1d4892309d204f408785a10296159477d826b1dcd02de49b8b28808f002c2f0810301fa011a031c99315bd011e3fe856307520df4b18403f8d0a))) (q (q (ReplayFast.packedGroup 6 0x2040058581038a08f400d408181c6177c040401b83460114176815107ae02d4b6d400f801e006a014c21503f6003e0078028816b212485382668157550c0718179276102760348a4a810306143a3406981ba28f2020c1a305da3a22012d2650082071c03481bb0b8e3ecc1f281a3004a02040e382ed177a06ac5b84081838e28b451d8a29045e035a012cfb300820f5c0408a1b065629441f88025148102067d983e5008201a41eb85c7010230440e3869702c902060208fb307ae02041f880b7203a2dfa040c041031a071c7d983e5034606ec1eb801518662e3c2a1956d0266212c6e7929d105612bc85640418102171c4fe8a3d00d23ecc38c85c7002a03740208a130d3619dc1f283d714a2289c0f58295092a4baa020c0d309da51749dc847f008101a604e806901563ecc1eb85c71496020405a8b9316ee2e8405bd1b52ad902d6040927d178e407460540ab80d202747d983d7002a4dd405580b5143602f450981eb016e1c843828a2714820cac6818d90816f2a4451b8a730e4e080a05acfb301ea000403480bd034a03e204fc17901dd02767d9809d016a0f9404f40b5998e3324055c63f002e043a04fc719013a29445c78c6909a22f3204ec015186629445c78c6500024dd411e8c5f04122f3204dc539035d001e0038c56807301142a183d12c1e40dc460926f211e096404d826f23364a6c60e8c5907d600e204dcbc904d2316a048c385039a3ab4a264071835229ca037d52102be194a033c4ef1d7d014e9328084808f15c42a340358e42150c06396c880673814b4f884a805b0ce449f83d280530e54004c3a5074e006a001d2651f6600a400486810ebe1bdc0018f25005a1bd4396817b27e900b69e88a1b0e421cb41cd85b101b2045470e889906ae193476a837d063a284c0bd80ab2555000e01480030e5a0984005400980520c3c50d87051f661cb41cd803300121a9434e8697005a284a004c0350b8e3ecc390872d001229c452b867b084e01bc30d8047092a09bc8168a65213e29f201ac5c71f661c843968a8714de295434b867701ba4ddc30d8047213e051453c403380520c3c50d8fb30736291401989b514dd00ce382872100661a5c0044033948a26d453840098c4e0022014c02914361c147d9872d0736408c34782c70592289c048829d261a284ca5286a507de00cc04d85c727e602d2019c22514e100a6001872d050e00a47f8815280533ecc14380712792008c986822d0e5a1d849f993f1016a12ac03e9343013a0322001c00300521cb493287ca800700a40c2872d0ec20e6c00180330766512484482872012291c4978a4b002a1b8a019d265005300a49e181851fc61cb41cd8a4f04364ca43e586ff01be03f40828349066e00d41eb9065027638a49239501148e00cc4978a4a806b1bfc46d88df1e062914390872d07363c9496a803513de1cdc39a85930b2a186c13c8139241e0c5a01ac89b0efe499c52040298ec2000c3968a4f006a00a4509818500a6550c1d990892b8a0fec140894f036d014e3b08a4f006a1bfc390839b000600a450992ab117a211439a861b030a07fc8f683fb070627f4a8b8fc5020a014c51f81dd031654fa029d3051492462cacd8a47149619fcaa240298e5a0fe49519547005100d63b080030e420e6c513803514261d9c37f88bd1176211448287351436186c989907b1492462c52340358ec2000c01a8a270dfe0614390839b255622f445d8845120a1cd450d861b074a41ec523892f258a292c524813f2b0900d651381850e421cb41cd830f02064224145805314260c9c35292ab006a22fc45e8a470fae2114962848705ca292430d824d21e1014e0c2872d21120cdc02681032a2e1bfc390839b0806014c45e884529fe29248c58035148d014e91290431496292431c9312805b54145474003830a000c19b8a51005a08bc1d4821524ca00d45268a4f0dfe00ca01ad07b03964812019ca4d03d6284c11783eb0736291c01a950500a600cc524403583d6284c14e83eb063a59fc9a4824d233e2922019c69d0e424de439a843d114221c4303824d209e484401a402d80060fac8f64029830a550c0f18032800700a400182a707d6061401695171f8a550c134810501ee02dc5258309277619ac35d80dd147e28f49098fe7132500b69518fc7067e061410a9059068e078c0f0803300ce0e6412e802d013e10bc20982370b9d027e10a80670b5a027a019c3b321125572001ca1314a200a40a7836f148608541f9833f07d606140658a4f2be6078c7e381e10006019c2d6803326563154b7d81368197284c0a7836f148608540c280cb0766512452682872012291c2e38a3d237e2902065c06707561c4c2e38157147a190c0bb4003876642241408002805300a411d8a128053294401480bd149500a600a8028806b00d45214029944e00a411783eb053a01f451e80dd01a6533c12184ed049a337c524402987d200a205ec0150905028608f81e125590206000804480df4d9c8d24045808a173c031c045157e2b0c0308ac700c60204412806f1592422c30d8cc5159e450c8bf8acd15961a0435480150db501be050806e80e7061406d406f80de418438c868700c601845638045158627f45588543017a2b3c30285a51f1625849b88073155502f60d28ab1008a2afc56180bd20ea45a4566921f1545) (ReplayFast.packedGroup 6 0x442019c51d0065020620180cc805b0f840164025985a00942e98058804b00940778c652df60202012cc3b004a292c5c4813305fa387a012c0ef18ca009462380810a86406c1eb91f718c2169492b8749046a186c8eb90af2d6e1c9c45d926f054903be52591691656587c5e382950ee20fac01289b1010100960228025266a3192012ca4b008a00040408761017203bc60e802504ca093a077ca4b008a1d8405c8081019605d45e38d4f165503b608180f2813f169404f800a819b1dc42e9800101720cdc82981c31f3a413c00280cd04ba01ac7ca40eb8426589a074d0ff0145035607b81e70f9e0352061cf311b6e076c72740058bbe0012020c77100820ff4017400584362d5caed83a906de0012056c23f0159027e039809f0185038604a81a1023e019a06fccd30aa2047c0138c7d0421032e1b780b8805b0a842a3802d047e01aa064c00d12460e0c110402581960092056c5510092073a017c02f148501b68008a40805f02440178a512df62902017c02f22d20244513933513fa00445094055a4b60ea419b80550359014e5268b2d015a011402986750192587c0368c688193014c5e487ed185d02b6596933500025c145e480c918d202b4029405b8f925aea00dc68500b6227400d40d781ae46041ea40cb87c2008a034c0cb00d23c9206dc17123d903667448e4f03aa36da045c4ed16a2022cb6b40d7854e47ba02fc1b300bd02fe111849d07e9000e00180be81a7000c0a040d18006065a065c00303710326001820e807b000c01e40c780060a3205ec003093502e600180b8816f000c84e40b58006303a053c003165d02960018a9c813b000c54040918006293a047c00318b902260018c6a8103000c631407d800630c2038c0eb21ad01a600183e880c7000c2e74061870a045c56c405980061732029c00318cd0106b0f85df266a45a47f0842d0eda19b433291e320ea0104a909531221e0b3407e93ec8083000c013933f241254842e783e9221e51e42a38385067601aa01cc4ed0ae647ea01ac08f078a028a019c5a30896216cb614005800600041f480e11e49000e932800524ca000c01a402ba9be068408f84f0800b00140424025aa7e067405240238056008c02e401f84362492001c003000a2d62008c199113e22a4b1c86e90dd649642df4005803e00140018c49149a0d24000821b23520112002c21f06921c4cac8800306920044000821b008a0c6400183490002086c01281a3241246cc00281330225009600183490002086c32240118006172c0198a3f0e26453c008802500fa292a019c0530006009452884cf148a213481b887111820aac89e8a430066292416f8a4b00fa01a2019c3eb004a2944389872720ee292c24b80550e86186c896824d2cfe4e8c0f64025804a00cc01c8a27065601042048a13052a03a402c885121420ee41f5877080b33f840e940539bd62902020c039004a069402087f7206e4efc0384041806600e401281a50ee20fac513832b01d20eea01cc03306921c4c012811b0002068c022830b0e261dc40488d8d21ee347a019c025003e0d240018c49149a00041768053008900be83a8a4a804b1fbc00f802527463182012c003004a007c0178c49025e059a017c003004a086c022801f06924e8c5268205031e48549f1826d1bc9009600f834900024e8c526401f869200940008003148a0d24012801f0466534483a8001147e3e7c525401f804a007c1b7872d0692000409a8349005e009200fc01f004a0d24000800314861cb402c401f86920094000801e804b1cb4001890b00c20094019804100721c14001916914261a6c031805f2a6a292451387230c420cac92e95930a7e056a038cfe1147d018e0768a3e806700e452180250e5a0104106868d0e4a162409883b1114628fc9c186b7093e291c3388719148200cc15081a4808300e45259075004900e601c8044806b000c82d4025800600940318feb0436010401a800480c700945284041804a2f340128a510082063400180538436068c90a404195a600960228003043646a4012872d069204d201cc003043646a201ac34902660cd46f292c11d75009600180050e421c144da833505120d3401a865d02d5007e0018a44800f3c441c282448007000c2e3800720ea3f8404e401b8a42349c8fa8dcc800f000c0538041266a000e2e380890036499401280530006001c5c58c2f04da314c606801f1bfd001e00387210006001c932803902da048c5de4039800e4994001800100c6014c044801500360094b0380390d261a049b586e10a8a4dfc2ef86168007014c044802524ca006c0b780071436290451e8a47149a150c33d84270e42000c792807103920d2cac0899080e33c9450d816f016a0d5c76684391e1201c43908080816b37dc9f88003087601c47084089a4ca06ea040c34f06ae223c766889b087257e439b405387ca0f5c003926500a628f45dc80010101014e9328007016a150c012805316e22f0c513842700020bb4a9590bf0111014e9328007016a12542a18025003605bc040800100a6291c526832b237e1c84446878d14862524430968b02ba16048bf8a13258e562c5244081834a020205acbbd1482064c0008081816a018a003d265004a001a00dc5c70102006c51e408180362904012801b148e1c4c4b4401ba4ca00042e38713004a)) (q (ReplayFast.packedGroup 6 0x3ac02240179e621dc400380191d120114018801701d500c601a8044803300640228e891c9e075c7984019803203640224019800e4c8c83c81b1000e057c07d8e89000e4c8c6b080870032433483c852512a6016400a8f031e2209dc0188f5f08e601c201aca2707e2415200cc019000e057ca908059008a3d8c0e8800500ca169402780f7006a1cec84680d8806b1eac09040199ec6001c0c3821701ee011406c80030031005e95180d4800f01640058045000e363400b801982fa01a40068047289d005e02c8045000e02340958107002e01e40338090802f01642d28002800f01640058007002e01a402280470489005e02c8015000e01648608002800f001c01a801900d2016400182a12032002c00b951926b200840f987aa806b005402c4019808a091402c800b001a21ea003c2450089000e01a833f00060114b0f801907f2001c021821b1d7e02dc02880531426294405d812d049d014e02f80c500cd014651f8205182d010e01a80032c3e00641fc800700a60f141e183eb0316010c02b804500a241fc17080a680a3014401a80032c3e00641fc800700a60fac0c5805b0085017e02280671f5647ea02dd3e300c6387c03381bd2a8603946b08f1109920d4c9bf8b9680a30064028805280af031c7924043808a284c5288a1b149a49bc45e8845117e20642e9805b147e1c8493788c10f7602ec0ef804303ba05cc93788bb205622fc40c88db012212648eb80f1274e015a02dc7050e421cdc51f88db11be0e7c1ce80f080a7587c02d8a5100b6001c19f82a107a60f5c51f8053049e0292029c72100a5016e003801907f2000c022803500b6017c071817901b1017e01a800300320fe4003805b008a36347d5864480b74c8c21680c51a3d014e048804ba3ae290201ecf252352012a01cc143006d001e150805b00320fe41f5961f0006017c5288007028600dc02983d703060242003c0590032000c02282a100160054003803d29be20348fd8039023e022a003c059001600d496080150032017c50d8003008a0914003817d00c61a449db84ed264657b4a6a85711f0e02f48f4405f80b2005400c83f900060cfc01a80772a86038c0a1807502f21eac03781390d66017c3458395113a03fc276407780b20064001803500164b04033cebf0c8a48242c5405b823a018a025c0d3148900f61e2932301d100660018045006a012c00c821b003e019c9918fab0631006602d801905a60cfc15083d50006011403b803d0366040422481a0807b01dc025833f05420f54001807d285e00f203ec0770006019c02240778096000c01a80aa80b7000c00c804500b60fcc798401f803e011202dc003067e006416980d70096011401a805b124a550c07181550725016eb0f8089006a587c0258c6918821c945c78c33244216142a080968033006402d80a70032012c00182e10089016e0258003008a0b8400182690096011402d8803011e02d404d908e80b7000c134804b2c3e011402d8fc3011e1c9cb03807c8033587c59880190111016e001813c8033000c134961f00960cfc15083d503163dfc1eb8045006a1dd43a988a920c24efc0c88c23135226946348c5f18821aec00c813b01bd012e001833f05420f5440680350096550c02d809502c6174202dc003009600d4aa1833f05420f5402d80ed0142047c0d080831e063c447988db71ac209dc3ec405b81860112025c003008a2494001833f05420f54070804480075b7c150905703163fdc1eb803500020fec1b78003056e012c509934914a202445268a490eea290c04882a11fee0f5c1fd915b071a28f40978130809700d400080e714862944352805b0cb202443ba86e4800700d4000836f01ce0a8482b818b1fee0f5c1fd8085017e093402580cd0006290c04e869b00ed027609f848f14a2016e3528763117640ac9d3400381ce1a4c04e81130222290c0018a6b00b62a52001c763117e22ec438902b0efe000c3ba87510cb24e9a04ec69301ce01de528876311761dfc7038090809702fc12682a120ae066c0c58ff707ae00d400083fb06de0214a7d8263009601dc0518693022a027406d82f114a1036e45f88bb10e21dfc7038002813b30f404e838f1505028e15081f524aa512c0a082cb0d16028a03bc0f905e603740fa80771809012e0cd90070d76012c15e95f0817f0a8482b833f006a0fec1da81c71dda3cc476b80db1e060b6405f40db834e1c6a051c45f01ea3d9201ac3e1005b00b406d803500c342e4a8b817f12b100d61f08037005b00b41f082a12a7e3f7c87f8ff7008a47ec1c2931d12b100b615083e11fbe54fc01a80a31eee3fdc016940d008a01848fd40f1a42e0774b3080f108ce434a0a3c17901c503ae79881d91b6d009607580248037006c0124145a0ea00920a1c6bf2a6101be35f806e80ef1afc03b410f821e009200bc01700490506b188024827f0a1401240138026009200ec01d004904f612d80248277080401240d18d7e034209cc6bf2ac504de1758024826b166c012413386420092098d67f004904be6f78024824f1afca774125a72a0092091d50b00490486a6e8024823b525c012411ba742009208bc6bf261d0456357802482271ab401241118d520092085c6850049040e35f86bc81fb1afc19340f9863a009207ac6bf0c9503ce290802481df1b8c01240cda3da) (q (ReplayFast.packedGroup 5 0x1c17380668013001c00280010436004c0224007800a00b4004400380060062002c00500060022002c0050002005c00383c5001a02540d0811900150036000801e8017000410d8045124a4c8c18c40078436001a002c00b000a000400b8019078a20141f080732761002e00280010012005c1e2800b285e00fc9d8400980020062002c001000a01a402c8017078a027a002c00107c20062000c059266a174c05c815d00020cdc2a385510a9e02a4004857d00160854014807f006611ec23f844f08f2018c0029347015a0032002c059266a174c05c815d0afa000419b85470aa2002c014847b00c6113c23f8033000a153c05482bb019e4d0c07780810205003602c93350ba6032c3488001001a101c9a3923b010203f4092400980b24cd42e980cb017200042a385510012057419b85a30b4e00a400781f7002a461406480af0631005602c93350ba602e400085470aa2057419b85a30052169c007800505820adc11f806b018200540844009801a19549a7800a800b000400d917300120014010801d12150086000833700360ddc00483a706f60a1c9928129009a0094002800900020cdc00d837b06ee0a1c1d391731216092400e9325009a4ca40948127020a024a00ec0990b510016000833700360dec1bb8005003a0264792861704920ae408b845c803b000419b801b06ee00141bd828722e6185c04c82b90216092409b400980020cdc00d83770ba64cd405c801d0b4600240008377000a185c0598062803b4cd42e980b902ba000419b801b06f6009c7ca857d0a9e002c124802300ba4ed403180490d2202c4086401b80b2174c99a80b90caa009c99f800a802700f4008c09100b2004400e802f0006004c08580310056008408980f30236006a015c3f9027900860108031008a284c1f9802b002e062c4e54031803a290c00e802f054200840088031147e04cc091848f14261a94816403186aa0082015c01d0042301481a8a60803b01640108011003a2934390804a804300440a28a50802302440088a430042236452040218022010c01740118122004414e802108122944068830d0d7607a451e402180320dbc008803100b2169402086bb0076005c01585e10042334a020d61f01a10046008836f0062015403440119426024402280410022289a020c043008a284c1f980410121010eb0f8a50806300c45288091149a1c8437f89ce808301ec520403581f2043c09a852c800f068c0034031a66a587c00cc1a3002f001c00c8179263a54840af812903620164003801700822944048803107d64a8c50986a500d900c60d28e88802f006498e801700624c8c0d840319d12) (ReplayFast.packedGroup 1 0x2200040018009000a000400c8f77000e057ca90803700724d0403090b9009e051c01a400780020064150800529d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31233 : (runProg 6 (evenMask 217) (s31233,get4 s31233 0) p31233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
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
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h45 h46 h47 h64 h78 h86 h91 h96 h106 h109 h111 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u49 := (R (R (R (R Z6705 u47 47) u64 64) u111 111) u128 128)
  have u113 := (R (R (R (R Z6706 u47 47) u64 64) u111 111) u128 128)
  have u125 := (R (R (R (R Z6708 u47 47) u64 64) u111 111) u128 128)
  have u110 := (R (R (R (R (R Z7850 u46 46) u47 47) u64 64) u111 111) u128 128)
  have good : Claims4 f s31233 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z759,(R Z4740 u78 78),Z759,Z759⟩,⟨Z1595,(R (R Z5587 u32 32) u96 96),Z1595,Z1595⟩,⟨(R Z2611 u113 113),Z7135,(R Z2611 u113 113),(R Z2611 u113 113)⟩⟩,⟨⟨(R u68 Z174 68),Z3823,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1004 68),(R Z4874 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1857 68),Z5707,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2781 117),(R (R Z7382 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4048 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1175,Z5052,Z1175,Z1175⟩,⟨Z2040,Z6736,Z2040,Z2040⟩,⟨(R u57 Z2948 57),(R (R Z7677 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4433 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1370 91),(R (R Z5343 u32 32) u96 96),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2242,(R (R Z6931 u64 64) u128 128),Z2242,Z2242⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3692,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z810 u78 78) u96 96),(R Z4793 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1723,(R (R Z5606 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2671,(R (R Z7172 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨Z228,Z3862,Z228,Z228⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4903 u78 78),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u117 Z1903 117),Z5747,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2819 53),Z7444,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4118,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1218,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1218,Z1218⟩,⟨Z2064,(R (R Z6776 u47 47) u111 111),Z2064,Z2064⟩,⟨(R u57 Z3000 57),(R (R Z7760 u47 47) u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4463 u32 32) u96 96),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5378 u106 106),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2268,(R (R Z6998 u47 47) u111 111),Z2268,Z2268⟩,Z3390⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3727,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z897 86),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1773,(R (R Z5624 u32 32) u96 96),Z1773,Z1773⟩,⟨Z2704,(R (R Z7262 u47 47) u111 111),Z2704,Z2704⟩⟩,⟨⟨Z309,Z3885,Z309,Z309⟩,⟨(R u86 Z1119 86),(R (R Z4980 u32 32) u96 96),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u110 Z1961 110),(R Z5782 u106 106),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2865,(R (R Z7488 u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4266,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5264,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2086 57),(R (R Z6828 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3098,(R (R Z7807 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R Z675 u46 46),Z4551,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1473 u61 61),(R (R Z5514 u32 32) u96 96),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R Z7050 u47 47) u111 111),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3775,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u91 Z958 91),(R Z4850 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1817,(R (R Z5647 u32 32) u96 96),Z1817,Z1817⟩,⟨(R u53 Z2735 53),Z7305,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1141,Z5008,Z1141,Z1141⟩,⟨Z2009,Z5858,Z2009,Z2009⟩,⟨(R Z2909 u128 128),(R (R Z7602 u47 47) u111 111),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z546,(R Z4381 u106 106),Z546,Z546⟩,⟨Z1319,Z5303,Z1319,Z1319⟩,⟨Z2189,(R (R (R (R Z6882 u47 47) u64 64) u111 111) u128 128),Z2189,Z2189⟩,⟨Z3211,(R (R Z7842 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z732,Z4690,Z732,Z732⟩,⟨(R u86 Z1531 86),Z5541,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u110 Z2495 110),Z7076,(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z771,(R Z4746 u78 78),Z771,Z771⟩,⟨Z1599,(R (R Z5593 u32 32) u96 96),Z1599,Z1599⟩,⟨(R Z2639 u49 49),Z7143,(R Z2639 u49 49),(R Z2639 u49 49)⟩⟩,⟨⟨(R u1 Z181 1),Z3829,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u68 Z1012 68),(R Z4891 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1863 68),(R Z5714 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2785 117),(R (R (R (R Z7396 u47 47) u64 64) u111 111) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z384,(R (R Z4069 u32 32) u96 96),Z384,Z384⟩,⟨Z1179,(R (R Z5195 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2050,Z6742,Z2050,Z2050⟩,⟨(R u57 Z2952 57),(R (R Z7711 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4442 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1378 91),(R (R Z5348 u32 32) u96 96),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2248,Z6937,Z2248,Z2248⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),(R Z4814 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1734,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1734,Z1734⟩,⟨Z2680,Z7191,Z2680,Z2680⟩⟩,⟨⟨Z250,Z3873,Z250,Z250⟩,⟨(R u117 Z1065 117),Z4935,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1919 u109 109),Z5751,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2833 117),Z7451,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z436,Z4206,Z436,Z436⟩,⟨Z1235,(R (R Z5242 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2070,Z6781,Z2070,Z2070⟩,⟨(R u57 Z3011 57),(R (R Z7779 u47 47) u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4467 u32 32) u96 96),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u91 Z1424 91),Z5389,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2276,Z7014,Z2276,Z2276⟩,Z3424⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3735,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z908 86),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1789,(R (R Z5635 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2710,(R (R Z7277 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨Z316,(R (R Z3923 u32 32) u96 96),Z316,Z316⟩,⟨(R u86 Z1124 86),(R (R Z4985 u32 32) u96 96),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u110 Z1968 110),(R Z5787 u106 106),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R Z2881 u64 64),(R (R Z7511 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z515,Z4290,Z515,Z515⟩,⟨Z1288,(R Z5268 u106 106),Z1288,Z1288⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6846,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R Z3102 u123 123),(R (R Z7817 u64 64) u128 128),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨Z706,(R Z4574 u106 106),Z706,Z706⟩,⟨Z1479,(R (R Z5518 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u110 (R (R Z2395 u106 106) u109 109) 110),Z7057,(R u110 (R (R Z2395 u106 106) u109 109) 110),(R u110 (R (R Z2395 u106 106) u109 109) 110)⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3782,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z973 4),(R Z4857 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1827 4),(R (R Z5651 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2741 117),Z7343,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4012 u78 78) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1155,(R Z5014 u106 106),Z1155,Z1155⟩,⟨Z2022,Z5867,Z2022,Z2022⟩,⟨(R u57 Z2917 57),(R (R Z7620 u47 47) u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4405,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1328,Z5309,Z1328,Z1328⟩,⟨(R Z2212 u47 47),(R (R Z6900 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨Z737,Z4704,Z737,Z737⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5550 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2573,(R (R Z7081 u64 64) u128 128),Z2573,Z2573⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z784 u32 32),(R Z4750 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u65 Z1692 65),(R (R Z5597 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,(R (R Z7151 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z207 65),Z3837,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1023,(R Z4895 u78 78),Z1023,Z1023⟩,⟨(R u53 Z1874 53),Z5721,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7412,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u1 Z395 1),Z4080,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1189,(R Z5225 u106 106),Z1189,Z1189⟩,⟨Z2054,Z6749,Z2054,Z2054⟩,⟨(R u57 Z2956 57),(R (R (R (R Z7731 u47 47) u64 64) u111 111) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u45 Z606 45),(R (R Z4450 u32 32) u96 96),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5353 u106 106),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2258,(R (R Z6958 u64 64) u128 128),Z2258,Z2258⟩,Z3372⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3715,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z849 65),(R Z4819 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1744,Z1744⟩,⟨Z2692,(R (R Z7201 u64 64) u128 128),Z2692,Z2692⟩⟩,⟨⟨(R u86 Z264 86),Z3877,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u86 Z1105 86),(R (R Z4966 u32 32) u96 96),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z1945 u46 46),(R Z5759 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2843 117),Z7459,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z453,Z4242,Z453,Z453⟩,⟨(R u57 Z1253 57),(R (R Z5246 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2076,(R (R Z6790 u47 47) u111 111),Z2076,Z2076⟩,⟨Z3072,(R (R (R (R Z7795 u47 47) u64 64) u111 111) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z657,Z4494,Z657,Z657⟩,⟨Z1436,Z5413,Z1436,Z1436⟩,⟨(R Z2289 u106 106),(R (R Z7026 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3430⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3741,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z938 u27 27),(R (R (R Z4837 u32 32) u78 78) u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1802,(R (R Z5639 u32 32) u96 96),Z1802,Z1802⟩,⟨Z2716,(R (R Z7292 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨Z323,(R Z3982 u78 78),Z323,Z323⟩,⟨(R u86 Z1128 86),(R (R Z4989 u32 32) u96 96),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1978,Z5810,Z1978,Z1978⟩,⟨Z2892,(R (R Z7536 u47 47) u111 111),Z2892,Z2892⟩⟩,⟨⟨(R u91 Z525 91),Z4309,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1299,(R Z5275 u106 106),Z1299,Z1299⟩,⟨(R u121 Z2125 121),(R (R Z6855 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7824 u47 47) u111 111),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z711,(R Z4585 u106 106),Z711,Z711⟩,⟨(R Z1495 u125 125),(R Z5522 u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u110 (R (R Z2400 u78 78) u106 106) 110),(R (R Z7065 u47 47) u111 111),(R u110 (R (R Z2400 u78 78) u106 106) 110),(R u110 (R (R Z2400 u78 78) u106 106) 110)⟩,Z3503⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3789,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z982 4),(R (R Z4864 u78 78) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1834 4),(R Z5670 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z7359 u47 47) u111 111),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4032 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1161,(R Z5020 u106 106),Z1161,Z1161⟩,⟨(R Z2027 u111 111),Z6717,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2928 57),(R (R Z7642 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4424 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1333,(R (R Z5327 u32 32) u96 96),Z1333,Z1333⟩,⟨Z2219,Z6908,Z2219,Z2219⟩,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z745,Z4719,Z745,Z745⟩,⟨Z1569,Z5557,Z1569,Z1569⟩,⟨(R Z2585 u49 49),(R (R Z7106 u64 64) u128 128),(R Z2585 u49 49),(R Z2585 u49 49)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z806 u78 78),(R Z4782 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1706 u113 113),(R (R Z5602 u32 32) u96 96),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R (R Z2665 u113 113) u123 123),(R (R Z7162 u64 64) u128 128),(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩⟩,⟨⟨(R u65 Z214 65),Z3858,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u53 Z1041 53),(R Z4899 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z5737,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u53 Z2809 53),Z7428,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4098,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u86 Z1209 86),Z5233,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2059,Z6767,Z2059,Z2059⟩,⟨(R u121 Z2977 121),Z7746,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u45 Z615 45),(R (R Z4457 u32 32) u96 96),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5364,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2264,(R (R Z6970 u64 64) u128 128),Z2264,Z2264⟩,Z3382⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3721,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z879,(R Z4824 u78 78),Z879,Z879⟩,⟨(R Z1763 u106 106),(R (R Z5620 u32 32) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2698,(R (R Z7237 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨Z291,Z3881,Z291,Z291⟩,⟨(R u86 Z1114 86),Z4976,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z1950 u46 46),(R Z5773 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2847 117),(R (R Z7478 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z466,Z4252,Z466,Z466⟩,⟨(R u121 Z1268 121),Z5257,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2080,(R (R Z6805 u64 64) u128 128),Z2080,Z2080⟩,⟨(R Z3078 u64 64),(R (R Z7802 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z664,Z4530,Z664,Z664⟩,⟨(R Z1469 u61 61),(R (R Z5509 u32 32) u96 96),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2293,(R (R Z7036 u64 64) u128 128),Z2293,Z2293⟩,Z3458⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3760,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z950,(R Z4846 u78 78),Z950,Z950⟩,⟨Z1813,(R (R Z5643 u32 32) u96 96),Z1813,Z1813⟩,⟨(R u53 Z2724 53),Z7297,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z330,(R Z3994 u78 78),Z330,Z330⟩,⟨Z1134,Z4995,Z1134,Z1134⟩,⟨(R Z2001 u47 47),Z5814,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2904,Z7567,Z2904,Z2904⟩⟩,⟨⟨Z532,(R (R Z4370 u32 32) u96 96),Z532,Z532⟩,⟨Z1310,Z5283,Z1310,Z1310⟩,⟨(R Z2157 u46 46),(R (R Z6868 u64 64) u128 128),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R Z7834 u47 47) u111 111),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z719,Z4619,Z719,Z719⟩,⟨Z1506,Z5533,Z1506,Z1506⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7071,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3803,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z989 4),(R Z4870 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1848 68),Z5699,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2758 53),Z7364,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4038 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1165,Z5044,Z1165,Z1165⟩,⟨Z2032,(R (R Z6730 u64 64) u128 128),Z2032,Z2032⟩,⟨(R u121 Z2944 121),(R (R Z7666 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4428 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1338,Z5339,Z1338,Z1338⟩,⟨(R (R Z2238 u111 111) u123 123),Z6917,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,Z3319⟩,⟨⟨(R Z755 u111 111),Z4731,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u91 Z1590 91),Z5582,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2606,Z7128,Z2606,Z2606⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z760,(R (R Z4741 u78 78) u106 106),Z760,Z760⟩,⟨(R u91 Z1596 91),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2623,(R (R Z7136 u64 64) u128 128),Z2623,Z2623⟩⟩,⟨⟨Z175,Z3826,Z175,Z175⟩,⟨(R u68 Z1006 68),(R Z4875 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1859 68),(R Z5708 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2782 117),(R (R Z7387 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4056,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1176,Z5053,Z1176,Z1176⟩,⟨Z2042,Z6738,Z2042,Z2042⟩,⟨(R u57 Z2949 57),(R (R (R (R Z7686 u47 47) u64 64) u111 111) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4434 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1372 91),(R (R Z5345 u32 32) u96 96),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2243,Z6932,Z2243,Z2243⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3694,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R Z4795 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,(R (R Z5607 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2673,Z7173,Z2673,Z2673⟩⟩,⟨⟨Z237,Z3863,Z237,Z237⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4924 u32 32) u96 96),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u117 Z1907 117),Z5748,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2820 53),Z7447,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4120,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u86 Z1221 86),(R (R Z5238 u32 32) u96 96),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2065,Z6777,Z2065,Z2065⟩,⟨(R u57 Z3001 57),(R (R Z7762 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4464 u32 32) u96 96),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5379 u106 106),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2273,(R (R Z7006 u47 47) u111 111),Z2273,Z2273⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3729,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z899,(R (R (R Z4829 u32 32) u78 78) u96 96),Z899,Z899⟩,⟨Z1782,(R (R Z5632 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2706,(R (R Z7264 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨Z310,Z3886,Z310,Z310⟩,⟨(R u86 Z1120 86),(R (R (R Z4981 u32 32) u96 96) u106 106),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u110 Z1964 110),(R Z5783 u106 106),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨Z2871,(R (R Z7500 u64 64) u128 128),Z2871,Z2871⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4270,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5265,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 (R u45 Z2089 45) 57),(R (R Z6838 u64 64) u128 128),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R (R Z3099 u123 123) u128 128),Z7810,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4554 u106 106),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1474,(R (R Z5515 u32 32) u96 96),Z1474,Z1474⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R Z7052 u64 64) u128 128),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3776,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u91 Z961 91),(R Z4853 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1818,(R (R Z5648 u32 32) u96 96),Z1818,Z1818⟩,⟨(R (R u53 (R Z2736 u49 49) 53) u61 61),(R (R Z7306 u64 64) u128 128),(R (R u53 (R Z2736 u49 49) 53) u61 61),(R (R u53 (R Z2736 u49 49) 53) u61 61)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4008 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1146,Z5009,Z1146,Z1146⟩,⟨Z2010,Z5859,Z2010,Z2010⟩,⟨(R Z2910 u128 128),(R (R Z7604 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4382 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1325,Z5304,Z1325,Z1325⟩,⟨Z2191,(R (R Z6883 u64 64) u128 128),Z2191,Z2191⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R (R Z7847 u47 47) u64 64) u111 111) u128 128),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z733,Z4692,Z733,Z733⟩,⟨Z1533,(R Z5542 u106 106),Z1533,Z1533⟩,⟨Z2498,Z7077,Z2498,Z2498⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z779 u32 32),(R Z4747 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1603 u96 96),(R (R Z5594 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2645,(R (R Z7144 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z186 1),Z3830,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1013 68),(R Z4892 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1864 68),(R Z5715 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7397 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z387,(R (R Z4070 u32 32) u96 96),Z387,Z387⟩,⟨Z1180,Z5207,Z1180,Z1180⟩,⟨Z2051,(R (R Z6745 u47 47) u111 111),Z2051,Z2051⟩,⟨(R u57 Z2953 57),(R (R Z7722 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z599,(R (R Z4444 u32 32) u96 96),Z599,Z599⟩,⟨(R u91 Z1379 91),(R (R Z5349 u32 32) u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2252,Z6940,Z2252,Z2252⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3710,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),(R Z4815 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1735,Z1735⟩,⟨Z2681,Z7193,Z2681,Z2681⟩⟩,⟨⟨(R Z251 u22 22),Z3874,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u117 Z1067 117),(R (R Z4939 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,Z5752,Z1924,Z1924⟩,⟨(R u117 Z2834 117),(R (R Z7452 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z440,(R Z4214 u106 106),Z440,Z440⟩,⟨(R u57 Z1242 57),(R (R Z5243 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2071,Z6783,Z2071,Z2071⟩,⟨(R u57 Z3013 57),(R (R Z7784 u47 47) u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z653,(R (R Z4468 u32 32) u96 96),Z653,Z653⟩,⟨(R u91 Z1429 91),Z5405,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2278,(R (R Z7015 u64 64) u128 128),Z2278,Z2278⟩,Z3425⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3737,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z914,(R (R (R Z4834 u32 32) u78 78) u96 96),Z914,Z914⟩,⟨Z1796,(R (R Z5636 u32 32) u96 96),Z1796,Z1796⟩,⟨Z2713,(R (R Z7280 u47 47) u111 111),Z2713,Z2713⟩⟩,⟨⟨Z317,(R Z3974 u78 78),Z317,Z317⟩,⟨(R u86 Z1125 86),(R (R Z4986 u32 32) u96 96),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u110 Z1970 110),(R Z5788 u106 106),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨Z2882,Z7520,Z2882,Z2882⟩⟩,⟨⟨(R Z517 u27 27),Z4294,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1289,(R Z5270 u106 106),Z1289,Z1289⟩,⟨(R u57 (R u45 Z2100 45) 57),(R (R Z6847 u64 64) u128 128),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R (R Z3103 u123 123) u128 128),(R (R Z7820 u47 47) u111 111),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨Z707,(R Z4578 u106 106),Z707,Z707⟩,⟨Z1481,(R (R Z5519 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u110 (R (R (R Z2396 u78 78) u106 106) u109 109) 110),Z7058,(R u110 (R (R (R Z2396 u78 78) u106 106) u109 109) 110),(R u110 (R (R (R Z2396 u78 78) u106 106) u109 109) 110)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3784,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z976 4),(R Z4858 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1828 4),(R (R Z5652 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),(R (R Z7352 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4016 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1157,(R Z5016 u106 106),Z1157,Z1157⟩,⟨(R Z2024 u111 111),Z5868,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2918 57),(R (R Z7622 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4418,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1330,Z5310,Z1330,Z1330⟩,⟨Z2213,Z6901,Z2213,Z2213⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨Z739,Z4706,Z739,Z739⟩,⟨Z1553,Z5553,Z1553,Z1553⟩,⟨Z2576,Z7086,Z2576,Z2576⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z791,(R (R (R Z4771 u32 32) u78 78) u96 96),Z791,Z791⟩,⟨(R u65 Z1694 65),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2660 u113 113) u123 123),(R (R Z7155 u47 47) u111 111),(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩⟩,⟨⟨(R u65 Z208 65),Z3839,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u53 Z1036 53),(R Z4896 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1877 53),Z5722,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2806,(R (R Z7422 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z398 1),(R Z4084 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1192,Z5226,Z1192,Z1192⟩,⟨Z2055,(R (R Z6761 u47 47) u111 111),Z2055,Z2055⟩,⟨(R u121 Z2973 121),(R (R Z7738 u47 47) u111 111),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u45 Z609 45),(R (R Z4451 u32 32) u96 96),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5359,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2259,Z6964,Z2259,Z2259⟩,Z3373⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3716,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z859 u113 113),(R Z4820 u78 78),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1750,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1750,Z1750⟩,⟨Z2693,(R (R Z7214 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨(R u86 Z270 86),Z3878,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u86 Z1107 86),(R Z4969 u106 106),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z1946 u46 46),(R Z5760 u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2844 117),(R (R Z7460 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z459,Z4243,Z459,Z459⟩,⟨(R u57 Z1254 57),(R Z5248 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2077,Z6791,Z2077,Z2077⟩,⟨(R Z3073 u64 64),Z7797,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z658,Z4502,Z658,Z658⟩,⟨(R Z1446 u96 96),Z5414,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2290 u106 106),(R (R Z7028 u47 47) u111 111),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3451⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3756,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z941 u27 27),(R Z4838 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1803,(R (R Z5640 u32 32) u96 96),Z1803,Z1803⟩,⟨Z2717,Z7293,Z2717,Z2717⟩⟩,⟨⟨Z327,(R Z3984 u78 78),Z327,Z327⟩,⟨Z1129,(R (R Z4990 u32 32) u96 96),Z1129,Z1129⟩,⟨Z1984,Z5811,Z1984,Z1984⟩,⟨Z2895,(R (R Z7556 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨Z526,Z4310,Z526,Z526⟩,⟨Z1300,(R Z5276 u106 106),Z1300,Z1300⟩,⟨(R (R Z2131 u106 106) u109 109),Z6861,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7826 u64 64) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z713,(R Z4586 u106 106),Z713,Z713⟩,⟨(R Z1498 u125 125),Z5523,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2454,Z7066,Z2454,Z2454⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3791,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u4 Z984 4),(R (R Z4865 u78 78) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1836 4),(R Z5671 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2754 53),Z7360,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4033 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1162,Z5025,Z1162,Z1162⟩,⟨(R Z2028 u111 111),Z6719,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R (R u57 (R Z2929 u49 49) 57) u61 61),(R (R Z7651 u64 64) u128 128),(R (R u57 (R Z2929 u49 49) 57) u61 61),(R (R u57 (R Z2929 u49 49) 57) u61 61)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4425 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1335,Z5328,Z1335,Z1335⟩,⟨Z2224,Z6910,Z2224,Z2224⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨Z748,Z4725,Z748,Z748⟩,⟨Z1573,Z5558,Z1573,Z1573⟩,⟨Z2599,(R (R Z7117 u64 64) u128 128),Z2599,Z2599⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z807 u78 78) u96 96),(R (R (R Z4786 u32 32) u78 78) u96 96),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1712,(R (R Z5603 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2666,(R (R Z7164 u47 47) u111 111),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z218 65),Z3859,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u53 Z1043 53),(R Z4900 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z5744,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u53 Z2810 53),(R (R Z7433 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4104,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u86 Z1211 86),Z5234,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2060,Z6769,Z2060,Z2060⟩,⟨(R u121 Z2979 121),(R (R Z7747 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z637,(R (R Z4458 u32 32) u96 96),Z637,Z637⟩,⟨Z1394,Z5369,Z1394,Z1394⟩,⟨Z2265,Z6976,Z2265,Z2265⟩,Z3384⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3722,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z885 u22 22),(R Z4825 u78 78),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1764 u106 106),(R (R Z5621 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2700,(R (R Z7247 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨Z301,Z3882,Z301,Z301⟩,⟨(R u86 Z1116 86),Z4977,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u110 Z1952 110),(R Z5776 u106 106),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u117 Z2848 117),(R (R Z7480 u47 47) u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4257,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1270 121),(R Z5258 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2081,Z6821,Z2081,Z2081⟩,⟨Z3092,Z7803,Z3092,Z3092⟩⟩,⟨⟨Z666,Z4548,Z666,Z666⟩,⟨(R Z1470 u61 61),(R (R Z5510 u32 32) u96 96),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2294 u106 106),Z7038,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3465⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3761,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u91 Z952 91),(R Z4847 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1814,(R (R Z5644 u32 32) u96 96),Z1814,Z1814⟩,⟨(R u53 Z2725 53),Z7298,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z332,(R (R (R Z3997 u32 32) u78 78) u96 96),Z332,Z332⟩,⟨Z1135,Z5000,Z1135,Z1135⟩,⟨(R Z2003 u47 47),Z5815,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2906 u128 128),Z7576,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4372 u32 32) u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1311,Z5284,Z1311,Z1311⟩,⟨(R Z2159 u46 46),(R (R Z6873 u64 64) u128 128),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u110 Z3203 110),Z7835,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z722,Z4674,Z722,Z722⟩,⟨Z1507,Z5538,Z1507,Z1507⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7072,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3806,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u4 Z990 4),(R Z4871 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1851 68),Z5701,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2759 53),(R (R Z7367 u47 47) u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4044 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1167,Z5046,Z1167,Z1167⟩,⟨Z2033,Z6732,Z2033,Z2033⟩,⟨(R (R (R u121 (R Z2945 u113 113) 121) u123 123) u125 125),(R (R Z7670 u47 47) u111 111),(R (R (R u121 (R Z2945 u113 113) 121) u123 123) u125 125),(R (R (R u121 (R Z2945 u113 113) 121) u123 123) u125 125)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1339,(R (R Z5340 u32 32) u96 96),Z1339,Z1339⟩,⟨(R Z2239 u123 123),Z6922,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3321⟩,⟨⟨(R Z756 u111 111),(R Z4734 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u91 Z1591 91),Z5583,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2607 u113 113),Z7131,(R Z2607 u113 113),(R Z2607 u113 113)⟩,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z762,(R Z4742 u78 78),Z762,Z762⟩,⟨(R u91 Z1597 91),(R (R Z5589 u32 32) u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2634 u49 49),Z7137,(R Z2634 u49 49),(R Z2634 u49 49)⟩⟩,⟨⟨(R u1 Z176 1),Z3827,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1008 68),(R Z4889 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1860 68),(R Z5710 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7391 u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4066,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1177,Z5054,Z1177,Z1177⟩,⟨Z2044,Z6739,Z2044,Z2044⟩,⟨(R u57 Z2950 57),(R (R Z7687 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4435 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1373 91),(R (R Z5346 u32 32) u96 96),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2245,Z6934,Z2245,Z2245⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R Z4798 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1726,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1726,Z1726⟩,⟨Z2674,Z7179,Z2674,Z2674⟩⟩,⟨⟨Z243,Z3866,Z243,Z243⟩,⟨(R u117 Z1062 117),(R Z4927 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1909 117),Z5749,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2821 53),Z7448,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4202 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u86 Z1224 86),(R (R Z5240 u32 32) u96 96),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2066,(R (R Z6778 u64 64) u128 128),Z2066,Z2066⟩,⟨(R u57 Z3002 57),(R (R (R (R Z7767 u47 47) u64 64) u111 111) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4465 u32 32) u96 96),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u91 Z1422 91),(R Z5381 u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2274,(R (R Z7008 u64 64) u128 128),Z2274,Z2274⟩,Z3415⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3732,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z901 86),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1787,(R (R Z5633 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2707,(R (R Z7271 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨Z311,Z3911,Z311,Z311⟩,⟨(R u86 Z1122 86),(R (R Z4982 u32 32) u96 96),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u110 Z1965 110),(R Z5784 u106 106),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2878,Z7501,Z2878,Z2878⟩⟩,⟨⟨Z493,(R Z4273 u106 106),Z493,Z493⟩,⟨(R u121 Z1279 121),Z5266,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2091 57),Z6839,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3100 u123 123) u128 128),(R (R Z7811 u64 64) u128 128),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4566 u106 106),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1476,(R (R Z5516 u32 32) u96 96),Z1476,Z1476⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),Z7053,(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3778,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z966,(R Z4855 u78 78),Z966,Z966⟩,⟨(R u4 Z1822 4),(R (R Z5649 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),(R (R Z7319 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4009 u78 78) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1151,Z5010,Z1151,Z1151⟩,⟨Z2013,Z5865,Z2013,Z2013⟩,⟨(R Z2911 u128 128),Z7610,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),Z4394,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1326,Z5306,Z1326,Z1326⟩,⟨Z2198,Z6891,Z2198,Z2198⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R (R Z7852 u47 47) u64 64) u111 111) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z734,Z4694,Z734,Z734⟩,⟨(R u86 Z1535 86),(R Z5547 u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R Z2505 u111 111) u128 128),(R (R Z7079 u47 47) u111 111),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z780,(R Z4748 u78 78),Z780,Z780⟩,⟨(R u1 Z1663 1),(R (R Z5595 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2646,(R (R Z7149 u47 47) u111 111),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z202 65),Z3833,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1015 68),(R Z4893 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1865,(R Z5716 u106 106),Z1865,Z1865⟩,⟨(R u117 Z2787 117),Z7402,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4071 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1181,(R (R Z5222 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2052,Z6746,Z2052,Z2052⟩,⟨(R u57 Z2954 57),(R (R Z7726 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z602,(R (R Z4445 u32 32) u96 96),Z602,Z602⟩,⟨(R u91 Z1381 91),(R (R Z5350 u32 32) u96 96),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2254,(R (R Z6943 u47 47) u111 111),Z2254,Z2254⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3712,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z843 65),(R (R Z4816 u78 78) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1736,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1736,Z1736⟩,⟨Z2684,Z7197,Z2684,Z2684⟩⟩,⟨⟨(R Z254 u22 22),Z3875,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u117 Z1069 117),Z4945,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1928,(R Z5757 u106 106),Z1928,Z1928⟩,⟨(R u117 Z2835 117),Z7453,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z446,Z4230,Z446,Z446⟩,⟨(R u57 Z1244 57),(R (R Z5244 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2072,Z6784,Z2072,Z2072⟩,⟨Z3052,(R (R Z7788 u47 47) u111 111),Z3052,Z3052⟩⟩,⟨⟨Z654,(R Z4474 u106 106),Z654,Z654⟩,⟨(R u91 Z1430 91),Z5407,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2285,(R (R Z7019 u47 47) u111 111),Z2285,Z2285⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3738,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z917,(R (R (R Z4835 u32 32) u78 78) u96 96),Z917,Z917⟩,⟨Z1797,(R (R Z5637 u32 32) u96 96),Z1797,Z1797⟩,⟨Z2714,(R (R Z7282 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨Z321,(R Z3975 u78 78),Z321,Z321⟩,⟨(R u86 Z1126 86),(R (R Z4987 u32 32) u96 96),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1973,Z5808,Z1973,Z1973⟩,⟨(R Z2883 u64 64),(R (R Z7521 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z518 u27 27),Z4298,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1291,(R Z5273 u106 106),Z1291,Z1291⟩,⟨(R u57 (R u45 Z2102 45) 57),Z6848,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨Z3158,Z7821,Z3158,Z3158⟩⟩,⟨⟨Z708,(R Z4581 u106 106),Z708,Z708⟩,⟨Z1485,(R (R Z5520 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u110 (R (R (R Z2397 u78 78) u106 106) u109 109) 110),Z7060,(R u110 (R (R (R Z2397 u78 78) u106 106) u109 109) 110),(R u110 (R (R (R Z2397 u78 78) u106 106) u109 109) 110)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3786,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z978 4),(R (R Z4859 u78 78) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1831 4),(R Z5653 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),Z7356,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4028 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1158,(R Z5018 u106 106),Z1158,Z1158⟩,⟨(R Z2025 u111 111),Z5871,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2921 57),(R (R (R (R Z7631 u47 47) u64 64) u111 111) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4421 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1331,Z5311,Z1331,Z1331⟩,⟨(R Z2215 u47 47),Z6902,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z742,Z4707,Z742,Z742⟩,⟨Z1567,Z5555,Z1567,Z1567⟩,⟨(R Z2581 u49 49),Z7087,(R Z2581 u49 49),(R Z2581 u49 49)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3679,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z793,(R Z4780 u78 78),Z793,Z793⟩,⟨(R u65 Z1698 65),(R (R Z5599 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2661 u113 113) u123 123),(R (R Z7157 u64 64) u128 128),(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩⟩,⟨⟨(R u65 Z212 65),Z3840,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u53 Z1038 53),(R Z4897 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5723,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u53 Z2807 53),Z7426,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z401 1),Z4088,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5231,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2056,(R (R Z6763 u64 64) u128 128),Z2056,Z2056⟩,⟨(R u121 Z2974 121),(R (R Z7740 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u45 Z612 45),(R (R Z4453 u32 32) u96 96),(R u45 Z612 45),(R u45 Z612 45)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5362,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2261,Z6965,Z2261,Z2261⟩,Z3375⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3718,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z864,(R Z4822 u78 78),Z864,Z864⟩,⟨(R Z1760 u106 106),(R (R Z5618 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2694,Z7216,Z2694,Z2694⟩⟩,⟨⟨(R Z276 u78 78),Z3879,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u86 Z1110 86),Z4972,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z1948 u46 46),(R Z5770 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2845 117),(R (R Z7467 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z461,Z4248,Z461,Z461⟩,⟨(R Z1256 u27 27),Z5249,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2078,(R (R Z6792 u64 64) u128 128),Z2078,Z2078⟩,⟨(R Z3074 u64 64),(R (R Z7800 u47 47) u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z660,Z4510,Z660,Z660⟩,⟨Z1447,Z5416,Z1447,Z1447⟩,⟨(R Z2291 u106 106),(R (R Z7034 u47 47) u111 111),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3454⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3758,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u91 Z945 91),(R Z4843 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1805,(R (R Z5641 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2718,Z7295,Z2718,Z2718⟩⟩,⟨⟨Z328,(R Z3985 u78 78),Z328,Z328⟩,⟨Z1130,Z4991,Z1130,Z1130⟩,⟨(R Z1998 u47 47),Z5812,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2897,(R (R Z7560 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u91 Z529 91),Z4311,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1302,Z5281,Z1302,Z1302⟩,⟨Z2138,(R (R Z6862 u64 64) u128 128),Z2138,Z2138⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R (R Z7831 u47 47) u64 64) u111 111) u128 128),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z716,(R Z4587 u106 106),Z716,Z716⟩,⟨(R Z1499 u125 125),Z5531,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2472,(R (R Z7067 u64 64) u128 128),Z2472,Z2472⟩,Z3538⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3799,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z986 4),(R (R Z4866 u78 78) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1837 4),Z5693,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2755 53),(R (R Z7361 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4034 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1163,Z5026,Z1163,Z1163⟩,⟨(R Z2029 u111 111),Z6725,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2933 121),(R (R Z7657 u47 47) u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4426 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1336,Z5329,Z1336,Z1336⟩,⟨Z2230,(R (R Z6914 u47 47) u111 111),Z2230,Z2230⟩,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R Z753 u111 111),Z4726,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R Z1574 u27 27) u32 32),Z5571,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2601,Z7118,Z2601,Z2601⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R Z4789 u78 78) u106 106),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1718,(R (R Z5604 u32 32) u96 96),Z1718,Z1718⟩,⟨Z2667,(R (R Z7166 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z219 65),Z3860,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4901 u78 78),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u53 (R u45 Z1891 45) 53),Z5745,(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u53 Z2817 53),Z7434,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4108,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u86 Z1212 86),(R (R Z5235 u32 32) u96 96),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2061,Z6770,Z2061,Z2061⟩,⟨(R u121 Z2981 121),(R (R Z7753 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z639,(R (R Z4461 u32 32) u96 96),Z639,Z639⟩,⟨Z1409,Z5372,Z1409,Z1409⟩,⟨Z2266,(R (R Z6979 u47 47) u111 111),Z2266,Z2266⟩,Z3385⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3725,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z891 86),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1765,(R (R Z5622 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2701,(R (R Z7254 u47 47) u111 111),Z2701,Z2701⟩⟩,⟨⟨Z302,Z3883,Z302,Z302⟩,⟨(R u86 Z1117 86),Z4978,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u110 Z1955 110),(R Z5780 u106 106),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2857,(R (R Z7482 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4261 u32 32) u96 96),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 Z1271 121),Z5259,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2082,Z6822,Z2082,Z2082⟩,⟨Z3093,(R (R Z7805 u47 47) u111 111),Z3093,Z3093⟩⟩,⟨⟨Z669,Z4549,Z669,Z669⟩,⟨(R Z1471 u61 61),(R (R (R Z5511 u32 32) u96 96) u106 106),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z7042,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3762,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u91 Z954 91),(R Z4848 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1815,(R (R Z5645 u32 32) u96 96),Z1815,Z1815⟩,⟨(R u53 Z2728 53),Z7301,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z333,(R (R (R Z3998 u32 32) u78 78) u96 96),Z333,Z333⟩,⟨Z1137,Z5005,Z1137,Z1137⟩,⟨Z2004,Z5816,Z2004,Z2004⟩,⟨(R Z2907 u128 128),(R (R Z7577 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u91 Z538 91),Z4373,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1313,Z5300,Z1313,Z1313⟩,⟨(R Z2161 u46 46),(R (R Z6875 u47 47) u111 111),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u110 Z3204 110),(R (R Z7836 u64 64) u128 128),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R Z729 u47 47),Z4678,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1510,Z5539,Z1510,Z1510⟩,⟨(R u110 Z2491 110),Z7073,(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3560⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3808,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z999 68),(R Z4872 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),Z5703,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2761 53),(R (R Z7369 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4046 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1169,Z5047,Z1169,Z1169⟩,⟨Z2036,Z6733,Z2036,Z2036⟩,⟨Z2946,(R (R Z7672 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1340,(R (R Z5341 u32 32) u96 96),Z1340,Z1340⟩,⟨(R (R Z2240 u111 111) u123 123),Z6923,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,Z3325⟩,⟨⟨(R Z757 u111 111),(R (R (R Z4738 u32 32) u78 78) u96 96),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u91 Z1592 91),Z5585,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2608 u113 113),Z7132,(R Z2608 u113 113),(R Z2608 u113 113)⟩,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3642,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z765,(R Z4744 u78 78),Z765,Z765⟩,⟨(R u91 Z1598 91),(R (R Z5591 u32 32) u96 96),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2635 u49 49),(R (R Z7142 u47 47) u111 111),(R Z2635 u49 49),(R Z2635 u49 49)⟩⟩,⟨⟨(R u1 Z180 1),Z3828,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1010 68),(R Z4890 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1862 68),(R Z5713 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2784 117),(R (R Z7395 u47 47) u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4068,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1178,Z5056,Z1178,Z1178⟩,⟨Z2047,Z6740,Z2047,Z2047⟩,⟨(R u57 Z2951 57),(R (R Z7696 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4436 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1375 91),(R (R Z5347 u32 32) u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2246,Z6936,Z2246,Z2246⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z819 1),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1729,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1729,Z1729⟩,⟨Z2677,(R (R Z7187 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R Z249 u22 22),Z3868,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u117 Z1064 117),Z4933,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1913 117),Z5750,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2822 53),(R (R Z7450 u47 47) u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4203 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1233 u96 96),(R (R Z5241 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2067,Z6779,Z2067,Z2067⟩,⟨(R u57 Z3010 57),(R (R Z7773 u47 47) u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4466 u32 32) u96 96),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u91 Z1423 91),Z5387,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2275,(R (R Z7013 u47 47) u111 111),Z2275,Z2275⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3733,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z903 86),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1788,(R (R Z5634 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2709,(R (R Z7275 u47 47) u111 111),Z2709,Z2709⟩⟩,⟨⟨Z315,(R (R Z3922 u32 32) u96 96),Z315,Z315⟩,⟨(R u86 Z1123 86),(R (R Z4984 u32 32) u96 96),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u110 Z1967 110),(R Z5785 u106 106),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R Z2880 u64 64),Z7510,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4274 u106 106),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 Z1280 121),Z5267,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2093 57),(R (R Z6845 u47 47) u111 111),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3101 u123 123) u128 128),(R (R (R (R Z7816 u47 47) u64 64) u111 111) u128 128),(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨Z705,(R Z4570 u106 106),Z705,Z705⟩,⟨Z1478,(R (R Z5517 u32 32) u96 96),Z1478,Z1478⟩,⟨(R u110 Z2388 110),Z7056,(R u110 Z2388 110),(R u110 Z2388 110)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3780,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z970,(R Z4856 u78 78),Z970,Z970⟩,⟨(R u4 Z1825 4),(R (R Z5650 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2740 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4010 u78 78) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1153,Z5011,Z1153,Z1153⟩,⟨Z2016,Z5866,Z2016,Z2016⟩,⟨(R u57 Z2914 57),(R (R Z7615 u47 47) u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4397,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1327,Z5308,Z1327,Z1327⟩,⟨(R Z2210 u47 47),(R (R Z6898 u47 47) u111 111),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨Z736,Z4700,Z736,Z736⟩,⟨(R u86 Z1544 86),(R Z5549 u106 106),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2560,Z7080,Z2560,Z2560⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3671,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z783 u32 32),(R Z4749 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1689 65),(R (R Z5596 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z7150,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z206 65),Z3835,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z1016 68),(R Z4894 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,Z5720,Z1871,Z1871⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z7410 u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4072 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,Z5224,Z1182,Z1182⟩,⟨Z2053,(R (R Z6747 u64 64) u128 128),Z2053,Z2053⟩,⟨(R u57 Z2955 57),(R (R Z7730 u47 47) u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u45 Z603 45),(R (R Z4446 u32 32) u96 96),(R u45 Z603 45),(R u45 Z603 45)⟩,⟨(R u91 Z1384 91),(R (R Z5351 u32 32) u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2256,(R (R Z6945 u64 64) u128 128),Z2256,Z2256⟩,Z3359⟩⟩,⟨⟨⟨Z35,Z3713,Z35,Z35⟩,⟨(R u65 Z845 65),(R Z4817 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1739,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1739,Z1739⟩,⟨Z2691,(R (R Z7199 u47 47) u111 111),Z2691,Z2691⟩⟩,⟨⟨(R u86 Z257 86),Z3876,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R u86 Z1104 86),Z4951,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1937,(R Z5758 u106 106),Z1937,Z1937⟩,⟨(R u117 Z2836 117),(R (R Z7458 u47 47) u111 111),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z452,Z4238,Z452,Z452⟩,⟨(R u57 Z1245 57),(R (R Z5245 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2073,Z6787,Z2073,Z2073⟩,⟨Z3062,(R (R Z7794 u47 47) u111 111),Z3062,Z3062⟩⟩,⟨⟨Z655,Z4490,Z655,Z655⟩,⟨Z1435,Z5411,Z1435,Z1435⟩,⟨Z2287,(R (R Z7021 u64 64) u128 128),Z2287,Z2287⟩,Z3428⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3739,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z924,(R (R (R Z4836 u32 32) u78 78) u96 96),Z924,Z924⟩,⟨Z1799,(R (R Z5638 u32 32) u96 96),Z1799,Z1799⟩,⟨Z2715,(R (R (R (R Z7291 u47 47) u64 64) u111 111) u128 128),Z2715,Z2715⟩⟩,⟨⟨Z322,(R Z3976 u78 78),Z322,Z322⟩,⟨(R u86 Z1127 86),(R (R Z4988 u32 32) u96 96),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1977,Z5809,Z1977,Z1977⟩,⟨Z2891,(R (R Z7530 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨Z523,Z4302,Z523,Z523⟩,⟨Z1294,(R Z5274 u106 106),Z1294,Z1294⟩,⟨(R u121 Z2123 121),Z6854,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z7822 u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z710,(R Z4583 u106 106),Z710,Z710⟩,⟨Z1487,Z5521,Z1487,Z1487⟩,⟨(R u110 (R (R (R Z2399 u78 78) u106 106) u109 109) 110),Z7062,(R u110 (R (R (R Z2399 u78 78) u106 106) u109 109) 110),(R u110 (R (R (R Z2399 u78 78) u106 106) u109 109) 110)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3787,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z980 4),(R (R Z4862 u78 78) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1833 4),Z5661,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2751 117),Z7357,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4030 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1160,(R Z5019 u106 106),Z1160,Z1160⟩,⟨Z2026,Z6716,Z2026,Z2026⟩,⟨(R u57 Z2922 57),Z7641,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4422 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1332,Z5312,Z1332,Z1332⟩,⟨Z2217,Z6904,Z2217,Z2217⟩,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z743,Z4708,Z743,Z743⟩,⟨Z1568,Z5556,Z1568,Z1568⟩,⟨(R Z2582 u49 49),(R (R Z7094 u64 64) u128 128),(R Z2582 u49 49),(R Z2582 u49 49)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3683,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z4781 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u65 Z1700 65),(R (R Z5601 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2663 u113 113) u123 123),(R (R Z7160 u47 47) u111 111),(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩⟩,⟨⟨(R u65 Z213 65),Z3854,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u53 Z1039 53),(R Z4898 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u53 Z1881 53),Z5724,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2808 53),Z7427,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4096,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5232,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2058,Z6764,Z2058,Z2058⟩,⟨(R u121 Z2976 121),(R (R Z7745 u47 47) u111 111),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u45 Z614 45),(R (R Z4454 u32 32) u96 96),(R u45 Z614 45),(R u45 Z614 45)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5363 u106 106),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2263,(R (R Z6968 u47 47) u111 111),Z2263,Z2263⟩,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3719,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z873,(R Z4823 u78 78),Z873,Z873⟩,⟨(R Z1762 u106 106),(R (R Z5619 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2697,(R (R Z7226 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨Z281,Z3880,Z281,Z281⟩,⟨(R u86 Z1113 86),Z4975,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z1949 u46 46),(R Z5772 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2846 117),(R (R Z7473 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z462,Z4250,Z462,Z462⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5255,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2079,Z6797,Z2079,Z2079⟩,⟨(R Z3075 u64 64),Z7801,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z663,(R Z4514 u106 106),Z663,Z663⟩,⟨Z1450,Z5417,Z1450,Z1450⟩,⟨(R Z2292 u106 106),(R (R (R (R Z7035 u47 47) u64 64) u111 111) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3456⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3759,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u91 Z948 91),(R Z4845 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1808,(R (R Z5642 u32 32) u96 96),Z1808,Z1808⟩,⟨(R u53 Z2721 53),Z7296,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z329,(R Z3993 u78 78),Z329,Z329⟩,⟨Z1132,(R Z4992 u106 106),Z1132,Z1132⟩,⟨Z2000,Z5813,Z2000,Z2000⟩,⟨Z2901,(R (R (R (R Z7565 u47 47) u64 64) u111 111) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4369 u32 32) u96 96),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1305,Z5282,Z1305,Z1305⟩,⟨Z2151,(R (R Z6866 u47 47) u111 111),Z2151,Z2151⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z7832 u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨Z717,Z4616,Z717,Z717⟩,⟨Z1500,(R Z5532 u106 106),Z1500,Z1500⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z7070,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3801,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z987 4),(R (R Z4867 u78 78) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1838 4),Z5695,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2756 53),Z7362,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4035 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1164,Z5042,Z1164,Z1164⟩,⟨Z2030,(R (R Z6728 u47 47) u111 111),Z2030,Z2030⟩,⟨(R u121 Z2934 121),(R (R Z7659 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4427 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1337,Z5336,Z1337,Z1337⟩,⟨(R (R Z2236 u111 111) u123 123),(R (R Z6916 u64 64) u128 128),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,Z3317⟩,⟨⟨(R Z754 u111 111),Z4729,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1579 u27 27),Z5576,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2602,(R (R Z7127 u64 64) u128 128),Z2602,Z2602⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3691,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z809 u96 96),(R Z4790 u78 78),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1720,(R (R Z5605 u32 32) u96 96),Z1720,Z1720⟩,⟨Z2668,(R (R (R (R Z7171 u47 47) u64 64) u111 111) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z225,Z3861,Z225,Z225⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4902 u78 78),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u117 Z1900 117),Z5746,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2818 53),(R (R Z7443 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4116,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1215,(R (R Z5236 u32 32) u96 96),Z1215,Z1215⟩,⟨Z2062,Z6773,Z2062,Z2062⟩,⟨(R Z2998 u106 106),(R (R Z7758 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4462 u32 32) u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1410,(R Z5376 u106 106),Z1410,Z1410⟩,⟨Z2267,(R (R Z6981 u64 64) u128 128),Z2267,Z2267⟩,Z3386⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3726,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z895 86),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1771,(R (R Z5623 u32 32) u96 96),Z1771,Z1771⟩,⟨Z2703,(R (R Z7256 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨Z303,Z3884,Z303,Z303⟩,⟨(R u86 Z1118 86),(R (R Z4979 u32 32) u96 96),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u110 Z1959 110),(R Z5781 u106 106),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2859,(R (R (R (R Z7487 u47 47) u64 64) u111 111) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4262 u32 32) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5263,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2083,Z6823,Z2083,Z2083⟩,⟨Z3094,Z7806,Z3094,Z3094⟩⟩,⟨⟨(R Z674 u46 46),Z4550,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1472 u61 61),(R (R Z5512 u32 32) u96 96),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z7048,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3763,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z956,(R (R Z4849 u78 78) u106 106),Z956,Z956⟩,⟨Z1816,(R (R Z5646 u32 32) u96 96),Z1816,Z1816⟩,⟨(R u53 Z2729 53),(R (R Z7304 u47 47) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z334,(R (R (R Z3999 u32 32) u78 78) u96 96),Z334,Z334⟩,⟨Z1140,Z5007,Z1140,Z1140⟩,⟨Z2007,Z5849,Z2007,Z2007⟩,⟨Z2908,Z7586,Z2908,Z2908⟩⟩,⟨⟨Z541,Z4374,Z541,Z541⟩,⟨Z1316,Z5302,Z1316,Z1316⟩,⟨(R Z2162 u46 46),(R (R Z6877 u64 64) u128 128),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R (R (R Z7841 u47 47) u64 64) u111 111) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R Z731 u47 47),Z4679,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1519,Z5540,Z1519,Z1519⟩,⟨(R u110 Z2493 110),Z7074,(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3809,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1002 68),(R Z4873 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1854 68),Z5704,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2780 117),(R (R Z7376 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4047 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1172,Z5048,Z1172,Z1172⟩,⟨Z2038,Z6734,Z2038,Z2038⟩,⟨(R u57 Z2947 57),(R (R Z7675 u47 47) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1368 91),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2241 u111 111) u123 123),(R (R Z6929 u47 47) u111 111),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3331⟩,⟨⟨Z758,(R Z4739 u78 78),Z758,Z758⟩,⟨Z1593,Z5586,Z1593,Z1593⟩,⟨(R Z2610 u113 113),(R (R Z7134 u47 47) u111 111),(R Z2610 u113 113),(R Z2610 u113 113)⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31233 ok31233)
