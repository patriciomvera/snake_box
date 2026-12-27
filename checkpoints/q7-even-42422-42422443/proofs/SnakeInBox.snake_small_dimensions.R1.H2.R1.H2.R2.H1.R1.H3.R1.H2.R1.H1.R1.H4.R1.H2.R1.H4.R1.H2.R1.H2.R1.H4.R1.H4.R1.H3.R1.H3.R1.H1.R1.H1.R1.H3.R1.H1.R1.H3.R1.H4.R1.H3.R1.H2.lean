import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s27483 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125353251864604) (lf 90117) (lf 90117)) (node (lf 2751782949) (lf 963864884700430380) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 1022408385884373028) (lf 1663051) (lf 1663051)) (node (lf 15638077617) (lf 990900782289698876) (lf 15638077617) (lf 15638077617))) (node (node (lf 1646745) (lf 1144016568860000314) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486540) (lf 1026922976333217846) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858316945) (lf 1022425980218163268) (lf 114912858316945) (lf 114912858316945)) (lf 1711436586065756220)) (node (node (lf 1812127763) (lf 927837185984806940) (lf 1812127763) (lf 1812127763)) (node (lf 1515577) (lf 1144026463994642508) (lf 1515577) (lf 1515577)) (node (lf 8523571287) (lf 1153040261258608652) (lf 8523571287) (lf 8523571287)) (lf 3260709)) (node (node (lf 33537050976269) (lf 1144052852273938460) (lf 33537050976269) (lf 33537050976269)) (node (lf 516157) (lf 1022435872064864268) (lf 516157) (lf 516157)) (node (lf 893003) (lf 7969822186842263846938) (lf 893003) (lf 893003)) (lf 3391845))) (node (node (node (lf 1204359) (lf 963857190736281630) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 9298185928430976794668) (lf 15637749925) (lf 15637749925)) (node (lf 12249124496039062568972) (lf 1022421580158320678) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 679987) (lf 1153040265822011472) (lf 679987) (lf 679987))) (node (node (lf 11476885643) (lf 125353251864672) (lf 11476885643) (lf 11476885643)) (node (lf 105015240155279) (lf 6443188278) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832787653) (lf 1044959922616074328) (lf 14832787653) (lf 14832787653)) (lf 17249067261)) (node (node (lf 84023517546404981246148614) (lf 138546787041308) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911276715) (lf 1144031961552732246) (lf 105015911276715) (lf 105015911276715)) (node (lf 811043) (lf 1153035863346249742) (lf 811043) (lf 811043)) (lf 3260721)) (node (node (lf 105014032031887) (lf 918821191845249054) (lf 105014032031887) (lf 105014032031887)) (node (lf 8338874188302428700867) (lf 124809334865934) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859755) (lf 990888686185218086) (lf 1859755) (lf 1859755)) (lf 3285391))) (node (node (node (lf 1613957) (lf 94566926204972) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 9297996778346138517550) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132676) (lf 1044959919931719728) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2023543)) (node (node (lf 81604190059559036492267526) (lf 1135032459349426276) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11215841098488869093392) (lf 138546787582006) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804250415303) (lf 1044912086343385100) (lf 135804250415303) (lf 135804250415303)) (lf 3178765)) (node (node (lf 5972893717) (lf 113255738097692) (lf 5972893717) (lf 5972893717)) (node (lf 8389107757) (lf 126451891093594) (lf 8389107757) (lf 8389107757)) (node (lf 57731273252903) (lf 120957285203988) (lf 57731273252903) (lf 57731273252903)) (lf 3473729)) (node (node (lf 11208532131) (lf 1144001175227203614) (lf 11208532131) (lf 11208532131)) (node (lf 118211393167559) (lf 16846127124) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676941) (lf 990893084902883376) (lf 15906676941) (lf 15906676941)) (lf 3416479))) (node (node (node (lf 335897) (lf 102263507337270) (lf 335897) (lf 335897)) (node (lf 103915460059301) (lf 1144009971320176686) (lf 103915460059301) (lf 103915460059301)) (node (lf 113813078204559) (lf 1022424880169648188) (lf 113813078204559) (lf 113813078204559)) (lf 66527500640313)) (node (node (lf 5435957263) (lf 783720896249823260) (lf 5435957263) (lf 5435957263)) (node (lf 12416606373) (lf 1026922976333529146) (lf 12416606373) (lf 12416606373)) (node (lf 14564384921) (lf 7231916387398939181068) (lf 14564384921) (lf 14564384921)) (lf 3162391)) (node (node (lf 102815008776331) (lf 138546787336220) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228243487) (lf 1135033558257041510) (lf 4228243487) (lf 4228243487)) (node (lf 66527500755045) (lf 7674593214670058078230) (lf 66527500755045) (lf 66527500755045)) (lf 3260753)) (node (node (lf 15369347237) (lf 1144008871808253996) (lf 15369347237) (lf 15369347237)) (node (lf 5436416069) (lf 1022408385213284378) (lf 5436416069) (lf 5436416069)) (node (lf 17114718439) (lf 140752253747248) (lf 17114718439) (lf 17114718439)) (lf 86870344319004)))) (node (node (node (node (lf 155655) (lf 8926461980) (lf 155655) (lf 155655)) (node (lf 3288670245) (lf 9298122878036193493036) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 1022420480512458788) (lf 13893214411) (lf 13893214411)) (node (lf 1071986469257216176) (lf 1153035866433257532) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1006739467) (lf 113258758144078) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994343) (lf 963882476215304246) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027432081) (lf 1044959921273897028) (lf 14027432081) (lf 14027432081)) (lf 1153060609606910172)) (node (node (lf 14161207443) (lf 1026916379263352860) (lf 14161207443) (lf 14161207443)) (node (lf 12416516248) (lf 9371909873022863589454) (lf 12416516248) (lf 12416516248)) (node (lf 8523571231) (lf 5682272792713718054926) (lf 8523571231) (lf 8523571231)) (lf 3227943)) (node (node (lf 2080595983) (lf 7895990176750040891422) (lf 2080595983) (lf 2080595983)) (node (lf 4094107697) (lf 124804099375118) (lf 4094107697) (lf 4094107697)) (node (lf 909355) (lf 1153024869035114522) (lf 909355) (lf 909355)) (lf 3408231))) (node (node (node (lf 1597579) (lf 86870479077406) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 837765192095285294) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 1022435873809694758) (lf 121509793849541) (lf 121509793849541)) (lf 2023635)) (node (node (lf 42334217805837) (lf 126452897726560) (lf 42334217805837) (lf 42334217805837)) (node (lf 131404458745999) (lf 138546787336246) (lf 131404458745999) (lf 131404458745999)) (node (lf 14497235140) (lf 140753059471464) (lf 14497235140) (lf 14497235140)) (lf 3260675)) (node (node (lf 711652314142883974) (lf 963872580610506780) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9224227824150620029082) (lf 1135024762163822678) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859747) (lf 828744798566531092) (lf 1859747) (lf 1859747)) (lf 3473719)) (node (node (lf 104464276209814) (lf 963857187716382750) (lf 104464276209814) (lf 104464276209814)) (node (lf 13758931139) (lf 124804904730644) (lf 13758931139) (lf 13758931139)) (node (lf 1941613) (lf 7674674288259443916838) (lf 1941613) (lf 1941613)) (lf 3539315))) (node (node (node (lf 319495) (lf 95666437537838) (lf 319495) (lf 319495)) (node (lf 33538393350181) (lf 7896134300734210031662) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854107422429315212) (lf 140754334122032) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121147447)) (node (node (lf 113810124972175) (lf 783713199668314140) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879686313) (lf 918836586618650682) (lf 11879686313) (lf 11879686313)) (node (lf 135804116066455) (lf 990874390789013516) (lf 135804116066455) (lf 135804116066455)) (lf 3293453)) (node (node (lf 12416393367) (lf 1144027563506122780) (lf 12416393367) (lf 12416393367)) (node (lf 16980091067) (lf 1035953265466703968) (lf 16980091067) (lf 16980091067)) (node (lf 131407277777095) (lf 846777889042399252) (lf 131407277777095) (lf 131407277777095)) (lf 3260741)) (node (node (lf 12013854883) (lf 7895990184446622285868) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 1022401787874983958) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906480301) (lf 7231970450385677025328) (lf 15906480301) (lf 15906480301)) (lf 3539325))) (node (node (node (lf 1187975) (lf 8926462006) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 1135002771931267118) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071971074416656526) (lf 972880880249536572) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 13872496543862660726840)) (node (node (lf 401425) (lf 927836086473162780) (lf 401425) (lf 401425)) (node (lf 12617973938) (lf 1144016568389992506) (lf 12617973938) (lf 12617973938)) (node (lf 16913244364) (lf 7969822179145682452492) (lf 16913244364) (lf 16913244364)) (lf 3293463)) (node (node (lf 102265185853578) (lf 8053850140) (lf 102265185853578) (lf 102265185853578)) (node (lf 69823216705591) (lf 1022399588180606988) (lf 69823216705591) (lf 69823216705591)) (node (lf 66527500738633) (lf 990893083158052886) (lf 66527500738633) (lf 66527500738633)) (lf 3227993)) (node (node (lf 88858040197222780681601030) (lf 837764095133827116) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047094345) (lf 1022420479841370138) (lf 7047094345) (lf 7047094345)) (node (lf 17114718383) (lf 1153024871048380472) (lf 17114718383) (lf 17114718383)) (lf 95666437472284)))) (node (node (node (node (lf 548875) (lf 138547525812252) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 1135001672419590188) (lf 7046832169) (lf 7046832169)) (node (lf 13893197963) (lf 1022431475628900388) (lf 13893197963) (lf 13893197963)) (node (lf 974965) (lf 1153049060572987452) (lf 974965) (lf 974965))) (node (node (lf 2885902347) (lf 1026938371845161046) (lf 2885902347) (lf 2885902347)) (node (lf 91277957943850287122169894) (lf 113255738097718) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107586627) (lf 124809335324742) (lf 6107586627) (lf 6107586627)) (lf 14093884496544902529086)) (node (node (lf 10182728842672787832836) (lf 1144009971319816220) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178124558541550665754) (lf 1144027563506221134) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12913288357932064948254) (lf 1153003977508569102) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3375405)) (node (node (lf 4228112407) (lf 963857187447685150) (lf 4228112407) (lf 4228112407)) (node (lf 1441185969646010416) (lf 1022413881966198798) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1958125) (lf 990906277566218266) (lf 1958125) (lf 1958125)) (lf 3178857))) (node (node (node (lf 7158066364012550996100) (lf 1144001175697211422) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959775267) (lf 1035923578652377134) (lf 3959775267) (lf 3959775267)) (node (lf 130306155323589) (lf 1022418282294476848) (lf 130306155323589) (lf 130306155323589)) (lf 2056371)) (node (node (lf 112711552868493) (lf 138547525812320) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651726) (lf 8053850166) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5973401683) (lf 747674506507747340) (lf 5973401683) (lf 5973401683)) (lf 3547567)) (node (node (lf 963857191810515078) (lf 1035930175722176540) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548349) (lf 1135024762164019286) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280612) (lf 747682203089190932) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440955)) (node (node (lf 794655) (lf 86867861782558) (lf 794655) (lf 794655)) (node (lf 15369609413) (lf 124806918242324) (lf 15369609413) (lf 15369609413)) (node (lf 8389501005) (lf 7010609516003201613862) (lf 8389501005) (lf 8389501005)) (lf 3424633))) (node (node (node (lf 1368199) (lf 927837189676056622) (lf 1368199) (lf 1368199)) (node (lf 90671650296583557193433100) (lf 963865983809404974) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523106831) (lf 1022425979412856888) (lf 44535523106831) (lf 44535523106831)) (lf 7986798679)) (node (node (lf 6420178585566483398790) (lf 963857187447488540) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3959873587) (lf 963872580879171642) (lf 3959873587) (lf 3959873587)) (node (lf 9076770979996205891734) (lf 7674539165976971395084) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260687)) (node (node (lf 1269787) (lf 1035945568885194780) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 126451891093600) (lf 1564735) (lf 1564735)) (node (lf 128108608413863) (lf 140750105313300) (lf 128108608413863) (lf 128108608413863)) (lf 3227975)) (node (node (lf 10773096719422698307588) (lf 918828887084285996) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8486466154191170060422) (lf 846759199962005526) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927727) (lf 1153025970023153712) (lf 7449927727) (lf 7449927727)) (lf 3441023))) (node (node (node (lf 1187973) (lf 139647037456438) (lf 1187973) (lf 1187973)) (node (lf 130304007577741) (lf 9298194936729743179822) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412365) (lf 1044959920737026108) (lf 53331750412365) (lf 53331750412365)) (lf 1007707)) (node (node (lf 11879456911) (lf 1026915279751708700) (lf 11879456911) (lf 11879456911)) (node (lf 34638441930791) (lf 9372080998813587701818) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510305311) (lf 990895281510252556) (lf 6510305311) (lf 6510305311)) (lf 3490077)) (node (node (lf 1946378253) (lf 125352379449372) (lf 1946378253) (lf 1946378253)) (node (lf 105015911243935) (lf 1022413881831981068) (lf 105015911243935) (lf 105015911243935)) (node (lf 15638257865) (lf 140752253534230) (lf 15638257865) (lf 15638257865)) (lf 3359067)) (node (node (lf 96218610196643) (lf 9297996777246626889772) (lf 96218610196643) (lf 96218610196643)) (node (lf 14564270279) (lf 1022425977399590938) (lf 14564270279) (lf 14564270279)) (node (lf 17248936113) (lf 1153025970560024632) (lf 17248936113) (lf 17248936113)) (lf 102263641554972)))) (node (node (node (node (lf 1138821) (lf 139647037456412) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 94566053838892) (lf 12416524455) (lf 12416524455)) (node (lf 44535388872717) (lf 1022413883576811558) (lf 44535388872717) (lf 44535388872717)) (node (lf 958515) (lf 1153040264614051902) (lf 958515) (lf 958515))) (node (node (lf 13624254603) (lf 6443188229) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510351) (lf 117654187327542) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728659) (lf 124809335406672) (lf 1728659) (lf 1728659)) (lf 9445881521099734106302)) (node (node (lf 47832446984211) (lf 6040240156) (lf 47832446984211) (lf 47832446984211)) (node (lf 105016045559963) (lf 1135020364117311566) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510288977) (lf 1153022669206519822) (lf 6510288977) (lf 6510288977)) (lf 3408175)) (node (node (lf 516127) (lf 1144001175226859550) (lf 516127) (lf 516127)) (node (lf 13624713411) (lf 1022424877082640398) (lf 13624713411) (lf 13624713411)) (node (lf 1958115) (lf 1153018272636338212) (lf 1958115) (lf 1958115)) (lf 3441003))) (node (node (node (lf 303109) (lf 837764097616855084) (lf 303109) (lf 303109)) (node (lf 11611234443) (lf 7527109347266800336942) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323533) (lf 1022425978875985968) (lf 130306155323533) (lf 130306155323533)) (lf 1126035161941164210)) (node (node (lf 918828891447050372) (lf 139647037456480) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288719405) (lf 1135032458745249846) (lf 3288719405) (lf 3288719405)) (node (lf 48934106488855) (lf 882782497342128140) (lf 48934106488855) (lf 48934106488855)) (lf 3227913)) (node (node (lf 3825410071) (lf 963882476215304220) (lf 3825410071) (lf 3825410071)) (node (lf 33539064438813) (lf 138546787385434) (lf 33539064438813) (lf 33539064438813)) (node (lf 1062977070778040484) (lf 936833390257324052) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3244351)) (node (node (lf 794649) (lf 1026907583170740254) (lf 794649) (lf 794649)) (node (lf 98530627489893313900199942) (lf 124807857881108) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2072813) (lf 990899681301659686) (lf 2072813) (lf 2072813)) (lf 3187075))) (node (node (node (lf 598023) (lf 1026916381478387758) (lf 598023) (lf 598023)) (node (lf 90673421238059478307602444) (lf 9371909855430677545006) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912858300559) (lf 1044959920468590648) (lf 114912858300559) (lf 114912858300559)) (lf 17114783959)) (node (node (lf 7600842271574514024582) (lf 1035914782559158300) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1466515) (lf 9298122885732774887482) (lf 1466515) (lf 1466515)) (node (lf 66526963769431) (lf 1153011673955860492) (lf 66526963769431) (lf 66526963769431)) (lf 3227925)) (node (node (lf 50031738740763) (lf 6443188252) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341883) (lf 139646433427552) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266394278) (lf 17181671444) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375437)) (node (node (lf 11611185315) (lf 94564442882092) (lf 11611185315) (lf 11611185315)) (node (lf 4899528773) (lf 1022435872735952918) (lf 4899528773) (lf 4899528773)) (node (lf 1958119) (lf 990906279042613296) (lf 1958119) (lf 1958119)) (lf 102263507337223))) (node (node (node (lf 1253521) (lf 102263507648570) (lf 1253521) (lf 1253521)) (node (lf 130304812884109) (lf 918836583665713206) (lf 130304812884109) (lf 130304812884109)) (node (lf 12396644407632502292496) (lf 1022424880303865918) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2056379)) (node (node (lf 14027202705) (lf 1144008871808172060) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855654) (lf 1026932871938179148) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8523620431) (lf 1153025967607234572) (lf 8523620431) (lf 8523620431)) (lf 3277089)) (node (node (lf 33537051025421) (lf 1135033558256893980) (lf 33537051025421) (lf 33537051025421)) (node (lf 105015844126878) (lf 1022421578413490188) (lf 105015844126878) (lf 105015844126878)) (node (lf 1049465172316979368) (lf 990888685379911706) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3539291)) (node (node (lf 1035920284480454790) (lf 918828890037256236) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012101) (lf 138003474497562) (lf 15638012101) (lf 15638012101)) (node (lf 17248919729) (lf 140752253812792) (lf 17248919729) (lf 17248919729)) (lf 9060433948))))) (node (node (node (node (node (lf 155653) (lf 125351036682247) (lf 155653) (lf 155653)) (node (lf 3288670247) (lf 8412679162496524402732) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 1022413883442593828) (lf 5302231115) (lf 5302231115)) (node (lf 17248690353) (lf 1153030368875036732) (lf 17248690353) (lf 17248690353))) (node (node (lf 1646761) (lf 1026932874152804428) (lf 1646761) (lf 1646761)) (node (lf 8707709974640019669132) (lf 102262634922038) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448521) (lf 1022431477776384068) (lf 14027448521) (lf 14027448521)) (lf 1711436586065690684)) (node (node (lf 5570224147) (lf 963865983540641820) (lf 5570224147) (lf 5570224147)) (node (lf 3825655833) (lf 963883575995449422) (lf 3825655833) (lf 3825655833)) (node (lf 6107619359) (lf 1044956069225103372) (lf 6107619359) (lf 6107619359)) (lf 3309861)) (node (node (lf 10478020865789331144716) (lf 774706000950558750) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228325425) (lf 124809334849548) (lf 4228325425) (lf 4228325425)) (node (lf 892971) (lf 990893083426488346) (lf 892971) (lf 892971)) (lf 3424613))) (node (node (node (lf 1335431) (lf 86870479028254) (lf 1335431) (lf 1335431)) (node (lf 12416589993) (lf 1035922480349102124) (lf 12416589993) (lf 12416589993)) (node (lf 114912724082885) (lf 1022424878693253158) (lf 114912724082885) (lf 114912724082885)) (node (lf 111830139851395718072385586) (lf 140752254074968) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13624369291) (lf 126450683084805) (lf 13624369291) (lf 13624369291)) (node (lf 131403519221903) (lf 125351037190198) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832836805) (lf 140752723837016) (lf 14832836805) (lf 14832836805)) (lf 17249059068)) (node (node (lf 84023517546408279848181766) (lf 139646432886812) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015911276699) (lf 1026938369496318038) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876195) (lf 1153040261392826382) (lf 1876195) (lf 1876195)) (lf 3309873)) (node (node (lf 105014031999119) (lf 927828390697353246) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 1044959917650018318) (lf 1613893) (lf 1613893)) (node (lf 2056363) (lf 8560081975002093977638) (lf 2056363) (lf 2056363)) (lf 3482023))) (node (node (node (lf 1105927) (lf 1026915281966759980) (lf 1105927) (lf 1105927)) (node (lf 12550758539) (lf 9371783754641110941742) (lf 12550758539) (lf 12550758539)) (node (lf 8117504253868195217548) (lf 140749300326448) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8523817079)) (node (node (lf 81605370651179753903570950) (lf 138547391594616) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11879702701) (lf 139646433427510) (lf 11879702701) (lf 11879702701)) (node (lf 119311441649815) (lf 140746883760140) (lf 119311441649815) (lf 119311441649815)) (lf 3195149)) (node (node (lf 466969) (lf 113256140750876) (lf 466969) (lf 466969)) (node (lf 8389107741) (lf 1135033558256894042) (lf 8389107741) (lf 8389107741)) (node (lf 108203214782563847118798918) (lf 846773490995822612) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522881)) (node (node (lf 11476967587) (lf 1144001175227400222) (lf 11476967587) (lf 11476967587)) (node (lf 127008023060679) (lf 127558583386132) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676909) (lf 8560118009296671146032) (lf 15906676909) (lf 15906676909)) (lf 3441021))) (node (node (node (lf 598041) (lf 8926265398) (lf 598041) (lf 598041)) (node (lf 95119232770189) (lf 1026916379263762478) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532684431) (lf 891816086956720188) (lf 131405532684431) (lf 131405532684431)) (lf 13872496543863466164312)) (node (node (lf 139277) (lf 94561624227868) (lf 139277) (lf 139277)) (node (lf 12685041829) (lf 1035930175722487866) (lf 12685041829) (lf 12685041829)) (node (lf 119311374549144) (lf 1153018271025725452) (lf 119311374549144) (lf 119311374549144)) (lf 3211543)) (node (node (lf 837756402512576650) (lf 139646433181724) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8523341871) (lf 138001326563388) (lf 8523341871) (lf 8523341871)) (node (lf 57731273498665) (lf 990883187553255446) (lf 57731273498665) (lf 57731273498665)) (lf 3342673)) (node (node (lf 8412490009117514285188) (lf 7527109346167288709164) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286981) (lf 1022413882771505178) (lf 5973286981) (lf 5973286981)) (node (lf 16040911055) (lf 1153049059767681072) (lf 16040911055) (lf 16040911055)) (lf 86863432089607)))) (node (node (node (node (lf 548871) (lf 8053293063) (lf 548871) (lf 548871)) (node (lf 3825541157) (lf 9371909854331165917228) (lf 3825541157) (lf 3825541157)) (node (lf 13758980291) (lf 1022421580024102948) (lf 13758980291) (lf 13758980291)) (node (lf 1153052362329948336) (lf 990910677894496316) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1812045835) (lf 1144027564110495822) (lf 1812045835) (lf 1812045835)) (node (lf 26941189316623) (lf 112156226453558) (lf 26941189316623) (lf 26941189316623)) (node (lf 941365585509941392) (lf 140752723673156) (lf 941365585509941392) (lf 941365585509941392)) (lf 1153060609606910140)) (node (node (lf 12013756563) (lf 1035923578652311580) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 113256140849230) (lf 1531963) (lf 1531963)) (node (lf 8523538511) (lf 6936651389728249266190) (lf 8523538511) (lf 8523538511)) (lf 3260711)) (node (node (lf 4228112411) (lf 783713203023888414) (lf 4228112411) (lf 4228112411)) (node (lf 499769) (lf 1022399588314824718) (lf 499769) (lf 499769)) (node (lf 811051) (lf 990896381961420826) (lf 811051) (lf 811051)) (lf 3424615))) (node (node (node (lf 1335443) (lf 1026907585519583262) (lf 1335443) (lf 1335443)) (node (lf 3154485291) (lf 963865983540707374) (lf 3154485291) (lf 3154485291)) (node (lf 112713566560397) (lf 124809335062566) (lf 112713566560397) (lf 112713566560397)) (lf 2023603)) (node (node (lf 80999653353768227677749252) (lf 8926462048) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7010555477762724118670) (lf 139646433181750) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14765670596) (lf 990869992742436876) (lf 14765670596) (lf 14765670596)) (lf 3326211)) (node (node (lf 7895918115861830975622) (lf 102260621656092) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224227824150619963546) (lf 1144031961552781398) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 846759197344448532) (lf 1876069) (lf 1876069)) (lf 3522871)) (node (node (lf 104464276209806) (lf 963857188119035934) (lf 104464276209806) (lf 104464276209806)) (node (lf 125907840311491) (lf 124805575901204) (lf 125907840311491) (lf 125907840311491)) (node (lf 8389501029) (lf 990893084231794726) (lf 8389501029) (lf 8389501029)) (lf 3252619))) (node (node (node (lf 581639) (lf 95666571755566) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 927837186790375470) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 846777891659677752) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523800679)) (node (node (lf 113811198713999) (lf 86865042718748) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879686289) (lf 927843783860142138) (lf 11879686289) (lf 11879686289)) (node (lf 1108004270019068102) (lf 6125012663782550487052) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3162383)) (node (node (lf 14563877015) (lf 117653784674332) (lf 14563877015) (lf 14563877015)) (node (lf 139100906021037) (lf 125352379449440) (lf 139100906021037) (lf 139100906021037)) (node (lf 131407277777063) (lf 120958627545108) (lf 131407277777063) (lf 131407277777063)) (lf 3342661)) (node (node (lf 12013887651) (lf 783720899605282860) (lf 12013887651) (lf 12013887651)) (node (lf 127008023109831) (lf 1022407285433204758) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 990895283926171696) (lf 1957999) (lf 1957999)) (lf 3359103))) (node (node (node (lf 1253511) (lf 138547391594550) (lf 1253511) (lf 1253511)) (node (lf 130304007577765) (lf 1144009971320225838) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071971074416623758) (lf 120958896332860) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 13872496542763149099064)) (node (node (lf 663569) (lf 963864884028997660) (lf 663569) (lf 663569)) (node (lf 12349489316) (lf 9371972912422530613306) (lf 12349489316) (lf 12349489316)) (node (lf 6510305367) (lf 990893082486964236) (lf 6510305367) (lf 6510305367)) (lf 3326231)) (node (node (lf 102264984453258) (lf 138546787385372) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216705583) (lf 1022401787203895308) (lf 69823216705583) (lf 69823216705583)) (node (lf 66527500738601) (lf 1153024868766679062) (lf 66527500738601) (lf 66527500738601)) (lf 3277145)) (node (node (lf 88859811084653856798556166) (lf 8412553061706957799468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159881) (lf 1022421579353014298) (lf 7047159881) (lf 7047159881)) (node (lf 16040714415) (lf 7674701319752812838968) (lf 16040714415) (lf 16040714415)) (lf 95666571690012)))) (node (node (node (node (lf 286739) (lf 139646432673797) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 1144008871808548908) (lf 7046897705) (lf 7046897705)) (node (lf 927853687049044106) (lf 124809335046180) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007733) (lf 7969930293024530235454) (lf 1007733) (lf 1007733))) (node (node (lf 9597722763) (lf 1035945571099918422) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 113256140750902) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107586579) (lf 1044959921408114758) (lf 6107586579) (lf 6107586579)) (lf 141304358953151)) (node (node (lf 1243006692703223812) (lf 102258474139676) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 94905178124558541550600218) (lf 1026933971449806926) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510288977) (lf 7010456380421731205134) (lf 6510288977) (lf 6510288977)) (lf 3391789)) (node (node (lf 253975) (lf 86867458834462) (lf 253975) (lf 253975)) (node (lf 1597507) (lf 1022418280012775438) (lf 1597507) (lf 1597507)) (node (lf 1941731) (lf 140752253567002) (lf 1941731) (lf 1941731)) (lf 3309929))) (node (node (node (lf 1089541) (lf 1144001175831429150) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 95665565122606) (lf 11745468587) (lf 11745468587)) (node (lf 114912724033677) (lf 846773493613166640) (lf 114912724033677) (lf 114912724033677)) (lf 1859795)) (node (node (lf 774698310208405636) (lf 139646433230853) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715618958) (lf 138546787385398) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48934106587159) (lf 792710503452540940) (lf 48934106587159) (lf 48934106587159)) (lf 3383707)) (node (node (lf 1253401) (lf 102262634922012) (lf 1253401) (lf 1253401)) (node (lf 4094124077) (lf 125351037239386) (lf 4094124077) (lf 4094124077)) (node (lf 130307766132933) (lf 828746997589819412) (lf 130307766132933) (lf 130307766132933)) (lf 3473723)) (node (node (lf 237593) (lf 1026907583170691102) (lf 237593) (lf 237593)) (node (lf 8412634141899923931268) (lf 103360737280020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389500973) (lf 990895283255083046) (lf 8389500973) (lf 8389500973)) (lf 3449251))) (node (node (node (lf 1630343) (lf 95666437832750) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 963865984212058158) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436465167) (lf 1022431476971077688) (lf 5436465167) (lf 5436465167)) (lf 7986798647)) (node (node (lf 7600770206283894702214) (lf 86867458637852) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3691405347) (lf 963872581281824826) (lf 3691405347) (lf 3691405347)) (node (lf 1108004270018969750) (lf 7969687071156861091852) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3326223)) (node (node (lf 32437673631771) (lf 117655797940252) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341815) (lf 1135033558256894048) (lf 4228341815) (lf 4228341815)) (node (lf 131407143297191) (lf 120959030247444) (lf 131407143297191) (lf 131407143297191)) (lf 3260743)) (node (node (lf 88255274378863047984037892) (lf 927836086473244716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489772093574) (lf 1022424877619511318) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8523735119) (lf 990899681972748336) (lf 8523735119) (lf 8523735119)) (lf 3473791))) (node (node (node (lf 1253509) (lf 918836587491065914) (lf 1253509) (lf 1253509)) (node (lf 103915460010125) (lf 9371981913024715604014) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396644407632502292552) (lf 140750105632828) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 1007675)) (node (node (lf 14026940559) (lf 1035922479140667420) (lf 14026940559) (lf 14026940559)) (node (lf 34638441930775) (lf 963882476886474828) (lf 34638441930775) (lf 34638441930775)) (node (lf 6510272591) (lf 8560136003903971360780) (lf 6510272591) (lf 6510272591)) (lf 3178785)) (node (node (lf 4093878299) (lf 1135032458745249820) (lf 4093878299) (lf 4093878299)) (node (lf 140200551866543) (lf 1022418279878557708) (lf 140200551866543) (lf 140200551866543)) (node (lf 15638257833) (lf 7010510430214329516058) (lf 15638257833) (lf 15638257833)) (lf 3391835)) (node (node (lf 127005338427555) (lf 7896125292435443646508) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012103) (lf 1022431474957811738) (lf 15638012103) (lf 15638012103)) (node (lf 16040730801) (lf 990900782021263416) (lf 16040730801) (lf 16040730801)) (lf 112159112134684)))) (node (node (node (node (lf 1204357) (lf 774706006386376734) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 1135001672419639340) (lf 15637749927) (lf 15637749927)) (node (lf 12249124497688531386436) (lf 1022418281623388198) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974947) (lf 140752253861950) (lf 974947) (lf 974947))) (node (node (lf 10403045515) (lf 8926265434) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155303) (lf 1035945568885194806) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134467) (lf 1044959922079203408) (lf 14430134467) (lf 14430134467)) (lf 1153061709118619838)) (node (node (lf 47832447049751) (lf 6442893340) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916399648939) (lf 1144027563506270286) (lf 103916399648939) (lf 103916399648939)) (node (lf 827491) (lf 1153024868229808142) (lf 827491) (lf 827491)) (lf 3457327)) (node (node (lf 2080563215) (lf 837756398552432670) (lf 2080563215) (lf 2080563215)) (node (lf 13624729795) (lf 1022425976594284558) (lf 13624729795) (lf 13624729795)) (node (lf 1958091) (lf 7969822192339821985828) (lf 1958091) (lf 1958091)) (lf 3457387))) (node (node (node (lf 565253) (lf 918828890909671468) (lf 565253) (lf 565253)) (node (lf 11745452195) (lf 7896044228741662457902) (lf 11745452195) (lf 11745452195)) (node (lf 121509793800333) (lf 1022431476434206768) (lf 121509793800333) (lf 121509793800333)) (lf 8389599349)) (node (node (lf 918828891648401540) (lf 1035953267547095140) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288719377) (lf 1144039658134208566) (lf 3288719377) (lf 3288719377)) (node (lf 5839052823) (lf 936825693675880460) (lf 5839052823) (lf 5839052823)) (lf 3260681)) (node (node (lf 5972893719) (lf 112156629106716) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860077) (lf 139646433230938) (lf 68723570860077) (lf 68723570860077)) (node (lf 1062975421309026468) (lf 972862187813158932) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3350935)) (node (node (lf 794641) (lf 1035914782559698974) (lf 794641) (lf 794641)) (node (lf 98531217785703672605851654) (lf 124808529051668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941709) (lf 990906278371524646) (lf 1941709) (lf 1941709)) (lf 3219847))) (node (node (node (lf 204817) (lf 95666438078510) (lf 204817) (lf 204817)) (node (lf 97318390292645) (lf 95663954804782) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967751) (lf 140752723574840) (lf 131405666967751) (lf 131405666967751)) (lf 16577781975)) (node (node (lf 1187857) (lf 86869471903772) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 102261024571450) (lf 12550824099) (lf 12550824099)) (node (lf 12691792317210438467608) (lf 7010510422517748121612) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3277077)) (node (node (lf 50031738707979) (lf 125351037190172) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228309039) (lf 1144052852273938528) (lf 4228309039) (lf 4228309039)) (node (lf 8781695141208057757862) (lf 7010456384819777716246) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457357)) (node (node (lf 15369281699) (lf 1026915279751790636) (lf 15369281699) (lf 15369281699)) (node (lf 5436416071) (lf 124809334931478) (lf 5436416071) (lf 5436416071)) (node (lf 2089199) (lf 1153035865627951152) (lf 2089199) (lf 2089199)) (lf 125353386082309))) (node (node (node (lf 1384593) (lf 1026922978548154426) (lf 1384593) (lf 1384593)) (node (lf 6936768500368374268044) (lf 963872580610506806) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396644407632502259728) (lf 1022431477373730878) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2072701)) (node (node (lf 1204243) (lf 95661135872028) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 1035940071327137868) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510207007) (lf 990900779068473356) (lf 6510207007) (lf 6510207007)) (lf 3326241)) (node (node (lf 1946329101) (lf 1144040757645852700) (lf 1946329101) (lf 1946329101)) (node (lf 139650796044462) (lf 1022424876948422668) (lf 139650796044462) (lf 139650796044462)) (node (lf 909421) (lf 1153018271965249562) (lf 909421) (lf 909421)) (lf 3162463)) (node (node (lf 1035923583082487942) (lf 9298077842039919706156) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564335817) (lf 1044959918455324698) (lf 14564335817) (lf 14564335817)) (node (lf 15906513073) (lf 990896384243122236) (lf 15906513073) (lf 15906513073)) (lf 8926265372))))) (node (node (node (node (node (lf 548869) (lf 126450682527751) (lf 548869) (lf 548869)) (node (lf 3825541159) (lf 8486466138791496826924) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 1022418281489170468) (lf 6107537483) (lf 6107537483)) (node (lf 1153052362330144976) (lf 7969930291925018607676) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 7379454317793767374980) (lf 113258623877198) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488437388) (lf 1135009369000722486) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448465) (lf 1022435875822960708) (lf 14027448465) (lf 14027448465)) (lf 14020088513050675347516)) (node (node (lf 10403111059) (lf 95663551791132) (lf 10403111059) (lf 10403111059)) (node (lf 8120639543) (lf 963883576398102606) (lf 8120639543) (lf 8120639543)) (node (lf 8523571279) (lf 140752253452300) (lf 8523571279) (lf 8523571279)) (lf 3162407)) (node (node (lf 1302559) (lf 774706003769131038) (lf 1302559) (lf 1302559)) (node (lf 516153) (lf 1044959917515800588) (lf 516153) (lf 516153)) (node (lf 909411) (lf 7010609509406131847194) (lf 909411) (lf 909411)) (lf 3457381))) (node (node (node (lf 1204363) (lf 86867861291013) (lf 1204363) (lf 1204363)) (node (lf 15637815465) (lf 9298194935630231552044) (lf 15637815465) (lf 15637815465)) (node (lf 121510062301387) (lf 1022425978204897318) (lf 121510062301387) (lf 121510062301387)) (lf 2056439)) (node (node (lf 7453250302387237781643) (lf 126452763508832) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015105904783) (lf 126450683035702) (lf 105015105904783) (lf 105015105904783)) (node (lf 120960776290500) (lf 127558584336488) (lf 120960776290500) (lf 120960776290500)) (lf 3162371)) (node (node (lf 118208171548823) (lf 918836583665713180) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015911211163) (lf 1035945568885276758) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892579) (lf 140752253468686) (lf 1892579) (lf 1892579)) (lf 3408183)) (node (node (lf 855771350710796430) (lf 927828391100006430) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11953832472922519257092) (lf 140752723230734) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1663147) (lf 1153018272770555942) (lf 1663147) (lf 1663147)) (lf 3359091))) (node (node (node (lf 122887) (lf 1035922481221517356) (lf 122887) (lf 122887)) (node (lf 6862972516324592599178) (lf 918829987938271278) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707800064226900869260) (lf 140752723509296) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8121147495)) (node (node (lf 81605370723245044590043142) (lf 139646903238776) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11879702697) (lf 7896125300132025040954) (lf 11879702697) (lf 11879702697)) (node (lf 135804250415255) (lf 6936651388628737638412) (lf 135804250415255) (lf 135804250415255)) (lf 3244301)) (node (node (lf 729113) (lf 113257751363612) (lf 729113) (lf 729113)) (node (lf 68723570745373) (lf 138546787582042) (lf 68723570745373) (lf 68723570745373)) (node (lf 108203214782563847118798886) (lf 120958090608660) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3547567)) (node (node (lf 12013838499) (lf 783720896786710572) (lf 12013838499) (lf 12013838499)) (node (lf 118211393151171) (lf 17181728788) (lf 118211393151171) (lf 118211393151171)) (node (lf 16980484301) (lf 1153022671488221232) (lf 16980484301) (lf 16980484301)) (lf 3473789))) (node (node (node (lf 598057) (lf 9060483126) (lf 598057) (lf 598057)) (node (lf 103915460059277) (lf 1035923578652721198) (lf 103915460059277) (lf 103915460059277)) (node (lf 1071971074416656582) (lf 936852083230507068) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 13872496543863466164280)) (node (node (lf 3288473613) (lf 837764092583575580) (lf 3288473613) (lf 3288473613)) (node (lf 12685090981) (lf 102262635233338) (lf 12685090981) (lf 12685090981)) (node (lf 12765696388194831515674) (lf 6936804511016068513804) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227927)) (node (node (lf 86871821664394) (lf 125351037239324) (lf 86871821664394) (lf 86871821664394)) (node (lf 8523341855) (lf 1022395190134030348) (lf 8523341855) (lf 8523341855)) (node (lf 66527500755017) (lf 1153018271696814102) (lf 66527500755017) (lf 66527500755017)) (lf 3178841)) (node (node (lf 1368103) (lf 7600896322462261133356) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 1022418280818081818) (lf 7047028805) (lf 7047028805)) (node (lf 16040911023) (lf 7010609525898806263864) (lf 16040911023) (lf 16040911023)) (lf 86870478536732)))) (node (node (node (node (lf 155659) (lf 9060679708) (lf 155659) (lf 155659)) (node (lf 7046766629) (lf 94564443177004) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 1022424878559035428) (lf 13758980235) (lf 13758980235)) (node (lf 1153052362061512880) (lf 1153040264479834172) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1812062219) (lf 117656670437462) (lf 1812062219) (lf 1812062219)) (node (lf 34637770711055) (lf 112156629106742) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 1022431477910601798) (lf 1728595) (lf 1728595)) (lf 1139548160517701820)) (node (node (lf 14161240211) (lf 95665565057052) (lf 14161240211) (lf 14161240211)) (node (lf 34638710399003) (lf 113257751461966) (lf 34638710399003) (lf 34638710399003)) (node (lf 8523538463) (lf 7010438366023221690382) (lf 8523538463) (lf 8523538463)) (lf 3309863)) (node (node (lf 253979) (lf 9371729702649489375262) (lf 253979) (lf 253979)) (node (lf 499761) (lf 1022401787338113038) (lf 499761) (lf 499761)) (node (lf 614443) (lf 1153025968546758682) (lf 614443) (lf 614443)) (lf 3457383))) (node (node (node (lf 1597587) (lf 1035914784774340638) (lf 1597587) (lf 1597587)) (node (lf 3959791659) (lf 95663551856686) (lf 3959791659) (lf 3959791659)) (node (lf 121509793849485) (lf 1044959919260631078) (lf 121509793849485) (lf 121509793849485)) (lf 2056419)) (node (node (lf 81000833945388945089052676) (lf 9060679776) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 125351037239350) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14765719748) (lf 693631310173995020) (lf 14765719748) (lf 14765719748)) (lf 3416479)) (node (node (lf 963853893275631750) (lf 102261024309276) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224218816401005428890) (lf 8486529212276024311894) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731139018789) (lf 891795194289242132) (lf 57731139018789) (lf 57731139018789)) (lf 3359035)) (node (node (lf 104464276177038) (lf 8486466131094915432478) (lf 104464276177038) (lf 104464276177038)) (node (lf 15369543875) (lf 124805710135316) (lf 15369543875) (lf 15369543875)) (node (lf 7315693645) (lf 8560118003799113007142) (lf 7315693645) (lf 7315693645)) (lf 3375481))) (node (node (node (lf 1171591) (lf 837765197128482862) (lf 1171591) (lf 1171591)) (node (lf 33538393350157) (lf 927837187193028654) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 1022421581366280248) (lf 1695823) (lf 1695823)) (lf 8523800663)) (node (node (lf 113810124955787) (lf 837756396002066460) (lf 113810124955787) (lf 113810124955787)) (node (lf 797232803100295312) (lf 927843784262795322) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 972895731106496662) (lf 6936669403027247153164) (lf 972895731106496662) (lf 972895731106496662)) (lf 3211535)) (node (node (lf 14564139161) (lf 117654187327516) (lf 14564139161) (lf 14564139161)) (node (lf 16980091053) (lf 1135032458745249888) (lf 16980091053) (lf 16980091053)) (node (lf 135805324288199) (lf 855787287454646292) (lf 135805324288199) (lf 135805324288199)) (lf 3162439)) (node (node (lf 8338730055520019054755) (lf 783720901215895596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7896134315035445444742) (lf 1022408384944848918) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8523735143) (lf 1153024870511509552) (lf 8523735143) (lf 8523735143)) (lf 3383707))) (node (node (node (lf 1384583) (lf 138547525812278) (lf 1384583) (lf 1384583)) (node (lf 103915728511117) (lf 1026916380605972526) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071970524325265550) (lf 124809335242812) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1024123)) (node (node (lf 5436219409) (lf 94564040146972) (lf 5436219409) (lf 5436219409)) (node (lf 12617924772) (lf 1135009369001230394) (lf 12617924772) (lf 12617924772)) (node (lf 6510305359) (lf 7010609501709550452748) (lf 6510305359) (lf 6510305359)) (lf 3162395)) (node (node (lf 837756402512576650) (lf 139646433230876) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216672815) (lf 1022407284762116108) (lf 69823216672815) (lf 69823216672815)) (node (lf 108807751456828358694338600) (lf 7674701301061115166742) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3293529)) (node (node (lf 88859811120682653817520134) (lf 8486340038001930223660) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512069) (lf 1130507970409906202) (lf 13490512069) (lf 13490512069)) (node (lf 17248936169) (lf 7969849224932702535736) (lf 17248936169) (lf 17248936169)) (lf 9060139036)))) (node (node (node (node (lf 548899) (lf 139646903238684) (lf 548899) (lf 548899)) (node (lf 11342766245) (lf 1026915279752134700) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 1044959919126413348) (lf 1679437) (lf 1679437)) (node (lf 958563) (lf 990906279982137406) (lf 958563) (lf 958563))) (node (node (lf 10403029131) (lf 117656804851798) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 1144027563506122806) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1761491) (lf 140752723689542) (lf 1761491) (lf 1761491)) (lf 141304358887615)) (node (node (lf 1243008891927830532) (lf 113254932594716) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 105016045559987) (lf 1035941170838765646) (lf 105016045559987) (lf 105016045559987)) (node (lf 794713) (lf 1153012773601722382) (lf 794713) (lf 794713)) (lf 3457325)) (node (node (lf 4228112399) (lf 86867861487646) (lf 4228112399) (lf 4228112399)) (node (lf 4765294659) (lf 846754801915494414) (lf 4765294659) (lf 4765294659)) (node (lf 1941707) (lf 990883188492779556) (lf 1941707) (lf 1941707)) (lf 3359083))) (node (node (node (lf 106501) (lf 783720902088310828) (lf 106501) (lf 106501)) (node (lf 11611234467) (lf 1135002771930923054) (lf 11611234467) (lf 11611234467)) (node (lf 130306960662733) (lf 1022420481317765168) (lf 130306960662733) (lf 130306960662733)) (lf 1859763)) (node (node (lf 918813498284261508) (lf 139646903238752) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959233624260750) (lf 139646433230902) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973401671) (lf 846753699786293260) (lf 5973401671) (lf 5973401671)) (lf 3178761)) (node (node (lf 1677910037) (lf 1135009369000722460) (lf 1677910037) (lf 1677910037)) (node (lf 4094124061) (lf 126450683084890) (lf 4094124061) (lf 4094124061)) (node (lf 128108474179749) (lf 846761396367736852) (lf 128108474179749) (lf 128108474179749)) (lf 3506491)) (node (node (lf 237585) (lf 1134993975838195742) (lf 237585) (lf 237585)) (node (lf 1630279) (lf 124807186710548) (lf 1630279) (lf 1630279)) (node (lf 7315497005) (lf 1153024869840420902) (lf 7315497005) (lf 7315497005)) (lf 3473785))) (node (node (node (lf 139271) (lf 95666437881902) (lf 139271) (lf 139271)) (node (lf 90673421238059478307651596) (lf 963865985822670894) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302181903) (lf 1022435875017654328) (lf 5302181903) (lf 5302181903)) (lf 7986667575)) (node (node (lf 7600842263877932630150) (lf 86867861291036) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1532083) (lf 8412679170193105797178) (lf 1532083) (lf 1532083)) (node (lf 1108003719927611542) (lf 990876589812301836) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3178773)) (node (node (lf 50029859676187) (lf 1135024762163740700) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341807) (lf 1144040757645852768) (lf 4228341807) (lf 4228341807)) (node (lf 135805189808295) (lf 140750239547412) (lf 135805189808295) (lf 135805189808295)) (lf 3293511)) (node (node (lf 10773348921001831055364) (lf 963864884029079596) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486466157489704943750) (lf 1022425977131155478) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523735087) (lf 1153029268558086192) (lf 8523735087) (lf 8523735087)) (lf 3539327))) (node (node (node (lf 1384581) (lf 927843786745823290) (lf 1384581) (lf 1384581)) (node (lf 130304812884133) (lf 1135002771931463726) (lf 130304812884133) (lf 130304812884133)) (node (lf 101553310987325458780586000) (lf 140752723607612) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2072827)) (node (node (lf 11879456909) (lf 94566053412892) (lf 11879456909) (lf 11879456909)) (node (lf 31339772698647) (lf 963882478497087564) (lf 31339772698647) (lf 31339772698647)) (node (lf 8523620439) (lf 1153024868095590412) (lf 8523620439) (lf 8523620439)) (lf 3211553)) (node (node (lf 15944730714125) (lf 1144039658134208540) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866527) (lf 846753702403866636) (lf 140200551866527) (lf 140200551866527)) (node (lf 15638241481) (lf 990883187821690906) (lf 15638241481) (lf 15638241481)) (lf 3473755)) (node (node (lf 783718705347707014) (lf 918828888023990316) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027399365) (lf 1022435873004388378) (lf 14027399365) (lf 14027399365)) (node (lf 17248919785) (lf 990906279579484216) (lf 17248919785) (lf 17248919785)) (lf 117656804573212)))) (node (node (node (node (lf 1335429) (lf 86870478733342) (lf 1335429) (lf 1335429)) (node (lf 11879653541) (lf 1144008871808598060) (lf 11879653541) (lf 11879653541)) (node (lf 100344827885064449117683724) (lf 846767996055027750) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 974899) (lf 1153035867104346182) (lf 974899) (lf 974899))) (node (node (lf 11476787339) (lf 9060483162) (lf 11476787339) (lf 11476787339)) (node (lf 97318524477583) (lf 117655797940278) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134419) (lf 140752723771472) (lf 14430134419) (lf 14430134419)) (lf 1153061709118554302)) (node (node (lf 84022336846697872777953286) (lf 126450682740764) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916399648923) (lf 1144027563506466894) (lf 103916399648923) (lf 103916399648923)) (node (lf 843875) (lf 1153025967741452302) (lf 843875) (lf 843875)) (lf 3522863)) (node (node (lf 87421577519247) (lf 9297996769550045495326) (lf 87421577519247) (lf 87421577519247)) (node (lf 14161600707) (lf 1022431474152505358) (lf 14161600707) (lf 14161600707)) (node (lf 1958059) (lf 1153024869706203172) (lf 1958059) (lf 1958059)) (lf 3506539))) (node (node (node (lf 1155205) (lf 927836090164428844) (lf 1155205) (lf 1155205)) (node (lf 12550791339) (lf 837765194645454894) (lf 12550791339) (lf 12550791339)) (node (lf 130305886822541) (lf 124809335144496) (lf 130305886822541) (lf 130305886822541)) (lf 8121131109)) (node (node (lf 1171471) (lf 1035953267681312868) (lf 1171471) (lf 1171471)) (node (lf 3288703017) (lf 1135033558256894006) (lf 3288703017) (lf 3288703017)) (node (lf 119311441748167) (lf 972854491231715340) (lf 119311441748167) (lf 119311441748167)) (lf 3293449)) (node (node (lf 204821) (lf 112158239719452) (lf 204821) (lf 204821)) (node (lf 68723570860061) (lf 1035953265466703962) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 120956614033428) (lf 1892455) (lf 1892455)) (lf 3375425)) (node (node (lf 10625756948515482959888) (lf 86869472444446) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 98531217821732469624815622) (lf 124809065988116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941677) (lf 6936804530807277813808) (lf 1941677) (lf 1941677)) (lf 3375485))) (node (node (node (lf 335889) (lf 1144009971790233646) (lf 335889) (lf 335889)) (node (lf 103915728511147) (lf 95665565417518) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858267791) (lf 855787289937690684) (lf 114912858267791) (lf 114912858267791)) (lf 139654554501334)) (node (node (lf 1140973581) (lf 1134993975837704220) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 102262635184186) (lf 12550824083) (lf 12550824083)) (node (lf 12691900407449987383320) (lf 6936768482219049484300) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3293461)) (node (node (lf 85232590831888008332066826) (lf 126450683035676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228309023) (lf 1135032458745413732) (lf 4228309023) (lf 4228309023)) (node (lf 9076870067985174806694) (lf 7305604289999667413014) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490125)) (node (node (lf 11611218085) (lf 94566053494828) (lf 11611218085) (lf 11611218085)) (node (lf 5973286983) (lf 1044959918186889238) (lf 5973286983) (lf 5973286983)) (node (lf 1958095) (lf 1153040263674527792) (lf 1958095) (lf 1958095)) (lf 126452897726469))) (node (node (node (lf 1646737) (lf 102263507845178) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486564) (lf 102260621656118) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632368042000) (lf 124809335259198) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1711436586065756268)) (node (node (lf 1543675923) (lf 837765192095219740) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 112158239883340) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8523620383) (lf 990906276626694156) (lf 8523620383) (lf 8523620383)) (lf 3178789)) (node (node (lf 4093878293) (lf 138546787581980) (lf 4093878293) (lf 4093878293)) (node (lf 139650796044446) (lf 1022425976460066828) (lf 139650796044446) (lf 139650796044446)) (node (lf 893027) (lf 6936804518712649908250) (lf 893027) (lf 893027)) (lf 3318163)) (node (node (lf 1035923583015338118) (lf 927836087681400876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638077641) (lf 140752723329050) (lf 15638077641) (lf 15638077641)) (node (lf 17248886993) (lf 1153025970828460092) (lf 17248886993) (lf 17248886993)) (lf 6442680327))))) (node (node (node (node (node (lf 90119) (lf 126452897726492) (lf 90119) (lf 90119)) (node (lf 7046766631) (lf 963864886311043116) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 846766896543399972) (lf 6107553867) (lf 6107553867)) (node (lf 1153052362330144944) (lf 990906279847919676) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1138699) (lf 113258623926350) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 1144016568389681206) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 124809335308356) (lf 14027432137) (lf 14027432137)) (lf 141304224522429)) (node (node (lf 12013723795) (lf 95663954444316) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136281) (lf 8412679181188222074958) (lf 66524279136281) (lf 66524279136281)) (node (lf 6107553823) (lf 140747017977870) (lf 6107553823) (lf 6107553823)) (lf 3211559)) (node (node (lf 2080595991) (lf 7600842271570151194654) (lf 2080595991) (lf 2080595991)) (node (lf 516145) (lf 140752723214348) (lf 516145) (lf 516145)) (node (lf 909387) (lf 990895282449776666) (lf 909387) (lf 909387)) (lf 3359079))) (node (node (node (lf 1335435) (lf 86870344859678) (lf 1335435) (lf 1335435)) (node (lf 15637881001) (lf 1135001672419835948) (lf 15637881001) (lf 15637881001)) (node (lf 114912724082829) (lf 1022431475763118118) (lf 114912724082829) (lf 114912724082829)) (lf 2023651)) (node (node (lf 1155085) (lf 126450683084807) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 8053801014) (lf 105015105872015) (lf 105015105872015)) (node (lf 14765719762) (lf 17181728988) (lf 14765719762) (lf 14765719762)) (lf 3195139)) (node (node (lf 118208171532435) (lf 927843783054671900) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150620029098) (lf 117655798022230) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859779) (lf 1153049057485979662) (lf 1859779) (lf 1859779)) (lf 3424567)) (node (node (lf 87421510402190) (lf 9371873817837565493278) (lf 87421510402190) (lf 87421510402190)) (node (lf 11953940559313576148996) (lf 140754333843470) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9224444023323630321834) (lf 6936804525309719674918) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424627))) (node (node (node (lf 188423) (lf 1135001673023848492) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 9298077843139431333934) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 140749300523056) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8121147479)) (node (node (lf 96217938927759) (lf 774706000279355420) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702673) (lf 918836585008037946) (lf 11879702673) (lf 11879702673)) (node (lf 118211661586583) (lf 7305586270103599759372) (lf 118211661586583) (lf 118211661586583)) (lf 3260685)) (node (node (lf 5973155865) (lf 1135020364117164060) (lf 5973155865) (lf 5973155865)) (node (lf 12685107373) (lf 139646433427546) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563297027211302) (lf 140749299908628) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3195205)) (node (node (lf 11476983971) (lf 6862972516317008347180) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 17181925396) (lf 127007486173379) (lf 127007486173379)) (node (lf 16980484269) (lf 7010609521500759752752) (lf 16980484269) (lf 16980484269)) (lf 3506557))) (node (node (node (lf 79791760605869320014184452) (lf 125353251864630) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915728511141) (lf 95665565466670) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781587041621250719886) (lf 1022431477239513148) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 13872496543863466033208)) (node (node (lf 5435957261) (lf 918828887084204060) (lf 5435957261) (lf 5435957261)) (node (lf 103366442500260) (lf 1135009369001033786) (lf 103366442500260) (lf 103366442500260)) (node (lf 16980353229) (lf 7010591487311040937996) (lf 16980353229) (lf 16980353229)) (lf 3277079)) (node (node (lf 102265185853586) (lf 126450683084828) (lf 102265185853586) (lf 102265185853586)) (node (lf 34638576148527) (lf 124803965157388) (lf 34638576148527) (lf 34638576148527)) (node (lf 66527500754985) (lf 7674674279463350894614) (lf 66527500754985) (lf 66527500754985)) (lf 3211609)) (node (node (lf 56628540203047) (lf 7896044227642150830124) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973352521) (lf 846761398985261082) (lf 5973352521) (lf 5973352521)) (node (lf 17114718415) (lf 990895284463042616) (lf 17114718415) (lf 17114718415)) (lf 94567060045852)))) (node (node (node (node (lf 286731) (lf 138547391594524) (lf 286731) (lf 286731)) (node (lf 3825606697) (lf 94566053789740) (lf 3825606697) (lf 3825606697)) (node (lf 13893198019) (lf 1022425978070679588) (lf 13893198019) (lf 13893198019)) (node (lf 1153051262549885104) (lf 140752253845564) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 5033287691) (lf 117656804655190) (lf 5033287691) (lf 5033287691)) (node (lf 91276186993368266130636814) (lf 1135019264605519926) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6107619411) (lf 1022435875957178438) (lf 6107619411) (lf 6107619411)) (lf 2089087)) (node (node (lf 945853788618670227) (lf 1135002771930857500) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 94905178124558541550665770) (lf 1135020364117262414) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523472927) (lf 990874390923231246) (lf 8523472927) (lf 8523472927)) (lf 3326247)) (node (node (lf 2080563215) (lf 837756396002263070) (lf 2080563215) (lf 2080563215)) (node (lf 466993) (lf 1022408384407977998) (lf 466993) (lf 466993)) (node (lf 109412288176133264657432618) (lf 990899680496353306) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539303))) (node (node (node (lf 1597603) (lf 86870479274014) (lf 1597603) (lf 1597603)) (node (lf 3959808043) (lf 95663954509870) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301381) (lf 140752723427366) (lf 121510062301381) (lf 121510062301381)) (lf 2056403)) (node (node (lf 112711552835723) (lf 138547391594592) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781442908838841073806) (lf 126450683084854) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1761367) (lf 738667307118788620) (lf 1761367) (lf 1761367)) (lf 3514795)) (node (node (lf 963857191877664902) (lf 1026922976333217820) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9224227823600260169882) (lf 9298185951520720978006) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280644) (lf 120956345565204) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391803)) (node (node (lf 253981) (lf 9371909846634584522782) (lf 253981) (lf 253981)) (node (lf 15369576645) (lf 124806381305876) (lf 15369576645) (lf 15369576645)) (node (lf 7315693613) (lf 1153022670817132582) (lf 7315693613) (lf 7315693613)) (lf 3408249))) (node (node (node (lf 1237127) (lf 918829990421299246) (lf 1237127) (lf 1237127)) (node (lf 33538124849165) (lf 9371873826633658515502) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436465223) (lf 1022424879901212728) (lf 5436465223) (lf 5436465223)) (lf 8523800631)) (node (node (lf 113811198828687) (lf 918821190502694940) (lf 113811198828687) (lf 113811198828687)) (node (lf 1466419) (lf 9371873833230728282170) (lf 1466419) (lf 1466419)) (node (lf 1108004270019068054) (lf 7010456379322219577356) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3244303)) (node (node (lf 118759605084310) (lf 1026938369496236060) (lf 118759605084310) (lf 118759605084310)) (node (lf 138551150198956) (lf 1144039658134208608) (lf 138551150198956) (lf 138551150198956)) (node (lf 135805324288167) (lf 120958896013332) (lf 135805324288167) (lf 135805324288167)) (lf 3211591)) (node (node (lf 1351717) (lf 9297942734051098345516) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 1022418280549646358) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927759) (lf 990896383437815856) (lf 7449927759) (lf 7449927759)) (lf 3408255))) (node (node (node (lf 1646727) (lf 139646903238710) (lf 1646727) (lf 1646727)) (node (lf 130304812916909) (lf 9298185929530488422446) (lf 130304812916909) (lf 130304812916909)) (node (lf 1712209) (lf 1044938474623098940) (lf 1712209) (lf 1712209)) (lf 1040507)) (node (node (lf 9731956877) (lf 94564442800156) (lf 9731956877) (lf 9731956877)) (node (lf 12617973924) (lf 1144016568390189114) (lf 12617973924) (lf 12617973924)) (node (lf 8523620443) (lf 7969840193544191967244) (lf 8523620443) (lf 8523620443)) (lf 3277083)) (node (node (lf 1946378261) (lf 1035953265466703900) (lf 1946378261) (lf 1946378261)) (node (lf 96114251522628260181950494) (lf 1022408384273760268) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15638257893) (lf 1153025968278323222) (lf 15638257893) (lf 15638257893)) (lf 3342681)) (node (node (lf 88859811120685952419553286) (lf 837764096744439852) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399367) (lf 1022424877887946778) (lf 14027399367) (lf 14027399367)) (node (lf 17248936145) (lf 990896383974686776) (lf 17248936145) (lf 17248936145)) (lf 102263507337244)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646432673799) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 1035922479141093420) (lf 11879653543) (lf 11879653543)) (node (lf 42336231399437) (lf 140752723410980) (lf 42336231399437) (lf 42336231399437)) (node (lf 958547) (lf 990910678028714046) (lf 958547) (lf 958547))) (node (node (lf 11476770955) (lf 1144031962157006934) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155307) (lf 117653784674358) (lf 105015240155307) (lf 105015240155307)) (node (lf 1728707) (lf 1022435876628267088) (lf 1728707) (lf 1728707)) (lf 1153061709118619886)) (node (node (lf 1237015) (lf 117653515976732) (lf 1237015) (lf 1237015)) (node (lf 105016045559979) (lf 113257751511118) (lf 105016045559979) (lf 105016045559979)) (node (lf 794705) (lf 1153018271159943182) (lf 794705) (lf 794705)) (lf 3522861)) (node (node (lf 253967) (lf 86869472100382) (lf 253967) (lf 253967)) (node (lf 13356277955) (lf 1022420479036063758) (lf 13356277955) (lf 13356277955)) (node (lf 1941675) (lf 7231916400593078714404) (lf 1941675) (lf 1941675)) (lf 3391851))) (node (node (node (lf 172037) (lf 94566925910060) (lf 172037) (lf 172037)) (node (lf 12550774955) (lf 1144009971319881774) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301325) (lf 1022424879364341808) (lf 121510062301325) (lf 121510062301325)) (lf 1728691)) (node (node (lf 7527046280383705464964) (lf 139646433230855) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 1035953265466703926) (lf 1450033) (lf 1450033)) (node (lf 5973401623) (lf 855760899175251980) (lf 5973401623) (lf 5973401623)) (lf 3211529)) (node (node (lf 204823) (lf 1144016568389681180) (lf 204823) (lf 204823)) (node (lf 8389107771) (lf 8053850202) (lf 8389107771) (lf 8389107771)) (node (lf 1062977070778040516) (lf 855768595756695572) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3522875)) (node (node (lf 794653) (lf 1144001175227154462) (lf 794653) (lf 794653)) (node (lf 56630687948871) (lf 124807723646996) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941733) (lf 7674701309857208188966) (lf 1941733) (lf 1941733)) (lf 3539321))) (node (node (node (lf 204807) (lf 95666572099630) (lf 204807) (lf 204807)) (node (lf 90673421238057828838834188) (lf 9298122879135705120814) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858300615) (lf 124809335210040) (lf 114912858300615) (lf 114912858300615)) (lf 17114783975)) (node (node (lf 7600842271574581174406) (lf 1026907583170199580) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1466531) (lf 963872582892437562) (lf 1466531) (lf 1466531)) (node (lf 1777753) (lf 1153006176397639692) (lf 1777753) (lf 1777753)) (lf 3195157)) (node (node (lf 50031738724379) (lf 1144031961552699420) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341791) (lf 138546787582048) (lf 4228341791) (lf 4228341791)) (node (lf 9076870068535266394310) (lf 120959567183892) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342663)) (node (node (lf 11342749859) (lf 94564040228908) (lf 11342749859) (lf 11342749859)) (node (lf 1646665) (lf 1022431474689376278) (lf 1646665) (lf 1646665)) (node (lf 7449731119) (lf 1153030368069730352) (lf 7449731119) (lf 7449731119)) (lf 95666437472263))) (node (node (node (lf 1646725) (lf 102263507599418) (lf 1646725) (lf 1646725)) (node (lf 130303739076749) (lf 1144009971320422446) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396576851988690042896) (lf 140754334220348) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2089211)) (node (node (lf 14026940557) (lf 1135001672419213340) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 112156629221452) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510272543) (lf 990896381021896716) (lf 6510272543) (lf 6510272543)) (lf 3244321)) (node (node (lf 33537051025429) (lf 126451891093532) (lf 33537051025429) (lf 33537051025429)) (node (lf 140200551768223) (lf 1022420478901846028) (lf 140200551768223) (lf 140200551768223)) (node (lf 15638241449) (lf 7010555466210603302938) (lf 15638241449) (lf 15638241449)) (lf 3490139)) (node (node (lf 8486285992611741450374) (lf 918828888426643500) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270277) (lf 124809334964250) (lf 14564270277) (lf 14564270277)) (node (lf 17248919761) (lf 1044956072177893432) (lf 17248919761) (lf 17248919761)) (lf 8926216220)))) (node (node (node (node (lf 1138823) (lf 837756401169678366) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 1026915281094344748) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531386380) (lf 1022420480646676518) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811059) (lf 990910679236673616) (lf 811059) (lf 811059))) (node (node (lf 13624270987) (lf 125351037239301) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221927) (lf 1135024762163740726) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832836819) (lf 140754334384208) (lf 14832836819) (lf 14832836819)) (lf 1148555360443678910)) (node (node (lf 84023517438318590189256710) (lf 8053506076) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916399583387) (lf 117654187360342) (lf 103916399583387) (lf 103916399583387)) (node (lf 811075) (lf 1153030365788028942) (lf 811075) (lf 811075)) (lf 3244337)) (node (node (lf 105014032031895) (lf 9371783745845017919518) (lf 105014032031895) (lf 105014032031895)) (node (lf 14161633475) (lf 1022435872199081998) (lf 14161633475) (lf 14161633475)) (node (lf 1859787) (lf 6789194543922755797030) (lf 1859787) (lf 1859787)) (lf 3539307))) (node (node (node (lf 1351813) (lf 963864887183458348) (lf 1351813) (lf 1351813)) (node (lf 11745452171) (lf 837765196256067630) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629901) (lf 138003474677808) (lf 130306960629901) (lf 130306960629901)) (lf 8389566565)) (node (node (lf 25840603766799) (lf 125353252028516) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288702993) (lf 1144040757645852726) (lf 3288702993) (lf 3288702993)) (node (lf 119311441748119) (lf 120955674460172) (lf 119311441748119) (lf 119311441748119)) (lf 3326217)) (node (node (lf 3825410069) (lf 1144026463994478620) (lf 3825410069) (lf 3825410069)) (node (lf 4094009373) (lf 1135032458745249882) (lf 4094009373) (lf 4094009373)) (node (lf 61029942616103) (lf 140747823333396) (lf 61029942616103) (lf 61029942616103)) (lf 3408193)) (node (node (lf 2617548835) (lf 1134993975838244894) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 15235514388) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16980484325) (lf 7010591507102250238000) (lf 16980484325) (lf 16980484325)) (lf 3391869))) (node (node (node (lf 598033) (lf 1144009971924451374) (lf 598033) (lf 598033)) (node (lf 97318390292621) (lf 1135002771931217966) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967695) (lf 882808887701962812) (lf 131405666967695) (lf 131405666967695)) (lf 66528306077785)) (node (node (lf 139279) (lf 1144001175226662940) (lf 139279) (lf 139279)) (node (lf 12685090995) (lf 1135009369000984634) (lf 12685090995) (lf 12685090995)) (node (lf 14564384969) (lf 7010555458514021908492) (lf 14564384969) (lf 14564384969)) (lf 3326229)) (node (node (lf 102815008776339) (lf 8053800988) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341879) (lf 1144039658134372452) (lf 8523341879) (lf 8523341879)) (node (lf 1908841) (lf 990876590483390486) (lf 1908841) (lf 1908841)) (lf 3244369)) (node (node (lf 15369314469) (lf 1135001672419295276) (lf 15369314469) (lf 15369314469)) (node (lf 7047028807) (lf 1022407285701640218) (lf 7047028807) (lf 7047028807)) (node (lf 1958063) (lf 1044956071641022512) (lf 1958063) (lf 1958063)) (lf 86863432089605))) (node (node (node (lf 1384601) (lf 1135009369605242938) (lf 1384601) (lf 1384601)) (node (lf 8707655931444491223180) (lf 102261024309302) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448525) (lf 1044959920871243838) (lf 14027448525) (lf 14027448525)) (lf 14020088513050675347516)) (node (node (lf 1812111379) (lf 918829986595848220) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730988573316399126) (lf 1135019264605683788) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6107619407) (lf 990910674673270796) (lf 6107619407) (lf 6107619407)) (lf 3195173)) (node (node (lf 4093878285) (lf 139646433427484) (lf 4093878285) (lf 4093878285)) (node (lf 139650795946142) (lf 1022431474018287628) (lf 139650795946142) (lf 139650795946142)) (node (lf 1007725) (lf 7010591495007622332442) (lf 1007725) (lf 1007725)) (lf 3514795)) (node (node (lf 1384489) (lf 963864884297777196) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 140754333941786) (lf 15638143177) (lf 15638143177)) (node (lf 17248886961) (lf 1153029269363392572) (lf 17248886961) (lf 17248886961)) (lf 9060483100))))))
set_option maxRecDepth 524288 in
private def p27483 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36602680d88abb14942ae412b809e04aa096c04f025904c60278130825f013c09740d7809a035a068c04d01a1034e02680d2816f00f405b40bb807a02ea094c04f025114e629185388ab714942ad45598a4a15622abc5250aad0ece02083b2864f19e419343298cf20ca2195c67906550cb633c832c8a77148c29d468d8cea1a32345c6750d151a2633a86889ce301347a24adf8cda2b7a66cc5bd1e391e560288794849b01047384249849a092466c4f5d8b5618fc75446a58d4a005a7adc0d11eb302747abc09f0b4d3d562518de09ea70f44293839d0c71029631c810f01493d462d08243048218e424dc49b093a00c27a7ce090a323832052c5a10b3e029474a4f4d9bd20e3c6e64f4b9c0215046d945458b9a15127a2c0f308b23d127a4c4571e8f0e6c1e74f45813e034a56fc6710ce62b7a7a1c05309993cee79e8f3a9e8335ec0b88ce29e7f12542544f3d89f213bc5874f3b9632141459c4f3999ee05ec6a94f3782de05ec66a446b8bba11aa79ac5dd081211a2799c01f00420592798cf31035e06c44b54f31937e06dc46e4f2f8bba11fc30546858cda1a12795c51d0ba2194c7954f2d845e3ca61b58f289e57079c2a24f298baa1f2e33687ca9e4f18fc2d5867f8cda19fa38ac7a30e293c962ee86069e4708bc72846818cda1a0212ec25d0b4d39fe2ec86068f9719fc73f87ca999b0d8c1ac884c8e5b05bc0bd8ccc8d0b1a143964f218f921d0c1c84ea78cda3a9c33f44bd897a18e278fc22d0666394278ec03d007e0b0c119827e9e3716743054f198e361cca723ce470c453c5e1008c2c9e073c0c0334cc185320a841974cb9807a0104660852d19713c562ec85589e27390439e47858f461e12788c5cd0a853c3e33b867905420dea35cc7ab0d72019a37dc763037a1cec37d4f0d88f63bbe77780668f071e0c3d987c29e1705240424f09853607da783c4c303593c163b286e18f721b8236bc7bb0dad3c0e77b86b6961303f408f4b05960a13ac27684ef16112c165828b1b09fe2caa582c5010a0a2c12285cb0b0a162c7a780cb2109e62c42581c4f509f22c0a730c6771cc13bfe0a581289cf32d6c59c850116511b0e73c86c28e4f1ecc39347a78f661e9c3114efd8d9e1da63d587689df71bcc365c7b90d953be63b487ab0ded3bde3dd86c29deb011c371811e960f14042828b069de7137435dc0670d761daa777ceef0d713bc63b48eef8f561d7a776c0f3010905a60a6808482cf05a401281669dd708b419d83129dd30b0c773c5df05613b9610481d09dc716cc1a086828ef30b7416d8e9e8e6f1cdc3a287789dc31d1439b4edf8e521e363d1878c9d07163c74187329d0319cc1b48e8085270ae414947cb8f961cb4348c66f0d2218741874edd9c821ef276dc2b70559394633983531d0138ae339835702b238ac188858d1ca138ae1ab8e2a9d0b14747424ed981e2034a76bc3b70a8538fe2da80a91c7d3b5623f84669da70fe404246ed8f721bb2768c6bb00cd3b3e1ff80849d9b19e41b9869c9d9716ec302479b8f36163a764c5db0d2d1efe32c86968d5b1ab43df4ec7847a169a762c4091d87033c2344ec1892a133a3b8c7cd0ee13afe2ed869c9d7b1efc3e0873e9d7704140984eb98b72169a75bc497093200c275ac67906ea1a7a269c67906ea176c34f44cd89a618a42664eb38baa19bc327836d0d213ac62ee84649d5f17742d34ead8bba11b2755c411081e00c2754c66f0cfa3a9e38e8ea58cde192c2e686908a8f14742a34ea38a4a178c1e5865b0ab93a8635086988f2f086c10a85388f2b149429481f68d671acc3ca858e8eef163c14887970f821c62357c6af0eed1dce3e087729d3f103420580309d3b00b40b24e9b8c720e7e051839f021a00c274cc34b0b8e09f274bc78b0fa13a56293852900611d6e3d1875a9d27057c0b080309d2317247364e8f8cde1a42746c5230b7e14e2745cd5502f633e2744c0cf047a0dc4158471d9cfe1f2a358c6b10e390e261c482f88f171ecc3c54e87845e0a42742c3b70a8d3a0e3d1879a9d030b441874e7f8f9a1ef238dc7a30e351aee3d086ba9cfb0e5c1e7429f80a2152c14f81f69cf7014410b829b03e902ce01e826d016539e63dd86f49cef0b541934e758c5618dc26545538a4a154c2d34e738382078a738c5230a4e0eca737c217042a09f2736c679046e169a735c5e30812169a732c2331cc9399e0288e669cd3014410c80849ccf07e401783d09ccb17941574e6380a60fcc0424e618cf20df272fc5250cee195c31c4e5d84e6395a72dc5c904f9396618c81629caf00f405946ff8f761bfa72ac21500a207040fc4e538536014410b81fa8e9b1ee43a646858d661ef43424e518c421392727c237050609f4196809501ea02d2726c6750b7e1a2a725c57d0d0a39263de86b30e5a1e94187858b0c4515f62be85830c460c3c723c7a70f661cc2722c2570b1a10823cec75d0b1e1abc3ce4e438bd611b2720c7cd0e5938fe2388403083d38f61e2803084af16d412b4e3b85aa0bb271cc1a90542069a29bc5230a6d38de0e782b704a51d0e35887429c6b0784719c523076214ea718c7cf0e5f1f0439742578152095a717c66f0baa08ac348858f0f9e1f043cb4e2d8c7616c433f4e2b8ce205641894e29857217541b183910d221cf4713c7cd0f953896117822d1399) (q (ReplayFast.packedGroup 6 0x405423343c1881240f41e08468a07f0f9c64d43c18c4e149420480f105420f0406887c10126111281ec40908c940ee0408083061140e65ac8561169d409e03d9026a06f16ec23f85dd0d2640d48128608a06b1f04029822707e615e47a982e10a7540ce322863b0cca1ed43d7878d0d5a150c2bd867ea0630524184502fa056289c816c33713dd40ae1a0833315d940a624d84ce9d2f192c7528e970f4518be20484690a46014c80b830900f2052481483c50c5e18ac31b84ce8c5f18bc31286290b4e0274152857f06f60684120810f006118be267862f0b4e0a947a8837aa0531f041e884450a7600a40f08e56a04f01e418450258446102433b869308d20a8480c83c10f82111412f80930b4e034480ad0152047020418447c187da1f021e0c22300a6102480b83c1010a052476050218c963a947af901f8e961f4214bc5a7052e0dec73682cc83a306fc0e8501d84d2078a80dc0531ea5406615080f10599280e2d585b31405405e020803d0889404e111805308120dec1bf8679202640542d38e9106420c5c19282cd1ea601c47eb50158a4e18cc1e884690346133a809c22300fa0fb41668445068e0b54808c26905d93bbe1968eef0651403e1a2900d8b661a0a805c71d0d05402615b82aea00f1c7434050058dae1b8a801c5e30b4d40060e782569fff03bc05d4ffd8e261cfa7fdc20d1da13fe631d86809fef1b1c36d4ff5847a0cba7f9cf51064d3fc62e3834b0d153fbe2d886829fdb04140954feb86921a2a7f4c5e30cb60f2c2ab4fe78c8a1e9a7f2c5830cfd3f8e11982809fc308cc2d34fdf8bd20dcc34f4fdd83c20bb27edc3050ccd3f6675585a69faf3d441964fd58a4a196c31c4f8b8bc63e2a7e9c63b0cf93f4616a832c9f9f078429c4fcd83ce0a427e5c65b0ab13f2632981e71e563b7e76f82f89f8f0b541944fc584860caa7e1c1311d76041c1944fc18d7e1ef27dfc39709513ef62d282809f770b441884fb9829604ba7dbc21903f53ed60f38db09f6701f41d94e9b8d2a1a4c74d8e6c9f630ae41c84faf892a132a7d6c495094d3eae16a82e89f5309d42d34fa783c2170c29d4fa586921a327d1c3331f4308b41894f9f8e961cc27cec237064d3e6e16a86389ddf08f41bf44779dde11da7ccc5ab0c7e19f27cbc09d01b13e5611b8e769f2709047c8c2431d6d3e3e04b8e569f1b076413e4f8b879611927c4c6570bc21a5a7c3c5b3068219fa7c2c3210482090c75b8e5e9f071e142974f818e3a19fa7bfc39707993df633f8f7b9dba0c427bcc5e10cae0fc41ff85569eef12542524f758252009406c4f73843607d27b8c3a50e76019a3b0c7610f593dbe11e82b49edb0c041734f6b813603427b4c6ad0f5d3d9e10f83089ecb04147b1c14902513d860a684e29ebf18f42b086649eb71adc38681e884770ac4159823b03f13d2611e83269e8f026c06c4f118b6619fa784c6a70d993bae04d80d29dcb16c433e4ee38b820ec429b4ed79dba0c4a750c5e70f7d393e2e284e70d1138a60828128998313643314b098bce1a5a3e6c0f101ad1f061cb83d08f7719e472747b98cda392a2bfc04d1eb515f62bf857c8f6719bc71447b18ca23b5a2a2c51d0a891eae33c8cc08f5305f439647a5808e2c223d1c51d1e211e860288f088f3f19cc775479b80723b923ccc66d1dc51e1e33b8ea08f03025472c43138ce60c4a297c51b0a5d150e28e854283a700e40e941d5807207520e8c03903a10e9601d83a4874f00ec1d340ab806a02aa056c035015904860238120823f011c08f4123808e048a08ec0470239044e01b81128183011406040c3808a030a062c045018907ae02481ea83db01240f641e9809207a208ac037022907be02481ee822300dc08843bb80960eea1dec04b07790ee602583b8877f012c1df47138f821c4a3bfc7c10f011afe3e686be8ec31f343c346a98f421aa23a4c7a10e911c2e3d0870a8e031e8438046c78f421b1a390c7a10e411b463d086d08ea71e843b047518f421d4a384c7ab0e111b963d586e48db31eac36c47458f561d42395c7450e551c5e3a287168ebb1dfc3ae46f18efe1bc23c9c7a30f351d2e3d987b08e771cec3a5476f8e761dba3b1c73b0ec51d5e39d87568efb1df43c947238efa1c8a386c77d0e191c0e3be87028d4f1eec35347478f761d1a352c7b90d491dee3dc877a8e0b1ee438246238f52188a35fc7a50c45163e3cf858e8d7b1e642c740678d7e019a35bc6bd00cd1ad635b80668d571ad403340178d56005a354c6a9002d1a9e3538016861f19cc18743118ce60c4233ec66d0cf91a0e33686829c5b19b471644e58ce21392298c51b0a613d160298f469e6b014c7a44eff809e3bfa76cc04d1db13c562928f149e5f11fc79a4f1d8b763cba774c2331dd13afe33b8ebe9d9319dc7644ecd8bd23b323dfc6770f7d0a7e10b829e816703d405947978a461e5a73ec0531cf93a6611b8e989d1317ac7444ebb809e3aea73bc6791ced39ce10a8e729cbb025472e41f580a207d20fbc05103ed07e602881f883fb01440fe43d180a60f421eac05307a90f3e02983ce879b014c1e643d380a60f4a34dc6770d351a6633b86988d3b19dc34e46978cee1a5a34fc6770d3d07ee02881fa83c700fc0f1432f8cf20cba05cc03d017102d601e80b4839b14a40e643a18a4e0e8206ac04d01a9) (ReplayFast.packedGroup 6 0x149432d860ea13f12a421d84a69193427c46450a18b723faa307c4950c71183630785910c191ec628e87b0a13f06c4483509d8bce3ad284dc64709b2426633e90979ed2198a84ac5430cc60ed426b84caa1270f2c7f4908b09aa157477f821b005607d2848c149025d423e7b48666a11b135c267508b8796196c265508989ce1a32735c5251cd5421e77087d51d1d242e1a085b30c26421c488835f1f0e3a9c3de890b1c823c7c47e86790c72196c48185011209421e1a085b30c2619dc31c86410cb2240c48683050cfe1f0c3a5866709b2241a841c21d05991d8633187610a8541fe16c82ec9e273a3c2c4830e9c9b176c3df46b38d661c42484d01f1d1d184e48386132105240635787c70d05184e30985bf121218f44864613921a41f448886130d131a8434448ff860a0d4c78f8f130721184e31e890920fa244427388ff120a39343438349069a41fc47e88e10a7614e42da822d074615bc48586130eb2421c238890109d63a844814613880a41f448886150c261acc27585cf12063a844804e4d8c7a242483e89110d423932843c41b080a2412841d083121d421611688e0a10718ec486508186be23ea83fc90520fe13bc488507f8c7a24240f088e10c76243c726834911fa08b44828e4f11fe10142da83310c321854309907f06a20c3c39987930b9613ac3df8902a0ff18ec487863d121239341a488fd05ca23ec18283531be141f627789049f2318dc82e8f91065938d62e48e34a0f70ea41d04f6d839e3db283cc3b1095541de0f085c304f941d624a84e28eff1dfc3d750739c4e3a3a838c2850502076411c8030a0df0cf43414a5189ea29427e7c5c31f9d41b614681e8a0d704b4084c109020e18e2834c09301de395c05a8adf01a2419e20485eb206d41963ab86d2a0c7052c261812aa0c303f4089444b8b22166c222444388961654221505f887e10b42d346fb81d61bec23a505d85b60904196401d844e007282dc54103d51b1e07586f70ebe06f423a8185089a2b7a003c0e3006a04f408a86db0d8e3b4400380ac8e1f15040f583bf0eae1c3a82cc6e10e0a04740f48185050e034282bc03501ce1aaa299c53308620eca82ac0e3006a011c07e86b520a71b5c8284ecf8b2e169422340238056009c0b5401d804600740a68ecea0a305ec088504f81fe05bc088504d8b6e15e2825c7570dd541262f0869e8d6f1adc391c7230581411e1b1835506b62a1a801d0030df9261e4c384fb130e13cc4c45045810601fc2714987949213dc4c350438c52129a820c5e906ee1a7281bc5c91fc140d639d86dea05b0534184502b820a3bfa812c3df0d71405e2e3868ca02b109c21c85a68273082c01c804702723b42809c14101fa12e409050038e0a07aa7fec10b0c713f0607e81109f07130c2714f53842a07d27a8c111001a02aa787c4c302593b4e535850514b53b0604a80b49c6302840b246dd8e061b72702c089018602b477b86cc96bb0444802811e965f01e42714adf812603bc06946919c4e39043484a6f8e7e1cf43978e270d21187e339861b0f261ccc3e986908c37186c30f8a6d9d1e2976718830e943f025c07b80b48c5f3aac801461d843e078a295c1bf03aa07b4295853d0af115360208ed289430f9c28c80eb1e190a5e2ee847f081211a414b86790cee0f061bd80cf06f90a5e2ee847f081211a42dd83c10b4e0a9423282970c12089c1f984a10af21534317861d206918be349837a8c3b177423f85bb052e182411390311d8115360298409202e0c8431786931ea23d4a250c5dd08fe102423485bb0782169c23282970c12157c0299017079615342b784a10c3a287a528c4ef14a1287e04e80ef143d2956815902c9443145c7024a1f9cae08d4501ceb70951187604e82a501de034405385bb202e0e8c21d861d0d461a341328e5693d713d42808b328a5f18f432186650f6a1eb43c28e270a5e276e2bd8e8e8c3b0a9404e822906a20c043508375094e123431b8eb7038608d417683310c3a276c5138b5d14ea16bc7fe49db93d6276c31e8b2f169a13ac59f49db8cca1edc4ed874314de3ec451049eb8c92191c54f49db8f6a1ebc3c2872f0a5e16bc4f88e5113bd187656f861d140618ec33587af0e5e1ab47938f8713b639444f54a039e1e280c50f85b31f060ae45198fc114d9187630e8f0f140629745588b4b0caa0b44728851b0c7e391a501ca55140e280c7fec2b91f05297652e8a1f943e27747e0c63f1f0b19543dcc2d10f7129762d98f83057213ac52e4f8384aa3ff41c84f0f95ca2b742758ad68c3b18ec30e8f0f0c8e13643328ae10f6a16ac7c14f0f94062b5433f87838f0614ba30ec63b1e1e1364501867f0f861ef43a58e410cca18741874f0f8c763c3c32386650f5e1cbc356830f1e4e0b445564f0f8c76280454c8b231f0e1924168851b1f811286152809d202e111422384e709421a8c31c8f8505c20b7c16b828504890a5e2ee847f081211a423283c10b7617fc11180f120323c3c2d38235052e39ec349855920493c3e2ee847f08123c3c2344479811a030a239c47300be11e21e0c40908fe177429285230782089c2bc83f308c90f06313862d0a4a14a423f85bb0812405c2ee86090782405402680f1054203340d18465205240dc809503d8baa08bc3e550158bba11fc2dd86090782149411186270812))) (q (q (ReplayFast.packedGroup 6 0x45ae01781e29ea707047a9516981e6122a8b3c5dd081245962dd85a69f3719e47cd46998bd20ddc34c48ff866623fa8b1c2d705b23aaa8b0c0f10afd457e201841aa2bb0fbc1e74b2f81be1b3c1b180c4856701f459742ab856616741555159a2b211028adc0951cad45662e48e5708853f0609a8fc0a2af16dc29c5155886602da7fec0d301a21134143870e821b04347fe4e33811245522e0c5c11c65455606e80aca2a7098c2d3512d889e44b28a8c3e51da1453e80a80b4a29b00ec1f08ed0a29712bc27146c38d8602b28a4c3f10109451e046910aa28b0fbc22e83cca2871d5c0335141886602d237cced10df206f22b1c0f70ac53e0e0b7818703790a1625790c484f709ec2cb82849407052c7c1401b804a008400d802b140544fe82583bca27b061c08f454b8a96177c0fb513b8a6a15e289cc5b70a6d44061de9101074d44de2a881f8a26b10ec05a51338866122a898c08b015944be32c90fea25b0f6c1dc512b8112037406151298b6e181a893c3f107994496082812c95bf024c07780b490672b7c1b890dc906320cc4188084a247179c34e502580964092890c01b0042021200cc019003e021288fc2e10c7144761ed844f08e9439677b90e4a0eb01e403e9074a2370e641d94f7180960e547b85119844e15e288bc1932189413e09e904ea22b04340b55113812e02642d351118a6a0eca887c453032e030a886c28d0181442e22880c2a1b700dc86d5109872a15041dd4f6b83423daa7f6c14b1fd9441e0778e56a20b125426a445f88b2117c2d3510387b20e541dc83a522031d1c3a750ff8bce1a7a87ec37703e943ee31d867e88c30d3480b42a388c2118c2d3429985320a8c2d350f98972047a12cc0ff02210946128858304b13be60de8ef909b53fee01c813b008e0fac7fd50f7840206fc0ea50f58ea23b4400283b8a1e7027414c80d4a14f429c0de4cad811a03023d4c7a9195a05cc65a50f184fa0a0c07a80b4a1df12e45ee50ed8a2a3282875c09b1d292fce5fa851917e53c5e06f8b9c982b04d407e811c975f2ebc64483e119352f8e5f18f17182943a60a2813d1779436e76890d98db60442811c0ef01260342126c24d069a408631a82e8a03f038c808c08b01552fa627383b2849b09344b7c5250a46089c81185788ac710dc05a424d849a171c1a6868b0d1a166431a896f0ac640443044be3841a081c6004bb5807600e46064baf87d20f9464145638c0610dc07b8ec10ac62e5e5cb817d02e62ea25cbcbb502de2fa22b1c0f7016a024c76090e7037206ec0d88563176a30d45f48b97006e084407f804502221b5436d86cb203e3b422b1c0f71d820e345d78be3027a00dc87380f7016a024c07f81110daa1b6c36b86cb03760e340d885631722407e23c83d7089a3c3a4b7c5c7069a1a2c4b7860321b125be1a68c71049a171c345868d0d42166430482cb12de05cc5fd84e71d8125be64d83010a46149428b896912ce25944b683812041202e80f8ea4849b171c1a685a10c660a0c10f824d0a5f0c240a684a8849b171c1a685a10d1a1a2c14086030d420c0427383a3049a0f5c1fb90db0a5e439c86a8037027a045436d86d70ac6201607180eb16fd158e29185250ac625c4401896f0ace3b422b1c80512ee202c2b18ed0900b15842b588050d69439e86389688a5f148c63890df12d225944b683810a5d439636b8f50a1c71b5c08a50dba1b62ddc0bd8bb4a1b705f486d50e184460c2286fcc9b0a32328286ec09301a939be73781f8a1b705fc5b34c19983231041018c2c983308441038c18a1b331041c68c70a1af145c28a8c96a1ab2ef428c8bbaa1a71b9c08f50d182de2fba867c16f17e5433608f8f0509b5432e06e8ed0a19305c4071808b030e02ac361c6c30379328e1fa8ca2a18f148c29289670ac22592862c137023d430e025804717a943063138633099d42fe1ff8578a17b032423450bb871e30ea651ce4f04991fae3f487eb010932766518519193942e621790b787ea0eca85ac2c9044e181a859cc87182614b465250b1970605ec5df50af98b20e3c62050ad980a14b462750ab98ae0e3c61e4f0f81ee122a733c7050d55316e09e820720a9142e3478b050a15311662d838f1889349e161837a9a470b0c303415582aa2b6a68cc1af137934563508ec89a0f0d4c5584ba78a0213bc5694ad195a213d456d4057808e015c68846bb8d76136a2aac5910b2e0ac202cc14b1e1d015e5d28ba70096347c02b90ab098d015e0248d150096347c02b85550292052c7338d191a4615443308d2680af002402b855500b2341c3b386d70225155685680491a2a012c68f8ba7174a155202cc05700b2052c691851509b942b60258d1f07e20fb404084a9092a12640964555825a00b4084855507a1131e26384c90c7142ae0248d152156072485690311a3142b61c783851a2e39ec68e50ab842e086468b838f1a31429e37a86d70221399e040807f1ccd41f610c81f8921703d472b432785b6090419348e18aba3dcc2ab45fb81ea03e422245f38bf617cc2d348c99192244483e89069193429c48186130bb6241c47d865511923ad41ba862b0c52189c75f890d0d421364182890f0cce242c3d788e10d5a08dc19383310d01429e8538906a153102423f8f8aa14f429c83e8910a14f176c32c8eb5119142963508e4ca147) (ReplayFast.packedGroup 6 0xd0c19a8ae6a50b37c43438deea5070d0419f896aa503364c0b78d58a4ff08dc8b3466f8bba11fc30445858cde16128c5d18b234149f60678f2ea4f717547475039a0722d5293bc5d524ed41ce83987bc9e270d0c3404d45a4e60d944cd46238d0e35122c5c7310b1516162c286230f4e3b842c5c7d11e2516162c58584a4e30d8c51e450fa4e249ec2878509161549ee59d8507163549e60d681a90136035293bc5d3149949d60cb8d1aa4e70d641ab89c0a00f17541b18343200e3a3a938c9c1136214144d24ec78bbe3b1a937c505159949b62d983411f01467e2ef919ea4d70d5453552699e3a0a847975267866e0ccc50d52659ab205ec68252638abe3c545a952619a36066c6b5508da11a3e7a92fc31f0b4d472623f91c8a4bb08bc8c88e50a4b7196475a4ec58bb611fc762525986823ec292bc47f0812111292acf691fb5494e1bb90fea48b0d249224f9f9f3e4832928c0a12405476e8ed88e09f2b0dd47ca524f860a29fa926c34b1f393e7e7cf8fdaa4970dcc7a4515f8bc2155a7f0c5c7049a3f823cec79d22bd492632c9242a48f010401f853aa48b0dcc8df52438bd20ddc34f4fdb8c923f6a920c16f13d948fe1828922a40316cc7c382b9045648043e24fe78a3a3f9a71bc5b70c1238dc29c47b9866e0d4c3dc4fb186b63ec291ec5df06fd48ee2b78fcea47309a4177523780a6126c263810ea46b08ac15c91f4a467444c05c523188de107a917c0a919e20c6467b522d860a46541c8855f056e1822725c3370cda0d4c16886551c9548ae0ab84e4a4530b541974dc19b9e3702913caab06b62982912c3e90d71488e16a91caa4433b747c3472185821c84373521f839e094a90ec05100a6157290dc5a504fd1c2e0f4870b0dcd1ee632487b89f6b0d6c7da41f7810607da90cc0e90d6d485e202841e9b9f0e146e74e67822e0bf2169c2fb05fa0b4c0248e6703d5485677d81bc8d87022c07181710d8527b607f908693cb279c4f68fe913c9391e33982d11e3e1954723521386aa08bc18952119d3e1102907cf1f1f3e4652906c3531f75482e2ec917ca41302a4678520789ca16341895205812a05aa901c10d02d5480638a82549db7079476d8390a3ff157c7e751af85ae46ba8fec5e10cae1562363c6b90d8d47ee19a8960a35f08d48d751f9866a0ccc47b51f78cb63c528fac0a90b6a09528f9c07f00f20b328f8c22323df409c16651ed9a9e05ec67851eb84460b328f4c1d905050e661cc84129a17064c0cb8d0aa3cf08dc16a8347065947961a38f94a3c708f4195443d885610f42d34ff586e63fd28f0c40509c9477e88980b49bcb37941c68dbea3bb43c404a82829d3b03d405d4d8380523a726a5c371237d33ae6a58d8302ea33aa8edc053079200c28ecc0f722b5475e027804d035947561568ed9056939d673a8eff09a9474e16d90f5065d47464c6835b1331473e2c084e4a39b0c241754ec38bd63b0a8e5c23d06e20cba8e4c4090b763cbc8838446a38f025405c51c58b7a182a394c22f05a2079c17c82910e361ca27c6c2351f19470e0a4812aa383157c1808664a37f08f473b51bd819211aa8dcc5df058616f4303827d0abe073c8dc51bb8c9e389c7208e8f0b1239428dcc5ab0c7e14c28dbc5af057205c412a51b58c8618ec39f873d0d5a389c4ed867ea32b19248ca51b3807e01d4039830905dd46c60188053232d0e76017839d232d46be0ec81cca35b16f48d5c23704f946a687a905ca34f16e434551a5866e08bc7938edd1ca13b7e0f38edf2347158479551a1866e19fc3de8e4106b2193c72885891f01467e11985bd0b4d46361f983cca1eb009c01581648e2f1c5c3e44f819f023a3a295c2010a55429e19a918c8c5f14943174fd78cf23f5a7f9c6791fe52cbe0ca8b2ea0a704f48295087827a429a7b8c3d91ee1415602590f4800f05ec003470f87be1c3a250c14509413e0e3279086974f04dc7c14ad1974e2b4230dc13720a916162c2861a94ab19ec52a519985a246628cbc5e1232d45ee1f5917a84b304fc12c514781c2451a885c0e12215443e070910ea2130f94884454b8436152a87cc13b21f1432609b90c8a16b16f485a5051827a4142702c0dd1c09416e103905a9ebf19147af51858296461289dc221227546061f991808a670ff4299454987e61522419c0ef106544461fc9110a26f086c89b519d8cb23f7a0e8c20103a1407e0b8901e8f63173c3d8501d843a40722a2c64b0a891e9609a87a491fb192c3d147a1842e1e823c3c5db0f0d232646488fca20f024c8834057808a015a86ec0ef21b9412632b9048a11317148444f7f87da3dfa79ac3ef1e6939f61f68e7c9ce700fc739519b8bd6033c15a508786d2421c7405199845a0da418751978cae23828b7c2d922dd46561828664a3270b0c7f151919dc21f24340518f869a1a2a8c6c35902ae421c189518b8af6160c5365189886e182a0b4c22302d1461e2f2855aa30b1314096518381ee02ea89dc3f922753bae0ce8eeaa1e714dc0f14f5781e203548798f56a30315441e7517f8b2a11a28bec5bd0c1145ee0a3866109b945e607a915aa2ef16742d2846ca2eb03dc21b8ec0995b062465651738b22167413e515581e60352051c0f722a9028605180a10b4d45c605184128a93152422d83cea28303dc8a0516f85ae00c28b6c6f50379)) (q (ReplayFast.packedGroup 6 0x1c8496283691d4a1a3c3518f3b12b618f444c84ef0a022d4c8018b4c91332d0c52f8899167d256e34786a305820c2c4ad84ef254e383a4adc9cb12c24b9c59c489985864aca390c7cf0e5e3c7c3908369113215c40db8a0c91331c7c477472192f2171c3e9878d05821a2c18287210c2e18f44ad88991d0213bc4b24e818b8e1a2c34681e11f9e3e9c93b85ff204e41dc13d82392269256e3e7872f0ee60cd474092d10b1a06dc96d489992b63f3c2af856f0bfe257495c8f2b12091c863e8872706d20b44324830505f2079412382c10f9e1cbc3a58673232a47042af87210ae213bc4b2851b1ebe1e9c4b3848f23ee2532390c2d10c920da43e88727060a0bec3a58fdb027646541f582f9040e079417f87d50e861c8444c8959066a29b490c83908e4346542af8fdb060a1c8426c83351296256c8fb8f5f12b948ae2ee86750cb6428c7f483cb0aba0b5c8b18573245607d28e0cfcf238249da4bcc97913970cdc4e551fb8abe47da4bcc7cf0e5e3c7c4bc91f925aa23da4bcc7d10e4e0da41688649060a0be40f287cf0e5e47ec4bc857112e618f49664571866a15c2966c74b232a157c182864905a219cc4b9851b1ebe1e9c966848f12a925e6168864906d21f44393830505f6045c3a582c11f9e4b442af83350cd2135c971895509723a5c2b78978a5c7078424a82ed0c56133a8fdd2e30c7a2cfc18282c123f64b463ea87430f9e1cbc1b48e8125a20e42971c7d10e9646542af8fcf0fa21d2c7ed919507d6157c393836905a2192418282f903ca0bec3e7872f1e3e19cc971851b1ebe1e9c08192e50966255459492e7866a1c82972c4af259a06bc19a872121994b8e4b981b716994b861cb83b29a4716f42ef8d22a59b47dc4bc52a3a58a13bc52f49db8f5e1eb43568e2713b53f662ee8fd8a19b04ec86642ff8092011c17f527783c20bba915c6752599463e1bd81aaa0130fdc25550038ade4a8a7ddc3a3095514c631e85ad0a613cf62e3918e8b9717ac2e542c185820cc44e58f3120063eec79e84ef20113cf616083311f76272c79e5199860a37c27ddc2c106620da432482d114da162c4e5872714d20c148dd82f90e7a07941c882b71f762c642f59003143608cc2e58f30a3170fac35c4fbb86620da42e98e8f0f9e1cbc7dd896b02ae2ce2804c33106d20b44324858b0e4e272c53682c114be284418291bb0bd6033c11982f90e7a07948048390a0070b041858247069d400618282fa93fb08cc2ef82c3055927ae267865b1cf9272e324863b231514de0df900303a90b0629b82c1069a06dc38fc4ef11d915c60ab8fba858314dc198836905a219242c5872714da15c42ee834d11de272c18291bb05f60be40d7873d03ca26141c880cf056e080c09b80e9055e0b04114871f1f061b9438485cd141a07ac0098501023d172e06782ae8ae314dc19883690c920d3447789fd0ba63a3c3e7872f1f76055c506453786620da416886490b161d2c393822d1f06173418282f903ca14dc27a84ef0a2a06dc334855f129647dc4ae453786620da416886490b161c9c970863d060a0be40f2919911fe0adc39a86af0e661c541168f830b9a172c2c385b90c2e1d2c29b89eb230e40043048fe908fe2c8c5798571129940062af856f0cd2135c8005187966a48ac4b3500196922c8c24a908a93d74b8431e85b9066208b47c1836905a219242c58727060a0be40f285cb11fe0adc29b919905f61ccc38a874b0a0212dc334855f0c1211fc4ac89eb15ee15c680085388a6f174c2e69277162a2c4c2b78537075e0eb42b883cd230d1c86324836905a216142c5874b0e4e29b418291bb1fb6465417d82f90e7a13641038103072206c486280e90e414b86198836905a219242c5874b25ba0cc4324836905a216142c5874b0e4e0c147ed919505f60fac25881370326040c86652dfa1460f2c06791631c854b7628a8fdaa46302a491852db966648ac4b252d982ae478296bc3cb09a94b561b48fbb2332055c508518b85a20da48c552d38b2a166c30345e595be0aba2b8c65b0bca1562135c25b04d6169a2adc5d90ab5155e7bf855a878715c432d85d90786155a968c229056e41da967c23705994b362f58fe0a597055c4d8471d8e3a3e62964c5bd0c0d1a16342830ea567176495952c783ca0be242bc1e710ad4b161b6927aa58708b47c152c183ce1cc439382f8818f01ec063823aa57f1cbc3568fe5061d4ace2db92b2a57b0ff424552bb9caa0ab295cc23320ed3fae1a48e770b2e3faa8ffd1ff1e554ade050816a94db0dac2ea822f14d94ad606785eb1d86169415852b38ade181a958c0cf03594abe2ce8280a55b16f413f49db93b619f2955c5bd05013ca619d822d0b663ca2954c50113553b5e76b868082db02540b652a7a50e4a9c49651b9846646e2953c33712d54a9632c86388d1316e434452a39fd22ca2939c5d324d935169398d4515d14a861718638a53f176c34f4f4589aa0fc47a24fcd84560ae47e647119c4e1c4230fc5d30806187a94ec5b32341496675e9258a5370ae447f5299822e133a94bc3cb0cb6178c470529586be0d8c517529186c649ea941d28325213f5e32d8fd68eef14742e881e70eed4a4e2dc868ca523286c1a188eea51f176c92d528d8ade3fa2945c3cb1fd217f42355289819e0aaa90fd21f05cd14362868b1ea50f) (ReplayFast.packedGroup 6 0x384a923cedd0eb12a4627584f315212c3e27584f3161d272e20489ca9cb708dc1a38e5aa46b19143248abca2bf0cdc8af47b18ac21ec2918c3570c920b440c39000a457191c1db85cf0ec133063238cc091c3176447045438ba2150a8c9c5bd232548860e18244a43316ac3c18f98a12b191484a51898b3a16ec04b80b32311485e12f890a95c72b8c3d752119baa14b46cc4b1189f62c42907c5e30796162c0ce846c95972a441608aca8ec315843b0480b86be202c8ca51f986be49ca8e9ce271d6547062b08e96a3330f142325173858224828b0c33d12d1424e8498a66a2a328cc1b48a3ea1273acc558501f89e2140c59350178af21832295c70d0e0614aa7f3c5bd22e6182a7cfc36915613e2e92c8f869e1b3fa42fe8f8a9d97178c8494e9987c23c32740c5bb1d8d37c61af91989bbf1194681c3f107a12b8e3568f98926324c40db8ae292f30224060491184da45e245bc0491da122d607891610bba035a459c3f7008201340788168902f0d2c80b4815870e37c2409c4c108d51ede2dd86a30c0d1e9e16a8679047a352c19680a102c91de605c91c704860cb22f2c237049a0d2c2dc86791d3243c4141841d8be2444a12bc5bb239618d43bc8ec6837311fc2ee8eca836b340c74e8dde8233145c90b40038232000c0db82c1130247e431d81b480070b042e5896d00062d6a08cc1b90c7a179408c82c123a606dc2dc830506a60b041688649116622d445b88b9143a2d3c11688ff1e3e0afc15e82b90e661cc43ad87150f1a1c9c3a582f90366197c58085b50152095c0e790f70a6e3a3429d86ff0abe0e8c35a866907ba0f9c20e85428cbf16e42738e4f1dc617041d890790bfa076c24c92108373179408c81b70bca046416091d30f6e2cea08cc2c1060a0d4c168864912da23e447f8f1f056e0afc15c82bd0e661cc439a89110eb61c9c3a586af0bbe0bec0d881b90f4e258c2dc86490232181c2af85150cd1046631e89750c2e192432f81010232255c24a88150d0e41e44094815a112204e8f0893e8cbf18f44ba8817102625e434388151dc617042af82e50cbe19a24bcc8171026422440ac93f0b6a13ac20290c50a2a145c20d86e722a219a23d3c1b9060a0b4432483531e3e1cc439382f903ca0bec3a588ff057a0afc1608817102619cc9078fdb0abe0fac26c8ed112ae1b9c8fb90c512f6040c7f345e58582179431e8815036e1e9c5a7481592ea1e9e1a68e808bcb0b042f287a70f6e06dc59d47b7836e3e7a3d3c2c112da17942e3830506a60b44339864908c20d342738e8112c625d43db82f903ca0bfc3d38979122117962e3830506a60b0416886730c920cc419a908912da24fc4b18e8112ea146c2d687b705f2079417f8911045e1e9c76f85e512f51e9e28d83050c921d2c3d391951ebe123c2af897b23ee255a3dbc81510320c1439587b709d63d7c4ab897b245613b44a44f039e06407a2f2c405102a206427589570d7a175c915894885ff177c11982c30bca0a020dac8f91bea2602001c63b060a06bc1a982d10c92457c6fb87250e7e1ebc17f82fb05f20e448ca8137040606d41f591c1000547e612382c10b960c141a982d10c92204c40b89810c76457c6fb87250e7e1ebc17d82f90722465409b820301d2157c1f586b71f9e46944ba4f9f860a06bc1a982d10c9215c40ab87311f3e1c9c3a582ff05f60be48ca813707d6081c0da84b70007433400186baa3a70cd419988f8a38312cc7254fe581fa436a6fbc3371fc937d69108f1e8f2710143c9465f8cbe14646fb85fd1be946ee26c8fdaa30f123c725515f8c763f6c3d78fe58e5e1ab47f28e50a11b3da47934537840214da763c6791d8d421619f9234a0ef09048e95003866e47e27fec6590d353f862dd92569ef719d47f04f3b8d42469a731ce63010a01342354e9b8cf23a6a795c2071ff910762c3841c8eff15843bf8f5e9d070b449608f229ccb08bc7418f2299ef0fec2454b5d845e42125a1c65722bd2cfe88387c124ad272e23f846492f31cc479145bf8b7e491a4adc07909151e760678e428807100c3ce48a3815233da44cc0fd16b91d66117830e8e430cdc7bd86808b970cd419b89808b17196c96b42c18c920b041b487211d4a4b1444c895b060a3a3c2c3857b05a242242dc868b167e172c28085090eb2228c19a857102ae162c39a87270e961abc17d84e50c2e124c7cf9195114f0fac86648a3920e23544e5894c8eb31c8432483691d4a4b14747857b0b0e256c1608899060a42242dc868b167e172c28082d112ce229c45183350ae2055c2c591bb0e6a1c9c3a5873d0d5e0bec17c8391230e04dc07482030c2e3e7c4bc91948b970da41688b3514b6256457b81af066a26c42c591bb019e1c9c39e875905f20e440f282b70b9639942d28a0d24623b0a59fc4fd09de13d40db895d11a624144a589cb819e4a2a4adc72106d2192474785d30b0e3a94168830512b62c544a18b0b0a160cd42b88157092a196c2c587350e4e1abc17d84e5022e185c846495b89de06dc4a0489993960da44ad889905821a3c18586a31e762cfc6fe837b24d213a259fd267066613bc508497987d61aea4adc89905821a3c35189cb12b6499c707495b89de28441998e0e9133272c44c86490e424b1434786a309d23cec78e82c3254629a23bfc77f0a6122664e582470c92)))) (q (q (q (ReplayFast.packedGroup 6 0x43245fd4f5d9ed23d7a7a4c1e305ca0a02790c18f17193c6603a807105993c261d184a89e0710cc1d94eed8682480276ac5250a4e130c1e84e8f980214b46114e879e423c9a741c63505d539d6291852904ce391e10e81e29c572dec5f780e3027a3c0a70ec00d20a135fe22680d69aef303c649852d1901348608290ea9a330ff471e4d0792fe25d42b0897a99db165c2ce860699bf0fec7764b598c76401a38cc5b321f51c4e389871896af37841c38e1a96a316448bf4b4b9a42115470e4b3780d601bc2718659092a299a593c5dd00a601342048ed4962f01ac03784e295fb178432b921c95cb0fc402c84c3005a0f32149c22b05252ac61a085b306c6402c93d4a67809e014c26a478f86be3a92395c56120651ac63158e748cab3c2406145cf816a02ec2de91128b13014c8a443898bae0b441a9865503ce173c3c4878f0e5e1ac43958f2307123a1a14ac3391f410a3e14a8589051d28662e88cde937b0dac4b4c5d50f9522b61a491be915705ec67646518ade14e2325c3ef07a10c0e1818b368b9f19442e745858ca63a0a181cd1915622d642828b170a1226f4325830315ca25a40ab833506b2341c593858516ae19d46bb86af115a22ac8448afd25b218841888ee10faa3a949488b5125be299a325c64b16a216145ab834d14322ac45ac8505162e341c593928d169616bc2f183cb0cb614944b48ab116b216145ab86751aee1d7445688ab0a1242a44de8afd0822101405484950c1e45bc210916307460e82325c30315ca25a45588b590b0a2d5c2e6864b069a286411690a69a332ac49338b5888231044066846c9a0f2ac42808b58956316145ab86a1156228642c28f3d16ad2ac6683858516ae1a84558851d1f122d42558c58516ae1a841818ae51c9a2c9c558848f1c8d341e6bb86af06062b9430b8d071e322bf2683c58516ae339e3508e4e8b0b38ac4de85851a322bf41818ae5066e341c3408ce70f7a2c9c7208d7e9a0f0c0c572863f169638d450c87990f7a39046834e2b86062b9419b8d770d5e05647158ee10f921a043418617239d34661818ae522c216c42028d770d5e0c0c5728e8f137a05642728d190c2e18841a88f7c9d1f3d247474ce7891e339a7a4c30315ca35dc35786171e334b644b44e8f8b620c0c57283370cfe1ef47208e8f0c42123c593865924924a7c53383510eb13a3e2d8830315ca0cdc33f87bd1c82339c5938d7fa49235fc5334ce786062b946738f85156138f629285230af116161818ae50b0a160c2bd8b59066e3e0c558458586062b948b0858494bb474c3de458596b20c0c5728f9f16b20c0c5728a5d0b9a49642e98b51162e2ac4168864f0b0a18fc5a5928d24d136fe31f91a094bb2d646df87bd1c4e499c74747cb8f9638f430c8a5c9c7b3a3c30887ca9b7f25a4181906f15c935fe7918ab09aef1cd44b48b3706062b9419a8157241a2ac2683cf1f156115662ae855907364632673c3031a0e2b9266fc3671e46079c78c8290914708840f1458d85b609041974303a4e60c0c45192228607299c7a4830315620d245ac864f0baa3d7450c924516ae3a3c3e786ad0f310c0e7a48f5d1432299c15c9273114649141ba82d506920cbc4b48b570b3a090c66f8ce7156249cc92d8b2706063d7450c85b324e62cdc71e82b9045606143cc87c50e2a47d412a84ff15fa1b0c58b858d2139339e6df8d7f121605c46734cdf914649cc1ba82d5065e090c4b48f5d1432299c15c9245204e47ac72b8d7702e2337a7a4ca6724e6228c7a483751f8d3f5e38a921e9e93228c16a832916b217549398ab11eba286415c822b248a22b445590930fa61c6c14881e716a23f5c9344e3d9eba286419f89689147228c59b4d19a516196480f48a39c7a2d644b48d191c7a2d644518b5712031a8485048a392d238f45ac81510cf6228c57e929f0b1b3d7450c85b3067e240432c8b27091e2ac432b8b510cf649147ae8a1909fe139458b85030b1a26f495c879914ce3cbc3e282b903ce02f438d828e914710549228f5d143225a48e384e9114538f63388f5d143214242828501137a2c5c5938969201e38f457e91c70b6a02a4202849512d222ac456815f02c23a549228f5d14320cfc7a48323063a33b27a4cab1248a3d7450c86790c72196c5a8877714ce0dc41a48f488eef08ac15c87769c7b22ac456815f02c23a5433c84090bba459c23f82411c7a1192807c509137a25a42808b270a0a2c5c7ae8a1916ae0d1480791c912d249147ae8a1915fa471c917500f96ae49147ae84e9081212549078b510b9a192c8398969201e2862922cab106be2d649518a6706ba26f459b8f5d14320b549228ff502a24ae65ab9249164e123c3cc87bd0ee213fc8f08b171d8a2bf2742c6a12081173e2e78e84a5470d6c558509386e2424a945c50721fe2c5a93bc09500613d768f28f5d16b20dd4939c9bd035e25a27aec8ad0b7a0d1c4558f5d166e479c11b867923ba07642828509162e26f40af81611d2a3f627aed1e512d23d745ac8d1986ea34627aecf5d16ae09349394f5da3ca0d4493985250a462d447ae8b4aa4e72cdc11b867922ce141458b5269964e140459b52678c9e2ac292cc6210c2e16242bd868495e306a404d81ac8b97172c49b834315e1495e01f82ea8903120485e4f01960a3c028e6c075007e01cc8e64e138a2e) (ReplayFast.packedGroup 6 0x44407d800d01fe00c45f7809516f602ac12388a30c111ade0c086db009e004c627813f04b204445f780fb18f234820c0c01519061c040c080e181da03845c88c371732308c14ec217053a1e520c0c037002a320c05f8013189e04fc76880491846004c31a85251caa0baa05fc3d707ce0f6c6518c84802b004c627838f0d6d004e00a8ef7017e2aec61b8c8701d2322409e81810dfe1b5c1c68c61133e456c72e8247181a1e6c0098110933f2aec61b80e9190e04f400a8b7b133e4392645c2112049322607b80f316f62e644cf80890155321e0c080bf02f62dec8ba8c8698f301cc0ce812896bf0a847b54abb96be02fa35bcb5f186d06065f780ff002a1b5c8688aba817f005437f80370c6618d42948527214e308c0248b91030230dc101813d070e31e435b828705162e640268c89017e00f407780930062408406840bf9912429c6118181186e080c02480bf006e2dec4cf8e2a9913060461b90a7184600dc02480150dfe2e44101813d070e31e435b828b1732013414386d70a52149c7b5809b00e203bc0188b7b01f6414235bc0bf0d721b3c2cf85930d6e0e34123899f191631845bd9107173232b45f791c706321104343834e933f148c294824704961874606418183022e646448b7b0112005437f90a718462e4402480bf19063bdc01b813d133e05ec6068e3304021ae437b86cf1ea206546bf8c789ea3030c23881bc9aff0614839818917a63d945f74c8983022e6411180150dfe429c6118b91009202fc01b85230a52407407a8c0d04022fa41368911059a2fbc143808d027a062435c86cf01812fa62948523203a2ed631a82ec8303005436b804d027a060401e80931d2a03ec55f8c6102fa04420c0d0a71846005437f8b91030202fc09e86d71dee2dec0bd8bb5048e3d425dacc0d040203c411182cd20320a1c63c8bb505ee42a45e94181809a088c00a8ef70a4614a401f81e3203a0b941238b7b18c206048729011026a2fbc6908bd29723320c291852901da03840738c3717322dec80e8b91181a091c0e840bf87ae42b200ad0a70dc600dc6118049201e2f4c09a8be921d61ad400a80eb1905005600a8c23201e2f4c09a8be9006e012437190eb0d6a03f4809828701b61b8c3a783fb07de0ff46428c81191243e425c8541030a02fc1df8d7f17310056611900f17a604d45f4803700921b8c87586b501d6320c371900f21d62f4c61187070e9e404c1fd83ef07fa32146408c890972416c2a080150779404e611900f17a604d45f4803700921b8c87586b501fa189c31a862d0a4a452c64290c120363204809914921f1452e611900f17a604d45f4803700921b8c87586b5029a452c07e81350f4a04848a4c2f718f241cc0748c36a1d72f4c292852707ae42b468c8c8907be32041e783d108ba12bc5cc819b0f4942b629185252159403e80790a9186d403e0748c230406308c02480370a46149409e86b507ae403c88c8c88a15b44645d750a9829243825f4c203040e30dc5f48c88a0e7063c5cc80f105423dac0c38bee9eb7012410386b4976b01246068bb5037e3d6a807c3d721520f7c651ced51901313631a8e7505d12fa62ff8c8a972709cc8834b918126242a5afc60319152afe04980b2957704f4088499f9cea401c630824702fe02aa438c38f186d217e1af884890bb0d7c51447b781be03a45c84467830e06245c5436186c2119c1ad87b708ce0d4442e885e8f6f119c1a885990b4214945af8e55055a0b0c803438386ba0d4c4cf436187060d8451b87b70586401c74143838a4a2afc2918abb08ce1edc4388b9318b20e0c620487188ce0d442cc85a120160ab451b836190de21c423383510b4218d48238361065e3a4c4cc446788ce248c0db8ab497271584561446788ce2fa473a8b5f8f6e3a0a233c4670f6e1a8c6224aeb845a1a12233c467060a25fc567c1b70605119e5f483490f6e16642918593189a41cc2338c590c0e181473a8ca3215a2bac0018b5e88cf41cc1a4900b06f61edc2cc859f0b4243ac5c982af0c02403c62983f308ce31442288acf00062c72875c2a1188941ce34387b718ad40860d1810ea0171494294821b03f13e865e68bdd0a822f525f4c7b720411ca632985d106ce1ca23dbd03b20e61edc2918527076642245f4896f0b3218cc2c98349094e40b41118609086642c44bf8923000624da64ec44d1cf9222e31984a68f6f25bc2cc85930f6e1a8c30247b78a46149c8398c9d07ee0ecc445804112de166424481690f6d3276839896f0d4632a48058fa1193a0c2281fd03f07d60fa464b503fa07e328285cc5230a4e42e244bcc9b0a82309a445d0730c4e18cc291852700de01b4027805311720ecc81684d1164e225c279888aa1530f941f58c84a14f1494294907ca12732042968c0ea0e741cc80585230a4a06dc683507392de18d46549093029a0c2410f86a305da1a1c83950938c6612a2839c63309553a4e0af81611d292636157837e90bf28dc1ae898c90bb168431a85290a4e217451b885f06a6290c749832e993b18cc29185270102327425384a9085e0eca837c3ff201d40e60bd81711751407e2cc85930c0e182c6228d19844e3462807c2251c79328e3018ca2a017148c2929038a00f148c2948e469f43166429185270106088c3db83b29f3f148c292822707f215e27c2cb8517ba)) (q (ReplayFast.packedGroup 6 0x78c1238c1902f6439437a81bd214e2f8c73a8c1f070230840c285a10c6a149429487a11eca2f8c172832d17c20de40c482a1171d0486002806100ba07fc45b800d111642e42d085230b2614a486f8bc30242078c172824718e205f41dd8b850502439437a81bd070231fc8188bdd1f0a063c5d1861b81e22d7a1ddc8b7000a04ae09085230a5240748538c188243429c5f14005800a2ef487488b70256010c006888b2172325c075903f17a62fd41dd812117010eee002800d111642e481f90e9177a325c07588b70256010c01b86b50dae328464790250dee329c0bd861b20a206f45ec80fb030a3d8a095cca7001a222c85c8005192e03ac81f85230a4a149c73e83ed089a0ecc20a843b21d22ef423a8b81077605ec3af87fd0d710016006888b21722e7c0028519116e003444590b9207e2e7402181450a46149c09580370d6a3bdc36b889f076601f45e98bf316e63b045bf4b7382f6045244fc00d111642e428c84150876227c5bf412b800a003444590b921a9019e35a8ef709b9001645b800d111642e481f8b9d00862dcc0a28005082a019c09583bb0d762e3425a8bb8971b010c0a283bb1de61aec863817b096a2df2095c88b001a42e481f88b7173a149c2918005082a019c5cd83b3010201f4021814502422b7c05a8025010e2f3c01b8bd30d721aec5f88b8d0d9e12bc25c910b179206140954bcf97722ea45c4845119021b4c3b1847a9737010c0a2800d21722f945dd80370d75019e00690b9188a2b7c4024005801a222c85c8b9f1116003485c903f116e2dcc5ce8005008605145cd8bcf0776019c3b190b908fa2eea5e7c00d217210ec5dd8bb908a22b7c5c44b9b9116003485c903f116e2e740218145006e019c3b186bb08fa2f9244fc17b112f387405644dd82e244c21ddc037006a2d9a021d0a7184900160a2800d217201042918897179e2f9423a875f0ec61b643b484dd008600145dc8037209e019c5f88045218634845cd40058e8a409400283bb0ac2227a5f2c00d217212d46464bd382de32b25e7c00d21722e7e06d8c45100a024c89a4897828a136c3b2874d173e03ac0748c45191a30ec1df829d112d2e7e26d876b190e41546464b9d801a222c85c85230a4a149c73e83ed0f8211341d984af082a10ec6538805028a136c643876f16fe2eec01a817b0ffa019a5b9c145001a222c85c85230a4a149c64d90df01d62dcc73e83ed0f8211341d984af082a321a5b9c145001a222c85c90df16e62e147158c9b01d640fc649804b006a1ae437b81bd030a1ad436b88b70d762f0c2578c2320a2052407d812a96e7324c025800d111642e464d80eb21be051481f8bc3006e2e7245bc00d111642e481f85230a4e313c60288b716e6328464d8b8521be03ac21d8bc3076600dc1f68c9300962e7635d86b518461b5c05f904f17f52dce006888b180a22dc62790b9207e148c2938b9d18aa314c5b98bb10a3203ac21d803707660fb4628804b0d761ad425c86d7179e413c05f8be4973b003444590b918b2301445b8c4f207e306c0228c2d173e14645bf8bd31739306e445800d217235fc64b8bbd170203ac0908c1b0d6a2fcc72ec6d7209d35fe445800d21721984181851921aa2dfc21d812115be433c5f98c45195b03fc86d4c598b32164c61b8c4d0c1130b6006888b180a22dc0228cad173f2e045e98b9e9837222c00686b500ce1b5c3b7917b177a2e04827812117e930162d085230b26149429481ff185a0844109820d040e30c46028c1b03c639d47374c2d83fe14942948c59040a07e461648b781c600d4627800d111642e481f85250a5235fc62c8e2b17860e148578c7f022a1e8436d88b7185938ae0bd8bc29aff35fc715817b176138ae65390e69aff329c6bf8cad177935fe653817b21cd32b63308302994f003444590b921ad328e1c78b72991317f465348bd844e15323eec0eb19311bee0c486fa8fb72fdc0b78bbe8087010c29187dd0ac2159c3ed80668fbb010c2918525117a1f742b58066990f0f9c23a8ef109b53216628838f1871320e85d8c52990306248a34c7980da38f2630c0e901c62dc2612c04b00923092627c145028631523cac1ff0f2a2f8a622c0eb1e2d1bee22886fa986f00dc01c8baa984732848778c92981b245c160892897df0d644984bd388762b7a5dbc45d1cf92ebe2cc85930c092e663f8880d05821fb25c8c36906c1226609a889896f7113427c850e8a17113427c850a9607149423f8e7c957704d47f2499f8c66148c29383b307ee129a438c5ab0c7e3a9a3cdc0bd0b32167c29284691cf91ade291852707ea3c0a325cc9109762f6a1ebcb030a15060631f9218827f04fc25a84b717a904fe64784bb17b104862918527012a10ec7d99134817f013c08280be81c310dc8c1400d801a2eda00ac5fd1889004e29285270c9500360098c4f10e2005400680e102f62dea070c015001a43440be891118c100560098c4f041e082c61b8c4d1819003600a8c830026313c09f800d17a603f408886db02421c04070412181fa011c6418013189e04fc01b85250a4e1b5436d86e11da20f5c5d783db19020f44257812105ea402c611400d802618d400682ea817f14a4293803d24ed003600a8c8301d600dc05f8013189e04fc35b8b99008a1ad477b81810db6013c2cc85230b2614a4293803f189a) (ReplayFast.packedGroup 6 0x150464840438a520034291901d000a0e8c85985230a4a2cb42808b3c801f013401e80931d2a003414e86010a52148c80e805501b6189c31a85250086047476c80d5050e0a843d5812102b6044c00792431802303c60583610a822fba089c0fb000a14945e48bcb179a2f547d081bf072a416c49881130e0d056e292852722b9003e00281210a5a024c06d811d01aa003476c804d007a3a5414e86270a461494093924300260d840ad800f175a07bc5dc400f81263b6431380db01aa490c1b080050a5a0614026803d1d2a03ec14e800e83df2c1c2a08b3c82b702cc5cb400f80b6017429181110daa1b6c376870121ee07545f0800f160e0572090c00d0c02048208ec00d0c020474090c60319510476294800d0a4640740498043089a117406d8121031a0472090c29d000a189c2cc85a10c6a14945f08bdf17922fc488481bf025615043aa869f065e2fac498870d06c20dac82d411d8a520034291901d0126010c226845d0c6a189c14e805d01b600141d185990b421494090812b0d3e0cbc08e836101a20a1c0ad8e8f0a5a424c8848c0b0a821d54498870d06d207ba0adc523136613bc4dc412b83460a8406841218ac62f6a08ec0cf001a113422e86350c4e16642d0869f065e0d8408e860319290476026803d01263a5407d800d053a14a4291901d00aa04743018c2e823b00141ca85250a824424498874f0226302c1b583691461044e002803b0a4614940df852d0d4e056c59e4043801a024c026803d1d2a14a4291901d01f6158c0214061872a0ee2021c00d053a016c02e80db182630ac5fb81bf030e005406a8287054231f417b870b0239005608b805b00be0014226845d0c96324408f83950dce1d441dc400d81d203ac3db8c611876024c2b18c3c800b0034030800518c21adc0894005824204f401b8061001a001425183f7002a42c402186e3025632941dd90ab029a429c2718c2b095e3d6c3d283df17b63b5464843bb801a0014251899f082a048400a8b8304022fdc020819317b6013c6908197174104ae00680050946267c00a85930b3e3224223406383fe0844109820d077630c200ac00d0d6e005400284a30a2e3262021c00d000a048436b904f0946267c20a84511f82010c03180bf17b5018e006800509462fda021c00d000a128c5c14015824204f401b8061001a0014251899f082a018c35b8c612162005423380430dea1bdc2288b7119162df2021c00d000a128c03186b7216201846308121027a267c20a81bd030a010c36b845102223f0409580fb1ec62da2021c121027a003403186b700c2318423380150abe00dc291852508ca429c60c80430d6a0c0c2b485651691119e031800d000a128c581899e88cb003403186b702560014030801518c2048409e80370946267c292847f1cfa11946188c510422012c1ef86b488cb0484030800d000a128c4cf841504260e3c61c83df000d04ae0308ca316e100560318061025600540958061215d04ae0318d190255114677b86d7112d018e2cc859300c2018c304412b801a00142518ca480c700347cf8113024204f401b800d000a128c1fb85230a4a15e403681ff0436018c73e8c2502561ae422883db19311146006800509463242095c11300c2003400284a3133e10543af812b08fa0f6c642412b80c2320a089c06101d603a461d406380c2003400284a3133e105422680630ebe11cc64140638b26003400284a3133e167c22380410b3211a40498e9501f6048409e86d902250186031800d000a128c4cf841502422e0c0718061192211440958bf680c3003400284a300c62e0c2c9899f0b3e111c030841507ee149473e8bb71daa11345d08bdb03363812228c00d000a128c0318b8301c6164c4cf859f088e18046528121027a00dc030841507be11445d08e330d8a3bdc8128f5b042630ac8538c5688a3003400284a30b26267c2cf8063088e18046528b8302420104026829d1a4230ac62d8bda8403038c095d04f1fee1372031c0630a2e1e82031c00d0d6e001425187dd17d2244400686b700c20014251899f082a04ac5dd8ba904022e240c484650da61b2c3b186f3037a018c23a879b08a22ee2232c189001a14946408479193a2ee2100c5290a464074006800502562eac35b8bbb17d2244461b80610946267c20a83f7008218cc31a804d01260a744598e95175a2ec408780490402050c76a8bb907b61b1a095cbe9122203d400686b700c200141fb80410b32167c3198635025601340498e9501f6043c8438ed5030a1194069412b97d2244400686b700c204ac2948523203a003400280f500820fdc0b48e82825704f4027805302561bec07e908708ce3c8237dc00d000a128c4cf841517aa2e2c5e483db0df504ae006812b00091f6e1ed8ed08f43003400286b70257128c64c4121801a00142518bbe80c3003400284a3216201844888bbf001a0014251817d18d90186006800509461f6a002c00d000a3e7c006800507f218d471e822105d5001645b800500c2328410390a71851018600288b7025600140908207116e003444590b90f42309c28c80608f43429c45b43bb8b42148c2c985291e92300a030c3bb00c201740ff85230a522eb460c8b6f17c62f340bd81e3048e439486486f517c206f40c78191171e186c61043bb80c201740ff85230a52429c5d68b6f17c6))) (q (q (ReplayFast.packedGroup 6 0xaf414a864325221f4c38d82930f9e1cbc123805d1e320ae40d9803d0b7e00fc8d98349100204740d781b706263e8c06f9241196500fe2a2807306c6175415e82950c864a443e9871b0526146c2d78e2f011e16e411582b905221f543a18715048e017478c847304aa094c06f91b3007e010403a80770626107c6ea9211082e378c056852b0d91107e200803d00821a1c22487f3082e119a189c17b0c46351a14ac073057a0d8c11581b30a764a443e987cf0e2a1cbc46185bf117e46cc1a48331101221f48db8294857b46cc0d982bd108e230c0d98313068e21fa189c643066201cc2ea81b3007a00fc020836b045e29b43488a6f24f6186416787ad0f9e1cbc7d3925706262304407830102a60e4433282bb036e05c4920847c857b0cc403985d5069a0d2441c822f1f0620da039c05d00e301cc038807500ee1fac0db8854836715a402e83bb03660af42b28834857b15a423283bb036616c42ea82bd108621ec115833b0c010af62b48465077606cc2d8863f057a20e419b8f2c857b18fc79482bd068a1fba15ec63f1e523c9c3de8e271d6621820d9c2d524ae0c0401f8e3b0662119402e80330af61f5c41a88590fd211d442f8f270f8a1d6c054863f0b6249b474381b70b0e174c15f82bd0366107c74c84208af70b5492b8301007e38ec19884650af6210c40087b301521844900457b86c6175416a9257060200fc71d83310cf211942d8863f10e23a1c7c082b90c9a2114851883e8ad300fc2b483471c7515a60208fa708ca16c402e85450ad2213443d85d506c618fc7c0864f10c115a60208fa708ca16c402e8ccd0c9621646df88488a8b0cc48d9453b8c9e21a223ac05d0c86216a232c46500ba00fc02084750a761514427888310760d8c31f85ab23660cc41a3903d10e5151601f804108ea14ec36391b306620d1c2a285830af616ac43d8f8310cd151601e80411fc201742a28569045e1ada363c03d00823f8441e85051081192e117896888cb0eec02e803f0c9638ec16a833124ae0c04232884f11060ae41b18e868d6f214428288528c9700f4020864b10e63f842a2464b8b660cec1168569937a15a2300c36b0f9515a602e803d0082213c6668fe10f96174c428456590b22134424863f2539151643a850510ed11f62af8cb9195d11d62dd85bd1075119e01e803f0082365c6708dd3049e1a1c6e44121808e2aea02ec05d024206dc3fb41d385aa4732090c89b00bb074c02e807300ee11d423e84670aca138c24a84d70c7a074c32185690cc61ed43d6878d1c4e048445285250cb6218c1608f9b10f104860e98ea511fa15142848351076a079409088268ad3157c2b08fe9114915960e9804109521254280888c88fb2b3c404447588ea0eec4504475877606dc400447386be0c141c8446789de074a232c03d00823f8402e41d383a6017a1ddc03f008207be2db853a83a7074c66c81ef061b0d3c8d941d383a60c3441381b70fc10c36039804100ee49241bb84e3095218a43c3429d85a20d7419b863b257e1c84392923083ef18a425541ef80e6010403b8fdf0c52196427184a883a706c40d787fa825732d40b88d348243033c8bb919a823b21ec2df887e822718ec84d40db8b662baa05fc63d0ec1017e462886f239a000c16a888080bb017444d84f9110901762778505110d016e1f692e080ab03540148027013a027c2a981f7079d010e0af82dd2395005e01a804521950056277892a8027097c7c7400f886e13a2006c00f01c6004c5b4805f100a037c5b2800d053a2dbc3008b85002a2df42a08005002a2df41ca8b67032612ec89f87a48027038c007800d100a18045c280df16ca0a745b7801516fa150400b804d1a42004a00bc0050a46149401f88bb0a5a2db2009c0e3001e2dac00680df16ca0a745b788050c022e1400a8b7d0a82036c00286270b32168431a85230a4a004c73a8b6d0a5a005c0958b79065e24c434f8b91156d005e00780e3001a037c5b2829d16de2db40df8005100a18045c28b6701fe05bc00a8b7d0a820e5402a805f00760094043804316f2062c00b86a90eae1bbc88483bd09fe0572021c63503463d8c175401396d62d9c0b7829d16de18045c285a10c6a2ddc1968013004a010c5bc81a31ec6313417340438a4a0c340c58931119a1504066815b16f9004e14e8b6f0c022e14026852502562de4186818b0fde24c44668e950a82049c0098b7c801f003407580db001e311455f8093053a319c613804300ba016c095838118f501762948523203a30440e8824722f1016e0078c45009a00f40498e950c6618d4087404381d6003c0028529001a148c80e8c11008614b464d8c45053a309c0df804d007a024c74a80fb157e016c06d86270b4218d437e87010db602fc5eb805d18f60a842ff8f6b01aa2c2419683c0808703ac294800d0a4640740078c11188a0a7461381bf009a00f40498e9501f62afc02d804318f6044c37e87010db601745eb80bf817e2e5c0888bba80bb016c02e80db05ee4162089c1bf00ba074c123890a808700340078c45009a00f40498e9501b618cc31a82a102563dac087400f801a037c00786031749003e007801588ba056a007c00d001e45d402680bf007a024c74a80fb0c02010c5ed81930029010e3138633017e13540068093053a036c76c80d524860d840218c2b194a) (ReplayFast.packedGroup 6 0x13f446484f5119a21ac494411d90ea21cc1bb88c905aa0b6416b892d10f21a5448987f110c618d41678631126618ec182811d10de1f0c4728ee51f3216f4492892f0eaa3e9c2d383ab10ed21e63158ec8823b0c1432487270e960be48ca81e503ce0472437cf8b11920ddc437487784721e6a43ac2d5125a0b5449588750bce13b449348758c561a7a439c2d5125a0b54437c1b1119921ae9248867802a24da431c2d510ce244c431862b06b60d7c464893724a64924493892b09fe24a2433c8630c56219c921835306aa23ea433c35310cd21a609681a490cf0d64491486390c60d5c1a988ca90c70b54466835d12251d8e7a2876290c3125426f84a890bf1a8479e4033809a00ca29ac53522d6444242dc43b1d81216607b83f5226521560a28ef887f31054100429f85c2183a135c1c1053e01441fc85351ce609ac3aa911a90a704148e1485181fa445a427cd3702f6333a426cd5302de362a424c1c903f120ee34787b710762832423c94d0a02256241fca530a02296a3dbc7b709de13d44ff47b7942613ac5054155a37a1eda078c0f10109054e0a988d52596266a0a9c15302aa24b20a9c15302b22562286c83f0a1a2704595850316752116028821b010920ee2808a008a1b20ec28689b0907714249544827907605f4413484386da2322127c24f0a5b14b441b484195260da458d483f907e13f427b84f1164120fe41f89b709d626ba41fc4f509de26a241ec5170a2a38821b5c36b24d62ba21b5d27106d60da451743d7960a0f5a363c6c709de13f44d14019803244840b543d787ae3c0459d4119815216d408c483b9156353241bc837142920e631d83370d0120de0db88f0906b0e8c002432985ba057c194482782fe32da40ac05b0951203e110822705d5202680484a6900b03dc1318801a226453a3fdc32d20ba18d416e87b48fef00dc09e80e90d551aee06e92150d750f060d483c1034d1fce10e82e68fdf0fbc22e91688623188418847eb82ae16123f4c1570fb91f8633a85d91d711f7619b92131dc20a4c3e486170d011f6e24290bc8fb3444c05b47d78a9e39523e5c5b50e2a1d6c0548e448f2719c43c947bb8ea20e822e1c5c3046e0d1c8f381e11c6a4772019c03319bd1ee60198e928b1300cc2c442578066095a3dbc0331cc51ed60198fd88cbf00cc32f47ad8066476a3d5c033246d1e8601991b08f3b00cc8b1479b806645ba0b4c03302d11e1e0198f928f0300cc7c8462f806618ba3b1c03320511d860198ff2893700cc24d475f80663a6a052c03301490e7e019839e8eaf00cc755475580663a7a3a8c0331d6d1cde0198e948e4300cc734471980661eea018c0330061021601980848e1f00cc2de90708e1733d41258d9c8e0f176c91e4701a2a20db41b58a828df718cc7dd80048ddf19dc9524569847a19e48ea82b5055a026c04f85f90f5618d42b446d3824a06b22f5c04b0bd505061f3814088a3038c22846b18c6e1ac2368c63d24551b26324900085ff16f417f46c78d1e2dea1c1c35f070515662cd855889031024240446781e6119a030c3d900c11afe1a0871880e30fc4038403f8d4200fa35dc0dd12f11ade1ef8f2a8ca7194c76f46918cb63b2a341c63b0f71192e1c78dce8c4700ec7b84601840e1c3a2b8c3530ae117ae07587da89ab066c09a80fd0976135486941418a2605022dfc199032e34722c3c3851bd1161619e8ed68b07297477245818cb648722bdc1450286199a2b4c299116909d613a8261054515961a7831d05d509660b782588a8b023406f818d0daa1b5c36586ed0dea11e40ae84ed08f914ee2b98e7e8a5739c406b80d3091602742ef916489bb11345bd850f09da26da033c03500cd13563688751018600441dc4395872a0f641d3447d832e06f223ad1410ac612b2233c45d01a504560d7811488cb3cd42f94449820a067c3c044218cf20b54851441f819e17ac1b88f6e882300cc2f5865b079615743ce841103e63aac24d812709a9105e07184dc877735440bd8cf4862700a4016816a861b0e3c40a42bd8b9208e4057827e8577067c7b2411f8276047a14ac3491c750a4e39a8ee10d5e1f2427285810d050a4611e82ac83a715c439b91e08283050425b819b09b63c143d240738066013c78540718986016401683d080bb05d412c404185e6305201ecf231dba38b2019c05d00e2074c01e8293007a074c020829110723e9c43d807323660cc479387c90e861f0c3a587270f7a1fbc43e863f0a361f643368033239a21841678649060a400417c91951fb61afc1c881b70276080c1f584b305761aea01ec073066e0d5401e863b239a0b3c8c88758807b00f40208fa7117e01cc8d28868807b074c01e830c8523074c148835505270d6c430429187760ae4039834103a60a4443d8e8710c20c1443e4291877608ac15c8073068216cc14890fb1e4e22fa148c7bd0f9239043a1830f07220b3c180925684ab421438a87c51fdd06ce2d28444823b24c42af91fc80ef123c2724073807a203c0db88ae807b16e4039803d0d1501d66e68ce3049e366201ec6a1007901ce01e86a1007a3e2403985bf00ea01dc2bc408f86a61612039c03d00ba0d3478c803e80bf08bc50c403d807a017a01fc5b90bb6181a01ec2bd00e606cc15c82950c864a443ea8743007a46cc198847310d500f603983630baa)) (q (ReplayFast.packedGroup 6 0x196434f4b6d8cb243fc0d19104879f0c4c1e74aef833e0c361868b6d1ba12b0e23584bd0b3e16642344a4f898a06b218ec679063a1ee431c4a4b949e13e42778a4a949f29842768a4e92932b0c577894909de2502577c4ed09f2258a561c96d05e7250c282895885e30bcc1788d6294ef2dbc72b47b78b4a07343ab470190761edc50e44518dae3f042288cc686cf1c0453b8aef06ce2b0a53bc70114ed26ce4d98d5697332e6440c4ba18746001415482a50879149e29385250b3e16646ef4af796022bdc2808af2973f05bc5fc4b9da30a069a423c04f034e1f923a4c84712da1d244ab4847908e1d2443a4b9b92320b044954b97972e2e6c0b98d3c973705f45cbcd4f02de361a5c8c2ef0ca20ba25c7cf5303fa0b5c1734b8d82f633f25a5c19703263442124c24916952e2e1a7827305d52e2607180ac81cf0c6444b40e581ca039c6ed4b85970a05341744b8585d22da67b382ec8e171c2c5b48d3e970705fc0be8cc2970341ac0d34ab797022adc69c4b81956e05c465d4b7f8f360bb25bdc17b19c50b6e0b082db00612de680188e5068224d25b9c1c703e92dc60b7817d1b112dbe2e482650b4d15062a08de296db0e146e2466b8c4e417c3354b6982f6335a2a0cda50a82375a5b2c5c9046a09fa3e6c2a10f99225e44b8f4d071637125afc26d1d392cf61038d46965b48a41a748a19a8e05bc6bd41138226231c2d988dc8227236c46a88d10226237218dc31b048609044504b21888a13a2583cb07196605fc6a14b11881217142234b0782f605f466e4b05833e3fb205bc095016d06ce2cb81b29117222c0d3477985aa1de24dec9bd19e205c46c349bd82e626f2581d02d05d1212672a884905d52bae19a8343067e27c2567c22720592afe228916c957715748cb81c91cbd2ade0b7817b19a12a6e12180d490d71d5443587ba8d630c9c19486b094df090c0184a6d86320d3a4c7c677021a263c92847378c6a18cc39b4a5d87020e146f34a318f360ba250cc6470c92191454d4a1585d20bbc31a827684df0e1c6f7425d84de0972509cf371a7a05c465f499d866a0d0c4ce4a0b800a2ee45d881430c45280e81c8b6702de2daa4ffc22501e126f60bf8cd4936f33240bd8d2e936705ec67d40b1815e02c48ac49af835e06dc41449a98b26168414149a3821a0c6495b499f84be09c42d3498f86ea05924bcc5951f7925a62c892ae927b47b40bf817d197d24be1ba81ac923b0fc41e9426184c23ea247ec3f7076523c682485e9257519ae21e81f68cd3025488a46118cd2184433548e1a24a06b2462c383131e0d644cc427784ee454a461c59524351eee3dd80309183052c8924207827a2f4a0fdc1ff03f6081a459c46b07e222ca45fc00504f62dc461a8c41049e300a45dc8bb1bd635b417a8db6917722ec6b382f11ac122ee17982f71b5122de17982f71b551cde0878736916b065c68448b38bce22be234846b081e0f4244fd0490bd208ea0cac13d113d0646044910e83170f841d340f1809a03c20c3c187031606540c88d0891571d5c72148a583ae0baa450c7510956043c435489f828604dc694489b843a088c17547839e4e18fc3c14897856e0e347a645e18cee178405087a0911b196c72a452d849614b2445d24301a9221e0a49124910b14a42c9863510fb43cc1754877872e00c23a4c4f509d6258a1d2c87d10ed002e09e904f17a61b6c00587490749220e27184af113122061f88a0290ff052c271487d8cea19dc351487989de13e443c487b89e22c4243ccacb161921de28b8c9e8fab164c2cf844488e3039c35586b90d961b1489584710159081e3ea82070422080c6d642078faa367c1038dc28fab0814109820f1b450e5681a83948f53084c912472d897243e482583be842f085c0fa46b19f8a00c2183c2dd0d6104ae095817f0f5104ee18382fb0276199a095c72d0255062e6ad818f1a25061e0c58189030e3432385c17102de330a26ac3db089e1352124c453089e347a03ac07504921c2a30fc3c711c113462688f3d023a1a84439861f023a134479e891b0d421e8c43944d18c56047426887d51a2a21ca3eac5b90d160cc408e82d5059e1a3c5cc88670006193c47a8303045a3e0c53685cd0ba6243427e8977128a13d446d841112a5134608e886305ae0b6416a82cf0d4221cc5cc84d111c6246c1168333061e3b843ea84f91d4a245448e84f50eae3c3448b44d185aa04744398b9905ae0b6416780030c9e23d4181833309a24b0c536893d0ba624343aa894509fa11fc76188da90eb13bc4a5465185c604742dc868b0d421944439c92310df000c4bf46518ca2219e48d87a389de2462328c2e30b721a2c350811d0c3f000c1d5830289a30b545cc811d10c608b419985b51f06187c2e6894512ee1e7427a8f0d12a50eae277895e823b0b5408e89350c5613441d58d15126d134616a811d126a16e449682e30d161a8443343ab85aa244c499811d126a0c14496864910c618dc31582cf07561f4c3e8878d0e4e1d2c36482f9022e079443784d709b224a426883b50ca224bc31e8f5f232a47ec49846518b72194474689310abe1e8a437c3050c923f6c334863d0abe3a34497411d85aa0474496486b875200c208ec2d510c6244c08e893707561f3c35687d10e961e647cc88e5125e3f3c2af89330c7646521d5c64f24f6) (ReplayFast.packedGroup 6 0xab42fc85a7073207da334c669167110fe1ba91e4883b07bc1598023062610741bb8b0511e2465c21f912722b60d3c600893c91e3135c1818835062605441598d0311e21d7c76084e9136e12ec4d948f1906a4a1c149483596522b4c8af8a98852719741c482930cd313fc58c465d95b613fc5664293973a0e242478292887f16f42ed86770a4a195c050898e883b411481688c103de0c4c01182b3162e2bc4824929f03f2340c315841d069e28c220ecaf1222a0c4c4fe92790ebe13a425588090766300c7e74339860a023a18ac5bd058608cc478827e84af296c550805f166907be3a482b3067207bc12b85b90d162e04346425783de0ce464141ef867207bc12b8c8d0b7219d45af80b304da139c72780990c06107441a844084af2b0c1598b17208a2d7c136834f04ae0b320f7c33903de19e418a85b9069610fc1eb85dd03e6138c0a58a0318fe182c0d4831708be069a21fc5b905662c5c645431583de19e419c8ac30d46407c3348317062a4a0424f84e9087e18e45f785d90cb907be19c81ef1912323663f870a991307bc2dc867505662c5c6448c8b8176395c7c784e7004e009437d87b507ad32260f78675056609341328c8922ce0f5a644cadf0b9e32162ef918e83df411456186a303de003c9404c838d46319c641928695871a8c38541ef8d460d3c3859281238a09cc25181ef158530be31d90971ff10ce6822833915a240b47d54bfb847a4b3a5eacc2f1c1d0ce619c834915a30c0c5f88bfb15a214040018a9886730ce435183190cd224441eb8bf324c919a65ec8f6106191616212864a86730ce49438585069e2f522c2c6a3185a16f435190450b0a499471a8669122212ac2198ac30c15161635182b31d82499219cc2b30d46161419c915b069e0eea2c2c6a302a20c0c2748c85250e31d463b83bb085a467c2c24c8589d21a8c25190451f4e32147f083d6990b24448ba8ac323892e06273868702562b7c5c0814b034d320e8f392828b0b2b4441f83551cf22b4441f863b0b092e769098b9c87132a8452d8b3507122c2a640c2cf178131fe5098687025531f6315906a9623139c5884b9da41a28ba2c2c22f0b092e0633a84e7016a02ec56f8025049a2e745c0484f909e05c40b78cb698f70d3c16b81d905d5161e2c38dfc985b30b47074c6da47204aa633cb711aa13186883812a91c323840d54c5b8b2a166c3024c5986d637f262bc1891c0931563198f0900091f5600283a30fa9314e31a900705d915de4f784d913cd15d62bb85750109070e0e18e46864341741908243021e00c2628c5950b361822627c47f0bba44a485b47d9a33e1f62622c437074a417a620c96922f930f62cb859d0c1130c688d8c30907f20fc5354c3b9df611e219cc339068a0cf44f4433994360ce45734c39958e2c041608a8c97c72f8c1814c3784ee30d607b91831f1e4052618c05b1d5930be0bf8d04985b05f46ac4c0d981a254a485c5151c2d107620e890a9857488412281cb05cd2ef62d98bbc9853169c8899220984f08645b94beb926a2fac4be4c19858224c2608c597055d2de66088b790c6a164c34685a118da4a9c19687b90a1930465bc85930d1a3062326c64d0c9e2a625bcd29318212bae5758b78984b39540e182ab0489308e70585191c0d308628a85171c3d307e24484870109256e040895a8fb317bc3ec4c1b846a00c2608cbd518324a0c1eb8c11046e306c33c8c0b0a1a16f433c82370ff647740af81d90ead1f662fb80f70fb1306e608867907ae49fc8e44c11982230663518c138a2a388a608d2a717ab1a8c7074ad195a22ba246ccbd515cd235e46b88db0ac22362607c0f319ed192e2f7864a981716f47574c058b2a166c3054bab8cb2179c5d54c03895644ec1754469a20e02e48c1809908d130062748bf3220e3cba5fdcadb17ef000c5504bf581e6109474080d4914b0b5c4524bf389d2128c7f04bf195d2000c55a4b9b9736257a5f7d0150c152fae8b9898097ab2f545ad4be9960202a450e4be5858226525f1cbdd12d92f869378ada97bb246c160892c958717645ee481390262b0a5efca9314df1414550458d821e1634537832e97bb2f6480b452b81e614aa5edc5db2389192e2fb85a684df192c1378dc08f072d6c3c18b4e83e70ffc1fd860883e30aac2ef81f303e208ea5ecc3ff07f618325ebc00507ca0f6464945738ae63fa25eac2c11565222e33b81a71eb2222a225c5bb08952f4e15c805e979f16d43bb4bcb835a0c640d34bc9884a182a337c5bb0cdd2f061aa87588897112c3054bbf878a1d7a5dec5ab106d2eee4208acc949b292c52641759aaa33e40ba8d8c96f72dec6a34bb18a2e06f245ac18d032622d24e5c1011395269e783846a8a1f13f45d845078a1e250c28389588a1f13c427d894089fb13f44b6850912b113f627884fd12c5137626e850f0d8e269a23ec0df08f902fe32280be971f3edc5c742db82be0b6a3c1c5ab0f051f6e2ee87da939704dc89e47e1826a418229ac2210a691eae29287e08ebf17744e5432386461d7a015c02b0f55019e07180668eef0d6c3bb47ad8cb61eb25dbc18d03322fb25cfcb9f17812ec646988df09de23525d6c193032e343a5d5c46b158611a4029879c90f7143c363887a975302143cd880e94ef444c53b4ba5835a475c0828030974703a40758dd896df))))) (q (q (q (ReplayFast.packedGroup 6 0x6d4198928706ea09467ce9282836b069412a8077036a09441ba82fb23ca07e417e443f9fc21f043af42fd89d2410a128c077036a0dd4181863b05f61a043e287c30e9609445928a99060a46547af855f164616dc89c85391dc60e8c0e78af30f96479450042518e9618ec128850b09fe0c147ed9195162a3d7c25a855f162616dc89c85391dc63dfc72a84e91be60b947a541b5860618ec34087bd1c820bf40d28077060618ec34087c30e961ef417d81b50bb610fc4988a7f249e46547af855f15c23b8c7e784e9158e0d3c234920913d110fe3b88e4106c20ede0678ec506ee13a4774834f1bf6382c258835315424b6454641b5860618ec17d86810f7a39040da82fd95a62c7c2b88a98836b18ec128848f0a16392c0da425580ee134c12a4251966a2a8458583b7060a40cc128855f0ac213a459985b7227214e47bf8e0105ca37ca12ac07705f64a1c181863b143210fc87f925306a2149c7fc87c50f861ef43c687270e960954927893114fe28f433381e70ba20bf425c8546887f01dc94383030c7610fa128cb3516160edc81985610abe0942293cad3163e1fa4529444195a62c940478a5285f701dc2ed86571d6a110459481a500ee0c0c323865715660c1459c848f0a4a176c33b8ae706a60b442b8815703a61cc457f87270b760bec106925121fe2c2414b84b71b01110603b86570bb63ad4220450b953213fc5494441860618ec943868100ee0c0c32b9287088243fc1a892530c7614942ed86770f861ef43e4874b0e860954569924f14fe28f432383911f62199415b89e90abe16f48be866f168647f4928848509d2115c2a98c270b9e33aa12ace410ee20954250c15706230c4490344418c76195c21fc1b50d021ef4720924306c309540ab8b9c84ab296c7918aa084a33b8c599420d8cd22ca20dac65d15a5060e5738a6916a6023c55940a78d7e0c0a03bc74915a206d412881b503062cac5688b5b00ee28741a282d5167608348e58a6b06061a8c31d84ff1dda2c6c05381b91fc2157c1d183b10f0508360c18ad1036a01dc1b088b902be058433c83d722ce3cbc120910700620ea47f0407783062d6c0da836116562b448f385c302a22d3c59d85ab0c7e0d0c33f87bd0ee201dc27f84011636177474841b583062b440d281b5041a28745f4833f21420d243bc8d4b19de29ac18182b919ba47cc2ff8cf30cc24384672420d83062b440da85b916022cac1a5868b0bca2cec24791e7039e0d2c59d8237156a0c0c45c815102be05848f087750f0a1e342e18d4b03b22d3c5358f53006214c48d1855f041a2d520dac18316022cac5688b5b036a28741a28b3b091e0b5421f91cb04aa29aa21fcb5b143a0d14580815123c21abc3e38fee836b060c45c8ad1034a13a41a38b7883072b440c181b504a30d2484441b58306193456883d724fa3cbc2fc91e50342479a0c1c64d15a2060c1a48d4b036a20ec57b883f087e42120dac3490b720b5433c824d046e479c38c815f03b206d2106c55b07361eaa0dac3d708821ed20c1c1a515a213a429382d50c9a4a0c2fc91cb238e054473c83d70a1620ec57b8e89019e403405482b70f8a1f1c67f8cab1a0a1c5437880450c0617fc1288183171a06d401c820d094117e673c883b156220fa293c34716f211064478501113910fe3889290887b383425b8d6a883b42143898fcc87132a3457d8bd313ed0b4e24792d883f316ec7978b3f0ebd07ce25b82d283df157c0e79156834b07bc0fc837503e606940f781f909ae0c0c4b5863b06ea246c7ed87af0d5a1afc12bd1e511dd07e618181a503de24b40fc85b90d421a2c198891b03e60ddc4838305011e3e244b341f9834a24b418184d712d6457c48d41a583de069448081a503de0acc0fc868909ce1a842ed86771a2a189c2e7870a83f306940f78677060605442ed85b90d121a8434584e70662008c0fc83771a2a3e2431380a110be09142d384010526095c54c8a5306722c92149cadb14fe28f456389e9126219c45e74257973a1cd43578077141a095c15c8a5a83f307bc0d281f38d423afa0d2c1ef056641140fc829306ea176c21e92290b2e08f41218bfb01aa07cc43f81a4852707e40f782b30606135c20e837707120d3c21f82931802472405d89bc887f176c33b82b30a4a04ac7c782ac871307bc2ed81f90cee0e2421f8441056617e41f883fb0ebe149c2e745f9962e4114271814b034e033456f873722ce11fc12f826322fa17042bc443f83de0e242ed9045205a07e433b8f7909c6052c0d3843f08832fcc509443f8b7a2b7c735840904ca28521c4c1ef083a135c18185bd0bb60ddc0fc843f05274a1c41a865d0712055c149443f8566149432b8f7910fe222a20ec1f903de10f420e834f18c206aa21ed0ff035218a40a5888109c61d7c2748808883b07bc0fc85bd0bb60acc0d481ab0d3e052c8c284e3004a07cc16180d4855b02ec72b8c3520be10f42dd8099088107e60f7841d06ea411481688c1056610fc0fc8c0125620b3413741f9a08a2c5c15981ef083a23041ba929f087e4a0c2ed869d060641240b0815f0f7219dc26b9279047a07e420982ad16522a645928b231ff20c147ae42ad855a2c645a986d11699104e01785b703b6169c2e08412855b18ec78987c50f861e343a58fdb155a2a4c3d88aae83f3247443581f909d2) (q (ReplayFast.packedGroup 6 0x140068885000a001c006800f0c06167a007ca8d175e31540b48c4d049d00360028e750c6a0bac002800d000e2a342cc8593001e1a1c54c8604801f2a3431385990c6602941a78a6d063a1a7c3518a0d0a1d00360028e750c6a0bac0028a99049a167c003c0050a4614a480e8bb5000a03d42918529203a189c2cc86350b2609b40708a8d0c0a1a1c351834f05d63f7c8f540058b42148c2c988a3000a001c1408a5b0a59001e00288a30b32164c0038a5b049a18b2003c005114616642d0859304fa038430440059146001c172901f0d0e164c2cc8609001e189c29185250d464a7c002834f14da3ad450184e90cde42bc28388d6800b189c80f86870d464a7c451800705ca164c2cc8609001e0034002803b0a4a14a41a381dd00c631541fd81332486067c0d090fd09d207ec0ca83cf149a10545eb86b50c4612742288a0a8267148c2928133215e235c0d890e6826742bc2918525036e06bc18189bb0ac226e2031d01f0d0e228c00382e50b261664304800f001a001401d8a0309d2315420a866f183e42bc0ad813302960f94031862321862ee422886b4800f407c34385930b32228c304800f0b4209fc29186270a4a1a8c1a7929f1d6a3f7c18c8795140613a420a866f02b62f5c40182070a0e001c46b8bc29147148c29288a3044215e41ff8c5491472ed480f86870bfa167c4b785230a52228a4b7c63512de0baa103cb6b16ce00341034a9998aa05a607c8168910b0934629416987f605a2052c0050746168431a8b2d113602944424a8da0de315252dc63514b518b60078608814b088c31386330c6a18b481890190149296e52d82e893534384173499d933a237419b88cc81b70cec06d424f935200142918c7519522e1c1278c16900700141d18523009635dc40148bf81f604b2296c8bf071a00142918b77181214b46384a5b800a0e8c2c98529043e43ca451c2731145294e11082e6949b01240238bcc949709dc614426984d2420a522c0f7086e173a521c309112d28de73b902717f5288e0b38e311ced28860378c788b3f00141d1859f0b262c82506cbc502de05ec5fe8911170d280621784e893ef0d3c59682d523962a6a3f0d0050fc127762dd8bc90b4d270e0a69045061118c621284e8821718c408592b69333190c5ac4997932e192432789c2932f265c3218998886b10d42128736937b009c00f802504721ed212ec5f104b920fe6338b71107d26ce21b8f0e92f31834826860a91e313840a7436191e20d82484cc5520bd1ac6358816100611ace32189090ccd19a6359866891e305cc0bf8cd691870dc411e8ee6916f03ac8a648a7846e3e3a445d17510ef2e0c1dd486987ea218242ec4951f7e133241fc1731a7d20ee1d884a8906b13e42778b0c90132f1c0b78bfe873709e48898443073600c2400c9dd13de273402f8a22879f3cbc1e741fd89f213bc56541f583fa07d23f4c5971e351f562ee8b510c151f065a384ed16391ee6696816f1ab907f629d81fc802719d412680f50026477a3d8c495095510ae215839885e322dc1788d688f5729345258ed28f273dcc90581fc8f0703dc4004775871e371a3b0c419190d0d9e12b8367208e28dc0018a428d6705f435947418a2a288239bc67924bd12760028a0b0c4605ec5be42db85b61d82221c26504f2169a16ec49d05ba043a058c4430eaa02c225ec4c109791c6638c8cbd02e234ea38cc17b02de334a15ec2bd196205c469842bd82f605bc66542a39186172415e8b6510ee1112122c0d5048a0a8a389cd8502de3532388d0dd231d1bc65ef8ab48da334ac0bd8cc48d6705cc699465d849a197212bc35904ad056e0ad87d48cd335f40b78d488cbb08dc2e3896912f2169a009c0f50026417a214c4a7085212a2326c1b7030501f603e80b48c7f0dd484e862b249917e67918edd1ff1154e31d90968767471c1d94547819e3ba2298ca1306323ce2259c30509650e2620285b50a3a08ac2e8838888d317748838f2f08d1149e28e85d10f25142e1828de889670d6c1c844b186c60d7c51644a586be37f2220c35b0ba23f3220ed195114e1b221dbd00d1ff23fbc4fc43b3817202ec883802500f221a21c4c6b32109074e0ab81d286c333d40b88d8885f718a425441d386a6074a0d2c35303490a4e0a4906a84af0d8c42e41a58c7606920dac2b725910696168829322bd01de03b8183129a06d417d892d06ea448c3508183129a01dc0da82fb125a0dd41819049123606944b5863b076e241c1828f8b04ad0bee48d82fb06060c1435085b91f1241043458967120e0cc404742fb92360b444b5830322be18ec1a982939c9637dc25987250d9106d60c18943129a13fc4ac418380ee060c48081b484ab393c1d984a884a30d6c2e8841c841b0e6c8b841b5830601dc35085b91f124104181868b066206d456d8e4f158e101442f8292836b0d8439a86af036a08342478a99060a1102106c6a125b2217c7278389148906d659a8aa10672296a0c1c077034a0bec0da818306ea0c0c106909d0c560edc12a833104a10ede84e862906ea448c76280cf1d1213a430184a50f8211aa12acab316a629a418282550e823ec41db42558ba20d6c38d8254876f479450d4255a3ca3f3450d4183a50e06d457382fb165201dc0d28b3915660c0c1068571060a1cd40c186af076d06d603b82550c56) (ReplayFast.packedGroup 6 0x3b0459e8d7a837f371410f822700ce37846f181bf087648420dfcdc5044e019c090821f1b3200e403d808300fe1c846d28049016e376c07581ff15321ad437f90f6816f019c04180b71366378205bcdc500ce06fc0c2844d043e089c6ea81211b3200e403d808300fe1c846d280491bc607fc78e85dd216a02dc5618fff1af6345c23c86cf0e8a1ae48848137028a375c6b288811bb906fe42c85dd151104866f183e907ca0f7c6ed8dd51bae21641cb824c80cf2dec6e28ce301c6087c6cc803900f6020c03f87211b4a01241138de303fe061417b8ddd00ce0f947aa8dd480cf07fc6e2807b010601fc3908da50092087c6cc803919c6038c0338a991da21b6c0388d7b033e35940908d4680e3413c6a3406799c6038c10f8d99007201ec041807f0e4236940df8049044e378c0ff81851ba20a3468b807103d235940ce8d7b1e820bdc6ee81ed1532019a0f6c3e907ca0f7c6ed8dd51bae11741cb84c3224d019e1468d1701c6369402486ab00ce1be438284150a2e0d6c0f68ddb0fde150217bc14507d6145437c41e9830a01ec041807f0e42089c10f8d991b4a338c6e880e31bc604dc17b81e91bba3fec37384b7024507a6041807f1a8e2dec44140719ba2087c6cc807b010601fc3908da5037e07fc0c280711aca0bdc0f4870d0dd230546a34071830a07fc03d808300fe1c84113821f1b3236940df803919c637441468d17033a3d0454c818503fe01ec041807f0e42089c10f8d991b4a06fc01c8dd1051a345c0ce8d7b01c6378c03886f70d8a06f420b85150a2e10546ee8ddb19ee1fbc22680cf2246156c6eb85410c0213d4539407180921c2435c902503d60fac6eb853d00e23772146c0e31b4a01246f18089051a4434367870920da07ac17b853d0a8235940388ddd028a462a258c4b1244d2b4606f8c3b08f921161fe88449597039c0de4ac381c6037c6718fff1a2d16262c48dd69563135488e8d17082a2b7a152c10d2409065e0d481a721ba0a94154852c82c703ac06f8ddb0066345a073c0e703263592073c185032e06340cc8d171af637440828f630136039c0b14a9b9892164c5bd4a99827a351a546c5931a2d2a2662480f70866173a4fdd0231ce2189c7ff49f98ac603844d9887b8b7a25ba26ec87b09b927ce28a8d0084d303d413449bd8dea1b5c7e0418f811201140718035031e1be246bc8d702251f860848efe8e2f1f843d242538b663c4438b82528aa7154c35f4939809e3d0a098c1090261243e24a86b0921b19cc732490793f627e44e881a513c5240e2f483771512240c57a490595e606dc49c45f9866e17e2481c353066e18ec18286491bea0b446fb89f30e4a1cfc1198edb05f103667cb89bd01b123ee3e487430f8a1c541298f6d0721232648686131192000c47d4613920a241c30984eb1205184e32c929f1c9a0d4432c88c911f60b4430986a1121a243c53bcdf722be125452dc72509ae4a6436441c3838630f20b4c24102d2078c71d43d1a09244bc1e844318472306a211c4310846148a526c1a703520ddc06a4a4b84b63dd410b4a458c764262510cf471a1528360c98d6e941724dc1a98922915f1774457425b8332096a501c5bd0a4926a68f98e47135127d63ab9199006127762d985b113e926f604f85229117222c41f49a3921e240c464861311f6461c482499f91b623440d288ca931f360c8b847b98e3212dc25a87b8886b2fec2cf4005800a10d24b7c0051379239e0028a448f0700143c1410b800a042a451c00513b922560028c7c8b0b00142c2425d800a09721cdc00507351cde0028736897b001425e4245800a0912221c00508850a4e00282928827001420942ad800a0ab2449c00518891f6600287d8912300144cf488f800a30d2325c0050c9522160028c0a908f001461b4843800a2fd2402c0051495200e0028bee9003001453b47fb800a477a3dac00524651e9e002906a8f2b00144c74793800a268a13bc00504ed098600282608ec7001492845e1800a17823aec005254109ae002826a8e5b001495b429f800a0a7a37dc005100909d6002827488cb001423246ef800a3a02295c0050a551ac600286ee8b9f00142e7466b800a1e9a31cc005240518d600287b48c670014763402b800a00aa050c005014118b600290668c4f00148cf4625800a3d5a307c00522cd17ce0028f9a8b4f0014889445f800a117a14cc00505310436002810c8b43001488f459f800a17ca263c005098d1666002860e821300140844593800a41a22bfc005206d15a6002905e8a5b001480a4323800a0c8a294c0050afd14960028e6c8a4700142d34507800a18e224ed00d10010d8e1b1908086d30da442144718c86193c48f4451875a078a215c199104d0f3e15c84b312450d762d985b111cd0c6e19386b0822b16f411b811484ff0d74364427d86b2244a12dc18d0326356a10bc199031a065c68941f5842e07d2127c2170f250936627860c840f3cbc618417182e2315a0fdc0990855070e12d81c2831f01142384169863e0c6a0adca670ec504ee324813a827f177c2b44133974a06aa08cc75d0231045633c87fa814b04f408a4063809a211a01dc6250cd5003e1ee872c801b2f741814005800a1bea003c0fd031e421a002c0051442014c02786270c66148c2928a67162e04fc44a888f1122224c2b090ec800b))) (q (q (ReplayFast.packedGroup 6 0x39c0038d651fda041483184af1bae115489586cf0e8a01840f6400780ba338c0448d4701c6016c07380071f82226436a86cb09e6030a02ecde100b601046bd80e7001645d46ed851711a9016e0208d7b0016039c6248de116f645d42c98ddb1a2e114c28b87d5134901060058c4900b6038c06f804080b705440198ddd00162a640738c491a8e228401b80ff209e421c36a86db0dda37842a285171a2e376c02680f307f614ac22e8dd700b6338c045815d09d602dc44c80850296359202dc43713f501065468ce28067002c01984af096e35946a3804111422dec0be88531b9a112418640418016145407388d480671454073800b11aa00cc6b28de1001631246a388a116f6164c8ba8d170282376a019cde101ce002c54d8d171a8e22845bd817d020a45d40b68dcd1bb60c640808dd0801706140338d17015635940058ddd0066338c071805b1bb6378428a84b700ba1fbc2178dd507c6010202ec00b1bba02ac6b284b70a2a00cc67180e3030a375c26683dd0306215202dc00b1bba0f9c28c803319c6038c0558d65030a12dc020cb7b10a900ce0058ddd0066376c28c80408067019c68b8033001637740558d650972375c05a87ee80830394019c0671a2e2b7c01986eb0ede1b9c0058ddd0156359409b80471bc2016c28a806509b500ce0558d65030a020a005c0410016145c6ed400b80ce345c0058033029a0c346a380671a2e06846bd88a11bc202b43f78415086e338c20b805d0d8902b60558d65030a375c02ac4bb113101060558d6500ce345c0058185189202ec6ed8033029a351c6e280ad008230546e882f51b4a0a9c02a87a50976375a02ac0f30fde11742dd8054815b351c6e280671a2e1b84379814301c602b20a1c0ab1aca019c68b8385174e37440d08d7a817702ac6b2813700ce345c005818501d6351c05d81a11ba20e146e2814d02861e9437386e10ea61bcc0de8b7b01de2ac42c44143815635946a380eb026e12bc0c189bd159502ee0558d651a8e03f407581851142421a055c0ab1a8d02b667180930ac63782055c0671a2e02ac07580e31bb6338c04984750016052c0b140ab8156019c68b819d1af605bc09e81a3001606140de830d0a2a145c0a48ddd0066376a055c0671a2e06746bd8e5d0de9019e05684af1a8e02ec0c2806711323592033c0ab00ce35ec005819f027340b418640ad8156019c6bd80ad11823592056c07700ce35ec0558de11a8e02ec0c285171bb645d467180ad089a115427984f91bae255c7c4891c815b44ac36786d91f8102ae6ee81450176145423e86f70ed202ac1f38120815702ec6ee81450a2a11f437b87690dea3bdc37986cb00ce35ec6f080df030a311c6218ddb22ea338c04480ad01561aec89585b50456175c20183e30243136c072c4af00ed02ee0338d7b030a378405d8d65033e37440728ddd0a2a060c25781011bb645d45bd41018a2a051422983e709b61d943b4877b165e1442072c0671af602ec6b2819f1ba2013c6f080bd1a8e2dec0be91751b9a376c28b84530306131425f8ffd134e0c745dd40bb9bc2019c6bd80df017a312408b8b7b012a45d46ed80bb1bba351c0be8dcd1796135428b86391bae13040c140bb80ce35ec6f08b7b22ea376c09b81850a320f9c0c184af09b61d9437080838f4a351a038c1b7095e060a033c1511a8e228409e80ff0a8a01c202ec6d900e100a60e09136801706fc6a38067005237740a3800b1af606140cf81a11aca378468b84b70a2a037c0a088511bb61b848ba86f316f606f2014c07f010606146a380291aca138c02bc4af0e2d00a60058d7b00ba041402c400b80ae00a400580b5886e3782005c0b51a2e037c02b80291bb610540ff8de1087637541f0800b1a8d02d6033805700520174180807b1892441c2e480bb016a43742318801112d02ee2168de0816b019c1808c490afe0aa4186405b886e10ec6ed88b71ba9015e014841502a2019c180818519c6022c02b8f410286105c36186c50d821b94376830d0346359408090c509d6057202bcd1719c600a420a815100ba020c7a08171089a16ec29d83d31c9a2522014c05d00ce01ec04181851892016c02b8d170052122c0f4844d19c644ac09086cc8053037c0a1815103fe01ec0418ddb01ca02d4014844d08f21b3c35c80371a8d02d66718f41031d00a66ed8143011a02ec05a8029079a12bc09c8d650986377441e910f1dfa136a09cc0df02024314373838b027237341398d9883d33c3c22d85ce81cb0f841f38dd51eaa377202dc05d0fde376c033807f00f601b40c2851715be05447a081430fde338c07280351bb61b0c0de87fd08321bdc3d48dd51bc615d402d41219a8e03fc82940b7809607fc0f48ed080bb07fc0338dd7024235ec05b8ce31bc2012c02e81e987ba093202ec0e3006a050c76886db00ba351a05bcde1016e13a405b807b1e7a02ea090c121016e375c03d8ec103d109361ec8ddd03db128c6ea41e999c635940c284bb037e068468b845522561b3c37288511a8d06fe033830106190486033830115dd02de6f080b719c610546eb806703fe050c07181211bb610bc3118dd48243038c01a8dd700960f6c23b844f1bad02de20a8dd700ce10dc21d8ddb1baa050c07581ff0c45019e6e280b71bb603ac1138067024201ec041807f0e42369402481ff037e) (ReplayFast.packedGroup 6 0x46606d84eb153d039e2758aa881b7036c33d80e7023228bc51584eb1459046606d8119153a0c0c2758aa68233036c03b867b06ee033c774904124a6195c76280db0192179c0a88a7b02ba240c4ea816d0f8e2a5c08c891682a3054419b863b019e3ba40b687c30e963304275855f1dd205b43e2871513ae2a944ee822d0ac22a8c8ab8e371caa180c155415182a229f20b6c63b1e2238b44e840dba49219ec07380c914524924519863b066e44bc1a8884b0cb219dc41c87bd1c821664167879d061e036c11488851389039e06480e702da29f432c849514ce44bc1a885e70cee166416782d90f3a2a9c31d833700ce16a42d885b30a462a2c4eb8bbf086105b60b68a83036a063c7fc41b5950619642f386770f861d2c3e2878d0c76125453382870b3202b43ce89310ba242542af8561150216dc771852314f208a42d8852682db44bc1a8822f0cb219dc19b87dd02ae247c7fc87bd1c820c3c167859882bb0cdc53d415189d629ea073c16d0192039c0db891281cf05b40a887dd02ae039a0a8c16d019205740a8418f866e0d0c4894151954e29f454b8aa50c762864117833709b230bc2af8561154605447e789d682bb05b40648a7d152e0cdc553863b02ba157c2b78cc1211a2a8a0aecaa7019229f419b904906a2195c78a81e502ba063c2d485bd16a243ec4eb80bd0f8a0ae438d828e831f05b4064828714fa057432b8f151ea62a9c31d8337152e41242f385390c122a8c73d8f2703921f0c3a5818e82bb0a1c0ae8f88831f195c32384d91982199c2af83011e2a05c67a982ea82db0324181863b14fe08bc1aa891b02c71fac550415d8cae19dc2fe85f71e2a2d0c1e3845708ba192c0e38b7300fe1e9c0d3810d0bc105461a082b90aa607bc1294141881205020a3c79b0a0d050e2e482350a4505062e48522822b04742cc410192be13ac4a940c98bce496c03b81b7020203244644101822a0402064c5e724b60dd408a807709d20a1c064826f1386242c1ad811b9232039e2758916819304541ba912309d2179c92d807723ca180c0738c2101924114166411586ea479482485e724b607e2080ce89019e039e1ba91232092179c92d860300ee13a44598c2081cb133424a89eb1eed030e0db808a817706c40d7800c816f0d945434043875a10c2006c0b700863cf4477800d00b624b44a6891b02360b4478f87310e4e09fc18140b78086428205ac4d1121d00360218e4d008625b4850800c80871a844b68043001902b67518fe905ae3dca021c0b70d4225b405680770086232448d8eb30f9e1dcc3e8874b0e4e1f4c38d80b5211224ec4ac840506da1754257818506060c1405d815109ca185c3108493083a1aca05dc91b0ffe045482e88ef252e11044b340b78d422522021c6a112da0bcc05680770d4225b405a87ff001a033c1b88043064e0c6c1e288aa816b0d24343868917c502b635084fd00b902ae33a85b90c69022e0d7805c81071f842628fb880cf491c33f405d91aa01744e08067130a0cfc1818995060a1924041899b015626fc35f863b0f8a1f0c7c5874b131619941b9855f209226ec2b089b922ae44e4771808a8157020c4cd805d1382019c4c288d50d42393c7c48ecd136226844dd898b0ce20e22041c99500ba27041818067130a235478f87351dc21abc3e486bf137e1a847278e4d1362268416989aa80cf01744e088d5060626c40418659132a26ac2478067133606940e989bf19ce2682033c05d1382020c033869323c9019e7f88066810726c446a83030b7a01744e085db0cee345434b869f137e0d4431d83431ff21f0c3de87c90e9639043a189950ae248b44cd8603046e1e0c1a392aa80cf26fc46a83030c763c4c3e487430f861d2c1a1805d1382176c75f8351132a0c148ca83910abe06d202ec05d0606019c5f2899a80cf170c4dc82370cf20c0c2de868f1052265403389bf102e3fc41a584e7060a26842f291a9039e1dfc4dd85d901060b0c7f182ff0f06169c8be87510a9e17ca041c37f23c9019e033898b0e3a3aca033c8d506861a3c79387c50f0a19ec1a386a32371017646a898500ba266c1818643015626fc1a2863b1e221f0c3e487270e961d0c03389b901062654182835f1fb64654239857b07d615ac15f8871104a26ec21081f31355020e4c288d5068a18ec0418f1080cf261446a80ab137e0d14181863b1e221ef471380ad00ce262a056c5b7130a235405589bf068a0c0c31d868f1e221f0c3a587c50eb616cc02e899b0c66100435180ad18b644e4771846f0746106c4d040ad8abe46544ca40ab8606261405580ad1316177c4c288d500ba266c19f85b90d1e20a416a83490cbe3bbc3bc866b134226c408280a90a021b4438b8cb4815b190c46a882925221f4c32f8715210a2682055c05d1336261446a833f0c8626e42d780ab131608ac15c92910f661f4c18082d506923f5a055c05d133616e42ef83490cd646a483f861d1f55022e1d181cf0f962682041c7bd1c4e019e759899480bb2f94181405b80ee2352020c8470b2a1fea019c3950221001e6f080331bba351c0038ddb00ba338c071805b1532039c2518dd50832145c55f400b829a220a003c0411af6351c02d800b01ce001c68b809b08ce375c03380551ac9019e00580411af600cc8158ddc800f378402e8ce3008235ec0198ddd0016)) (q (ReplayFast.packedGroup 6 0x2c9c79786770bce102400e8143028216f44b7805f1fc20fb41cb843107a21e6c0d181a10ea2043a02fc75f164e007420485e70cee05042de896f04ee099402f839716fd017e33b801d0b7a25bc31685e70812050c3af82770282099402f88910cde0fcc7d391191429017e1e3907f0f4100f62b791fc803b179c33b803d09023b1479785bb0c1e1d7c06680ad0d42032412281cb00be00f47628f2f019a19dc2f384810ebe16ec05686a10192091401791eb2076007433740ad807a3e240a8401d87a2007414b405fa4420d3c173403d80be02b401e83311e7502b6742805e807b02f4056805f007a02fc2f386a11f121a741ba864d12660c1449880071ca647cc8708daf03ce232205ec03d017e02f432b811b060606dc0dc411b817e0d4c056803d060a01dc1c8873f0e5e3c8c0c740bd9a2a017a056d0a500bf00f405f8677019202f408d92490cb2017c8178305015a055202fc11b0cb2492405f80bd06a6032401e805f02ba06fc7708e410f921cf41c88305093906fe1a98f1f1e4606fa0aec11b02ba3a8202fc11b1d42492405e803d017e017c0aec3cb1fd217f45b6846a80bf057447f8a7500be2d820dcc613036b017c4bb415d939e017c5124155866e0ccc4e787291449046e08d80bf017a0d4c16880c9007a055418288ff02ba2bac0b68391139e1cfc3978bc082ab046c05f80bd019240bc1818e251ca23b843e481b702aa1e644be4155817a02fc064902f023638947288ee10f9205747f78a268237179c92983772082195c0e440bd819202fc0aa80bd036a06e44f3811b00ed06e605f80c902aa02f40da81b90c760c1401e85e706823e2c0b68351224641240e48a3b023628f20e4c0cf11c2020403f88af0c0608ea0dccac502362b1a0dac155017a18ec05f8305019200f4897924906a206d451c8f8b13c506d61828aeb02db0e4475e8e2c817b055433680c9007a02fc52a89ef15922b742d9840502da3a84897924906a228fc1db87770f8a24c438d8ea307963fa40f285fd051e02f4235416d81922b5c2758076823718ec08d84d91fb61ebc35686bf1c5a05720aac0c915ce06dc49a403d82aa412489780e701920adc05f803d02da27c45138a09144a286c1a9830509b206d44e78aeb011d06d6824912f019e4a2444f81f120fa41146f6416d807a05548919049225e039c06482b7017e179c33b82b902da2b9c56c8a4115da136406782b12512227c95a830503e2169411f8c2520fa41143ec8d9b049633a20b6d0ff0c8244bc05f82d11e3e0d4c398872702da0c1417c81e5251229a40c7c1b7119105b6598830309d62d1201ec0bf007a0d040dc803d05720d040aa80e701920adc0b69049126244bc05f85e714762b5c06782b10aaa0aac44f830522ee1e5c1da872b15a905b6824912f017e179c0b68a3f019e227c03f88e082db24c4182863b0d7e1f0c3a591951ebe3f6c2af84d9147a2b8406782b10aaa14e411f8c24807b055489780e7019202fc0ae803d13de279c4f4863b0233136408c415d920e241201ec0bf06a60cdc168815521fe190489782b702ba0c1401e863b034a37dc4e48725019e4b1c155415d82aa44bc503830309d6283a0aac0e7019202fc1a8837702aa05740da81c9120e063c16881a51c4a05b4187418f817e12bc4f7863b031e38b20e4c1b502ba05541bb835101ce032405f844d039227bc4f389c713c61924182863b1c5a19643e187270e963f6c8ca84d70abe12544f284cf03ce399a0e4c1b502ba05541bb80bf03922414503803d139107260da815d02aa0ddc1a880bf0cb206fc0b68f22837f0b444e6863b14ed06d60ae815506ee039c06480bf057206d40dccf1f1dc21f2480641b5817e28fc31d86bf0f8628f43a592dc831f1f0c3a58fdb09b201da0b6cee10f920eda0aec37706a2039c06480bf02ba0ae45208a4714ea0b4478f822d0b6a192418287310e6a3b84393874b0d5e0be4364811702da295c52f80c914820b4c464416d83ca032452086730cb212547518a5f099e29c420284d70a3a163c29f861082bb05541bb835101ce032405f89f1139e289c1688f230c920c14398808f0e4e289417c81e514223a8c50d84eb1411055607380c915d5046e257902f06820cdc31d890713d215dc08cd2551dc902b6056859881cf02fc2f386a11e763e2434e8ea120820cc41ba8077036e232415c88e511ea0ce447940db8cae2aea05fc0bf2082036c07386a11565039e05f90410d4202fc92480db01cd02fe06d85e70cee046408d840908fe16ec797875f02a21a840648abd156605548978659034602fc2228447092a128c26740bf946a174456083b5100a170424a8ab9099e135c05f4155946a2af42e88ac10ebe0ed42dd8409087e2a7c40284d9017e170455c41519e5e10242f3867703721a7478e8ea1044a4064448843e8237054432c8077036e046a0a8c11901b6179c33b8eb521fe34545598351150a28d45609235157a2a3c339822f0a3a17440a88ab90c7a15842d681550d7a101455441558f161d2c2a18cc10cc60ed454f84d71f5d05465478ab302a2055428385b7146a2a14117886d05ae0b6431a804313be0ccc2da87590e66149c554404380863e9a0aac49501cd0546167859901cf039c54f41199f121a8406d8ab30cae2aa408c83c30ae60f2c7f48495220a132c2fe814b02a9) (ReplayFast.packedGroup 6 0x640a340ab803202aa0f6c0190861074e00c89f4839f006418d41cb80320e6a0e4c01905b502c600c80b08387006415141bf80320c820dcc0190ae9065600c8b78830f006460f418380322ea20b8c0190f6d05ae00c8a3082d300643dd4157803221aa0aac0191179053e00c8410828700643874141803218d209fc0190f3904c600c879a824700643c3411b80321e02089c0190a99036600c862e819b006424d40cb80320c8a042c019073d01be00c875680d300643aa405380321d42018c0190061013600c8084807b0b5433b804d0b32176c026869f1d6a16ec7ef8677007a01a481385291e5e40ec02985f30d420b544e1806f073a0f342ae8b43184e3d4c2af85fd0bfe396c1768319055a22d402e81130e32144c55b406f8b7617cc7db801905aa1e1c24c85230eaa073417291a880d7224c2968c2080d3014c0268fdf0bb63ad401e86a10cee01a403580190be60b542dd8787092e126430785230eaa03641ea840d082643d445a91e711ae0bac4528e5500de0acc24f82ad142501be00c85bb0c1e036445a805d029e307c61089090f720af44c3899103ce26b2035c069009a3f7c2ed869f05aa16ec33b806b0c1e148c0b8855880d70b5418b82e880d3013416a86770b31014e02685db1d6a0b5433b85990261013601e86a105aa176c33b86290cb21a4c32b91e5009a07e402980691f560bac03582b3010623040a589f711c101ae2dd84a9085220ec89d81c30a4501a68f290272122052444388e113ee3f1a029c04d007a1a4c8f286570cb218a416a85bb0bb619dc029903b138610a441d80690dde148c88c8327135230f2029c03d0cb21a4c32b82d505d6395402991e503f201340358a9100db06dc48b406b8a2e22ea034c01905aa12a421483a90e6e1632031c5151c25014e01e86930cb201dc83b805d23ca1a84941865703f218a42dd85db00a642444e1907d04b610a409f87371441014e029803d0d26196403b907700ba479432b81f90c8218a416a85db0cee018c2dd84291f561bbc291831f1f2e085a031c07706061a8494185bb09ae411425182eb21e6157c6178f3080a700f434991e50cb2013431482d52086411481682b300c6014c83c807705d641dc0f14063914e3b3a029c03d0cb219dc2ed8693009a479432b81f92086411481682b30c520b542dd830b0d1e48a41569079118242fc42482eb0c12078c1669077050e06140ca805305e20dbc39c86e51522245c09189b680a7145c70a404d807a1a4c8f286570cb218a433b847f090e0f4c02680190bfa0b542dd842f084a16141d08243048200c400d9045205a21f2026c4870cb200f42fe869323ca18a42ed86771dc6014c00c84a7208a21fc0b4403d8b76176c33b803d009a1a5c75f83170a46108c21281f680a7108c0fb404d9c9a176c2dd8605009a0ffc305803d068e3afc1b991f309c5013641e804c80a3254c1828916809f0b54487404d8b76176c3058605044a00f41a38ebf06ea01747268373063240648f9812f116900f601e8e4d0bb616ec303860b07fa0b540268e5f009e3eac41d9118809f270c174404d8c523b2201ec01905aa492c2ed85bb009a41748f3832d03ea47cc4d485a521c200f4173821d059a307c2fd913b0c09013602785bb0bb619dc050804d0cae1e52026c0190cee176c2dd83250a46102c05082d524962e3c02691af05920e7c518902d0851013e16a924b23ca0b54026d1f321c20ba2010c1570f7a1dc47208310803f222c616401982aa01a4035806d00a6018c0378019003e00840b280cb028219ec028804d009e01dc44e83430a0a2224593841f1d4613a45e5816b1b65032e06581551171014e026804f0286014c45a805c80a7050c065814100d601a4026804f00da01bc066805306a222d4418881d105e18ec1608ea9103e16cc8f3881a80a7050c026804f030e2074035806d00d201bc065883100a620bc160881f02360c1c19791770d8d046e27a8820819b05040a180cb00d601a40298051009a013c036806f0306061c418882d103a156c06685d90b02193c417855f105620842d5811a830705040a180cb00d601a40298051009a013c036806f06a222d44cb8831105a20bc2ad85d90b0218ec2af882113b633020b5c8a910ae2192065cb3712720134027816b034e22d4065805d09d6208a0b5c06b00d2008400f804d009e01b40378165125e00620aec18300b905560db80628283018c0a081b71161050603189af00d201ac036814100de00640a141518bb6148a0a1c04d009e069a0a0c06b00da0d241848faa8197013402780ca819b014c02880cc8237136452240cd8ade156a065c1a7116a2082031c06d00d6032c184806317222042065c0631022032c1a687e681971fb4066811b0fe2032c78f87330e36050457e8377100e110446441419732046e0318349102103360658021003e396402787e5009a22d2065c0cb23ae1f92065c04d009e032c0c3406380c620643ff84ef0ff1032e0c28f3280c7032c03187f5009a013c497880d0fda06943f840cb8fca3ccc026804f1169018e010801f009a013c03187e502ca22d2031c021003e0614947816b00c502f67f483ff1d46086c32d85e3243a12542c5814b010a02f423591bd01961a4205ec4950b16052c7f4865b0bc648741ff8ea30436121404240ad803a0ddc2a3405f8ebe)))) (q (q (q (ReplayFast.packedGroup 6 0x31940768517210d00060008c69002f128c635400187ea00d461980250252000400b8149018100e60c681ee802f2ecc07a804d1c5203cc5f38039172900060008c6f07d600d46198211030a009407483f502b2012c63183970a2a01142578125009a03dc0798b75172a005c3b58162808b05648a28bb3172a03d402286f8800300d46198b6300ca000460e80d118c604a4025820f0412312c60381490fae0a7c3d34129806e2eca025c04b01d2056428f851d0d561d3425a83bc81a30e5c2a4853302510006101800080cb061401a8c3301d205645b1806507ba318c1cb85490a6614540948c1d01a21c1437981bd01ea2eca094d1370aa2071c79a852281a3148428e8128804b00d4619802501a231bc11380c0825307ac144828b18ba068c5ca40d183fe0fac0008c1d043203061c78c4a80030614074815900022e540d1802b870e3172000c0490a42147414581eb0e0a1c2435586cf00020302012c1ff00fe01ec1fa80351866148428f8e29025204bc5f3802501f6041c2578bb3005600dc62581550e4231bc60e83eb009203443fb8b95011a1a92068c52108ce1adc631402b804a147428d802b18de08844228c07183a14dc143828b01a22e52015c025095e2d8c28f851d07d605f43c8874d077a00ac6314035806a05ee3018c7282c7056426d40f582f605bc5ba8be722ea31aa01ac03502c62ecc0bd816f16ea2f9c63580f510b5058e6328c690a320032089c16f001900e60c481ee806b42a46258c6502b2148428f814b07ee00e4637822513fe044c5ca80f5008a2dd401a808902c6230409680fb176604ac12241638a3e12bc2618c63032241948964039829603ac0ac85210a3e084c1f48039180e087402680f101ea2e545ba8045006a415c0448163117e1a9201cc2130072058c4608be71766072c36e825880e70fd407c80728397148428d81d482fb147428d866104260fac2b641738a3e146c1d3416d81d62ec20b1c4c318c6012c0ac816307be450a0b1c51f0a3a12bc2618c6307be0ef20acc13d1765054e02e8217001a213c2c9867902a62fb20a1c17302fa34da06dc659253d029e03c8a4a811f013c02e81af0019013e924804f145e492432c8d15251e0c0c534929f147a18ec8af849506a20b446fb8a5a809f003432c8677009e4a3c053822f06aa34541818599059e320439887270e96023c559863b02c5023e24a8355060a1924364808f05f2045c0f284cf09ae457c9318610814f003492486590cee29fc1ad8d150bb60c0c573863b060a12542cc8f8b059e0b6416b89e90b7a029c3ae82df028624c406d87ad039608e4050852319d6103427441438ca63f24570855f22ad029e53f830506b6196433b80a712622e3c32981e71f92369c570855f0b42455a053c5bd14fe0c142ed867701b61eb41e482390b4e148c0a1840d056e05b4563404f801a0cc41a183351e760cc45738f952505003602d81850a1e013c46480a7001a0dcc8f2400d9236016c496800d053a0c0a053c05b030a143c02788c9014e24b4137919d1299029e477895900b600341ab81590f3e3b843e480a6809f016c27e804f129a09be02d850312b1013e137804f125909be006826f0605016e02d800d04e625b413b891b0c9e0d7c181863b0842259c2e6880b24da157c2b088ef1f9e259213bcbe304e7016c02e800d0cb24a3c9218303125a2324137c5f91235094e02e81b703dd039e8ca8922818f17cc1be400d801a25aa048c4d90c76191c257809106623fe43e1874b1fb6248a048c67b0c7602442e5834111f2170c4ba923f15c6199a048c67b0d46383449189c30a1500fe4a68929122e00fc4aa8c0d12ae252c278809112a60b441a9863b0bf219241828df51bee184c475872506ee4b1c4fe403f92a630344ab8929007e094c464403f981a255c3508929122e393c4a5894d007e217c475403f8b72176c350824709e223fc04882b701ce1a641bb803f0c164af432b80c684a7217c47582b9122e23fc4a941cf8652073a126c3491a95092e16182332559091635490d8847f0d240b5cfc7047e046c16a829503be05ac29782e882d70b54196824302360eb40b59031037d08fe82e82d523ce0a540f1823b843e0ba2118c4ef0a12017208ac115125108b60d881ee845706bc0ae42298c76423c7c3418f831e28f20fcc2650a5907d611a91e881b3187c0f680d883e7176c50141f18bbe46fc16a823d0cf216f450182c3232646ac7c6806f010a20cc283888d055d02f61e580bc83df017404888df09de234a048c09103de07c446e8341133a07cc463409183e2237404888c703ea4a7c1a888db0d7e1ef472081f90c263f7c46688cb045a0b4418741f98122231c0f888dd11b61afc3e48743057212cc46541f580ba024446381f111ba196446d88d1119618ec26c92551e2102460f7809103e74794349869523ca479c33b85bd027702843ca4091919a07cc464809103e2237432c899e8123236c33b80910a0e12340f888dd0d06232a048c8d30bd207c446e86770fbe1f8c16782d905ae218c46581f5119e16c446d8ff90c76069434187c30d0a3df424884930e4e1d2c04882310d4e1b2409d8ef483eb01a42bf41f3919a07c446e88db0bf2232a0f7c1ef1c9a23420f8cd150cb223440f7c05d09d6234a021d02708c20d3427387fb0501006600c8042828f) (ReplayFast.packedGroup 6 0x3eb424a83a9098a051a01cc01f109900de00f81a8806b04c42cc401f9426441c56f809301de00d40d191e700520dec5cb8a13003e00d456f81a3173e033c0cb8ba105420a9c8838247172600dc01c816f1a5d00e60b7803903a2350201cc6fd0dc201c44e540379b2a36846b18db91b7608240748047026e453428b86e700ee12bc4e540359cc2164a00fca13012603bc56f8bf90b26068c00f802980be293200fca1317f2164c0d18d5f026e011c88391e7030a2b7c1bd83c11c720a9c5d081971af22e8c6ba91af1b1e02c46c8820301f6145c8a680770dce0a12008c6871f5900260088e0d0a2a0044004843d001a004470680091ad6354407e801f219a06140149260803f004470683e7003e3822008c0111c1235440048d6b006a061407e80eb0a2e421c02b815c806b004470480091ad6064c28b805c805331dc2c983ba802300446c483fb18ee383c4fc8cf51aa2080420a91a709d1004600f8e0f001a45d467a80091ad6354407e8135002200a40c98e0309d613cc08886d50d9644ac68d845d128100a60048d6b032622646a84011801235ac0c980551aa10026008800918ee00a441f804524ea0572019c18d13d900a600680118a2a383428b8e0907f621fc004c0391c1a05142578515001237fc1f184db0ed61d4c01b801100923822008c0290022380c63b83ef01ee07a40148039001210dc7bb40298072383428a8145095e00246ff83e309b61d9436580111c0600dc67a80e30ec23824014845d01e6250c7758360805300dc68d92752255002601c8e0d0a2a12bc01b8009082a00a47048433085e2f540064029828a03ac64340098022380c1cb84c9007238340a28515095e31dc08480331c120f9c26d87650ece1da401486d70dee2b7c1f380eb028a145467a8d5110ee41440b68009030a3d8c01a40338022380c1cb80391c1a051428a87ef1a3600a4379801f08f900a601c8e0d0a2a49d402e8d1b01be004470184c9095e00dc365877b08f203142888d89050e1a3c0cf81c918b1004601c8e0d028a1454257803707ba136c3b287670e9a3bdc03083b91bfe00440258e09006600a41814033882a10cc2178cf517aa2e22014c04b1c1212bc01c8e0d07ba00dc0a2851509b61d943a683b9072601846ff83bf0ed600a482a80e901c6037c6e68cf50066346a014c1ff0ace00a40398e11000e44441048d9c809712bc01b80391c1a0f740a2851509b61dac3a9804981d611ea01cc0391c12145c261803718ee00340478c67008a49d4235805d1636067c2528a92808b06742c98876807300e409e8d508073130c70184af006e383c2518d51003e37fc03090e30e9d00de01c804500ee00dc022c039008a145c27d8e09003e07ba022c05d031a3aec6c44039889a00e40228e0d0a2a017493a8199031a37f46c487cd0576225a022c039089a31dc2618e03089e11547048d1b07f614aa01cc039006f354422685170a2a38247078e0d07f626cc01b8cf51a36067460783f91b1100e60c284af008a38340248e0908a600e468d819d107d012600f800c808b06146a8844d098600dc7018d1b089e06747048d89107e27b463b80e901c6037c6e68cf51a362b7c86e842708720a6201cc0eb07ce215201bc44d08aa2b9470140299bd2082c0144035806e37a41c78dcd028a00d476886f90db6029201acde9040a082c6da8d9d038239ec2c3402980523672019cfff18ee097c138845f05864372014cde918ee081410782131b6a37340148e108057455c85b402984d60b641744025876211a47f04017898a1662007c02f08a1002e60c8aae800300a428f852100022f445d980fd0252011c00b8c690066047c37186a7010e002c62f802516c6147401a844d001e318c22e8457172a00ac0468b7517ce028c8ba84a7110a08d402940358a3e14840008bd1176603f409480470d4e002c62f802507ea21645ba808918d62e542179168805700045e88bb301fa04a40128047089a11745ca80dd0112066c0154033800212dc5e840178016005c62f402598d60094634800b0946317a015c5210a3e1952012cc6507ce00045e88519176612dc0c9800117a21e9437581590ede136a005c025001631a428d851f07c60e9a005c00b005300040c98bd080172ecc0148c6501ea0fec0008bd10056002c625402b805231941c7817b186500a628f851b0316009639d86df00022f440ac906117650006000802b0a2e14546328c6907f621fa000c02b004a000462f851f0a3a146c25781270a2a31a402c8028805700940008c5f005631a41f1815902e61d1c3b381208057052c015912517ce2ecc0b7812d01f600b401281850002317c0ac803318c62b941f8844d15a22e540d180cf18ba0ca41e883668067056428d80328057000462f851f0a3a146c25784c30053318c1ec9100804b2ecc0128c6920562f9c0b78038804b00945d9800118be05641f181730e8e1cec3b386df09b6413c2578ebb17cd0096012851518d100965d9851718ca03d40008c5f02b2146c77f8fb9098603ec0198c62800300046328517004a2ecc0898be6804b00945d98037006a30cc0008c6501da05647b2902b1d76312c63484af0a32083c1f381630eda1dac381877d0bd63b440e5817d18c601246038c6f00523072012c035186600940cf802a804b2f9c5d980ff02de061401a8c330002)) (q (ReplayFast.packedGroup 6 0x3c16a80410c1a01d4048807f00360bb40038fad095a065401e8534800f003c03a80410fd20b541768e770c1a001c02d85d90e0e44ec79f807680b7024403a800f00821fa403f8081214219e445189791f12108402d4007801e01d402080071e9d006e16a800f0fd20cb43068c050b8616f48e28fe712d23e342ec913b012a15e400d83f302d1024616a800f008218344078a4280eb0b5400780410c1a203c5814065800213a2020c2d505d203d402091e7065a08f48f7404185aa0ba407a8041146d016e27481948083003c03282d505d20aec30d883d00820194007883d05aa0bb40c28d4b00b609a443b406585aa0ba407a902c80832d2c02e400f85aa19e407f800f00820114850806501f203d421a8631032901960228009000f0e3400340458082003c35185f70c0617bc16a867905da011403280751a9601dc3a48b070e020ae404840758082003c2864049a2360bea020c041007a3cec07f82fc808319e416a85070236048c73b8ec90bb617dc09d400f85aa243c007402583b20bb2007c02505aa003c19680410cf201242cf91ad2556077407b81871d81012602480250082166c7d590b50611012601285bd001e19e42f786030f064aaa012c2d5001e0cb473b804101fe19e4012848509120124325820d099a067c7144049804a03e403d804121420c2408840258156009402480ff05aa003c19680411c5219e48518106809319e4007859f05aa0cb473b804101fe1c1c1bf8e290a46034c06480fb00920bb2012c0ab21420b54007832d1cee010407f8679033e476426690a307de119400480ef009a4a0c10f8c1313e601d4274817f004902ae16a800f065a39dc07f86790c9602ac0cf84cd08423cd2055c679001e0b5419680410bee192c351868d0b0a263c241804d01f603ac0b881d70155003e084800f047a0dfc007804105aa3f1c07680eb144503b618488970d4602ee05d825281d708ec83f400f846e03b40e782d50082003c351810919da03f418480ea82130b5407c80f517f5003e12082370b2e42842fe8295001e087c7d5400f801e43ca076c2d5047a08dc192810905ce03b411f81118d46225a084c04121c2165c2ce8309044e181c10f82950d45010616a8041214203fc33c8fad0b32280417d40d38136119c266404985aa0cb473b86790536070472a92b30cb6078c08681f0808301e407f82d50cf217bc30185fd0bee3eac0a482ed00820124196864b014204246a580d3055e070472a80cd1fa904267a98fcb020d012603f8237048243cc4ad86a3085e1a32020c5f71f561a8c16a82ed0bfa3fa472a847f0292180c2f7807f01fe19e402080651e7e125400790b703b6042416e815f009239dc22f898c809308f4024811103de209c258823123a10446215850e821319e40a082430061041e79a84cc8123294404840ff85aa2e1207ec22714a503ee10c821505cd03d611187f281df0b541738371112e03b607c908281d700247d58aea81cf1a8c575800881c70d3c00440dd94160d7c13e40d191920d8c1ad892280af015c03b40c98b223042062c67702a1024653084eb14b1009600080c511f21a2447b8025001a13ac47588f5007a024447240c58002009428291c911d102f6277800c811b24cc19d897c804b009400091c8804b23b44a0802512c6174c046896121120cc41a4892b25862462046c8ed128200944b1895f0c76023448c402591da0004344896112be1afc3de8e410049029601e834e8003000447684e712c2257c31d8f870f7a39040528963004b246478f803d1255000601280a5000202f447c897f09ce18ec7c387c30e961f243a186a30682031437783cf119103162128c5b0abe039a05ec4e7014a2604012c03d0003003406484e7004a02944c08001128e0074798400189ce2bac24a84e7004a23dc05289810cee003400085a90b5e25cc2ed83b11dc6170435881c505c60b6403484f10012148c0f785fd036649244024001926a2484203800100ab13c40f74001a49223242eb890d069e0002012c0a500aa21cc02a8025001a02f406280c989d600fa062c4f103de0cec06284ed1289031692488c90c764974060c4ed122902f602a800d11ea13ac475809191c6028c92485f911910156012892709da0032012c0a5004a24dc00e81ef023a243c281803e804b029405e844d001a105419d84f103de00744bf8ff901221f144ab878d092a01544bd80250c8a341c4ba81812206150c93e88c8817b23e4058c01d01450296433800d0e3e193c05285b3016223241b48eb30f9e1ab47cc8f870c2a18ec717895f12e2101c012894481631a3c4a4927d0a1d029600684e709de2582051c22d0019022e027808a812735140a9408f81ae1774294403382de00ca046c64f23f1010607b80408027171c009408982861c4a043c5311279012618b804880e719dc5d5407188fe210a032c6790cb90186205907a809f013c03b40598c7e032202ac0bd2115012e066815a80930c940df404788862852022c6fb111d00ee1d781b9227100e66c681771aa9007e509801f173e164a00fca13220e2e5c1368039003e0e1c61f401f942600dc8838b97003e479402280770076441c2308adf171631ec083889500d2052c023403ba20e099456f8149052600ec2cd903b09c6011e88382651842192c6094045942600dc0498adf0f62) (ReplayFast.packedGroup 6 0xae10b8185006a00ac2f480a701ad00ae34f8659005500d6897802b807e13dc0064023800202cc13680971659006e0008aea80271fa404b9216802327644eb801109da274a008c8e3002200740d789828023275c27789e0801f0d1c003400b81c60006000800b036e022a005c001036e02ec0058043001e010405d804300260244000800b211230e4054833f002211a42ee85b90d16061433a8c7f196a1cb402b81051989004605d800b0086010401a804b001f42240008013049a1de40b592950076006c413400b8176000432680bb008a010c009804908d20d2433a85b90bba1cb4082806900de06843b1865b00460284066810b06260104031800f05ca40ec8138011021205342668255076a3a342af800a802319d4343801103ee204c567802a80df000474586871e7101a61a892b104ad002e07a8e970015003e0248063008a0d2433a85b90bba1cb4082802301420334085831305d623c4007806910d2121408440698bba16e400986750c0a182c29a84a910c227fc409400f808a02ec1a486750b7201242ee872d020a23c408582eb00c61d8c1898687002207dc25e88fd001e12148de4063802611a423f8b1080930d24021804b0081011600080bb0692012434384e7008a1c2a024c34900860104024804b81f60b0403b40498002004c2348a12808700d402140458b72004c33a9107238e32143da4043800208ac0098a1d008216e40008ab517e23e9421084e716aa2c0412880c3049a29aa020c303006b06dc000c045001a000427780348003000400988ec806b000400988f88003010c0098045124600d42e280011f4a21bc49b4035808a010c33a803512ae248c4b18671001a24fc20285b509a2428c4bf897b00061ddc0208936808b00d405a8901007d010e006803510ea0034021830b00e9010e433867509a21a3c02190a3001a02f4495895d1d4a1f4c38d844100832324126822c806b00d4020804386a2034445680dc80831a84020803501ba00d41a88ebe808300d41a88fea806b00d42578748806b00d4020800d095e1a8479d895f09b2246470c830513864a12020c04109ea0032020c03512c6257c00988ed001a010446482b901460dd449588ff123101061bb822c806b13ac006402f86ea028a016c0eb07160e143ba401390be004c3a48013036e08aa013c3751f39004e0138f3d069a1a840099193006a00bc16c82d509a20dfc0b2802c806b3cf435080270cea21ec26e402f869a004c8c985c703ea3cf435080270cea033428384dd005e12142fe8483011e3f3c5c2820705f500be013834d0026464c79e86a10b8e07d41bf91e502ce024c05b85dd0cea03340e980630106043a009cf3d0d42009c1a684610cea125401a887b0bba158c009917d005e141c176865b03ba078413185790ad201f201ac0271e7a1a8426e402f8cea18ac31b82d509a2031c152802d816e0222013cf3d069a11842e38675004e00bc02085231ef608e411a86a1005a201447382ed05b2042c0e98710805b171c01386750082148c11a8239019a3cf41a6802d0fb600d423f86030bfa120c13d8fcf03ba01342708125102a133201ac027005a3cf433a85c70082148c11a82391ef600bc350837b06ce0d3475881d305b212f40318827001900b633a85c7004e0104291823504723dec0178f3d0d420dec0169155015606aa016c6750b8e009c0208523046a3dec0178f3d0d420dec1a6824f005a18ac01a872d024e0ba48139278806b196c1bd83670352131401a8063001900d61bd8367008500b633a85c7004e01042918235047203347bd802f1e7a1a841bd8367069a1d8c01a8507005a13443d68043810201fc03b87ab0006079c49840418b3a00bc0138f3d069a19d402186a10c4e221432580410be20dec62090dd0355010e0178313069a00942ce80271e7a19d43508627110a192c02085f106f6310404a90dd026500be0138f3d069a11842e38675046e479c2928045008217c462084e71d82409c7d54027869a166c013824d23ca479c012815f02c2067c03780690f5a00bc025402788c2139c013802f869a18ac7ee859b0b4a171c33a82e9008640ec111902d0091009e2cd85a51e7a0d342e386750ec6009c04c82830b3231fc32840278b8e19d41a680270b4a00d4066840f0816141c87882e10ca2171c2cd86750ec63cf41a686a10cd206dc1818bf1249e000c5ef4027805e009c01a4109809a060c44d8f24820f287c3c140b7870623141ab80b681b7036c35140ff824a0d445ab838521c237e2065d1e50196479a07ec3370e5e1ab45e086190d01016602c801c81f707f45f040a38186028a07cc60d07e6154410d918112f200bc2a540e395d6038a07bc1a71c72189207ace97126213bc55282c1168103be19b863b0ce615f472490fa804b0b5c01240ed85ca3edc0e640eb9bca0e041c38dbc80f301e471440d383f6110a064c2df0a0d00ee6a58fab23e22c1a00dc19f02c2057c1ba83511a960b540c28675211206dc181815d21462e1426683b500360a540ed885d0061006e00d82b9007628748e08a1681570c4c09940918606276416089e8810335cc6d8817919b501fe18188350f8101de3788879155613b454a407589de2e6a02dc60f1cf901062f685f50a4500ee41b8aad1692094457c401b94d629948e08a62801f077c01d804c800f))) (q (q (ReplayFast.packedGroup 6 0x2ba456d850904a62664282818f24fa2b32001c00306a2003e1818083067a2fdc0108ff880070c0c041833d001e3fe43de87711c82000c2508bf680070c0c1b5927d1082000c5378ab4801f059c049400d801e018c007800d017a00ea006c00f00ee00440078063001a01642768042801f003c3478749001e12bc01b8011007206140228919005e11c44af801511d901160228011006e00bc4764045807200dc00780450c9e1e643de8e2725221e3c27c88c912ba053c4a04045806e246201cc253001e1a3c27e4037817a003a00ac35f0b66005431d8fd3060a46d43e18229072203a43a5885507d64652007c0a30022003c0248074801f0044022800f0c7625fa007c011008a003c47c87990f861d2c4918011008a003c006896300ca13ac4ab897f1fb6135c7d6400b801601fc00340299136203c30640198072176c02486770032195c8249243005201bc04585bd232e1e4c0d3805105d60b6403480d900ce070c01b405185c63d4c1308275097a1562014c5db05d20bbc7a991fd0bea00a200cc0490bb619dc00c82e90c56004449e812b006a16ec3b140298216014200cc0490072176c33b806f0b7a018412582eb05b2042c0d38069255a00a404e806d01aa01ec00c90be80db012402f803680d316f412e813f0c4900a60d380490bb64ab48be809d01e600a401b4061809201bc2de85db0cee0774130826703c242fc8be80690d260ddc3c98061034d01a60d6831500c100e602485db0cee1efc7648f890c560ba4175806f04c2099c0f092d317b200e2033c06100ce455201cd0450af1002601c800880cf02743254061813e11648aa402f801e16f41a3802f1f1a032c03a402f801e08dc1a38e77058600bc1ba8074805f08dc1a38e77005e0dfa01bc011006a00da02ec4370069015e5cb8a1303f209e408340239222008a016c49700c100ae2dd8802800300040d485db0d3e18ac015814916d100ae2ed869f0c560ba2000c02b00ee017475f805700023ee48488015005a180c3a04057805606a412940558fd21764451405182560042025c443220d012601384d2808b009c1ba869a807f099c17540258b7e026c0b281050332283200ec5f300dd005600a83410686003400e88ed09d623ac012928f00a9009600a8343001a00741a088ed09de23e200ec331003a479c01385f3004a02140f9401d80ea003a00ac343002300340088015008613b40314015802a02c400a8677003a07bc43d8011002a179c02280b5007d011600684eb00c500760c2801100ed005604c8011801a004402283ab12fd00461168011002a06140569249007e01244a284ff12bd004600883790039011600a80030f46248a008c015119200440c2804b00a246944b8923b0089012e05f804a809301442798914808b03f43c48051234a25dc8ff8970803b176c00a822d030a2dbc01f84eb12be014448c4011803a0034008805700d100760378015066e003400880dd00cd004603780a100de005419b805711920de40088185003a011402888f5057201240364051860a06940284069802a23241aa806f066e019e0328dfa80af002c0378015066e003402b80651bf6028c924838714ba372c30189c31845015e1bb80a28097030448c401191920d545ae804b0022247c2d982b921f618ec03382cf11f5011602280692536015a022cf231dc21f245de91a521f625c200ac00d126608b40468091011e005449b8045017e017c08c8924811b005404689368123011431d8932811f249c276892a811b00fc32c8677022901b6185891f011a06d2028d15f0c9218ec19b835305a237dc6fa80ef0e4a1cfc36482f90722040c08f81bb04061ba492e8722809315bc05d404185b20b5c098839702ad009e32c80490082009c27b84eb1326009c02c8a90808300bc0db803d004e01b4028804106ba19f47b491ba80db06dc32c810080a30104013863b036e13ac4af402f805e4792020c02709ee13ac0208059011d009e0138659009308ac00640278cb2009c0db8048804f01b4315809100a2009c0514051818e18ac048924b0cb203341a087990f921d0c02840cd8cb223aa063c6570c5602449258b8f0cb20d0c0638009019a1a4c5028fb51391024632c8331068e034401e83b70f921d0c0db8051812223ac0288fb081a300f40db862b24960cc432c83b70f861d2c7fa86570c82254c4a880510c763d7c0d88665129e07bc2af91390b6e00740b083990c6503363cc87c50e2a1d6c32c803d120a421471f8a49003a06bc4c4406d8cb201b2063d1e5068e1a4c00440c39a46002a05dc5d90b6e44e429c8f5323ee155a05bcac7036e249205ac6590cee12542cc8147027e0f145b6846c816701d400440339ae2304c07f8e1b033e068c6c98d2501be00cc6ac40ab806a126424b85c903da148a054d09f0069029e28b8ab68003000406d406580020192052c00101490236000808c81430004073409980022faa048c0011345023e0008b0e8117000463d408380022362040c001171501fe0008a6c80fb00042b2407780023cc203ac0010d4501be000834e80d300044be40638002258202bc00111ed012e0008920809300044aa4045800224d2021c001128d010600089b4807700044c04035800213a2015cbb7042e06142c9812b09fa2edc10b81850b26096c095802b0656478c7e1912f1f2d) (ReplayFast.packedGroup 5 0xca009c46b0029001600180010022012403a8007063e002c2ef8013058e0b1400286d3056a013418483c31091005603a883d04920c0c5498df116350016009800122f2177c0018011009201d4005819d019e001426684211cfa3cfa002d2650006001c000803509c2137c00280088027177c00080030022012403a800b02c20b5446182911d120674009801504320854175401580ea04e2009c003099a039407c80710fdd0046001867900020044013803d21ea360c08680350062026c009929e800706dc00140118022059c000401180ea0042009c00106a2094c0438bad012a01e472b40118002004418c80068023000401282528013000433c91e505aa001c8838029205a03c403e860d00aa44ec22540018002004403a88088003004c00080351425000600480130b7a000400a85230022005c3c18036802b004400491e70bbe00d400c40138022002405191e70002183c00a85df0e22004a00ac011002e000400a8a1300ea00aa00ac0010022005c03a88a28023005c00485bd000219dc2ed80c50022005400d801f11261614053401f881a102c098800923ce00045cb8a1300ae01ac0408acf18a1006e00480110bb619dc01a8b971426015c00f85cf184241d4159807301a612aa00bc00923ce0b2c16180170cee176c00d80350b9e284a00dc001001216f405191e70586005c06285db0cee0b2402f840d081603dc0989031007e31b200cc36706f6213200bc0091a4e004c1b380230111005600480010bb62f6c02b88a30069002600a806f0032002400a806f002e006602480a2802f005c03a9280802f441c00a806f01462f2c23480a300920b5433c803508760f5c00b8f3e802b00047e8801b172e04ac07080b300060e942ed85690069004e1bd8367109d000600a8001002604ac88381ab0145004e000859d0b4601bc12180190172223c0528075002500660518049001301d43854001802a00242d2859d0b4600bc11c862706ce028c0d5929f0002012c315826114260bac01a902700be035200ac5a50b3a168c01c80a3007608d400c8b970256097c02e8047002a2b3c8be4019847216942ce85a304ca1c2c5098693006a02ac064805f0042051c00c8ae5005900ee01c80a300920ddc037812b00de3e3c04b9027185500e603a883f062e0dec119806e8013002403a8089014601240378265109d00260048e1b006a46240ba403780ea3012010c507008212a200ac035015202bc029400f806a0ecc932400380220c0c0418bf10022000c1ac800e80070c0c31d8011000602dc77287c30e9629fc2c1818f00ea46542af80c28007000c008c04f0145000e18180830006)) (q (ReplayFast.packedGroup 2 0x133424a842124ca12a402d80348013001488380010022000c0248075001605849328003006a138426f80710011001600080030022012403a800b000e06b400284bf149e0072002c0030cf20b540088001009201d400581ad098e045c3698005000e0c7c0af8161084200540ab80ed114a061c0094015806a) (ReplayFast.packedGroup 1 0x68003005e00440018049000a000403a8007063e002c00180490cf20f5c307800e800b000c0008011009201d4003831f0cf200140ce91070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27483 : (runProg 6 (evenMask 217) (s27483,get4 s27483 0) p27483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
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
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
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
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h16 h32 h46 h47 h64 h74 h78 h90 h91 h96 h106 h109 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have good : Claims4 f s27483 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4026 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z973 4),(R Z5158 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,Z6350,Z1871,Z1871⟩,⟨(R u120 Z2904 120),(R Z7750 u46 46),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u68 Z172 68),Z4418,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1126,(R Z5425 u91 91),Z1126,Z1126⟩,⟨Z2060,Z6602,Z2060,Z2060⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u1 Z398 1),(R Z4773 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1394,(R Z5692 u112 112),Z1394,Z1394⟩,⟨(R u47 Z2413 47),(R Z6877 u64 64),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3493⟩,⟨⟨Z669,(R Z4903 u78 78),Z669,Z669⟩,⟨(R u32 (R u16 Z1609 16) 32),Z6010,(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨(R u53 Z2724 53),Z7348,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4088,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),Z5181,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1949 u46 46),Z6414,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2928 57),(R Z7836 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4650 u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1163,(R (R (R Z5481 u91 91) u109 109) u112 112),Z1163,Z1163⟩,⟨(R u106 Z2167 106),Z6682,(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u120 Z3292 120)⟩,⟨⟨Z517,(R (R Z4811 u78 78) u91 91),Z517,Z517⟩,⟨Z1484,(R Z5795 u109 109),Z1484,Z1484⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7026 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3548⟩,⟨⟨Z745,(R Z4995 u112 112),Z745,Z745⟩,⟨Z1706,(R Z6086 u46 46),Z1706,Z1706⟩,⟨(R u117 Z2748 117),(R Z7574 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4158 u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),Z5233,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1971,Z6486,Z1971,Z1971⟩,Z2999⟩,⟨⟨Z302,Z4686,Z302,Z302⟩,⟨(R Z1205 u56 56),(R (R Z5506 u91 91) u124 124),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2223,(R Z6746 u74 74),Z2223,Z2223⟩,Z3372⟩,⟨⟨(R u4 Z561 4),(R (R Z4851 u78 78) u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1515 32),(R (R Z5829 u109 109) u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2623,(R (R Z7091 u46 46) u74 74),Z2623,Z2623⟩,Z3617⟩,⟨⟨(R u65 Z840 65),(R Z5041 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1796,(R (R Z6156 u46 46) u74 74),Z1796,Z1796⟩,⟨(R u117 Z2785 117),(R Z7639 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4314 u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1107,(R Z5291 u109 109),Z1107,Z1107⟩,⟨Z2016,Z6538,Z2016,Z2016⟩,Z3072⟩,⟨⟨(R u4 Z341 4),(R Z4751 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u90 Z1316 90),(R Z5566 u112 112),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u106 Z2272 106),Z6821,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3422⟩,⟨⟨Z639,(R (R Z4881 u78 78) u109 109),Z639,Z639⟩,⟨(R u32 Z1561 32),(R Z5866 u124 124),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2668,Z7221,Z2668,Z2668⟩,Z3692⟩,⟨⟨(R u90 Z908 90),(R Z5101 u91 91),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u4 Z1831 4),Z6242,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2843 117),(R (R Z7684 u46 46) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4038 u78 78) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z982 4),Z5163,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1900 117),Z6362,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2908 120),(R Z7758 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4528 u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1134,(R Z5445 u91 91),Z1134,Z1134⟩,⟨(R u120 Z2072 120),Z6622,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R Z3205 u122 122)⟩,⟨⟨(R u65 Z428 65),(R Z4778 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5724,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u47 Z2417 47),Z6901,(R u47 Z2417 47),(R u47 Z2417 47)⟩,Z3501⟩,⟨⟨(R u16 Z707 16),Z4928,(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R u32 Z1617 32),(R Z6030 u74 74),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u53 Z2729 53),(R Z7361 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4096 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5208 u91 91),Z1023,Z1023⟩,⟨Z1955,Z6430,Z1955,Z1955⟩,(R u121 Z2937 121)⟩,⟨⟨Z248,(R Z4656 u112 112),Z248,Z248⟩,⟨Z1175,(R (R Z5486 u91 91) u109 109),Z1175,Z1175⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R Z6710 u64 64),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,Z3323⟩,⟨⟨(R Z540 u91 91),(R Z4817 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1496,(R Z5800 u112 112),Z1496,Z1496⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7042 u74 74),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3577⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z5021 u109 109),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u106 Z1743 106),(R Z6106 u74 74),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2753,Z7582,Z2753,Z2753⟩,Z3841⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4194 u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1087,Z5259,Z1087,Z1087⟩,⟨Z1975,(R Z6492 u64 64),Z1975,Z1975⟩,(R u57 Z3003 57)⟩,⟨⟨Z316,(R Z4734 u78 78),Z316,Z316⟩,⟨(R u120 Z1221 120),(R Z5529 u124 124),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2235,(R Z6760 u46 46),Z2235,Z2235⟩,Z3378⟩,⟨⟨(R u68 Z580 68),(R Z4858 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u90 Z1533 90),(R Z5838 u112 112),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2645,(R Z7118 u74 74),Z2645,Z2645⟩,Z3637⟩,⟨⟨(R u65 Z851 65),Z5064,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,Z6170,Z1805,Z1805⟩,⟨(R u117 Z2789 117),Z7644,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4358 u91 91) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1114,(R Z5296 u112 112),Z1114,Z1114⟩,⟨(R Z2027 u111 111),Z6549,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R Z4757 u78 78),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R (R u90 (R Z1337 u74 74) 90) u122 122),(R Z5571 u112 112),(R (R u90 (R Z1337 u74 74) 90) u122 122),(R (R u90 (R Z1337 u74 74) 90) u122 122)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6834,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3428⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R (R Z4886 u78 78) u112 112) u124 124),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1566,Z5962,Z1566,Z1566⟩,⟨Z2680,(R Z7244 u46 46),Z2680,Z2680⟩,Z3727⟩,⟨⟨Z938,(R Z5108 u112 112),Z938,Z938⟩,⟨(R u4 Z1837 4),Z6254,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2847 117),(R Z7696 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4044 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R Z5170 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1913 117),Z6378,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2914 57),(R Z7768 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z192 1),Z4600,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1151,(R (R Z5456 u91 91) u109 109),Z1151,Z1151⟩,⟨(R u57 Z2100 57),(R Z6638 u46 46),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z462 u42 42),(R Z4783 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1470,(R Z5731 u109 109),Z1470,Z1470⟩,⟨(R u47 Z2426 47),(R Z6916 u64 64),(R u47 Z2426 47),(R u47 Z2426 47)⟩,Z3527⟩,⟨⟨(R u16 Z711 16),(R Z4957 u91 91),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6054,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u117 Z2737 117),(R Z7384 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4118,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1041 53),(R Z5217 u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1962,Z6450,Z1962,Z1962⟩,(R u121 Z2941 121)⟩,⟨⟨Z270,(R Z4668 u112 112),Z270,Z270⟩,⟨Z1179,(R (R (R Z5491 u91 91) u112 112) u124 124),Z1179,Z1179⟩,⟨(R u47 Z2190 47),(R Z6735 u74 74),(R u47 Z2190 47),(R u47 Z2190 47)⟩,Z3339⟩,⟨⟨(R Z545 u91 91),(R Z4821 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1500,(R Z5814 u124 124),Z1500,Z1500⟩,⟨Z2582,(R Z7055 u74 74),Z2582,Z2582⟩,Z3593⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R (R Z5029 u109 109) u112 112),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨(R u106 Z1755 106),(R Z6126 u74 74),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2761 53),Z7588,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4210,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1097,(R Z5277 u109 109),Z1097,Z1097⟩,⟨Z1984,Z6506,Z1984,Z1984⟩,(R u57 Z3013 57)⟩,⟨⟨Z328,(R Z4742 u78 78),Z328,Z328⟩,⟨(R u57 Z1248 57),(R Z5551 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2239,Z6773,Z2239,Z2239⟩,Z3386⟩,⟨⟨Z599,(R Z4871 u78 78),Z599,Z599⟩,⟨Z1553,(R (R Z5844 u112 112) u124 124),Z1553,Z1553⟩,⟨Z2649,(R (R Z7136 u64 64) u74 74),Z2649,Z2649⟩,Z3645⟩,⟨⟨(R Z885 u26 26),(R Z5090 u91 91),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1815,Z6193,Z1815,Z1815⟩,⟨(R u53 Z2819 53),(R Z7659 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4368 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1118,Z5305,Z1118,Z1118⟩,⟨Z2032,Z6562,Z2032,Z2032⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z366 68),(R Z4762 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1346,Z5586,Z1346,Z1346⟩,⟨(R u47 Z2405 47),(R Z6844 u46 46),(R u47 Z2405 47),(R u47 Z2405 47)⟩,Z3456⟩,⟨⟨(R u16 Z654 16),(R (R Z4891 u78 78) u124 124),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1593,Z5982,Z1593,Z1593⟩,⟨(R u120 Z2698 120),(R (R Z7289 u46 46) u64 64),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3733⟩,⟨⟨Z944,Z5113,Z944,Z944⟩,⟨(R u68 Z1853 68),Z6266,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2894 120),(R Z7704 u64 64),(R u120 Z2894 120),(R u120 Z2894 120)⟩,(R Z3996 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4048 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R (R Z5175 u112 112) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1937,Z6402,Z1937,Z1937⟩,⟨(R u57 Z2918 57),(R Z7790 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4621 u109 109) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1158,(R (R Z5474 u91 91) u112 112),Z1158,Z1158⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6658 u46 46),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3259⟩,⟨⟨Z509,(R (R (R Z4805 u78 78) u91 91) u109 109),Z509,Z509⟩,⟨Z1476,(R Z5736 u112 112),Z1476,Z1476⟩,⟨(R u16 Z2472 16),(R Z6991 u64 64),(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3538⟩,⟨⟨(R u47 (R u16 Z715 16) 47),(R Z4965 u91 91),(R u47 (R u16 Z715 16) 47),(R u47 (R u16 Z715 16) 47)⟩,⟨(R u65 Z1692 65),Z6070,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2742 117),(R Z7511 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3805⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4134,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1059 117),Z5223,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1966,Z6466,Z1966,Z1966⟩,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z279 u78 78),(R Z4672 u112 112),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u32 Z1184 32),(R Z5497 u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2198,(R Z6740 u74 74),Z2198,Z2198⟩,Z3353⟩,⟨⟨(R u4 Z554 4),(R Z4840 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1508,(R (R Z5821 u109 109) u112 112),Z1508,Z1508⟩,⟨(R Z2608 u122 122),(R Z7062 u74 74),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3609⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R Z5036 u112 112),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨Z1787,(R Z6142 u74 74),Z1787,Z1787⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7608 u46 46),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4230,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1102,Z5284,Z1102,Z1102⟩,⟨Z2007,Z6526,Z2007,Z2007⟩,(R u121 Z3037 121)⟩,⟨⟨Z333,(R Z4746 u78 78),Z333,Z333⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5557,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2248,(R Z6805 u64 64),Z2248,Z2248⟩,Z3415⟩,⟨⟨Z615,(R (R (R Z4876 u78 78) u109 109) u112 112),Z615,Z615⟩,⟨(R u32 Z1557 32),(R (R Z5851 u112 112) u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2661,(R (R (R Z7169 u46 46) u64 64) u74 74),Z2661,Z2661⟩,Z3671⟩,⟨⟨(R u90 Z895 90),(R (R Z5095 u91 91) u112 112),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u4 Z1822 4),Z6214,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7674 u46 46),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z3919⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4394 u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1122,(R Z5419 u91 91),Z1122,Z1122⟩,⟨(R Z2054 u56 56),Z6570,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z379 68),(R Z4767 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1363,(R Z5687 u112 112),Z1363,Z1363⟩,⟨(R u47 Z2409 47),(R Z6855 u64 64),(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3472⟩,⟨⟨Z660,(R Z4896 u78 78),Z660,Z660⟩,⟨(R (R Z1600 u91 91) u96 96),Z5994,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R Z2716 u124 124),(R Z7339 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3741⟩,⟨⟨(R Z967 u91 91),(R Z5135 u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1860 68),(R Z6280 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2900 120),(R (R Z7729 u46 46) u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩,(R (R Z4020 u78 78) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4027 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z976 4),Z5159,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),Z6354,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2905 120),(R Z7753 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u68 Z173 68),Z4490,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1127,(R (R Z5428 u91 91) u124 124),Z1127,Z1127⟩,⟨(R u120 Z2062 120),Z6606,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u1 Z402 1),(R Z4775 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u32 Z1400 32),(R Z5717 u109 109),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u47 Z2414 47),(R Z6879 u46 46),(R u47 Z2414 47),(R u47 Z2414 47)⟩,Z3495⟩,⟨⟨(R Z677 u46 46),(R Z4906 u91 91),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u32 Z1611 32),(R Z6014 u46 46),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u53 Z2725 53),(R Z7349 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4092 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),(R Z5184 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1951,Z6418,Z1951,Z1951⟩,⟨(R u57 Z2929 57),(R (R Z7845 u46 46) u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4653 u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1165,(R (R Z5482 u91 91) u109 109),Z1165,Z1165⟩,⟨(R u106 Z2173 106),(R Z6686 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨Z518,(R (R Z4812 u78 78) u91 91),Z518,Z518⟩,⟨Z1485,(R Z5796 u112 112),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7030 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3550⟩,⟨⟨Z748,(R Z5004 u109 109),Z748,Z748⟩,⟨Z1712,Z6094,Z1712,Z1712⟩,⟨(R u117 Z2750 117),Z7576,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3830⟩⟩,⟨⟨⟨Z88,Z4166,Z88,Z88⟩,⟨(R u117 Z1069 117),Z5234,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1972,(R Z6489 u64 64),Z1972,Z1972⟩,(R u57 Z3000 57)⟩,⟨⟨Z303,(R Z4722 u124 124),Z303,Z303⟩,⟨(R u120 Z1212 120),(R (R Z5507 u91 91) u124 124),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2224,(R (R Z6747 u64 64) u74 74),Z2224,Z2224⟩,Z3373⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z4852 u78 78) u112 112),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u32 Z1516 32),(R Z5830 u109 109),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2634,(R Z7108 u74 74),Z2634,Z2634⟩,Z3619⟩,⟨⟨(R u65 Z843 65),(R Z5055 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1799,(R Z6162 u74 74),Z1799,Z1799⟩,⟨(R u117 Z2786 117),Z7641,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4342 u91 91) u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1108,(R Z5292 u112 112),Z1108,Z1108⟩,⟨Z2022,Z6541,Z2022,Z2022⟩,(R Z3073 u64 64)⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R Z4753 u78 78) u91 91),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u90 Z1319 90),(R Z5567 u112 112),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6828 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3424⟩,⟨⟨(R Z646 u78 78),(R (R Z4882 u78 78) u109 109),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1562 32),Z5914,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2670,(R Z7223 u46 46),Z2670,Z2670⟩,Z3696⟩,⟨⟨Z913,Z5103,Z913,Z913⟩,⟨(R u4 Z1833 4),Z6246,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2844 117),(R Z7687 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z3975 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4039 u78 78) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z984 4),Z5164,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),Z6366,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2909 120),(R Z7759 u46 46),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u1 Z180 1),Z4552,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1135,(R (R Z5446 u91 91) u109 109),Z1135,Z1135⟩,⟨(R Z2078 u112 112),(R Z6626 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R Z3206 u122 122)⟩,⟨⟨(R u65 Z430 65),(R Z4779 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,(R (R Z5725 u109 109) u112 112),Z1447,Z1447⟩,⟨(R u47 Z2418 47),Z6907,(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3503⟩,⟨⟨(R u16 Z708 16),(R Z4930 u112 112),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R u32 (R u16 Z1618 16) 32),Z6034,(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨(R u53 Z2732 53),(R Z7366 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4100,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),(R Z5213 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1957,(R Z6434 u46 46),Z1957,Z1957⟩,(R u121 Z2938 121)⟩,⟨⟨Z249,(R (R Z4662 u112 112) u124 124),Z249,Z249⟩,⟨Z1176,(R (R Z5487 u91 91) u109 109),Z1176,Z1176⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),(R Z6727 u46 46),(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,Z3327⟩,⟨⟨Z541,(R (R Z4818 u78 78) u109 109),Z541,Z541⟩,⟨Z1497,(R Z5801 u112 112),Z1497,Z1497⟩,⟨Z2560,(R Z7043 u74 74),Z2560,Z2560⟩,Z3579⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R Z5022 u112 112),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨Z1744,(R Z6114 u74 74),Z1744,Z1744⟩,⟨(R u53 Z2758 53),(R Z7584 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4196 u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,(R Z5260 u109 109),Z1088,Z1088⟩,⟨Z1976,Z6493,Z1976,Z1976⟩,(R u57 Z3010 57)⟩,⟨⟨Z317,(R (R Z4736 u78 78) u91 91),Z317,Z317⟩,⟨(R u120 Z1224 120),(R Z5534 u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2236 u111 111),Z6766,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3382⟩,⟨⟨(R u68 Z581 68),(R (R Z4868 u78 78) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1535,(R (R Z5840 u112 112) u124 124),Z1535,Z1535⟩,⟨Z2646,(R (R Z7124 u46 46) u74 74),Z2646,Z2646⟩,Z3641⟩,⟨⟨(R u65 Z854 65),(R Z5066 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1808,Z6178,Z1808,Z1808⟩,⟨Z2806,(R Z7648 u46 46),Z2806,Z2806⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4362 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1115,(R Z5297 u112 112),Z1115,Z1115⟩,⟨(R Z2028 u111 111),(R Z6553 u46 46),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4759 u78 78),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),Z5576,(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩,⟨(R u47 Z2402 47),(R Z6835 u46 46),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3430⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4887 u78 78) u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1568,Z5966,Z1568,Z1568⟩,⟨Z2681,(R Z7256 u64 64),Z2681,Z2681⟩,Z3729⟩,⟨⟨Z940,Z5109,Z940,Z940⟩,⟨(R u4 Z1838 4),Z6258,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2848 117),Z7699,(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4045 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R Z5171 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1919 u109 109),(R Z6386 u46 46),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2915 57),Z7782,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4604,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1153,(R (R Z5457 u91 91) u112 112),Z1153,Z1153⟩,⟨(R u57 Z2102 57),Z6646,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3244⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R (R Z4799 u78 78) u91 91),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨Z1471,(R Z5732 u112 112),Z1471,Z1471⟩,⟨(R u47 Z2459 47),Z6923,(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3528⟩,⟨⟨(R u47 (R u16 Z712 16) 47),(R (R Z4958 u91 91) u109 109),(R u47 (R u16 Z712 16) 47),(R u47 (R u16 Z712 16) 47)⟩,⟨Z1659,Z6058,Z1659,Z1659⟩,⟨(R u117 Z2738 117),(R (R Z7394 u46 46) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3799⟩⟩,⟨⟨⟨Z35,Z4120,Z35,Z35⟩,⟨(R u117 Z1053 117),(R (R Z5219 u91 91) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1963,Z6453,Z1963,Z1963⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z275 u78 78),(R Z4669 u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1180,(R (R Z5492 u91 91) u112 112),Z1180,Z1180⟩,⟨Z2193,(R Z6736 u74 74),Z2193,Z2193⟩,Z3341⟩,⟨⟨Z546,(R (R Z4823 u78 78) u124 124),Z546,Z546⟩,⟨(R u32 Z1502 32),(R (R Z5817 u109 109) u112 112),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2598,(R Z7057 u74 74),Z2598,Z2598⟩,Z3594⟩,⟨⟨(R u32 (R u16 Z770 16) 32),(R Z5030 u109 109),(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨Z1761,(R Z6129 u74 74),Z1761,Z1761⟩,⟨(R u53 Z2762 53),(R Z7593 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4222 u109 109),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1098,(R Z5278 u112 112),Z1098,Z1098⟩,⟨(R u47 Z1986 47),Z6510,(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R u57 Z3014 57)⟩,⟨⟨Z329,(R (R Z4743 u78 78) u109 109),Z329,Z329⟩,⟨(R u57 Z1250 57),(R Z5552 u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2240 u111 111),Z6774,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3390⟩,⟨⟨Z602,(R (R Z4873 u78 78) u124 124),Z602,Z602⟩,⟨(R u32 Z1554 32),(R Z5845 u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2658,(R (R Z7141 u46 46) u74 74),Z2658,Z2658⟩,Z3647⟩,⟨⟨Z887,(R Z5091 u91 91),Z887,Z887⟩,⟨Z1816,Z6202,Z1816,Z1816⟩,⟨(R u53 Z2820 53),(R Z7663 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4374,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1119,Z5306,Z1119,Z1119⟩,⟨(R Z2051 u56 56),(R Z6565 u64 64),(R Z2051 u56 56),(R Z2051 u56 56)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z367 68),(R Z4763 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1347,(R Z5673 u112 112),Z1347,Z1347⟩,⟨(R u47 Z2406 47),Z6846,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3469⟩,⟨⟨(R u16 Z655 16),(R Z4892 u78 78),(R u16 Z655 16),(R u16 Z655 16)⟩,⟨Z1594,Z5986,Z1594,Z1594⟩,⟨(R u120 Z2699 120),Z7323,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3735⟩,⟨⟨Z956,Z5129,Z956,Z956⟩,⟨(R u68 Z1854 68),Z6270,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2895 120),(R Z7714 u46 46),(R u120 Z2895 120),(R u120 Z2895 120)⟩,(R Z4002 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4052,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),(R Z5176 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1945 u46 46),Z6406,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2920 57),(R (R Z7793 u46 46) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4622 u109 109) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1160,(R Z5476 u91 91),Z1160,Z1160⟩,⟨(R u121 Z2123 121),Z6666,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3260 u111 111)⟩,⟨⟨Z512,(R (R (R Z4806 u78 78) u91 91) u112 112),Z512,Z512⟩,⟨Z1478,(R Z5737 u112 112),Z1478,Z1478⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7000 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3540⟩,⟨⟨(R u47 Z723 47),(R Z4972 u112 112),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u65 Z1698 65),Z6074,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2744 117),Z7517,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4142,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1062 117),Z5226,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1968,Z6470,Z1968,Z1968⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z280 u78 78),Z4674,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u32 Z1190 32),(R Z5498 u91 91),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u47 Z2207 47),(R Z6742 u74 74),(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3355⟩,⟨⟨(R u4 Z555 4),(R (R Z4842 u78 78) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1509,(R (R Z5822 u109 109) u112 112),Z1509,Z1509⟩,⟨(R Z2611 u122 122),(R Z7063 u74 74),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3613⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R Z5037 u112 112),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨Z1788,(R Z6146 u74 74),Z1788,Z1788⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7619 u46 46),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4242 u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1103,(R (R Z5285 u109 109) u112 112),Z1103,Z1103⟩,⟨Z2009,(R Z6530 u64 64),Z2009,Z2009⟩,(R u121 Z3039 121)⟩,⟨⟨Z334,(R (R Z4748 u78 78) u124 124),Z334,Z334⟩,⟨(R u121 Z1279 121),(R (R Z5559 u109 109) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2264 u42 42),Z6809,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3417⟩,⟨⟨Z619,(R (R Z4877 u78 78) u109 109),Z619,Z619⟩,⟨(R u32 Z1558 32),(R Z5852 u112 112),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2662,Z7179,Z2662,Z2662⟩,Z3675⟩,⟨⟨(R u90 Z899 90),(R Z5096 u91 91),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u4 Z1825 4),(R Z6218 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7677 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,Z3950⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4398,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1123,(R Z5422 u91 91),Z1123,Z1123⟩,⟨(R Z2055 u56 56),Z6578,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3158⟩,⟨⟨Z387,(R (R Z4769 u78 78) u91 91),Z387,Z387⟩,⟨Z1364,(R Z5688 u112 112),Z1364,Z1364⟩,⟨(R u47 Z2410 47),(R Z6865 u46 46),(R u47 Z2410 47),(R u47 Z2410 47)⟩,Z3475⟩,⟨⟨(R u16 Z663 16),(R Z4897 u78 78),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5998,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2721 53),(R Z7342 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3750⟩,⟨⟨(R Z968 u91 91),Z5136,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1862 68),Z6286,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 Z2901 120),(R Z7737 u46 46),(R u120 Z2901 120),(R u120 Z2901 120)⟩,(R (R Z4022 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4031 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z978 4),Z5160,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),Z6358,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2906 120),Z7754,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4522 u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1128,(R Z5429 u91 91),Z1128,Z1128⟩,⟨(R u120 Z2066 120),Z6610,(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R Z3183 u46 46)⟩,⟨⟨(R u65 Z424 65),(R (R Z4776 u78 78) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1401 32),(R Z5718 u112 112),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u47 Z2415 47),(R (R Z6880 u46 46) u64 64),(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3498⟩,⟨⟨Z705,(R Z4914 u112 112),Z705,Z705⟩,⟨(R u32 (R u16 Z1612 16) 32),Z6022,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R u53 Z2726 53),Z7353,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4093 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),Z5185,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1952,Z6422,Z1952,Z1952⟩,(R u121 Z2935 121)⟩,⟨⟨Z225,(R Z4654 u112 112),Z225,Z225⟩,⟨Z1169,(R (R Z5483 u91 91) u109 109),Z1169,Z1169⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6694 u46 46),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,Z3317⟩,⟨⟨Z526,(R Z4814 u78 78),Z526,Z526⟩,⟨Z1487,(R Z5797 u112 112),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7033 u46 46) u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3574⟩,⟨⟨(R Z752 u80 80),(R Z5005 u112 112),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R Z1734 u42 42),(R Z6098 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2751 117),(R Z7577 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4170,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1070,(R Z5251 u112 112),Z1070,Z1070⟩,⟨Z1973,(R Z6490 u64 64),Z1973,Z1973⟩,(R u57 Z3001 57)⟩,⟨⟨Z306,(R Z4726 u124 124),Z306,Z306⟩,⟨(R u120 Z1215 120),Z5523,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2225,Z6754,Z2225,Z2225⟩,Z3375⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z4856 u78 78) u124 124),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1520,(R (R Z5835 u109 109) u124 124),Z1520,Z1520⟩,⟨Z2635,(R (R Z7114 u46 46) u74 74),Z2635,Z2635⟩,Z3620⟩,⟨⟨(R u65 Z845 65),(R Z5058 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1802,(R (R Z6166 u64 64) u74 74),Z1802,Z1802⟩,⟨(R u117 Z2787 117),(R Z7642 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4344 u91 91) u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1110,(R Z5293 u112 112),Z1110,Z1110⟩,⟨(R Z2024 u111 111),Z6545,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z346 4),(R Z4754 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u90 Z1325 90),(R (R Z5569 u112 112) u124 124),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R Z2320 u46 46),Z6829,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3425⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4883 u78 78) u112 112),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1563 32),Z5954,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2674,(R Z7237 u64 64),Z2674,Z2674⟩,Z3725⟩,⟨⟨Z917,Z5104,Z917,Z917⟩,⟨(R u4 Z1834 4),Z6250,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2845 117),Z7688,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4040 u78 78) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R (R Z5165 u109 109) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1907 117),Z6370,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2910 120),(R Z7762 u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4594 u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1146,(R (R Z5447 u91 91) u112 112),Z1146,Z1146⟩,⟨Z2083,Z6630,Z2083,Z2083⟩,(R Z3209 u122 122)⟩,⟨⟨(R u65 Z431 65),(R (R Z4781 u78 78) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1450,(R (R Z5729 u109 109) u124 124),Z1450,Z1450⟩,⟨(R u47 Z2420 47),Z6908,(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3505⟩,⟨⟨(R u47 (R u16 Z709 16) 47),Z4936,(R u47 (R u16 Z709 16) 47),(R u47 (R u16 Z709 16) 47)⟩,⟨(R u32 (R u16 Z1620 16) 32),Z6038,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R u53 Z2735 53),(R Z7369 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4104,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),(R (R Z5214 u91 91) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1959,Z6442,Z1959,Z1959⟩,(R u121 Z2939 121)⟩,⟨⟨Z250,(R (R Z4664 u112 112) u124 124),Z250,Z250⟩,⟨Z1177,(R (R Z5488 u91 91) u112 112),Z1177,Z1177⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),(R Z6732 u74 74),(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,Z3331⟩,⟨⟨(R Z543 u91 91),(R (R Z4819 u78 78) u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1498,Z5802,Z1498,Z1498⟩,⟨Z2576,(R Z7046 u74 74),Z2576,Z2576⟩,Z3589⟩,⟨⟨(R (R Z756 u80 80) u111 111),Z5024,(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R u106 Z1746 106),(R Z6118 u74 74),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2759 53),Z7586,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4198,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,(R Z5261 u112 112),Z1090,Z1090⟩,⟨Z1977,Z6498,Z1977,Z1977⟩,(R u57 Z3011 57)⟩,⟨⟨Z322,(R Z4737 u78 78),Z322,Z322⟩,⟨(R Z1229 u96 96),(R Z5535 u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2237 u111 111),Z6769,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3384⟩,⟨⟨(R u68 Z592 68),(R (R Z4869 u78 78) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u90 Z1544 90),(R Z5841 u112 112),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2647,(R Z7128 u74 74),Z2647,Z2647⟩,Z3642⟩,⟨⟨Z859,(R Z5070 u124 124),Z859,Z859⟩,⟨Z1813,Z6182,Z1813,Z1813⟩,⟨(R u53 Z2817 53),(R Z7651 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4364 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1116,(R Z5300 u124 124),Z1116,Z1116⟩,⟨(R Z2029 u111 111),(R Z6554 u46 46),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z353 4),(R (R Z4760 u78 78) u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R u90 (R Z1339 u74 74) 90) u122 122),(R Z5584 u124 124),(R (R u90 (R Z1339 u74 74) 90) u122 122),(R (R u90 (R Z1339 u74 74) 90) u122 122)⟩,⟨(R u47 Z2403 47),Z6839,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3441⟩,⟨⟨(R Z651 u109 109),(R (R Z4888 u78 78) u112 112),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1571,Z5974,Z1571,Z1571⟩,⟨Z2690,Z7259,Z2690,Z2690⟩,Z3730⟩,⟨⟨Z941,Z5110,Z941,Z941⟩,⟨(R u68 Z1848 68),Z6260,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2890 120),Z7700,(R u120 Z2890 120),(R u120 Z2890 120)⟩,(R (R Z3992 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4046 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z999 68),(R Z5172 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,Z6394,Z1924,Z1924⟩,⟨(R u57 Z2916 57),(R Z7783 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4612 u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1154,(R Z5463 u91 91),Z1154,Z1154⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6650 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3246⟩,⟨⟨(R (R Z466 u26 26) u42 42),(R (R Z4802 u78 78) u91 91),(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨Z1474,(R Z5733 u112 112),Z1474,Z1474⟩,⟨(R u47 (R u16 Z2461 16) 47),(R Z6970 u64 64),(R u47 (R u16 Z2461 16) 47),(R u47 (R u16 Z2461 16) 47)⟩,Z3531⟩,⟨⟨(R u16 Z713 16),(R (R Z4959 u91 91) u112 112),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R u1 Z1663 1),Z6061,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2740 117),(R Z7497 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4122,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5220 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1964,Z6454,Z1964,Z1964⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z276 u78 78),(R Z4670 u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1181,(R (R Z5493 u91 91) u112 112),Z1181,Z1181⟩,⟨(R u47 Z2194 47),(R Z6738 u74 74),(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3351⟩,⟨⟨(R u4 Z548 4),(R Z4824 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1503 32),(R (R Z5818 u109 109) u112 112),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2602,(R Z7058 u74 74),Z2602,Z2602⟩,Z3595⟩,⟨⟨(R u32 (R u16 Z772 16) 32),(R Z5034 u109 109),(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,⟨Z1765,(R Z6130 u74 74),Z1765,Z1765⟩,⟨(R u53 Z2763 53),(R Z7596 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4226 u112 112),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1100,(R Z5282 u124 124),Z1100,Z1100⟩,⟨(R u47 Z1995 47),Z6514,(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u57 Z3015 57)⟩,⟨⟨Z330,(R (R Z4744 u78 78) u112 112),Z330,Z330⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5553,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2241 u111 111),(R Z6775 u46 46),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3412⟩,⟨⟨Z603,(R Z4874 u78 78),Z603,Z603⟩,⟨(R u32 Z1555 32),(R Z5846 u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2659,(R (R Z7144 u64 64) u74 74),Z2659,Z2659⟩,Z3649⟩,⟨⟨(R Z888 u26 26),(R Z5093 u91 91),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1817,Z6206,Z1817,Z1817⟩,⟨(R u53 Z2821 53),(R Z7666 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4378,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1120,(R Z5310 u124 124),Z1120,Z1120⟩,⟨Z2052,(R Z6566 u64 64),Z2052,Z2052⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z372 68),(R (R Z4765 u78 78) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1349,(R Z5677 u124 124),Z1349,Z1349⟩,⟨(R u47 Z2407 47),(R Z6847 u64 64),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3470⟩,⟨⟨Z657,(R Z4893 u78 78),Z657,Z657⟩,⟨Z1595,Z5989,Z1595,Z1595⟩,⟨(R u120 Z2704 120),(R Z7328 u46 46),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3738⟩,⟨⟨(R Z964 u91 91),(R Z5130 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1857 68),Z6274,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2896 120),(R Z7719 u46 46),(R u120 Z2896 120),(R u120 Z2896 120)⟩,(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4064 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R Z5177 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1947,Z6409,Z1947,Z1947⟩,⟨(R u57 Z2922 57),(R Z7822 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4624 u109 109) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1161,(R (R Z5478 u91 91) u124 124),Z1161,Z1161⟩,⟨(R u121 Z2125 121),(R Z6670 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3261 u111 111)⟩,⟨⟨Z514,(R (R Z4808 u78 78) u91 91),Z514,Z514⟩,⟨Z1479,(R Z5751 u124 124),Z1479,Z1479⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7008 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3543⟩,⟨⟨Z742,Z4977,Z742,Z742⟩,⟨(R u65 Z1700 65),Z6078,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2745 117),(R Z7530 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4146,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5228 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1969,(R Z6478 u46 46),Z1969,Z1969⟩,(R u57 Z2948 57)⟩,⟨⟨Z281,Z4676,Z281,Z281⟩,⟨(R u32 Z1193 32),(R Z5501 u91 91),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2217,(R Z6743 u74 74),Z2217,Z2217⟩,Z3357⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z4846 u78 78) u124 124),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1510,(R Z5823 u109 109),Z1510,Z1510⟩,⟨Z2613,(R (R Z7064 u46 46) u74 74),Z2613,Z2613⟩,Z3614⟩,⟨⟨(R u16 Z780 16),(R (R Z5039 u112 112) u124 124),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1789,(R Z6150 u74 74),Z1789,Z1789⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7633,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4250,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1104,(R (R Z5289 u109 109) u124 124),Z1104,Z1104⟩,⟨Z2010,Z6533,Z2010,Z2010⟩,(R (R Z3050 u91 91) u124 124)⟩,⟨⟨(R u4 Z335 4),(R Z4749 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),(R (R Z5563 u109 109) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2268 u42 42),Z6819,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3418⟩,⟨⟨Z621,(R (R Z4878 u78 78) u109 109),Z621,Z621⟩,⟨(R u32 Z1559 32),(R Z5860 u124 124),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2665,Z7181,Z2665,Z2665⟩,Z3677⟩,⟨⟨(R u90 Z901 90),(R (R Z5099 u91 91) u124 124),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u4 Z1827 4),Z6226,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7681 u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,Z3954⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4410 u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1124,(R (R Z5423 u91 91) u109 109),Z1124,Z1124⟩,⟨(R Z2056 u56 56),(R Z6586 u46 46),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4770 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1366,(R (R Z5690 u112 112) u124 124),Z1366,Z1366⟩,⟨(R u47 Z2411 47),(R Z6870 u46 46),(R u47 Z2411 47),(R u47 Z2411 47)⟩,Z3488⟩,⟨⟨(R u16 Z664 16),(R (R Z4901 u78 78) u124 124),(R u16 Z664 16),(R u16 Z664 16)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6002,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2722 53),Z7343,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3756⟩,⟨⟨(R Z969 u91 91),(R Z5141 u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1863 68),(R Z6290 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 Z2902 120),(R Z7740 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩,(R (R Z4023 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4032 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z980 4),(R Z5162 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),Z6361,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2907 120),(R Z7755 u46 46),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z175,(R Z4526 u112 112),Z175,Z175⟩,⟨Z1129,(R Z5430 u91 91),Z1129,Z1129⟩,⟨(R u120 Z2068 120),(R Z6614 u46 46),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3200⟩,⟨⟨(R u65 Z427 65),(R (R Z4777 u78 78) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1404,Z5719,Z1404,Z1404⟩,⟨(R u47 Z2416 47),(R (R Z6900 u64 64) u74 74),(R u47 Z2416 47),(R u47 Z2416 47)⟩,Z3500⟩,⟨⟨(R u16 Z706 16),Z4926,(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z6026 u64 64),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u53 Z2728 53),(R Z7358 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4094 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),(R Z5190 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1954,Z6426,Z1954,Z1954⟩,(R u121 Z2936 121)⟩,⟨⟨Z228,(R Z4655 u112 112),Z228,Z228⟩,⟨Z1172,(R (R (R Z5485 u91 91) u109 109) u124 124),Z1172,Z1172⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R Z6698 u46 46) u64 64),(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,Z3319⟩,⟨⟨Z532,(R Z4815 u78 78),Z532,Z532⟩,⟨Z1495,(R (R Z5799 u112 112) u124 124),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7036 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3575⟩,⟨⟨(R (R Z753 u80 80) u111 111),Z5011,(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R Z1736 u42 42),(R Z6100 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2752 117),Z7578,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4182,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1076,Z5256,Z1076,Z1076⟩,⟨Z1974,(R Z6491 u64 64),Z1974,Z1974⟩,(R u57 Z3002 57)⟩,⟨⟨Z315,(R Z4733 u78 78),Z315,Z315⟩,⟨(R u120 Z1218 120),(R Z5525 u112 112),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2230,Z6757,Z2230,Z2230⟩,Z3376⟩,⟨⟨(R u4 Z566 4),(R Z4857 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u90 Z1531 90),(R (R Z5836 u109 109) u124 124),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2639,(R (R Z7117 u64 64) u74 74),Z2639,Z2639⟩,Z3633⟩,⟨⟨(R u65 Z849 65),Z5059,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,(R (R Z6168 u64 64) u74 74),Z1803,Z1803⟩,⟨(R u117 Z2788 117),Z7643,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4346 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1113,(R (R Z5295 u112 112) u124 124),Z1113,Z1113⟩,⟨Z2026,Z6546,Z2026,Z2026⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z347 4),(R Z4756 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R u90 Z1336 90) u122 122),(R Z5570 u112 112),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R u106 Z2391 106),Z6830,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3427⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4884 u78 78) u112 112),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1564,(R Z5958 u74 74),Z1564,Z1564⟩,⟨Z2675,Z7242,Z2675,Z2675⟩,Z3726⟩,⟨⟨Z935,Z5106,Z935,Z935⟩,⟨(R u4 Z1836 4),Z6253,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2846 117),(R Z7693 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4042 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R (R Z5169 u109 109) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1909 117),Z6374,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2911 120),(R (R Z7765 u46 46) u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u1 Z188 1),(R Z4596 u112 112),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1150,(R Z5452 u91 91),Z1150,Z1150⟩,⟨(R u57 Z2095 57),Z6634,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3211⟩,⟨⟨(R Z436 u74 74),(R Z4782 u78 78),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1469,(R Z5730 u109 109),Z1469,Z1469⟩,⟨(R u47 Z2421 47),(R Z6913 u46 46),(R u47 Z2421 47),(R u47 Z2421 47)⟩,Z3506⟩,⟨⟨(R u16 Z710 16),(R Z4952 u91 91),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u32 (R u16 Z1623 16) 32),Z6050,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R u53 Z2736 53),(R Z7373 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4112 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R (R Z5215 u91 91) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1961,(R Z6446 u64 64),Z1961,Z1961⟩,(R u121 Z2940 121)⟩,⟨⟨Z264,(R Z4666 u112 112),Z264,Z264⟩,⟨Z1178,(R (R Z5489 u91 91) u112 112),Z1178,Z1178⟩,⟨Z2189,(R Z6734 u74 74),Z2189,Z2189⟩,Z3337⟩,⟨⟨(R Z544 u91 91),(R Z4820 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1499,Z5805,Z1499,Z1499⟩,⟨Z2581,(R (R Z7049 u46 46) u74 74),Z2581,Z2581⟩,Z3591⟩,⟨⟨(R u32 (R u16 Z761 16) 32),Z5028,(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨(R u106 Z1752 106),(R Z6122 u74 74),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2760 53),(R Z7587 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4206,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,Z5267,Z1093,Z1093⟩,⟨(R u47 Z1982 47),Z6502,(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u57 Z3012 57)⟩,⟨⟨Z327,(R Z4739 u78 78),Z327,Z327⟩,⟨Z1235,Z5541,Z1235,Z1235⟩,⟨(R Z2238 u111 111),Z6770,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3385⟩,⟨⟨(R (R Z595 u74 74) u80 80),(R Z4870 u78 78),(R (R Z595 u74 74) u80 80),(R (R Z595 u74 74) u80 80)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5842 u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2648,(R (R Z7133 u46 46) u74 74),Z2648,Z2648⟩,Z3644⟩,⟨⟨Z864,Z5071,Z864,Z864⟩,⟨Z1814,Z6190,Z1814,Z1814⟩,⟨(R u53 Z2818 53),(R Z7656 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4366 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1117,Z5301,Z1117,Z1117⟩,⟨Z2030,Z6561,Z2030,Z2030⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z361 68),(R (R Z4761 u78 78) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R u90 (R Z1340 u74 74) 90) u122 122),(R Z5585 u124 124),(R (R u90 (R Z1340 u74 74) 90) u122 122),(R (R u90 (R Z1340 u74 74) 90) u122 122)⟩,⟨(R u47 Z2404 47),Z6843,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3446⟩,⟨⟨(R u16 Z653 16),(R Z4889 u78 78),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1579,Z5978,Z1579,Z1579⟩,⟨(R u120 Z2693 120),(R Z7264 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3732⟩,⟨⟨Z942,(R Z5112 u124 124),Z942,Z942⟩,⟨(R u68 Z1851 68),Z6262,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2893 120),(R Z7701 u46 46),(R u120 Z2893 120),(R u120 Z2893 120)⟩,(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4047 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R Z5173 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1931,(R Z6398 u64 64),Z1931,Z1931⟩,⟨(R u57 Z2917 57),(R Z7787 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z207 65),Z4620,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1157,(R (R Z5473 u91 91) u109 109),Z1157,Z1157⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6654,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R Z3258 u111 111)⟩,⟨⟨Z493,(R (R Z4804 u78 78) u91 91),Z493,Z493⟩,⟨Z1475,(R (R Z5735 u112 112) u124 124),Z1475,Z1475⟩,⟨(R u47 (R u16 Z2463 16) 47),(R Z6981 u64 64),(R u47 (R u16 Z2463 16) 47),(R u47 (R u16 Z2463 16) 47)⟩,Z3534⟩,⟨⟨(R u47 (R u16 Z714 16) 47),(R (R Z4963 u91 91) u124 124),(R u47 (R u16 Z714 16) 47),(R u47 (R u16 Z714 16) 47)⟩,⟨(R u65 Z1689 65),Z6062,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2741 117),Z7504,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4130 u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5221 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1965,Z6462,Z1965,Z1965⟩,(R u121 Z2944 121)⟩,⟨⟨Z277,(R Z4671 u112 112),Z277,Z277⟩,⟨Z1182,(R Z5494 u91 91),Z1182,Z1182⟩,⟨(R u47 Z2196 47),(R Z6739 u74 74),(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3352⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4825 u78 78),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u32 Z1504 32),(R (R (R Z5820 u109 109) u112 112) u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2607 u122 122),(R Z7059 u74 74),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3596⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R Z5035 u109 109),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨Z1782,(R Z6138 u74 74),Z1782,Z1782⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7599,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3864⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4228 u112 112),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1101,Z5283,Z1101,Z1101⟩,⟨Z2004,(R Z6518 u46 46),Z2004,Z2004⟩,(R u121 Z3036 121)⟩,⟨⟨Z332,(R Z4745 u78 78),Z332,Z332⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5556 u124 124),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2242,(R Z6778 u64 64),Z2242,Z2242⟩,Z3413⟩,⟨⟨Z609,(R Z4875 u78 78),Z609,Z609⟩,⟨(R u32 Z1556 32),(R (R Z5850 u112 112) u124 124),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2660,(R (R Z7154 u46 46) u74 74),Z2660,Z2660⟩,Z3651⟩,⟨⟨(R u90 Z892 90),(R (R Z5094 u91 91) u109 109),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z1818,Z6210,Z1818,Z1818⟩,⟨(R u53 Z2822 53),(R Z7672 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3907⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4390 u109 109),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1121,(R Z5311 u124 124),Z1121,Z1121⟩,⟨(R Z2053 u56 56),(R Z6568 u64 64),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z373 68),(R Z4766 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1358,(R (R Z5680 u109 109) u112 112),Z1358,Z1358⟩,⟨(R u47 Z2408 47),(R Z6852 u46 46),(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3471⟩,⟨⟨Z658,(R (R Z4895 u78 78) u124 124),Z658,Z658⟩,⟨Z1599,Z5990,Z1599,Z1599⟩,⟨(R u120 Z2705 120),Z7334,(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3739⟩,⟨⟨Z966,(R Z5131 u112 112),Z966,Z966⟩,⟨(R u68 Z1859 68),(R Z6278 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2899 120),(R Z7728 u46 46),(R u120 Z2899 120),(R u120 Z2899 120)⟩,(R (R Z4018 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4068,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R Z5180 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1948 u46 46),Z6410,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2927 57),(R Z7833 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4649 u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1162,(R Z5479 u91 91),Z1162,Z1162⟩,⟨(R u106 Z2163 106),(R Z6672 u64 64),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R Z3263 u111 111)⟩,⟨⟨Z515,(R (R (R Z4810 u78 78) u91 91) u124 124),Z515,Z515⟩,⟨Z1481,(R (R Z5789 u109 109) u112 112),Z1481,Z1481⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7021 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3547⟩,⟨⟨Z743,Z4978,Z743,Z743⟩,⟨(R u65 Z1703 65),Z6082,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2747 117),Z7567,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4154,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5232 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1970,(R Z6480 u46 46),Z1970,Z1970⟩,(R u57 Z2951 57)⟩,⟨⟨Z289,(R Z4682 u124 124),Z289,Z289⟩,⟨(R u32 Z1196 32),(R Z5502 u91 91),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2219,(R (R Z6744 u46 46) u74 74),Z2219,Z2219⟩,Z3359⟩,⟨⟨(R u4 Z560 4),(R Z4848 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1514 32),(R Z5826 u109 109),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2620,(R (R Z7067 u64 64) u74 74),Z2620,Z2620⟩,Z3615⟩,⟨⟨(R u1 Z814 1),(R Z5040 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,(R (R Z6154 u46 46) u74 74),Z1790,Z1790⟩,⟨(R u117 Z2784 117),Z7634,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4252,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1105,(R Z5290 u109 109),Z1105,Z1105⟩,⟨Z2013,Z6537,Z2013,Z2013⟩,Z3066⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z4750 u78 78),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R u90 Z1315 90),(R Z5564 u109 109),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u106 Z2270 106),Z6820,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3420⟩,⟨⟨Z637,(R (R (R Z4880 u78 78) u109 109) u124 124),Z637,Z637⟩,⟨(R u32 Z1560 32),(R Z5861 u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2666,(R Z7184 u46 46),Z2666,Z2666⟩,Z3691⟩,⟨⟨(R u90 Z905 90),(R Z5100 u91 91),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u4 Z1828 4),Z6238,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7683 u46 46),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,(R Z3973 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4414,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1125,(R (R Z5424 u91 91) u112 112),Z1125,Z1125⟩,⟨(R u120 Z2059 120),Z6594,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z4772 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1367,(R Z5691 u112 112),Z1367,Z1367⟩,⟨(R u47 Z2412 47),(R Z6874 u46 46),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3489⟩,⟨⟨(R u16 Z666 16),(R (R Z4902 u78 78) u124 124),(R u16 Z666 16),(R u16 Z666 16)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6006,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2723 53),Z7344,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3763⟩,⟨⟨Z970,(R Z5157 u109 109),Z970,Z970⟩,⟨(R u68 Z1864 68),(R Z6292 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2903 120),(R Z7747 u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩,(R (R Z4024 u78 78) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27483 ok27483)
