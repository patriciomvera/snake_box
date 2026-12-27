import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s37871 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277077) (lf 7010501415318493364236) (lf 90117)) (node (lf 4228112399) (lf 1135019265209892940) (lf 8560226106682844512324) (lf 4228112399)) (node (lf 4228309023) (lf 86869472395294) (lf 4228309023) (lf 4228309023)) (node (lf 8523571279) (lf 1144027563506221134) (lf 8523571279) (lf 8523571279))) (node (node (lf 1253521) (lf 3178833) (lf 990893082621181966) (lf 1253521)) (node (lf 783718705347707014) (lf 1144052852273938439) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98531217821735768226848774) (lf 7600896323561772761134) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108013067185963174) (lf 1044959917515800588) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 5435957261) (lf 3473789) (lf 7010591492808599076886) (lf 5435957261)) (node (lf 61026184060943) (lf 138546787041308) (lf 61026184060943) (lf 61026184060943)) (node (lf 121509793800333) (lf 1026919679140855860) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248919729) (lf 1044959918455324698) (lf 17248919729) (lf 17248919729))) (node (node (lf 5972893719) (lf 810743599364210734) (lf 1153030366995988512) (lf 5972893719)) (node (lf 34638441930791) (lf 9297933719155262193694) (lf 34638441930791) (lf 34638441930791)) (node (lf 117112149942421) (lf 8486430117691059191866) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528306077785) (lf 124809335259198) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1335429) (lf 3277089) (lf 7969849200743446724620) (lf 1335429)) (node (lf 1318945) (lf 116557159006292) (lf 1318945) (lf 1318945)) (node (lf 105015844126878) (lf 810742496966901804) (lf 105015844126878) (lf 105015844126878)) (node (lf 17248755921) (lf 9298185950421209350228) (lf 17248755921) (lf 17248755921))) (node (node (lf 13624254603) (lf 3359067) (lf 7674521155976508391444) (lf 13624254603)) (node (lf 11879653543) (lf 1144001175226662940) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 9298113871936450363438) (lf 5973286983) (lf 5973286983)) (node (lf 15638241449) (lf 1022435872199081998) (lf 15638241449) (lf 15638241449))) (node (node (lf 1543675923) (lf 95666437472284) (lf 6789122479731647971354) (lf 1543675923)) (node (lf 855780697969082510) (lf 1026932871938015260) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 114912858300615) (lf 1026932871938015286) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056437) (lf 1044959918857977888) (lf 2056437) (lf 2056437))) (node (node (lf 14564139161) (lf 954862085975212084) (lf 990893084231794726) (lf 14564139161)) (node (lf 66524279136297) (lf 837756396002263070) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973401671) (lf 1035930175722438714) (lf 5973401671) (lf 5973401671)) (node (lf 139104664527069) (lf 1022435876628267088) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 565253) (lf 3522863) (lf 1153002877996924942) (lf 565253)) (node (lf 55528357437477) (lf 1135024762163740679) (lf 55528357437477) (lf 55528357437477)) (node (lf 1597507) (lf 7896125292435443646508) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 1035953265466703962) (lf 1892579) (lf 1892579))) (node (node (lf 112711552868493) (lf 3359079) (lf 7010555462912068419604) (lf 112711552868493)) (node (lf 11611234443) (lf 95661135872028) (lf 11611234443) (lf 11611234443)) (node (lf 15638077641) (lf 9372080992216517935150) (lf 15638077641) (lf 15638077641)) (node (lf 1859787) (lf 124809334915092) (lf 1859787) (lf 1859787))) (node (node (lf 1220629) (lf 125353251864604) (lf 1153025968546758682) (lf 1220629)) (node (lf 3691421747) (lf 1035944469373550620) (lf 3691421747) (lf 3691421747)) (node (lf 114912858316945) (lf 117653784674358) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389599349) (lf 1022425978204897318) (lf 8389599349) (lf 8389599349))) (node (node (lf 102265185853578) (lf 117656670355510) (lf 990899681972748336) (lf 102265185853578)) (node (lf 105015911211163) (lf 8486340030305348829214) (lf 105015911211163) (lf 105015911211163)) (node (lf 972895731106496662) (lf 7896161338824648720460) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17249067261) (lf 990869992742436876) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 335879) (lf 3547567) (lf 7010483402019495477262) (lf 335879)) (node (lf 6641602578041397330052) (lf 1144039658604183652) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117111747289283) (lf 9298185928430976794668) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003074085041039229092) (lf 1022399588180606988) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 113811198713999) (lf 3506547) (lf 7010456384819777716246) (lf 113811198713999)) (node (lf 97318390243469) (lf 954862082686615580) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162573) (lf 918833286070501428) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941677) (lf 1044959918186889238) (lf 1941677) (lf 1941677))) (node (node (lf 84022336846697872777953286) (lf 86870345056286) (lf 7674638256163890004000) (lf 84022336846697872777953286)) (node (lf 3557072917) (lf 125352379449372) (lf 3557072917) (lf 3557072917)) (node (lf 14295916739) (lf 1144040757645852726) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 140749300326448) (lf 2023543) (lf 2023543))) (node (node (lf 34636831121435) (lf 102262634921991) (lf 7969885253729721565240) (lf 34636831121435)) (node (lf 434221) (lf 9298086841542593069086) (lf 434221) (lf 434221)) (node (lf 119311441764553) (lf 9298194953222417596492) (lf 119311441764553) (lf 119311441764553)) (node (lf 3227913) (lf 1153003977374351372) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155655) (lf 3211543) (lf 990883186882166796) (lf 155655)) (node (lf 88521357582479) (lf 963883575726948357) (lf 990906280519008326) (lf 88521357582479)) (node (lf 8523341855) (lf 9298185920734395400222) (lf 8523341855) (lf 8523341855)) (node (lf 5839118367) (lf 1144027563506466894) (lf 5839118367) (lf 5839118367))) (node (node (lf 1646745) (lf 3342673) (lf 990896381156114446) (lf 1646745)) (node (lf 1035923583015338118) (lf 810734797835190300) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023060679) (lf 8486340039101441851438) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273498697) (lf 1022399588314824718) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9731956877) (lf 3383707) (lf 1153022669743390742) (lf 9731956877)) (node (lf 91277957943850287122137102) (lf 954865381221548060) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8117504253868195217548) (lf 1144013269855305780) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638077617) (lf 1022413883174158368) (lf 15638077617) (lf 15638077617))) (node (node (lf 3825475609) (lf 954858787440328750) (lf 140752253616160) (lf 3825475609)) (node (lf 34638307680295) (lf 7895990176750040891422) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311307415701) (lf 7896161328929044070458) (lf 119311307415701) (lf 119311307415701)) (node (lf 13872496543863466033208) (lf 1022425980218163268) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1335431) (lf 3227941) (lf 8560172032700990390284) (lf 1335431)) (node (lf 10805829777) (lf 1144030862511161428) (lf 10805829777) (lf 10805829777)) (node (lf 139650795946142) (lf 9371756731943835041836) (lf 139650795946142) (lf 139650795946142)) (node (lf 140752254075088) (lf 1135023662652391508) (lf 140752254075088) (lf 140752254075088))) (node (node (lf 11476885643) (lf 3490139) (lf 6789095454835348815892) (lf 11476885643)) (node (lf 12416524453) (lf 837764092583575580) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 963865985822670894) (lf 7047028805) (lf 7047028805)) (node (lf 893003) (lf 140752723230734) (lf 893003) (lf 893003))) (node (node (lf 5570224147) (lf 8925921308) (lf 990879889286758426) (lf 5570224147)) (node (lf 3288719377) (lf 1144026463994478620) (lf 3288719377) (lf 3288719377)) (node (lf 114363102478534) (lf 963883575726948406) (lf 114363102478534) (lf 114363102478534)) (node (lf 2056439) (lf 1022421580024102948) (lf 2056439) (lf 2056439))) (node (node (lf 50029859676187) (lf 1035926879402246196) (lf 1153025969352065062) (lf 50029859676187)) (node (lf 101716906541208) (lf 963857187447685150) (lf 101716906541208) (lf 101716906541208)) (node (lf 5839151127) (lf 8486529196882861523002) (lf 5839151127) (lf 5839151127)) (node (lf 1153060609606910172) (lf 124809335472216) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1613957) (lf 3359031) (lf 6493929531958414721038) (lf 1613957)) (node (lf 88255274414891845003001860) (lf 8926462042) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624713411) (lf 7896134299634698403884) (lf 13624713411) (lf 13624713411)) (node (lf 59930430971941) (lf 1144040757645852762) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 918828891447050372) (lf 3539303) (lf 7674674278363839266836) (lf 918828891447050372)) (node (lf 12550758563) (lf 954858784151683100) (lf 12550758563) (lf 12550758563)) (node (lf 5302231115) (lf 98962086740020) (lf 5302231115) (lf 5302231115)) (node (lf 1663147) (lf 1130488178931875862) (lf 1663147) (lf 1663147))) (node (node (lf 83418980840614172431630340) (lf 8053293063) (lf 1153035864151556122) (lf 83418980840614172431630340)) (node (lf 3691405331) (lf 117653784674332) (lf 3691405331) (lf 3691405331)) (node (lf 14027448465) (lf 1135024762163740726) (lf 14027448465) (lf 14027448465)) (node (lf 8389566565) (lf 1044959919260631078) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143888236557) (lf 9060679734) (lf 1153035865627951152) (lf 18143888236557)) (node (lf 1126002723126591642) (lf 7822338308443889827870) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1108003719927611542) (lf 954875279242330188) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195139) (lf 6789068428839538032652) (lf 3195139) (lf 3195139)))) (node (node (node (lf 598033) (lf 3293509) (lf 8560009904213916385294) (lf 598033)) (node (lf 8412526040113757855876) (lf 1135033558861054054) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125908377215173) (lf 810743596478529582) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 1022408384273760268) (lf 1892455) (lf 1892455))) (node (node (lf 6420178585566483398790) (lf 3408249) (lf 6493974572352735019030) (lf 6420178585566483398790)) (node (lf 1062946280693907620) (lf 1035926877187244060) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912724082885) (lf 9298086853637220974644) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484301) (lf 1022407285701640218) (lf 16980484301) (lf 16980484301))) (node (node (lf 118207768879251) (lf 837764097616855084) (lf 1153018272367902752) (lf 118207768879251)) (node (lf 134702591025317) (lf 1135033558256893980) (lf 134702591025317) (lf 134702591025317)) (node (lf 963886882651390098) (lf 7822338323837052616762) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8121147447) (lf 1022421581366280248) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214846487) (lf 1144016568994218042) (lf 990910677626060856) (lf 2214846487)) (node (lf 1024045) (lf 8486457123895660675102) (lf 1024045) (lf 1024045)) (node (lf 14564368537) (lf 7896161339924160348238) (lf 14564368537) (lf 14564368537)) (node (lf 3178765) (lf 7969687071156861091852) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 286731) (lf 3326231) (lf 1153018271025725452) (lf 286731)) (node (lf 105014032031895) (lf 1135020364855738446) (lf 8560262136579375169606) (lf 105014032031895)) (node (lf 69823216705583) (lf 9372080983420424912926) (lf 69823216705583) (lf 69823216705583)) (node (lf 1576329144852660254) (lf 8486466160781729382484) (lf 1576329144852660254) (lf 1576329144852660254))) (node (node (lf 1006739467) (lf 3473749) (lf 1153030365788028942) (lf 1006739467)) (node (lf 3825541159) (lf 927828389891653660) (lf 3825541159) (lf 3825541159)) (node (lf 7896134315035445444742) (lf 8412634127599762243630) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500738633) (lf 1022407284896333838) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10805715085) (lf 3506559) (lf 1153029266813255702) (lf 10805715085)) (node (lf 97318524510351) (lf 1035930175722176540) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898083468) (lf 963872580610506806) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 129757943038128) (lf 1022421579755667488) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 10805780631) (lf 95666438078510) (lf 7231952429390097743908) (lf 10805780631)) (node (lf 93696104703966975552176150) (lf 810734797969588254) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470204565) (lf 9371900854828492554298) (lf 134704470204565) (lf 134704470204565)) (node (lf 1040507) (lf 1044959921273897028) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597579) (lf 3211559) (lf 1153035863212032012) (lf 1597579)) (node (lf 2885984291) (lf 1026938369496236039) (lf 2885984291) (lf 2885984291)) (node (lf 4228325425) (lf 7600896322462261133356) (lf 4228325425) (lf 4228325425)) (node (lf 140751985574048) (lf 1135024762163773526) (lf 140751985574048) (lf 140751985574048))) (node (node (lf 42333143965709) (lf 3318163) (lf 1153006176934510612) (lf 42333143965709)) (node (lf 15637881001) (lf 963864884028997660) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 1135002771931217966) (lf 13490512069) (lf 13490512069)) (node (lf 909355) (lf 1022405086275698708) (lf 909355) (lf 909355))) (node (node (lf 12013707411) (lf 112159112134684) (lf 990888685379911706) (lf 12013707411)) (node (lf 97318524526737) (lf 1026933971449659420) (lf 97318524526737) (lf 97318524526737)) (node (lf 113813011087502) (lf 1135020364117164086) (lf 113813011087502) (lf 113813011087502)) (node (lf 2056419) (lf 1022435873675477028) (lf 2056419) (lf 2056419))) (node (node (lf 50031738707979) (lf 1135006071070359604) (lf 7674674293757002055728) (lf 50031738707979)) (node (lf 12416516248) (lf 86869472100382) (lf 12416516248) (lf 12416516248)) (node (lf 119311441748167) (lf 9298194943326812946490) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523735103) (lf 127558584336488) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 319495) (lf 3522871) (lf 8559964868217642598414) (lf 319495)) (node (lf 125905424130211) (lf 139646903238746) (lf 125905424130211) (lf 125905424130211)) (node (lf 8338874188302428700867) (lf 9371900847131911159852) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280612) (lf 1135032458745413732) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 43433863553039) (lf 3441003) (lf 990896381558767636) (lf 43433863553039)) (node (lf 24741897609229) (lf 1035923578652311580) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980291) (lf 7600896326860307644468) (lf 13758980291) (lf 13758980291)) (node (lf 7315693645) (lf 1022418280549646358) (lf 7315693645) (lf 7315693645))) (node (node (lf 117110136283283) (lf 139646432673797) (lf 6493992592248802672672) (lf 117110136283283)) (node (lf 12148170899) (lf 1135024762163740700) (lf 12148170899) (lf 12148170899)) (node (lf 14027432081) (lf 138546787336246) (lf 14027432081) (lf 14027432081)) (node (lf 7852564533) (lf 1022418282294476848) (lf 7852564533) (lf 7852564533))) (node (node (lf 1946378253) (lf 927843786880041018) (lf 1153049059767681072) (lf 1946378253)) (node (lf 483357) (lf 9298077834343338311710) (lf 483357) (lf 483357)) (node (lf 66526426865689) (lf 8486466156383682871372) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326211) (lf 990873291277369356) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1187975) (lf 3260743) (lf 7305658328797149446158) (lf 1187975)) (node (lf 88858040197222780681601030) (lf 1144040758250029158) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670170696942895236) (lf 927837185984872494) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118798886) (lf 1130504670935449612) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7600842271574514024582) (lf 3506553) (lf 7674566193072293806102) (lf 7600842271574514024582)) (node (lf 1062946280693858444) (lf 102258474139676) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 112713566560397) (lf 954862085102796852) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927759) (lf 1022421579353014298) (lf 7449927759) (lf 7449927759))) (node (node (lf 7895918115861830975622) (lf 963864887183458348) (lf 7969822190140798730272) (lf 7895918115861830975622)) (node (lf 1098979476296319140) (lf 1144052852273938460) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48933972254741) (lf 8486421110491804434490) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 1022435875017654328) (lf 7986798679) (lf 7986798679))) (node (node (lf 17044242358287) (lf 954875280114745420) (lf 1153029269497610302) (lf 17044242358287)) (node (lf 8389042205) (lf 963857187716382750) (lf 8389042205) (lf 8389042205)) (node (lf 14832804045) (lf 963883575995449422) (lf 14832804045) (lf 14832804045)) (node (lf 3162383) (lf 6789122472035066576908) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548899) (lf 3277083) (lf 7969822179145682452492) (lf 548899)) (node (lf 855771900802187414) (lf 116557158760532) (lf 140752254009424) (lf 855771900802187414)) (node (lf 105015911243935) (lf 9297942734051098345516) (lf 105015911243935) (lf 105015911243935)) (node (lf 14832836769) (lf 1035944469373599828) (lf 14832836769) (lf 14832836769))) (node (node (lf 5033287691) (lf 3211609) (lf 140752253468686) (lf 5033287691)) (node (lf 3825606697) (lf 1026907583170199580) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489704943750) (lf 8412643134799017001006) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608659625) (lf 1130507969604599822) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14027071633) (lf 8926461959) (lf 1153035863883120662) (lf 14027071633)) (node (lf 105015105904783) (lf 927853678659469340) (lf 105015105904783) (lf 105015105904783)) (node (lf 7449747535) (lf 102262634922038) (lf 7449747535) (lf 7449747535)) (node (lf 958547) (lf 1022431475360464928) (lf 958547) (lf 958547))) (node (node (lf 12416393365) (lf 98964972421172) (lf 140752253648932) (lf 12416393365)) (node (lf 3825655861) (lf 810734800385507358) (lf 3825655861) (lf 3825655861)) (node (lf 9002984002601856041108) (lf 963872582892437562) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089211) (lf 1022435875957178438) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7158066364012550996100) (lf 3457325) (lf 140752253452300) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 117656670634070) (lf 11476983971) (lf 11476983971)) (node (lf 466977) (lf 837764096744439852) (lf 466977) (lf 466977)) (node (lf 843875) (lf 1035945570093285462) (lf 843875) (lf 843875))) (node (node (lf 81000833945388945089052676) (lf 3391845) (lf 7969714097152671875092) (lf 81000833945388945089052676)) (node (lf 3959808043) (lf 94566053412892) (lf 3959808043) (lf 3959808043)) (node (lf 14027399365) (lf 1035923579860729902) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133264657432618) (lf 1022424877485293588) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14161207443) (lf 116557292929052) (lf 1153022670011826202) (lf 14161207443)) (node (lf 11879686313) (lf 1144027563506122780) (lf 11879686313) (lf 11879686313)) (node (lf 1513254010252492816) (lf 1035944469373550646) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1859763) (lf 1022413883576811558) (lf 1859763) (lf 1859763))) (node (node (lf 102815008776331) (lf 1144013269854748679) (lf 1153022671488221232) (lf 102815008776331)) (node (lf 3959840795) (lf 7822257243650597011486) (lf 3959840795) (lf 3959840795)) (node (lf 135804250415255) (lf 9372080998813587701818) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153061709118619838) (lf 5903597691702104670220) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1368199) (lf 3440955) (lf 990876589946519566) (lf 1368199)) (node (lf 99517413531813) (lf 125352379449349) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926090784102505085681668) (lf 9371909854331165917228) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134705812644005) (lf 1144052852273938552) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 81605370723237347941498886) (lf 3359091) (lf 140752253517844) (lf 81605370723237347941498886)) (node (lf 90673421184014633310388236) (lf 98959670804508) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 927853687049044106) (lf 9297996781644673400884) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315497005) (lf 1022425977131155478) (lf 7315497005) (lf 7315497005))) (node (node (lf 954862087049461892) (lf 837756401035460638) (lf 7010510433512864399392) (lf 954862087049461892)) (node (lf 3557187605) (lf 8053800988) (lf 3557187605) (lf 3557187605)) (node (lf 6107603027) (lf 1135032458745249846) (lf 6107603027) (lf 6107603027)) (node (lf 16980549813) (lf 1022431476434206768) (lf 16980549813) (lf 16980549813))) (node (node (lf 1946329101) (lf 102263641817146) (lf 7969876246530466807864) (lf 1946329101)) (node (lf 8389091381) (lf 927828390697353246) (lf 8389091381) (lf 8389091381)) (node (lf 103972048106303450790821912) (lf 1035940071327088716) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3547567) (lf 6789077436038792790028) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187973) (lf 3440973) (lf 1153018271159943182) (lf 1187973)) (node (lf 96218610196643) (lf 139646903238776) (lf 96218610196643) (lf 96218610196643)) (node (lf 56630687948871) (lf 1035923578652377134) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805324288167) (lf 1022431474018287628) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3288473615) (lf 3375485) (lf 1153009475603660822) (lf 3288473615)) (node (lf 34637904994343) (lf 117653515976732) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724033677) (lf 9298122882434240004148) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449731119) (lf 1022431474957811738) (lf 7449731119) (lf 7449731119))) (node (node (lf 1253401) (lf 94566926450732) (lf 7969849211738563002400) (lf 1253401)) (node (lf 1098979476296204436) (lf 7822194193255813709854) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12544308434414017740820) (lf 7822347331036307374138) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114783959) (lf 140749837197368) (lf 17114783959) (lf 17114783959))) (node (node (lf 4228112411) (lf 1035940073407561804) (lf 1153040264614051902) (lf 4228112411)) (node (lf 4228341807) (lf 9298122870339612098590) (lf 4228341807) (lf 4228341807)) (node (lf 138553297895628) (lf 9298122896727891165262) (lf 138553297895628) (lf 138553297895628)) (node (lf 3326223) (lf 990879888347234316) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 155653) (lf 3293461) (lf 7231862344203410636812) (lf 155653)) (node (lf 88521357615255) (lf 1144026464464650316) (lf 8560262135479863541828) (lf 88521357615255)) (node (lf 8523341879) (lf 1134993975838195742) (lf 8523341879) (lf 8523341879)) (node (lf 6107553823) (lf 9298185947122674466894) (lf 6107553823) (lf 6107553823))) (node (node (lf 1384593) (lf 3211601) (lf 1153022669206519822) (lf 1384593)) (node (lf 8486285992611741450374) (lf 1144052852877934716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118210990497987) (lf 7896044228741662457902) (lf 118210990497987) (lf 118210990497987)) (node (lf 1108012517094375590) (lf 140752723214348) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 3288604689) (lf 3506557) (lf 7305739397988488773654) (lf 3288604689)) (node (lf 34637770711055) (lf 139646432886812) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 9371972909123995729972) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906513073) (lf 140752723329050) (lf 15906513073) (lf 15906513073))) (node (node (lf 2214797333) (lf 837765197128482862) (lf 7969930276531855818784) (lf 2214797333)) (node (lf 34638441930775) (lf 9371720695450234617886) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510599237829) (lf 927843785873408058) (lf 121510599237829) (lf 121510599237829)) (node (lf 66527500640313) (lf 138003474792510) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1597573) (lf 3326241) (lf 990896381021896716) (lf 1597573)) (node (lf 2214846493) (lf 116556286296071) (lf 2214846493) (lf 2214846493)) (node (lf 139650796044462) (lf 8412526040109193527340) (lf 139650796044462) (lf 139650796044462)) (node (lf 14564335777) (lf 9371972926716181774420) (lf 14564335777) (lf 14564335777))) (node (node (lf 10403045515) (lf 3391835) (lf 7969669061156398088212) (lf 10403045515)) (node (lf 12416524455) (lf 783720896249823260) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 9371900848231422787630) (lf 7047028807) (lf 7047028807)) (node (lf 1049465172316979368) (lf 124809334865934) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1812111379) (lf 98964972404764) (lf 7010483408616565243930) (lf 1812111379)) (node (lf 855780147877691534) (lf 1035940071326973980) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912858300559) (lf 112158239719478) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007267) (lf 140752723378208) (lf 2007267) (lf 2007267))) (node (node (lf 7969822190145161576596) (lf 954862082686615559) (lf 8560118003799113007142) (lf 7969822190145161576596)) (node (lf 66524279136281) (lf 918821190502891550) (lf 66524279136281) (lf 66524279136281)) (node (lf 7986683991) (lf 102262635184186) (lf 7986683991) (lf 7986683991)) (node (lf 9445872513900345131228) (lf 124809335406672) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1155205) (lf 3211569) (lf 5682272792713718054926) (lf 1155205)) (node (lf 55528894341157) (lf 1144031961552699399) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 918828888023990316) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 1135032458745249882) (lf 1859779) (lf 1859779))) (node (node (lf 774698310208405636) (lf 3408231) (lf 990888684977258516) (lf 774698310208405636)) (node (lf 11745452195) (lf 837765192095219740) (lf 11745452195) (lf 11745452195)) (node (lf 15638143177) (lf 837768490630168628) (lf 15638143177) (lf 15638143177)) (node (lf 1859755) (lf 1044959918052671508) (lf 1859755) (lf 1859755))) (node (node (lf 46732801187861) (lf 125353386082332) (lf 990899680496353306) (lf 46732801187861)) (node (lf 3959857203) (lf 116556286296092) (lf 3959857203) (lf 3959857203)) (node (lf 14027448521) (lf 1026938369496236086) (lf 14027448521) (lf 14027448521)) (node (lf 8121131109) (lf 1022431475763118118) (lf 8121131109) (lf 8121131109))) (node (node (lf 102264984453258) (lf 125353251864630) (lf 1153029268558086192) (lf 102264984453258)) (node (lf 1126004372998078634) (lf 837756400163045406) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1108004270019068054) (lf 954875277229064268) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2105599) (lf 1152999579327774732) (lf 2105599) (lf 2105599)))) (node (node (node (lf 598023) (lf 3457347) (lf 7674566188674247294990) (lf 598023)) (node (lf 8412490009117514285188) (lf 1144039658738401380) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840311491) (lf 9298194935630231552044) (lf 125907840311491) (lf 125907840311491)) (node (lf 8707908163813707907236) (lf 1022401787203895308) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 96217938911371) (lf 3539315) (lf 7969687076654419230742) (lf 96217938911371)) (node (lf 130304007577741) (lf 963869282075574300) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124497688531386436) (lf 918833288083767348) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16980484325) (lf 140752723296278) (lf 16980484325) (lf 16980484325))) (node (node (lf 84023517438318590189256710) (lf 783720902088310828) (lf 7969786161343779700768) (lf 84023517438318590189256710)) (node (lf 101716973740181) (lf 1135032458745249820) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295916691) (lf 138546787582006) (lf 14295916691) (lf 14295916691)) (node (lf 8523817079) (lf 140752723509296) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214846491) (lf 1135009369605242938) (lf 1153030368606601272) (lf 2214846491)) (node (lf 434205) (lf 9371873817837565493278) (lf 434205) (lf 434205)) (node (lf 14564384969) (lf 9371981929517390020684) (lf 14564384969) (lf 14564384969)) (node (lf 3260681) (lf 5903651734897633214476) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286727) (lf 3227927) (lf 6789194529629104635916) (lf 286727)) (node (lf 105014166282391) (lf 963883579015348302) (lf 8560226107782356140102) (lf 105014166282391)) (node (lf 34638576148527) (lf 9298194927933650157598) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523538463) (lf 9372081009808703979598) (lf 8523538463) (lf 8523538463))) (node (node (lf 1646761) (lf 3375445) (lf 1153025967741452302) (lf 1646761)) (node (lf 1384489) (lf 86865042718748) (lf 1384489) (lf 1384489)) (node (lf 118211393151171) (lf 837765196256067630) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273498665) (lf 1022401787338113038) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10805715087) (lf 3408255) (lf 990896381692985366) (lf 10805715087)) (node (lf 91277957943849737030778894) (lf 963872580610506780) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707800064226900869260) (lf 9372080995515052818484) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248690353) (lf 828750299010629664) (lf 17248690353) (lf 17248690353))) (node (node (lf 5972959257) (lf 963865986695086126) (lf 6789149506826970382372) (lf 5972959257)) (node (lf 34638307581975) (lf 783713202621235230) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704738771093) (lf 954865381624414266) (lf 134704738771093) (lf 134704738771093)) (node (lf 13872496543862660726840) (lf 1022431477776384068) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1597575) (lf 3260709) (lf 1153029266142167052) (lf 1597575)) (node (lf 88521290481808) (lf 1144030862041055239) (lf 88521290481808) (lf 88521290481808)) (node (lf 516153) (lf 94566053494828) (lf 516153) (lf 516153)) (node (lf 120960776274080) (lf 1144030862041350228) (lf 120960776274080) (lf 120960776274080))) (node (node (lf 13624369291) (lf 3539291) (lf 7010456383720266088468) (lf 13624369291)) (node (lf 15637749925) (lf 918828887084204060) (lf 15637749925) (lf 15637749925)) (node (lf 5973352521) (lf 9298122879135705120814) (lf 5973352521) (lf 5973352521)) (node (lf 892971) (lf 140747018821646) (lf 892971) (lf 892971))) (node (node (lf 3422773267) (lf 9060139036) (lf 1153009475872096282) (lf 3422773267)) (node (lf 3288702993) (lf 954876376337989660) (lf 3288702993) (lf 3288702993)) (node (lf 936862535504150670) (lf 113255738097718) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2023651) (lf 1022424878559035428) (lf 2023651) (lf 2023651))) (node (node (lf 50031738724379) (lf 98964972961844) (lf 1153030367398641702) (lf 50031738724379)) (node (lf 12416614568) (lf 86867458834462) (lf 12416614568) (lf 12416614568)) (node (lf 5839052823) (lf 9298185936127558189114) (lf 5839052823) (lf 5839052823)) (node (lf 1139548161054703836) (lf 1044959922616074328) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1105927) (lf 3408183) (lf 6789077437138304417806) (lf 1105927)) (node (lf 88255274414894044227608580) (lf 8053800967) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13624729795) (lf 927836087278747692) (lf 13624729795) (lf 13624729795)) (node (lf 64328477483045) (lf 138546787582042) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 918828891648401540) (lf 3260777) (lf 7969822183543728963604) (lf 918828891648401540)) (node (lf 12550758539) (lf 963865983540641820) (lf 12550758539) (lf 12550758539)) (node (lf 6107537483) (lf 98964100005940) (lf 6107537483) (lf 6107537483)) (node (lf 1126029664382959786) (lf 1022405086409916438) (lf 1126029664382959786) (lf 1126029664382959786))) (node (node (lf 83418980840616371656237060) (lf 9060679708) (lf 990910675612794906) (lf 83418980840616371656237060)) (node (lf 92484965266054652776169490) (lf 1026938369496236060) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14027448465) (lf 125351037190198) (lf 14027448465) (lf 14027448465)) (node (lf 8389566549) (lf 140748629237798) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214830107) (lf 138547391594550) (lf 1153040263674527792) (lf 2214830107)) (node (lf 9224227823600260169882) (lf 7896125284738862252062) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777753) (lf 9298113888429124780108) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 7010429357724455305228) (lf 3227907) (lf 3227907)))) (node (node (node (lf 335897) (lf 3162439) (lf 1153009475066789902) (lf 335897)) (node (lf 1368103) (lf 1144040757645852677) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 810743598491795502) (lf 125908377247941) (lf 125908377247941)) (node (lf 65428391796839) (lf 1022413881831981068) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 7600770206283894702214) (lf 3424633) (lf 6789122477532624715798) (lf 7600770206283894702214)) (node (lf 8707655931444491223180) (lf 98964099989532) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301387) (lf 7896161325630509187124) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980484269) (lf 1022408385213284378) (lf 16980484269) (lf 16980484269))) (node (node (lf 118208171548823) (lf 918828890909671468) (lf 7010591498306157215776) (lf 118208171548823)) (node (lf 134702591025301) (lf 1144040757645852700) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 7896125300132025040954) (lf 1744981) (lf 1744981)) (node (lf 8523800679) (lf 1022424879901212728) (lf 8523800679) (lf 8523800679))) (node (node (lf 34636831121423) (lf 927853678659469317) (lf 1153040264211398712) (lf 34636831121423)) (node (lf 1024029) (lf 954849990474891294) (lf 1024029) (lf 1024029)) (node (lf 977398781112287384) (lf 954876376740692046) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3195149) (lf 990876589812301836) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548875) (lf 3162395) (lf 7231952416195958210572) (lf 548875)) (node (lf 105014032031887) (lf 1144027563976278094) (lf 140752253927494) (lf 105014032031887)) (node (lf 69823216705567) (lf 7895990184446622285868) (lf 69823216705567) (lf 69823216705567)) (node (lf 1576329144584224798) (lf 963886876543598676) (lf 1576329144584224798) (lf 1576329144584224798))) (node (node (lf 1812045835) (lf 3490133) (lf 990906276760911886) (lf 1812045835)) (node (lf 7046766631) (lf 954849988058529820) (lf 7046766631) (lf 7046766631)) (node (lf 8486430125394151096454) (lf 9298077843139431333934) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738601) (lf 1022408384407977998) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11879456909) (lf 3539327) (lf 990900779739562006) (lf 11879456909)) (node (lf 105015240155303) (lf 102262634922012) (lf 105015240155303) (lf 105015240155303)) (node (lf 1695823) (lf 102260621656118) (lf 1695823) (lf 1695823)) (node (lf 140753327751344) (lf 1130507970812559392) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 12416393367) (lf 1135002772535476270) (lf 1153022670682914852) (lf 12416393367)) (node (lf 93696104730989123407757334) (lf 6862999530218191224862) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406084) (lf 963872580879171642) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007707) (lf 140752723673156) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1335443) (lf 3227943) (lf 990910674673270796) (lf 1335443)) (node (lf 3422855203) (lf 1026938371845161046) (lf 3422855203) (lf 3422855203)) (node (lf 4228325409) (lf 7896044227642150830124) (lf 4228325409) (lf 4228325409)) (node (lf 1153042465383121056) (lf 1144031961552732246) (lf 1153042465383121056) (lf 1153042465383121056))) (node (node (lf 42334217707533) (lf 3342687) (lf 6789122476433113088020) (lf 42334217707533)) (node (lf 1400875) (lf 94564040146972) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 1144009971320176686) (lf 14027399367) (lf 14027399367)) (node (lf 811083) (lf 1022407285298987028) (lf 811083) (lf 811083))) (node (node (lf 14161191059) (lf 112159246352412) (lf 1153018271965249562) (lf 14161191059)) (node (lf 11879702701) (lf 1035941170838618140) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 1144027563506122806) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 124809335046180) (lf 2056403) (lf 2056403))) (node (node (lf 85231410240267290920763402) (lf 1135006071204577332) (lf 7969822198936891752496) (lf 85231410240267290920763402)) (node (lf 101716906541208) (lf 1134993975837900830) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311441748119) (lf 9371981919621785370682) (lf 119311441748119) (lf 119311441748119)) (node (lf 14093884496544902529086) (lf 17181728988) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 581639) (lf 3178809) (lf 1153003977508569102) (lf 581639)) (node (lf 99517413499043) (lf 139646433181703) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 963864884297777196) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 9372081021903331885156) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 43433863667727) (lf 3457387) (lf 1153025968144105492) (lf 43433863667727)) (node (lf 26941055082509) (lf 95665565057052) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 7896044232040197341236) (lf 13758980235) (lf 13758980235)) (node (lf 7315693613) (lf 1022421579084578838) (lf 7315693613) (lf 7315693613))) (node (node (lf 117110136316053) (lf 139646903238684) (lf 6789140497428692369440) (lf 117110136316053)) (node (lf 12550824099) (lf 1144031961552699420) (lf 12550824099) (lf 12550824099)) (node (lf 1712329) (lf 139646433181750) (lf 1712329) (lf 1712329)) (node (lf 7852433461) (lf 1022421580829409328) (lf 7852433461) (lf 7852433461))) (node (node (lf 18143888187405) (lf 954865384510095418) (lf 7969849224932702535736) (lf 18143888187405)) (node (lf 1024059) (lf 9371864810638310735902) (lf 1024059) (lf 1024059)) (node (lf 12691900403601495457864) (lf 963882478497087564) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3416479) (lf 1153002877862707212) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1253511) (lf 3293511) (lf 990883187016384526) (lf 1253511)) (node (lf 88859811084653856798556166) (lf 138546787581957) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172895966150788) (lf 963865983540707374) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214755541699262988326) (lf 1022421578413490188) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1187857) (lf 3539321) (lf 7969714098252183502870) (lf 1187857)) (node (lf 1433647) (lf 112155286749212) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 9371900851529957670964) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927727) (lf 1130507970409906202) (lf 7449927727) (lf 7449927727))) (node (node (lf 963853893275631750) (lf 94566926204972) (lf 990893083829141536) (lf 963853893275631750)) (node (lf 1098979476296319124) (lf 6641602572536254922782) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 64327403610133) (lf 918836586618650682) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986798647) (lf 120958627897400) (lf 7986798647) (lf 7986798647))) (node (node (lf 34636696870935) (lf 963882479369502796) (lf 7674737351848366751806) (lf 34636696870935)) (node (lf 8388976669) (lf 8412679154799943008286) (lf 8388976669) (lf 8388976669)) (node (lf 16980353237) (lf 8412679181188222074958) (lf 16980353237) (lf 16980353237)) (node (lf 3211535) (lf 7010483400919983849484) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178785) (lf 990893082486964236) (lf 77978150488493595035746308)) (node (lf 855771900802187406) (lf 1026937272199315540) (lf 140752254074968) (lf 855771900802187406)) (node (lf 140200551866543) (lf 6862999537914772619308) (lf 140200551866543) (lf 140200551866543)) (node (lf 17248788689) (lf 1135023662652145748) (lf 17248788689) (lf 17248788689))) (node (node (lf 9597722763) (lf 3227993) (lf 1153049057485979662) (lf 9597722763)) (node (lf 7046832169) (lf 1035914782559158300) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 927837188803641390) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 1022424877082640398) (lf 15638257865) (lf 15638257865))) (node (node (lf 14027202705) (lf 86870344319004) (lf 990910675344359446) (lf 14027202705)) (node (lf 105015105872015) (lf 954875276826345500) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465167) (lf 1135009369000722486) (lf 5436465167) (lf 5436465167)) (node (lf 679987) (lf 1022435873407041568) (lf 679987) (lf 679987))) (node (node (lf 14563877013) (lf 837768495663366196) (lf 990888686185218086) (lf 14563877013)) (node (lf 31339772813353) (lf 810734802398773278) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002017000365523092) (lf 9298122885732774887482) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056379) (lf 124809335324742) (lf 2056379) (lf 2056379)))) (node (node (node (lf 106501) (lf 3408175) (lf 5903624714399380570126) (lf 106501)) (node (lf 12013854883) (lf 117656804851798) (lf 12013854883) (lf 12013854883)) (node (lf 401441) (lf 9297996777246626889772) (lf 401441) (lf 401441)) (node (lf 811075) (lf 9298194958719975735382) (lf 811075) (lf 811075))) (node (node (lf 81000834017446539126980612) (lf 3424613) (lf 990879888884105236) (lf 81000834017446539126980612)) (node (lf 11745468587) (lf 1135001672419213340) (lf 11745468587) (lf 11745468587)) (node (lf 14564270277) (lf 9298194936729743179822) (lf 14564270277) (lf 14564270277)) (node (lf 1941731) (lf 1022425976996937748) (lf 1941731) (lf 1941731))) (node (node (lf 12013756563) (lf 117656670355484) (lf 7231979445490303877146) (lf 12013756563)) (node (lf 11879686289) (lf 963886874261880860) (lf 11879686289) (lf 11879686289)) (node (lf 1513254010118275088) (lf 116556286296118) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1728691) (lf 1022418281623388198) (lf 1728691) (lf 1728691))) (node (node (lf 837756402512576650) (lf 102263507337270) (lf 7969849220534656024624) (lf 837756402512576650)) (node (lf 94905178124557991190806554) (lf 7896044219945569435678) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 118211661586583) (lf 7822347340931912024140) (lf 118211661586583) (lf 118211661586583)) (node (lf 140754603163838) (lf 6493893502061884063756) (lf 140754603163838) (lf 140754603163838)))) (node (node (node (lf 1630343) (lf 3522875) (lf 1153006176531857422) (lf 1630343)) (node (lf 125905692598437) (lf 125353252028516) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115941660810297348) (lf 1026915279752085548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474179749) (lf 124807724097604) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81605370723245044590043142) (lf 3391859) (lf 5903651740395191353366) (lf 81605370723245044590043142)) (node (lf 97318390292645) (lf 837768490630152220) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 9371783757939645825076) (lf 1679437) (lf 1679437)) (node (lf 1941733) (lf 1022431474689376278) (lf 1941733) (lf 1941733))) (node (node (lf 954862087250813060) (lf 837756401169678366) (lf 8560036935707285307424) (lf 954862087250813060)) (node (lf 3825639461) (lf 138546787336220) (lf 3825639461) (lf 3825639461)) (node (lf 6107619411) (lf 1144039658134208566) (lf 6107619411) (lf 6107619411)) (node (lf 16443547861) (lf 1022435874480783408) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302559) (lf 1026922978548154426) (lf 990899682509619256) (lf 1302559)) (node (lf 3959791645) (lf 8412643126002923978782) (lf 3959791645) (lf 3959791645)) (node (lf 12691900403601495359512) (lf 112158239834188) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3383707) (lf 7674521151578461880332) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253509) (lf 3457357) (lf 7010591488410552565774) (lf 1253509)) (node (lf 127004935774371) (lf 139646433427463) (lf 127004935774371) (lf 127004935774371)) (node (lf 98530627489893313900199942) (lf 95665565122606) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608413863) (lf 1022435872064864268) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5435957263) (lf 3391869) (lf 990883187553255446) (lf 5435957263)) (node (lf 26941189316623) (lf 6040240156) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301325) (lf 98964100300852) (lf 121510062301325) (lf 121510062301325)) (node (lf 17248919785) (lf 1022435873004388378) (lf 17248919785) (lf 17248919785))) (node (node (lf 1677910037) (lf 1135001673023848492) (lf 990896382364074016) (lf 1677910037)) (node (lf 34638441930803) (lf 7895981169550786134046) (lf 34638441930803) (lf 34638441930803)) (node (lf 119311307530437) (lf 7896134307331279798330) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781975) (lf 140752723574840) (lf 16577781975) (lf 16577781975))) (node (node (lf 34636696838159) (lf 112158239719429) (lf 140752253861950) (lf 34636696838159)) (node (lf 4228341791) (lf 9371909846634584522782) (lf 4228341791) (lf 4228341791)) (node (lf 6107619407) (lf 9371909873022863589454) (lf 6107619407) (lf 6107619407)) (node (lf 3178773) (lf 1153009474932572172) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 548869) (lf 3326229) (lf 6789149493632830849036) (lf 548869)) (node (lf 88521357615247) (lf 954876376337989637) (lf 140752253911108) (lf 88521357615247)) (node (lf 4228243487) (lf 1144001175227154462) (lf 4228243487) (lf 4228243487)) (node (lf 8523571231) (lf 9298194954321929224270) (lf 8523571231) (lf 8523571231))) (node (node (lf 1646737) (lf 3244369) (lf 7305766415188206534670) (lf 1646737)) (node (lf 1035920284480454790) (lf 774706000279355420) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 118211393167559) (lf 837765194242801710) (lf 118211393167559) (lf 118211393167559)) (node (lf 1908841) (lf 140754333827084) (lf 1908841) (lf 1908841))) (node (node (lf 5436088337) (lf 3539325) (lf 7969822184643240591382) (lf 5436088337)) (node (lf 91277957943850287122169894) (lf 918836583665713180) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960629901) (lf 1035926878395613236) (lf 130306960629901) (lf 130306960629901)) (node (lf 17248886993) (lf 1022407286104293408) (lf 17248886993) (lf 17248886993))) (node (node (lf 3825410069) (lf 837765197262700590) (lf 1153040262600785952) (lf 3825410069)) (node (lf 31339772698647) (lf 783713200205316126) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510599237781) (lf 9298086856935755857978) (lf 121510599237781) (lf 121510599237781)) (node (lf 13872496543863466164312) (lf 1044959920871243838) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1138823) (lf 3178789) (lf 1153025967607234572) (lf 1138823)) (node (lf 10625473221738958618640) (lf 1135023663256404052) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 139650796044446) (lf 810742498980167724) (lf 139650796044446) (lf 139650796044446)) (node (lf 17248755873) (lf 9298194957620464107604) (lf 17248755873) (lf 17248755873))) (node (node (lf 11476787339) (lf 3440987) (lf 1153003977911222292) (lf 11476787339)) (node (lf 15637749927) (lf 810742494416699420) (lf 15637749927) (lf 15637749927)) (node (lf 5436416069) (lf 963865983809404974) (lf 5436416069) (lf 5436416069)) (node (lf 909421) (lf 1044959917650018318) (lf 909421) (lf 909421))) (node (node (lf 1812127763) (lf 98959536390151) (lf 7231844337501482516506) (lf 1812127763)) (node (lf 1450033) (lf 112158239719452) (lf 1450033) (lf 1450033)) (node (lf 114912858267791) (lf 1135019264605519926) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007251) (lf 1022408385884373028) (lf 2007251) (lf 2007251))) (node (node (lf 1269787) (lf 1026919680013271092) (lf 1153022670817132582) (lf 1269787)) (node (lf 8120639541) (lf 927828389891850270) (lf 8120639541) (lf 8120639541)) (node (lf 5973401623) (lf 1135009369000984634) (lf 5973401623) (lf 5973401623)) (node (lf 1153060609606975724) (lf 1044959922079203408) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1220741) (lf 3309873) (lf 5903633721598635327502) (lf 1220741)) (node (lf 88253503491431971867082756) (lf 126450683035655) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97322144410151951708749891) (lf 8412634126500250615852) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1859747) (lf 1144039658134208602) (lf 1859747) (lf 1859747))) (node (node (lf 918813498284261508) (lf 3424615) (lf 1153018271562596372) (lf 918813498284261508)) (node (lf 12550791339) (lf 918829986595848220) (lf 12550791339) (lf 12550791339)) (node (lf 8560262142083443769540) (lf 927840484519755828) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2056395) (lf 140752723279892) (lf 2056395) (lf 2056395))) (node (node (lf 83417800140907063963435012) (lf 126452897726492) (lf 1153030366593335322) (lf 83417800140907063963435012)) (node (lf 3959873587) (lf 1135023662652096540) (lf 3959873587) (lf 3959873587)) (node (lf 14027448521) (lf 1035945568885194806) (lf 14027448521) (lf 14027448521)) (node (lf 8121131093) (lf 1022435873809694758) (lf 8121131093) (lf 8121131093))) (node (node (lf 837756402512576650) (lf 8926462006) (lf 1153030368069730352) (lf 837756402512576650)) (node (lf 1126004372998078618) (lf 9297996769550045495326) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076770979996205891734) (lf 8412670172889455689804) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2105597) (lf 5682263784414951669772) (lf 2105597) (lf 2105597)))) (node (node (node (lf 204817) (lf 3227973) (lf 7969714093854136991758) (lf 204817)) (node (lf 8412526037914533249156) (lf 126452763656294) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377182403) (lf 1135001672419835948) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003056068993060733092) (lf 1022405085738827788) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 113810124955787) (lf 3252619) (lf 990876590483390486) (lf 113810124955787)) (node (lf 130303739076749) (lf 98962086723612) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124497688531386380) (lf 9371864822732938641460) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906676941) (lf 1022405086678351898) (lf 15906676941) (lf 15906676941))) (node (node (lf 84023517546404981246148614) (lf 810742499852582956) (lf 990888685782564896) (lf 84023517546404981246148614)) (node (lf 99517816152213) (lf 1144039658134208540) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134467) (lf 139646433427510) (lf 14430134467) (lf 14430134467)) (node (lf 8121147495) (lf 140749300523056) (lf 8121147495) (lf 8121147495))) (node (node (lf 18144022421519) (lf 1135009369739460666) (lf 990906279579484216) (lf 18144022421519)) (node (lf 1024053) (lf 7896161313535881281566) (lf 1024053) (lf 1024053)) (node (lf 14564384921) (lf 1135019264605880396) (lf 14564384921) (lf 14564384921)) (node (lf 3293449) (lf 6789095450437302304780) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548871) (lf 3277079) (lf 7010555458514021908492) (lf 548871)) (node (lf 105014166282383) (lf 113258624122958) (lf 1153035867104346182) (lf 105014166282383)) (node (lf 34638576148511) (lf 9371981904228622581790) (lf 34638576148511) (lf 34638576148511)) (node (lf 8523472927) (lf 963886874530332756) (lf 8523472927) (lf 8523472927))) (node (node (lf 7379454317793767374980) (lf 3391829) (lf 1153029266276384782) (lf 7379454317793767374980)) (node (lf 2751782949) (lf 837756396002066460) (lf 2751782949) (lf 2751782949)) (node (lf 127008023044291) (lf 9297996778346138517550) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755017) (lf 1130488178395004942) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11879456911) (lf 3441023) (lf 1153025968278323222) (lf 11879456911)) (node (lf 97318524510375) (lf 102260621656092) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132620) (lf 918836583665713206) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140753327947984) (lf 1022418281220735008) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 5973155865) (lf 95666437832750) (lf 990888686051000356) (lf 5973155865)) (node (lf 93696104730989123407855654) (lf 9297942726354516951070) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206597) (lf 8486457139288823463994) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872496542763149099064) (lf 1022435875822960708) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1204363) (lf 3309861) (lf 1153030365653811212) (lf 1204363)) (node (lf 1335331) (lf 117653784674311) (lf 1335331) (lf 1335331)) (node (lf 516145) (lf 1135001672419295276) (lf 516145) (lf 516145)) (node (lf 140752254075040) (lf 9372081013107238862932) (lf 140752254075040) (lf 140752254075040))) (node (node (lf 7453250302387237781643) (lf 3162463) (lf 7969687075554907602964) (lf 7453250302387237781643)) (node (lf 12416589993) (lf 927836086473162780) (lf 12416589993) (lf 12416589993)) (node (lf 7047094345) (lf 1026916379263713326) (lf 7047094345) (lf 7047094345)) (node (lf 909411) (lf 140754333843470) (lf 909411) (lf 909411))) (node (node (lf 10134659219) (lf 102263507337244) (lf 990883187821690906) (lf 10134659219)) (node (lf 11215841098488869093392) (lf 963883575726948380) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114363102478478) (lf 1026933971449659446) (lf 114363102478478) (lf 114363102478478)) (node (lf 2023635) (lf 1022425978070679588) (lf 2023635) (lf 2023635))) (node (node (lf 50029859659795) (lf 98964099989511) (lf 140752253665318) (lf 50029859659795)) (node (lf 12416614552) (lf 1026907583170396190) (lf 12416614552) (lf 12416614552)) (node (lf 7986667543) (lf 9371972912422530613306) (lf 7986667543) (lf 7986667543)) (node (lf 2089087) (lf 140751984681048) (lf 2089087) (lf 2089087)))) (node (node (node (lf 122887) (lf 3424567) (lf 7969669057857863204878) (lf 122887)) (node (lf 95119098552483) (lf 138547391594586) (lf 95119098552483) (lf 95119098552483)) (node (lf 14161600707) (lf 8412643133699505373228) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 139646433427546) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1171471) (lf 3359083) (lf 990893083023835156) (lf 1171471)) (node (lf 6862972516324592599178) (lf 95663551791132) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107553867) (lf 1135006070465806388) (lf 6107553867) (lf 6107553867)) (node (lf 1941613) (lf 1022407285433204758) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190675) (lf 138547391594524) (lf 1153040262198132762) (lf 99516071190675)) (node (lf 12550840499) (lf 1035945568885194780) (lf 12550840499) (lf 12550840499)) (node (lf 14027432137) (lf 126450683035702) (lf 14027432137) (lf 14027432137)) (node (lf 8389566517) (lf 140752723427366) (lf 8389566517) (lf 8389566517))) (node (node (lf 15944730714125) (lf 139646903238710) (lf 1044956071641022512) (lf 15944730714125)) (node (lf 483381) (lf 918821191442595870) (lf 483381) (lf 483381)) (node (lf 66526426882133) (lf 9371900864724097204300) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260675) (lf 7231790286609372577804) (lf 3260675) (lf 3260675)))) (node (node (node (lf 598041) (lf 3211591) (lf 6789140487533087719438) (lf 598041)) (node (lf 30239724216359) (lf 1144040758115811430) (lf 30239724216359) (lf 30239724216359)) (node (lf 7822338331541218279556) (lf 837765192095285294) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273252903) (lf 828739303894351884) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7600842263877932630150) (lf 3449251) (lf 7010483406417541988374) (lf 7600842263877932630150)) (node (lf 1062946280693907596) (lf 1135006070465789980) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912724082829) (lf 954862083089530932) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906480301) (lf 1022413882771505178) (lf 15906480301) (lf 15906480301))) (node (node (lf 118208171532435) (lf 927836090164428844) (lf 7231952427191074488352) (lf 118208171532435)) (node (lf 134702322458773) (lf 138546787581980) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972369429) (lf 918836584605384762) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800663) (lf 1022425979412856888) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214846479) (lf 927853682350473292) (lf 140752253812792) (lf 2214846479)) (node (lf 3557138461) (lf 9298113863140357341214) (lf 3557138461) (lf 3557138461)) (node (lf 6107586587) (lf 9298113889528636407886) (lf 6107586587) (lf 6107586587)) (node (lf 3244301) (lf 1153006176397639692) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286739) (lf 3195163) (lf 7305739392490930634764) (lf 286739)) (node (lf 105014031999119) (lf 1144027563506122759) (lf 8560262142076933308496) (lf 105014031999119)) (node (lf 69823216672815) (lf 8412499018511429255212) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832836817) (lf 9298122900026426048596) (lf 14832836817) (lf 14832836817))) (node (node (lf 2885787659) (lf 3424599) (lf 1153035863346249742) (lf 2885787659)) (node (lf 3825541157) (lf 963857187447488540) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 7896134300734210031662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751456828358694338600) (lf 1022413881966198798) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14026940557) (lf 125353386082309) (lf 1153030366324899862) (lf 14026940557)) (node (lf 97318524477583) (lf 1135009369000722460) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465223) (lf 1026922976333217846) (lf 5436465223) (lf 5436465223)) (node (lf 140753059315888) (lf 1022424878290599968) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 14563877015) (lf 1144009971790233646) (lf 1153025969217847332) (lf 14563877015)) (node (lf 93696104730988573316399126) (lf 7600869293167915466782) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8117540287063797563540) (lf 8412679170193105797178) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1007675) (lf 140750642700356) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597587) (lf 3260711) (lf 1153040261258608652) (lf 1597587)) (node (lf 11208532131) (lf 1035945571099918422) (lf 11208532131) (lf 11208532131)) (node (lf 4228259873) (lf 837764094731173932) (lf 4228259873) (lf 4228259873)) (node (lf 1859683) (lf 8486529212276024311894) (lf 1859683) (lf 1859683))) (node (node (lf 42334217805837) (lf 3514795) (lf 7010483405318030360596) (lf 42334217805837)) (node (lf 3154485291) (lf 1026915279751708700) (lf 3154485291) (lf 3154485291)) (node (lf 14564270279) (lf 8486529190285791756334) (lf 14564270279) (lf 14564270279)) (node (lf 811051) (lf 1022408384810631188) (lf 811051) (lf 811051))) (node (node (lf 10403111059) (lf 113258757996572) (lf 7010591495007622332442) (lf 10403111059)) (node (lf 11879702697) (lf 113257751363612) (lf 11879702697) (lf 11879702697)) (node (lf 12396576851988690042896) (lf 963886874261880886) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056371) (lf 1044959919126413348) (lf 2056371) (lf 2056371))) (node (node (lf 85232590831888008332066826) (lf 1144013269854748677) (lf 990893084902883376) (lf 85232590831888008332066826)) (node (lf 1531963) (lf 1144001175226859550) (lf 1531963) (lf 1531963)) (node (lf 135804250415303) (lf 1135009369001230394) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304358953151) (lf 17181925596) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1171591) (lf 3277113) (lf 5903651735997144842254) (lf 1171591)) (node (lf 125905692565667) (lf 1035953267547095140) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530505150531) (lf 8412679162496524402732) (lf 55530505150531) (lf 55530505150531)) (node (lf 130307766132933) (lf 1144040757646000230) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 81604190059559036492267526) (lf 3285391) (lf 990906277163565076) (lf 81604190059559036492267526)) (node (lf 3288702989) (lf 1135002771930857500) (lf 3288702989) (lf 3288702989)) (node (lf 13893198019) (lf 837768492777685044) (lf 13893198019) (lf 13893198019)) (node (lf 8389501005) (lf 1130507970141470742) (lf 8389501005) (lf 8389501005))) (node (node (lf 810731505810817156) (lf 139646432673799) (lf 7010501426313609642016) (lf 810731505810817156)) (node (lf 12550824083) (lf 125351037190172) (lf 12550824083) (lf 12550824083)) (node (lf 1712273) (lf 1035953265466703926) (lf 1712273) (lf 1712273)) (node (lf 16980549861) (lf 1022424879364341808) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214830101) (lf 963872583764852794) (lf 990896383974686776) (lf 2214830101)) (node (lf 3959857197) (lf 7822347315643144585246) (lf 3959857197) (lf 3959857197)) (node (lf 12691760790363645214744) (lf 9298122895628379537484) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3449251) (lf 5682272791614206427148) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1384583) (lf 3342663) (lf 1153012773601722382) (lf 1384583)) (node (lf 88859811120682653817520134) (lf 138547391594616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172896167501956) (lf 95663551856686) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108203214782563297027211302) (lf 1022424876948422668) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1140973581) (lf 3187075) (lf 990879889018322966) (lf 1140973581)) (node (lf 26941189349415) (lf 113254932594716) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510062301381) (lf 963869282344288308) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735119) (lf 1022424877887946778) (lf 8523735119) (lf 8523735119))) (node (node (lf 963857191877664902) (lf 1026915281966759980) (lf 8560118000500578123808) (lf 963857191877664902)) (node (lf 9002839869819446395028) (lf 6862963501421172195358) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308436063486623812) (lf 9298077849736501100602) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986667575) (lf 124809335210040) (lf 7986667575) (lf 7986667575))) (node (node (lf 2080595991) (lf 112159112249420) (lf 990906279982137406) (lf 2080595991)) (node (lf 1564735) (lf 8486466131094915432478) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 8486466157483194499150) (lf 16980353229) (lf 16980353229)) (node (lf 3244303) (lf 7674566187574735667212) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138821) (lf 3211553) (lf 8560117989505461846028) (lf 1138821)) (node (lf 855771900802154638) (lf 1026937269984591879) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 140200551866527) (lf 7822230229749414133804) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832771233) (lf 1144030862041104468) (lf 14832771233) (lf 14832771233))) (node (node (lf 10403029131) (lf 3277145) (lf 5903633724897170210836) (lf 10403029131)) (node (lf 7046897705) (lf 86869471903772) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 9298086850338686091310) (lf 4899528773) (lf 4899528773)) (node (lf 15638257833) (lf 1022425976594284558) (lf 15638257833) (lf 15638257833))) (node (node (lf 7674638256168252850316) (lf 86870478536732) (lf 140752253534230) (lf 7674638256168252850316)) (node (lf 855780697969082534) (lf 963882476215304220) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 5302181903) (lf 1144016568389681206) (lf 5302181903) (lf 5302181903)) (node (lf 111830139851395718072385586) (lf 124809335013408) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416458905) (lf 918833288956182580) (lf 1153018272770555942) (lf 12416458905)) (node (lf 66524279136309) (lf 9297969747952281223198) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003002018649834291348) (lf 9371909862027747311674) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2072701) (lf 1044959921408114758) (lf 2072701) (lf 2072701)))) (node (node (node (lf 172037) (lf 3440943) (lf 7674512145478718750734) (lf 172037)) (node (lf 8338730055520019054755) (lf 1135024762163740677) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 3825606689) (lf 9371783753541599313964) (lf 3825606689) (lf 3825606689)) (node (lf 811043) (lf 1144031961552978006) (lf 811043) (lf 811043))) (node (node (lf 81000834017453136398098436) (lf 3457381) (lf 1153009475469443092) (lf 81000834017453136398098436)) (node (lf 11611234467) (lf 1144008871808172060) (lf 11611234467) (lf 11611234467)) (node (lf 15638012101) (lf 1135002771931463726) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 1022431474555158548) (lf 1941707) (lf 1941707))) (node (node (lf 14161240211) (lf 117656804573212) (lf 7674701303260138422298) (lf 14161240211)) (node (lf 797232803100295312) (lf 116554273030172) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027448525) (lf 1135023662652096566) (lf 14027448525) (lf 14027448525)) (node (lf 9224480056518695862450) (lf 1022421580158320678) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 86871821664394) (lf 102263641554998) (lf 990896383437815856) (lf 86871821664394)) (node (lf 105015911276715) (lf 837756398149779486) (lf 105015911276715) (lf 105015911276715)) (node (lf 135804116066455) (lf 927853679464792140) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204511772862) (lf 6789041407241773760524) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 139271) (lf 3350935) (lf 6493974567954688507918) (lf 139271)) (node (lf 125906229469349) (lf 125352379449351) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115943860034904068) (lf 1135001672419590188) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 134705543946405) (lf 1022395190134030348) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 96217938927759) (lf 3424627) (lf 6493947550754970746902) (lf 96217938927759)) (node (lf 97318390292621) (lf 918833285130780700) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 7822338320538517733428) (lf 44535388921869) (lf 44535388921869)) (node (lf 2072813) (lf 1022435872735952918) (lf 2072813) (lf 2072813))) (node (node (lf 1237015) (lf 954849991347306526) (lf 6789194540624220913696) (lf 1237015)) (node (lf 3825639445) (lf 139646433181724) (lf 3825639445) (lf 3825639445)) (node (lf 6107586579) (lf 126451891093558) (lf 6107586579) (lf 6107586579)) (node (lf 16443547829) (lf 124809335144496) (lf 16443547829) (lf 16443547829))) (node (node (lf 18144022454295) (lf 1035930177802911802) (lf 1153029269094957112) (lf 18144022454295)) (node (lf 8389091373) (lf 8486430102297896402974) (lf 8389091373) (lf 8389091373)) (node (lf 12691900403601361141784) (lf 1135019264605634636) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3178761) (lf 7969669056758351577100) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1384581) (lf 3490125) (lf 7305739393590442262542) (lf 1384581)) (node (lf 127005338443943) (lf 1144052852273938437) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217785703672605851654) (lf 1135002771930923054) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 124809334849548) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2214731789) (lf 3416479) (lf 1153012774138593302) (lf 2214731789)) (node (lf 61026184060967) (lf 125351036895260) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323533) (lf 1135006070466101300) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906709713) (lf 124809334964250) (lf 15906709713) (lf 15906709713))) (node (node (lf 2214797335) (lf 1135001673158066220) (lf 1153025968949411872) (lf 2214797335)) (node (lf 31339772796967) (lf 774706003366477854) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307530389) (lf 927843783860142138) (lf 119311307530389) (lf 119311307530389)) (node (lf 139654554501334) (lf 1022424880303865918) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 2080563215) (lf 112159112495180) (lf 1153049060707205182) (lf 2080563215)) (node (lf 8523341883) (lf 1026907583170691102) (lf 8523341883) (lf 8523341883)) (node (lf 8523571287) (lf 113257751461966) (lf 8523571287) (lf 8523571287)) (node (lf 3195157) (lf 6493992581253686394892) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 90119) (lf 3162391) (lf 7969741114352389636108) (lf 90119)) (node (lf 105014166282395) (lf 954876376337989639) (lf 7969930297422576746566) (lf 105014166282395)) (node (lf 8523341871) (lf 8486529181489698734110) (lf 8523341871) (lf 8523341871)) (node (lf 8523538511) (lf 1135020364117508174) (lf 8523538511) (lf 8523538511))) (node (node (lf 1384601) (lf 3260753) (lf 7674701296663068655630) (lf 1384601)) (node (lf 1035923583082487942) (lf 783713199668314140) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127007486189767) (lf 8412553062806469427246) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500755045) (lf 1022398488803180558) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5436219409) (lf 3359103) (lf 990893083158052886) (lf 5436219409)) (node (lf 91277957943850287122169870) (lf 927843783054671900) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132676) (lf 1135006070466347060) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248886961) (lf 1022408385615937568) (lf 17248886961) (lf 17248886961))) (node (node (lf 5972893717) (lf 918829990421299246) (lf 1044956070567280672) (lf 5972893717)) (node (lf 65424767508519) (lf 7600842271570151194654) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771141) (lf 9371873833230728282170) (lf 134704738771141) (lf 134704738771141)) (node (lf 13872496543863466164280) (lf 140754334236734) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1204359) (lf 3195173) (lf 7969876222341210996748) (lf 1204359)) (node (lf 10805829785) (lf 1144030862041055237) (lf 10805829785) (lf 10805829785)) (node (lf 1144019321196232862) (lf 9297969755648862617644) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 17248690337) (lf 9371981933915436531796) (lf 17248690337) (lf 17248690337))) (node (node (lf 13624270987) (lf 3473755) (lf 5903651739295679725588) (lf 13624270987)) (node (lf 11879653541) (lf 94561624227868) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 8412679163596036030510) (lf 5973286981) (lf 5973286981)) (node (lf 893027) (lf 140747018625038) (lf 893027) (lf 893027))) (node (node (lf 3422740499) (lf 98965106622492) (lf 7969714100451206758426) (lf 3422740499)) (node (lf 3288719405) (lf 1135019264605519900) (lf 3288719405) (lf 3288719405)) (node (lf 113813078204559) (lf 1144026463994478646) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007219) (lf 1022418281489170468) (lf 2007219) (lf 2007219))) (node (node (lf 32437673631771) (lf 1026919677798285319) (lf 990896382766727206) (lf 32437673631771)) (node (lf 94300641405253634983526424) (lf 954849988058726430) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 48934106488855) (lf 1144016568389943354) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153060609606975708) (lf 140752723771472) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1351813) (lf 3195187) (lf 6124994650483552600078) (lf 1351813)) (node (lf 88255274378863047984037892) (lf 8053800965) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13356277955) (lf 9371864818334892130348) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 1135033558256894042) (lf 1876069) (lf 1876069))) (node (node (lf 7527046280383705464964) (lf 3457383) (lf 7231952420594004721684) (lf 7527046280383705464964)) (node (lf 11745452171) (lf 927837185984806940) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 954862082686631988) (lf 1663051) (lf 1663051)) (node (lf 2056363) (lf 1022401787874983958) (lf 2056363) (lf 2056363))) (node (node (lf 83418980732527781374738436) (lf 8053293061) (lf 990906277566218266) (lf 83418980732527781374738436)) (node (lf 3691405347) (lf 1144030862041055260) (lf 3691405347) (lf 3691405347)) (node (lf 1712335) (lf 117655797940278) (lf 1712335) (lf 1712335)) (node (lf 8121131061) (lf 124809335062566) (lf 8121131061) (lf 8121131061))) (node (node (lf 18143888236565) (lf 8053506055) (lf 990906279042613296) (lf 18143888236565)) (node (lf 1126004372998013082) (lf 9371783745845017919518) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1108004270018969750) (lf 8486457149184428113996) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3162371) (lf 5903624713299868942348) (lf 3162371) (lf 3162371)))) (node (node (node (lf 335889) (lf 3260741) (lf 990879888481452046) (lf 335889)) (node (lf 8412526040113556504708) (lf 126451891093511) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 9372080991117006307372) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074083391570215076) (lf 1022407284762116108) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 113811198828687) (lf 3375481) (lf 1153006177068728342) (lf 113811198828687)) (node (lf 792728653582860428) (lf 1026919677798285340) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12249124496039062568972) (lf 927840487338524724) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906676909) (lf 1130491477735243802) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517546408279848181766) (lf 94566925910060) (lf 8560081971703559094304) (lf 84023517546408279848181766)) (node (lf 101716973625493) (lf 126451891093532) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 1144052852273938486) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 140754334122032) (lf 8121147479) (lf 8121147479))) (node (node (lf 34636831121431) (lf 1144016568860000314) (lf 1153035866164822072) (lf 34636831121431)) (node (lf 368669) (lf 954849988461625374) (lf 368669) (lf 368669)) (node (lf 14564368585) (lf 9372081008709192351820) (lf 14564368585) (lf 14564368585)) (node (lf 3326217) (lf 7010456379322219577356) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155659) (lf 3293463) (lf 990888684440387596) (lf 155659)) (node (lf 87421577519247) (lf 113257751363591) (lf 990910678565584966) (lf 87421577519247)) (node (lf 69823216705591) (lf 1134993975838441502) (lf 69823216705591) (lf 69823216705591)) (node (lf 1576309353374924830) (lf 8412679184486756958292) (lf 1576309353374924830) (lf 1576309353374924830))) (node (node (lf 1138699) (lf 3424597) (lf 990900779202691086) (lf 1138699)) (node (lf 3288670247) (lf 918821190502694940) (lf 3288670247) (lf 3288670247)) (node (lf 127008023109831) (lf 9371783754641110941742) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500754985) (lf 1022405085873045518) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14026940559) (lf 3473791) (lf 990899680227917846) (lf 14026940559)) (node (lf 105015240155307) (lf 1026922976333217820) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707854107422429315212) (lf 927843783054671926) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140753327947952) (lf 828750300621242400) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 10268893333) (lf 1035923580733145134) (lf 8560081973902582349860) (lf 10268893333)) (node (lf 93696104730989123407855638) (lf 9371729702649489375262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 9298113878533520130106) (lf 121510330671253) (lf 121510330671253)) (node (lf 1024123) (lf 124809335308356) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335435) (lf 3162407) (lf 990906276626694156) (lf 1335435)) (node (lf 2617548835) (lf 1026938371710943318) (lf 2617548835) (lf 2617548835)) (node (lf 516129) (lf 1144008871808253996) (lf 516129) (lf 516129)) (node (lf 140752254009504) (lf 117655797973078) (lf 140752254009504) (lf 140752254009504))) (node (node (lf 1155085) (lf 3277151) (lf 990876590349172756) (lf 1155085)) (node (lf 15637815465) (lf 954857684640038940) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 1035923578652672046) (lf 7047159881) (lf 7047159881)) (node (lf 909387) (lf 1022401787740766228) (lf 909387) (lf 909387))) (node (node (lf 10403094675) (lf 102263641554972) (lf 1153012774407028762) (lf 10403094675)) (node (lf 97318524526761) (lf 113255738097692) (lf 97318524526761) (lf 97318524526761)) (node (lf 114363102445710) (lf 113257751363638) (lf 114363102445710) (lf 114363102445710)) (node (lf 2023603) (lf 1022431475628900388) (lf 2023603) (lf 2023603))) (node (node (lf 50031738740763) (lf 98965107179572) (lf 7010591507102250238000) (lf 50031738740763)) (node (lf 101716906541208) (lf 1035914782559354910) (lf 101716906541208) (lf 101716906541208)) (node (lf 103367511405016791359471638) (lf 1035930176930496570) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800639) (lf 140752723837016) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 188423) (lf 3473719) (lf 990874390923231246) (lf 188423)) (node (lf 99517145063587) (lf 138547525812314) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161633475) (lf 9298086849239174463532) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280644) (lf 1144052852273938522) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 25840603766799) (lf 3391851) (lf 1153022669609173012) (lf 25840603766799)) (node (lf 1417261) (lf 1026916379263352860) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 1144013269854765108) (lf 13893214411) (lf 13893214411)) (node (lf 8389501029) (lf 1022408384944848918) (lf 8389501029) (lf 8389501029))) (node (node (lf 117108257235091) (lf 138547525812252) (lf 140752253567002) (lf 117108257235091)) (node (lf 12148170915) (lf 117655797940252) (lf 12148170915) (lf 12148170915)) (node (lf 1712333) (lf 8053801014) (lf 1712333) (lf 1712333)) (node (lf 7852564565) (lf 140748629434406) (lf 7852564565) (lf 7852564565))) (node (node (lf 1946378261) (lf 139647037456438) (lf 140752253747248) (lf 1946378261)) (node (lf 483373) (lf 918821193455861790) (lf 483373) (lf 483373)) (node (lf 66526426882073) (lf 963882476483821644) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293443) (lf 7969660049559096819724) (lf 3293443) (lf 3293443)))) (node (node (node (lf 79791760605869320014184452) (lf 3227975) (lf 1153011674090078222) (lf 79791760605869320014184452)) (node (lf 56628540203047) (lf 1144040757645852679) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412634141899923931268) (lf 918829986595913774) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798918) (lf 1022418279878557708) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7600842271574581174406) (lf 3473785) (lf 7231844335302459260950) (lf 7600842271574581174406)) (node (lf 1062944631225090188) (lf 1144013269854748700) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121509793849541) (lf 8412670159695316156468) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523735143) (lf 1022418280818081818) (lf 8523735143) (lf 8523735143))) (node (node (lf 711652314142883974) (lf 954857687928700972) (lf 7674674284960909033504) (lf 711652314142883974)) (node (lf 828761849185206420) (lf 139646433427484) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 46734814781461) (lf 8412634134196832010298) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800631) (lf 1022431476971077688) (lf 8523800631) (lf 8523800631))) (node (node (lf 4228128799) (lf 927853678659469319) (lf 990899682912272446) (lf 4228128799)) (node (lf 8389042221) (lf 9371900839435329765406) (lf 8389042221) (lf 8389042221)) (node (lf 12765696388194831515674) (lf 9371900865823608832078) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260685) (lf 6493974566855176880140) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 548883) (lf 3244315) (lf 7674674273965792755724) (lf 548883)) (node (lf 720663361889681550) (lf 963886877416013908) (lf 1044956073788506192) (lf 720663361889681550)) (node (lf 69823216607263) (lf 8486285994806401679404) (lf 69823216607263) (lf 69823216607263)) (node (lf 17248788697) (lf 9371909876321398472788) (lf 17248788697) (lf 17248788697))) (node (node (lf 1812062219) (lf 3178841) (lf 1153040261392826382) (lf 1812062219)) (node (lf 7046766629) (lf 86867458637852) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489772093574) (lf 927837186790375470) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638257893) (lf 1022421578547707918) (lf 15638257893) (lf 15638257893))) (node (node (lf 11879587985) (lf 126452897726469) (lf 990906277297782806) (lf 11879587985)) (node (lf 105015240155279) (lf 1144016568389681180) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523106831) (lf 1035930175722176566) (lf 44535523106831) (lf 44535523106831)) (node (lf 974965) (lf 1022425977802244128) (lf 974965) (lf 974965))) (node (node (lf 10805780629) (lf 1144009971924451374) (lf 990910676283883556) (lf 10805780629)) (node (lf 1515577) (lf 7822230222052832739358) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 8486466146488078221370) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2072827) (lf 1022431477910601798) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597603) (lf 3309863) (lf 1044956069225103372) (lf 1597603)) (node (lf 11476967587) (lf 117655797940229) (lf 11476967587) (lf 11476967587)) (node (lf 466993) (lf 8486340038001930223660) (lf 466993) (lf 466993)) (node (lf 827491) (lf 9298185951520720978006) (lf 827491) (lf 827491))) (node (node (lf 80999653353768227677749252) (lf 3375461) (lf 7674566191972782178324) (lf 80999653353768227677749252)) (node (lf 3959791659) (lf 1035922479140667420) (lf 3959791659) (lf 3959791659)) (node (lf 15638012103) (lf 9298185929530488422446) (lf 15638012103) (lf 15638012103)) (node (lf 614443) (lf 1022418280415428628) (lf 614443) (lf 614443))) (node (node (lf 12013723795) (lf 116557158711324) (lf 990893083426488346) (lf 12013723795)) (node (lf 11879702673) (lf 1135020364117164060) (lf 11879702673) (lf 11879702673)) (node (lf 12396576851988690042896) (lf 116554273030198) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859795) (lf 140752723410980) (lf 1859795) (lf 1859795))) (node (node (lf 102815008776339) (lf 1144013270325116980) (lf 8560118009296671146032) (lf 102815008776339)) (node (lf 4228341787) (lf 7600896314765679738910) (lf 4228341787) (lf 4228341787)) (node (lf 119311441649815) (lf 1144016568390189114) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754603163894) (lf 140753059471464) (lf 140754603163894) (lf 140754603163894)))) (node (node (node (lf 1237127) (lf 3309881) (lf 7010456380421731205134) (lf 1237127)) (node (lf 125906229436579) (lf 1035953267681312868) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042086981) (lf 9298122878036193493036) (lf 55531042086981) (lf 55531042086981)) (node (lf 134705812644037) (lf 9372081023002843512934) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 81605370651179753903570950) (lf 3482023) (lf 1153040261795479572) (lf 81605370651179753903570950)) (node (lf 3020201997) (lf 1144009971319816220) (lf 3020201997) (lf 3020201997)) (node (lf 13893197963) (lf 837768494790950964) (lf 13893197963) (lf 13893197963)) (node (lf 8389500973) (lf 1022424877619511318) (lf 8389500973) (lf 8389500973))) (node (node (lf 954846693886673028) (lf 139647037456412) (lf 6789149504627947126816) (lf 954846693886673028)) (node (lf 1482805) (lf 126450683035676) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 125352379449398) (lf 5839167571) (lf 5839167571)) (node (lf 16980549845) (lf 1022425978875985968) (lf 16980549845) (lf 16980549845))) (node (node (lf 2214830093) (lf 963872583899070522) (lf 1153025970560024632) (lf 2214830093)) (node (lf 3959857181) (lf 7896134291938117009438) (lf 3959857181) (lf 3959857181)) (node (lf 12691900403601495457816) (lf 9371909871923351961676) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3514795) (lf 5903633720499123699724) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646727) (lf 3375437) (lf 990888684574605326) (lf 1646727)) (node (lf 88859811120685952419553286) (lf 138546787581959) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1630279) (lf 1026916379263418414) (lf 1630279) (lf 1630279)) (node (lf 135805324288199) (lf 1022425976460066828) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 2214731791) (lf 3219847) (lf 8560009908611962896406) (lf 2214731791)) (node (lf 26941189349391) (lf 116553870131228) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323589) (lf 963869284357554228) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735087) (lf 1022425977399590938) (lf 8523735087) (lf 8523735087))) (node (node (lf 963857191810515078) (lf 1035922481221517356) (lf 1153022670414479392) (lf 963857191810515078)) (node (lf 1098977826827436180) (lf 7600833264370896437278) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12544308436063486623764) (lf 9371864826031473524794) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17114783975) (lf 1044959920468590648) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080595983) (lf 1026932874152804428) (lf 1153035866567475262) (lf 2080595983)) (node (lf 4228341815) (lf 963857189729648670) (lf 4228341815) (lf 4228341815)) (node (lf 139103053717709) (lf 963883578008715342) (lf 139103053717709) (lf 139103053717709)) (node (lf 3260687) (lf 7969714092754625363980) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1204357) (lf 3244321) (lf 1153022669072302092) (lf 1204357)) (node (lf 855771350710796430) (lf 116556286296069) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140200551768223) (lf 7896017206044386557996) (lf 140200551768223) (lf 140200551768223)) (node (lf 17248788641) (lf 1026937271326900308) (lf 17248788641) (lf 17248788641))) (node (node (lf 11476770955) (lf 3342681) (lf 6789077440436839301140) (lf 11476770955)) (node (lf 11342766245) (lf 1134993975837704220) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 9371873826633658515502) (lf 5436416071) (lf 5436416071)) (node (lf 15638241481) (lf 1022431474152505358) (lf 15638241481) (lf 15638241481))) (node (node (lf 1204243) (lf 94567060045852) (lf 6493974574551758274586) (lf 1204243)) (node (lf 792729753094504590) (lf 112156226453532) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 100949364581849158054887438) (lf 927853678659469366) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2023669) (lf 138003474546720) (lf 2023669) (lf 2023669))) (node (node (lf 14563942553) (lf 927840488345157684) (lf 7231952430489609371686) (lf 14563942553)) (node (lf 8120639543) (lf 9371756724247253647390) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 1026922976333479994) (lf 1761367) (lf 1761367)) (node (lf 1711436586065756268) (lf 140752723689542) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 303109) (lf 3457327) (lf 990873291411587086) (lf 303109)) (node (lf 1351717) (lf 1135024762768031830) (lf 1351717) (lf 1351717)) (node (lf 1441185969377509408) (lf 7822338316140471222316) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1876195) (lf 9372081014206750490710) (lf 1876195) (lf 1876195))) (node (node (lf 112711552835723) (lf 3506533) (lf 990883187419037716) (lf 112711552835723)) (node (lf 12550774955) (lf 810743593928343580) (lf 12550774955) (lf 12550774955)) (node (lf 14564335817) (lf 1144009971320422446) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 1022435872601735188) (lf 1941675) (lf 1941675))) (node (node (lf 7748434236364146507923) (lf 9060433948) (lf 990896381961420826) (lf 7748434236364146507923)) (node (lf 1466419) (lf 1026937269984591900) (lf 1466419) (lf 1466419)) (node (lf 14027448525) (lf 1144030862041055286) (lf 14027448525) (lf 14027448525)) (node (lf 2007157) (lf 1022424878693253158) (lf 2007157) (lf 2007157))) (node (node (lf 102265185853586) (lf 116557158711350) (lf 1153025970023153712) (lf 102265185853586)) (node (lf 105015911276699) (lf 8412553054010376405022) (lf 105015911276699) (lf 105015911276699)) (node (lf 1108004270019068102) (lf 9298086866831360507980) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17249067261) (lf 7674485122781442850828) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 204807) (lf 3522881) (lf 6789122473134578204686) (lf 204807)) (node (lf 125906229502117) (lf 1135032459349426276) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713432342723) (lf 1144008871808548908) (lf 112713432342723) (lf 112713432342723)) (node (lf 9003074085041039229124) (lf 1022398488668962828) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 113810124972175) (lf 3473779) (lf 6789095455934860443670) (lf 113810124972175)) (node (lf 95119232770189) (lf 927840484519739420) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 7896125296833490157620) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941709) (lf 124809334931478) (lf 1941709) (lf 1941709))) (node (node (lf 47832447049751) (lf 963857187447488517) (lf 7010555469509138186272) (lf 47832447049751)) (node (lf 31339638464533) (lf 1035953265466703900) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 1135033558256894006) (lf 14430150867) (lf 14430150867)) (node (lf 16443416757) (lf 1044959919931719728) (lf 16443416757) (lf 16443416757))) (node (node (lf 18144022454287) (lf 1035930177937129530) (lf 7674737348549831868472) (lf 18144022454287)) (node (lf 8389091357) (lf 927828392710619166) (lf 8389091357) (lf 8389091357)) (node (lf 14564384981) (lf 1144026463994593356) (lf 14564384981) (lf 14564384981)) (node (lf 3211529) (lf 990874390789013516) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1646725) (lf 3359055) (lf 7674674275065304383502) (lf 1646725)) (node (lf 127005338427555) (lf 1144052852743716988) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821732469624815622) (lf 1144009971319881774) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108013067185963206) (lf 138003474382860) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 3288473613) (lf 3441021) (lf 1153018271696814102) (lf 3288473613)) (node (lf 34637904994319) (lf 8053506076) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306960629957) (lf 1144013269855060020) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248919761) (lf 138003474497562) (lf 17248919761) (lf 17248919761))) (node (node (lf 3825410071) (lf 1144008872278605868) (lf 1153029267484344352) (lf 3825410071)) (node (lf 31339772796951) (lf 8412490003615593103390) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510330785989) (lf 8412643141396086767674) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528440295513) (lf 1022431477373730878) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 4228112407) (lf 112158239719431) (lf 7969930296323065118788) (lf 4228112407)) (node (lf 4228309039) (lf 1035914782559649822) (lf 4228309039) (lf 4228309039)) (node (lf 6107619359) (lf 1135020364117262414) (lf 6107619359) (lf 6107619359)) (node (lf 3227925) (lf 6789140486433576091660) (lf 3227925) (lf 3227925)))))))
set_option maxRecDepth 524288 in
private def p37871 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cd61888317079502f603793210179468e2a3870ca33f050c4a6518b808e01248c591a30c9a467a999c2b5060922f646b88bca6631e643cd8317084d4cbe377866ea65b1e643cd831708451f8647287e100dd208e444822510ba208a995c53925eb4bd403752fd80de4bf41225329917623b447f532783260232141c31305054c962db821ca647225c403c8f5100d236e47e88db0e394c46112931110151ff647b87fca6434c243ef531f8242058a928c79924a149e60ca816e8fd749e43f5531d8aaa0232674ccfd0c0233a298dc38f26332434426c8ed1099309e1f183e7184d237647688dd0e394c5e3fa889b91ca226a98ac81b0fe323d43f8531391364c46472881ea5db4c449768e30a62317f43038dfea61f0ff42018d1aa61b0434929530b91064c2647b87eaa60f09bc68d5305833e4c0e08b808ca603046404652ff8bfa18046f952fd904e1f7a97dc5dd0fc701bc3f1889ca5f301bc29d92f5a5ea1f8297bc89b25eb239444252f386ae0ea2978c055064520a6472882894c72984531808ca5df043c04641c1834202320dfc1c1005a06fa976c6011bf1167619983208b2b1654392859ca5d711342238592a5d30d541a992aea5671e6495952898f2e4a221eec3dd0cea335a44ac8ed11294b9e08d808c90b7218442d52e5909e231e46b88c6984b0c9c18343dd8dc21b7461283dd1a0d4b8e3cd87a50e4e0f0a43fc90910fd4a3e31c928ea5c3043407552df855a0eca96ec0b508ae139a96dc53f0a554b662678506a5af12f4046481391ea204a96ac7e300dd215e4588856a58b177c96252d38f36106c3dd52d18cf61a8a967c6df0e19234e46986b891f71de43db47d38fa623ea966c2c50d954b2e073852ca59311ac28352c58abe170a95ec7270e76165a95cc79b058a106c1e1872f0f79228648488a0a52b1f149588d06a51b04d40de4d05826a05da67bc6dd0d9531ae2b08563007119d633a8cfa918b037c19e4675918a34242fe8cf70c02339c33a82bf184a0b146358327080e1bdc3c886c30566332c3b792b9251926be157833c918b19d415f8c250f3633ec4d7841d173617fc67b87790f6e1f041f48d068ceb231467b86751a121e6c67d85ff173610744d7c7c30f75231633a8d090ef21e6c3e187b68fab1e6c20e87bc8ceb19d43cd87d50785171e2a3852e8b83171c39685c08f671bdc3c8876f082a1eca3eac9af13560d4c1aa87d5258e4a523ead295258a33dc1aa8353135e26ac3ea80390916151c29447d58cea4af45cd92c519ee332c39c89af01ca100c46287d518d523161a992990a620c8c150848f050919d646283c90e5e1cec1a98355199619d49628cf68ceb4af45cd841918d61bdc3b783f50f2226bc4d58cfb0c02339c96392c908ee123c682863904de19d495387b2a593172410a8530a58f135c26a8038918b4b1467b88c525294b162fe8cfa918b231495e8b9aa5871e443cf884125831e443b586ef0f6523161fa89af135606e420c8213036e31ac66592a50fab1dbc37b87910f6624343ea88c52572151c2978477091e341495fc6390ce94ae6135826f257234121e4c79b07914af63028cfaa577190495cc48f0ef61a0a95bc4cf253d4ad63df87b8a567106c3dc48cf854a0a7c33048cd8c82191414147db8fb6233435c483b8d720c1446788fd107522a6370926905d20ccc14147d78fae22a2451c8fd11454ac61f58aeaa55f134c2688038a55b00d40de52ab8e7a4aa6055844f027a00e2953d29312194a963218645007121ee46b887aa54717d437487a8a54306dc0dc8038a53f1bb4931529d8f221eca946d28d0f654a6e8be90d303a6409294cc0e7058a10641905285858a0c82483c63f0dce498a420d285120d1f663ec8840a52b4a546735297886e0e3294ac60119f520f641e929391da2312948c2b906094a3e23c8674a51b4a0c182528b8d72229c46b88d2a51317cc3ab87a2a50f2284942c90911f120fe46b883ea50720fc46b890ea503010c09981548fc723543f1527f888e124a1bcc047053e08d4132436f86de1c9c1bc527d80b20a841898280a4f71ff493cc8f7103904ce09981310e7949de1a683c28187032c06186df01420b1c36552758e5e1cec2df5273a4e6457414e9166a4e70a6414d9174a4e301140cc808ca4df19ec25b9256a4db1904365526b846a098a934c2a1053e0ba2933cf17093e3c62932c4b10966141a931c79b057e1b2a930c4cf0d95497e15d831e8003004c000857108b1495e02c9256a4bb0164151808ca4b704bc0aa5259825e06640aa5257850a00dc24a5255833a08aa929c05b096e0232243c487091235ea928c79b0849493e097836702a9493692380c524971bb41745249822208aa923c0430185491635c8671119e23f4461482791ee209a920c0592481490e14f8059046a0a12920c2850042023291fc05905420a1a003c013000e0004037847b0fba21ae47a886aa47b0afc17782e90792027408980c4a4771e5c37187550f4948e6260808ca46f04b40ac523589921392919c48b007148c61a68376a45f086418b82168cbf18fc32f522d901623943fa485f8fb2217a915c25f245318fc2358666a44f1fc447a8880875b1e4437b82b50f661ae448588fd119d0eae1d68087075548961a98284a4471d1c1d28788a4432424483521f8eae1eaa90ec44b0931) (ReplayFast.packedGroup 6 0x4bd697a8536a7e7242c3e9879ea7e31b3c3a4879ea7df029407853ed857e49da9f5c09f248d4fa612982e8a7cf123c29453e58eee1eda9f1c6850cfd4f864308884a7bf1a149eec5cb0f094f6e4498902a7b3111c24853d788ae15d4271887b11214e3e2fa938ea7ab1ddc25a84c30cfd4f4e2af8592a7a30a9414053cf86c605529e6c6e30eaa1e8a9e5c7430c9d4f262f88506a78f1e149e2c8b511cd4f0e1628322a72b1b8c9ca53c1814603a29dfc7d311d14ef615483b0a77704d49dcc19302dd4ede2a48630a76b00d424953b38e861a1c3c353b1857e0f229d7c7df106e09c29d6c5f30b2d4eae0cc8154a7530b141e153a7814603c29d2c68727471b4447e53a18a7a4e7e2fa862ea73b097c1b8539b88ae48129ccc8070fa14e5e3ad865ea72b1d5432f539388124b0a9c8c5f108d6157c2ef875b0b254b2629e84cf0dca17c4964538f8dd21e8a9c6c0a301d54e2e29e9389899e14a29c3c64f26ff15d49b6c893117d4cd636a879ea65f1b8c944531fa50e1e7a95ac10f01dd4a0637485f70f45493e2fb8470a49b223c452523d826a05ba484c5c10b7e159c0b748fd88ae193a47bc10d01dd23d615a88b291db111c24a48eb8b9a1e1205ec03b0179239615483ae91c71e6c91e48e180aa4dfa454c0591151237e0cb92808187010c06148d98086493246bc63926d923563cd933491a7013c98f48d18c724cba141c0590505232e0c983a891831e6495a4001894e000245dc199249d19ce31c86728c9f18dc3274145807a0512337c6390cdd091e01f8246849300fc1244245807e091222cc04108b1116e020845a817700ec05d40b7807602da05cc03b01710596027816482c7013c0b14167809e059a0b0c04f02c1052601e814881ab013406a40d9809a036206bc04d01ad036e02680da84e70144139427580a209d2138c05104e1052e01e814a88bb010422e424b807e092a13bc05104ed051e01e814688fb014c23e447f80a611fa23dc05308f5120602984808ce318e4338488d91fa223245cc8fd11711f9648487e4916b24244604849921221223e6c8d50f99219e46a8866906b235441a482b91aa20aa3f7c8d50fdd221e46a88ca8fef23543fb487191aa221a437c8d510e11f2e47287ca90cb2394432483391ca20ca405c8e510151ffe47287fe90c32394437485190c22142449c8b5112521f645a887c9167235c469444591ae1112458c8ed11d5223e476888e915b23b445d485d90ba22ca44fc85d113d222642e888890eb217443a48459162211241bc8b1106d20b6458882c869723dc1a547c991ee1f2240ac8f710291f1e47a87c690c723d4456482f91ea20ba38ec8e30e39211e470871c8fcf237c38e47e591b21c7235cc8d10d71111643184448697211c1a5406f8fce01ba3efc7e500dd1f763ef806e8fa31f74037401b8fa2006a3e6c7cd00351f3e3e7801a8f971f2c00d47c98f92006a9c2c4570da21d3c27380af05de4e0e11f865287771e541dd479f8f1e1e7a2f7c7930bdd194631b86508ca718dc329536980b64da2290c05b0a414d9e02a9366a6ab190c9aa527980ae49e2970c05525c14e0629f9350a6971b7c9a553458dbe4d122cec2bb0b3923ee3cc88faa43f1e5c90f48cf8c7e233a93fc05b24fd341602b8d04a5471e5c95152778f3649da935c29f24d549660229258a4df0a94937525b808a496a140c05905010a1602c828485130164144449580b6125224cc05b0931124e02d84928923016c248449780b6125a90ec05b24391ee63cc87b88f771e643dd47b78f321eda3dec7990f790a1e02c828684c7011c131522580b248921e5c79b07951e9e3cb87a68193010c06440c58086031211ec64504791146321845082b301140ac4157808a055a0aac04502a903b602a80ec81e3015407846838c821a0a91bc045246d05c602b817082e7015c0b9417780ae05da0bac05702e903be02a80ee81d3015407440eb80aa03aa063c043018d032e02180ca82df015c0b7415b808a056a330c63f0cc1199631f86648d031904340467f8c8219fa130c04704c109a6023826884cb011c1324267808e099a237c04908dd11b6024846c88e701242394471809211c223ac04908e90f0e3cd83c2878b1e6c1e243c78f360f1a331c63f0cc5199e31f86668f571e5c3d547a98f2e1ea23d2c7970f491e8e3cb87a2a6d701549b5533b8dc24cea466c05911991f1e3e3801aa6ff03a4052937d814e1b2a9bdc06f028a1ff43ef5379892a190c226873ca6ef3f5c84e81cd21b54dd636182cb05921cf49b9c5650ace00e29b8c6c30d8202b4952536f806a00b426c536d8dde19c29b5c10f0a464d9a290c52126d3112c2495367814e03aa9b2c05b0b814d8e1068630a6c3422c17d91a8a6bf44cc0e49010a6bb433c0e39138a6b71bdc3778cbaa6b3157c2cc535789ae03940565355896a12ec2285353838e074c7f55351899e14b29a7d12921ea07c4833534d804a009c0de534b8a7e1c4a9a4d221116d4d1e31c86f30ee609bc338483991ae20e29a2c0430092153c2885343839a3b928c5c3ff06820e6431b86f30ee609bc8c5838d0d0a2144338886111914d060e68ffaa67f42f47fd81cd22554cf62a387128b6316c439e5339a5ca4ce299dc043008e0ccc15d82eaa6670c9c999533986820e641c65337851a3d22990d32100dd)) (q (ReplayFast.packedGroup 6 0x562456b956f158e1e8456a95470daa1e7c48088ff117a22c447e958d15a123f6aa394532b161a1434b855f159e23f4564558daa8a4b0aab7d5892ade2b5aac5d54728a655cc56986850b961d8c3c255898f8623eaac3c6410ef65162ac2c5990a02165aac1c6dd289951662af9458ab03239c3c4557f88661e22abec6df0a9e1c32abdd2870bdd4efe9df8784aaf3123ca2995730b921a0c93c82a500660a02abbc19302e955d645a88f895470fa45515573891e1dec2df5571aa8a4b02ab7c601159917de2fb921ea4c31904930556d835e439a914c75b245155ae949890d08564a72ab4c7bf0f495596201929caabb2b2c2fe8acc95830a9c19e48438f422b52196c29b01fe02dc196930910852afe9e2866e8f431f14ab395651586558c3aa8acf0eae2b249518ac508ae1b44569955d0c6e1d6455f87272a8e1e8456687930ab255a432988b715821f92ab4c921047e090c4718aa2aacb559cab18759157e0d0c3ca8755159e1d5c56492a3158a115c3688ad32aba18dcaa387a1159a156426587e5116e559432755678dba1ea2ab1c7c52ac5559634295470c6e1b4422b87e710f6138c299870caac71b743d255618d2e1c32aafc2270bca18c2aaec76515a21d8c9f28ad6aab722cc3f35559a91e4a729dbc229276d555e45e88a6aaab139caa9c87d117d554625e8474aa9b0d043f24ac186822b02aa3d5472a99553e25e846eaa931f149c75547aa8e2b5437187c525125524564554d959e1d0c569554b8f7e1e8aaa4c74515a5551e3a08ad2aa8b100c56055438326550615883b0a5b314f496c522b8dda48aaa9fc72f06e154f61a6923106e206640ab553b8e5e0f22a9cc25f0dce0ba2a9bc7872a6b22e44745533a4424a72a13c6e7284d54c6019802d02d2526aa97c1332a3554b61af8244827304e409b873caa57026c0849247018a531c0749529899e53ca00bc017001e145c06b952788f6549643a87f8aa470b0c13f831caa4300cc1049400aa3f042c102822a8a23543c3e845098a221af428445058a0a13cc3654823820a208c29a551d86a60b241e4551b832e055a434c82d10d154663368272aa2f1b9c3305515820a207c44282250a6a076c28994c6aa27064c15183aeaa2311c423686e524c1543e403882f02c209c40ed82f301d1543601d81010fa1542e07e803b009e04843ee87fd2a09542635f86c90a19541e019802f0385000600080b88dfb1bf4365550583a6051aa81c123038e051a32ac4bd0dbe1952a80c6db0d4553fe30b86150e2534763ae8666902321d440848458fbe211419643f9880e0fe41ff8d1ca9fb16945fb54fb82c2005413854f9862e1eeaa7bc71f0e5a165aa7ac41f0f7553ce3769444a9e306841d854ef826a49e2a76c4a30fc153ae35e86c905d153a637587590f5513f627684fd0d95539e14a803f009e05fc96a4587830e04842d381648af715ec2c3873ca9cb149407646558caa11baa71c13b0e79538609081468cb3196413254df853e0a02a6ec58902ad536e0a2800f016d53662db8172a9af04bc0ab54d5824607340a354d3813a0312a68c54f08dd533e05481bc84eb0e141178274a99b024406b80b929974c243f9546f828a51bc0b154c98b0a055aa63c09b021203aaa62c09f022a0312919d373293616fc0b69232a9870a9c13254c18552098aa5fc1e502fa52b409287f51016058a96bc04925ad52f62558105265552ee21180e7084952e63a787510e8633c2a5bc55b0aae386aa41c3d3290552d63af8c6b0b3152ce352929ca9631f9447354afa652193aa56c09701ad52ae2558fa4a95306641bb54a79f323d143368faaa94b043418b933111c1528e044808b076152560419494a943020c04083b2a93f156c2ab8e1ca93b064c1d8549ba6e6170aa4cc76b25824a9c46854978e5e1cec2e1549581020ec2a49c089076123b625888eca9231dac96093b3291f22c4486548d845e0912a45c2e104c5522676183611e69521e1e683e107c62aa2a42c317021a0cf262ac6cf0dae3152a41c3cf18ad52061a6947f87924fd41e2547d857e51dca2d547b8336056aa3cc2bf078d51de39383c8a8eb0d541e454738222032aa38c19102e951be3fe8808a8db02740de546b814606f2a34c1090195519e3ac834d0f4a1afc1e4546587960d540bb5463852e4b52a20c6d1288115a63f78800889b11342b454618996139aa2fc1430af102ee98580baa8bb04d40b8545b8dd61e92a2cc75f0e79515e0408156a8ab02d427354538ef6123c33f545184861d44328544f86822372a26c7590f49512e3b288dca8930aec176544785760c82a22c2bb0d95510e20d87bca883115c329543f84be0ddaa1ec7690e8250ee1cf8788a8734b1c365539d8eba4e72a1bd375079150d6320877b0e7950ce29e9431899e4f9aa17c75d0cbd50b604d8038a857063c0b75429869a0f22a13c25f0cc150961378304a8474a9c9a354218ef61a02972d2e50719507e1a683c491eb1be447a541d85960f1a915c75b2455506e3f288f8a8331f843fa5417888e1662a0ac7412669504e36482eca82306540ba540f85460a1aa06c08508dd4aae3da92ab24c5502e2ef94098abe165aa03c19d076150162308592a8070d341b95401832205ba9ffc25f0dce199a9fec6a90f3d4fee2ab8574a7f30afc1e153f7869a1cf29fac2c50851) (q (ReplayFast.packedGroup 6 0x3ea43c18f749f5f3edc7d787831ef5423606f852ca0df19043228284a08310f47ac4f638d6e17ba756c63f0c8a0aac1324d4f8da2115c9c34a7b9f2615c47d74a4b86761c4a2c1c63f0c86160c238484585f62112518c77307fe4d1c1379338924f248c493808c89eb13d4511c4b908dd287619c82b10e1d283e1c28eca93c333ec1cc8d4e8caf011432b49c79f1e3ccc3268fb0935b06640ad49a79cfa074c76049a39eee10f47af49199e3a3dd421e8f5c910f0aa413247e383060a4ca8546959e1a3c141af8eb08cfb3c8c7bd843d1ec519ee19984228cd30ccc3874657825e0274952457b8b0a51ea226c7bf0f6d0e563aa87aa86db1d74a134063896e288a006c04f001a414a030c7e30ba9017e437889c801b3aa4756805120ea014c84883950cfa003409c805f0bb2425a02fc57b0c8e017c02890752a26420c7548ead00a642441ca867d001a04e433d909b0cd2018c03087830d2a221c44e836d089a05ca2bdc05f00a241d4a8990831d523ab40299091072a19f400681390cf6426c1bc906f0af6425c3c189ad2b1e0d7c0aa90408af7014483a8ea91d5a014c84883950cfa003409c85d8801b014c848805120ea0e5433d909b0cfa017c0068ead1d521c9c3ad951306f2420c8378657212e15ec2c5908d134e410232ec6e70cbd0e56028907500a642447568ea9072a0a14019823b0cba16ec92b81728cbb014c848805120ea0e5414280330bb2425c921906f00be00343ad95132106195c84d84b70d45195e3ad8a1d0f0642344d6859106be41022ecc19529b10e560289075248641bc02990910116021c1ca90970b6e125422dc03502e50e5602890750546420c152909b010e017c3c189ad06be41041b4c12d02a9017e006805120ea014c848815d1d5a3aa43af805f0b6e16ec84b833f04760d341b48285054a0a8c47d909b21061e0c4e389e114f6299c3b7840f072a4c64960436980a6424402f805120ea16dc84b867b091e4f9484d83690546420c3c18a0f14f61804525436980a6424402890750cf6426c02f93e506d23aa4756800d0ebe16ec2db909724fa0ec4835908326061e0c84589c7080629ea1b4cea91d5a014c848800d0ebe017c2dd819124fa41aa02fc05120ea014c848805f06d2064c0ca92572106425c33d87832135017e00683570ad6002402f836902a6113482088990ffa05221b4c369001a1d7c028907500a642447568ea92b2d1136006856b00be018c0ca85dd212d0db6006856b00a6424402f80630b3e16dc2ec909686d30da40299091096a12c4044800d0ebe16642af856302e50da6044800d0ebe014c8488ead1d5204b41b4908306c628c21b4c00d00a6424425a808b011202143af8918801b1134029909106d216dc84b845b06da4104006908d088e219c3ae86570cba426a006c36d2082014c84883690b6e425c2cf805120ea15c491b89a3001a191c1bc906f06be544c84152378ae2167c004805f00c60d5c0a48805900a227c2ea436d88b6014c84883690b6e425c226805120ea48dc1b6836b0eba41bc8418867211a287484d8a23854a4b4250ec7830c9a2972433c44708e1116e029909106d216dc84b859f00a241d40458489096e12cc2589243050a426c846906f0066193400685712082546c318400d801a017c03185d508b6219c44e436980a241d4029909124de426cacd909706d2022404584b102e6423409690410ae2288c3c183b121050da6acd909700a64244028907524de426c1b481730322063c0c9904121061e0c5118571211a4264223846d09ea18c21b4c44d006a04b4820865d0eba11c48468571144628743c1864d21060da4837465d889a014483a951321061e0c51189ad0ae20d7c846906f0cba11c2acdc05321220654accc4b50bd5269e1af864d134d1136028907500a642447568ea9089a06542db84b52b2f05cc01a81390cfa1252981c191041605d40b781370b752466028907500a642447568ea912320a14019823b146316ec0b94919a12e014483a80532122015c7568ea90cf619f484d81390f0605cc48c848901191136226906b0322425c028907500a6424402b8ead1d52565c33d867d213604e40b9816f0912082c8458a31280e420c218878320f22464981559780a241d402990911d5a3aa4acb8035006604dc14285bb01161252acbc19100a241d402990911d5a3aa40b9816f0b76082c11d908b050a28c615082a320f210c4841444d80a241d402990911d5a3aa493e85bb146219f409c844d0e7916ee2dd85bd0e7949f602890752b2e08ec93e949d210549f621e843320f249f4845559785420a8c83c843d2105565640e87fd028928c684b805120ea014c84888ed211a490c937906f0cca426c3268a1d1462173452e52578112021c92b559385460a12ac8c12d031e05caac7c18f032641041af9082ab1b08d413052818eae4a02ac5c113248d55c61a982c9078555be0cb8154aabb1a0c9e8867eaa8f199c155865e95a71a843884ad18dda0bba566c19b24b52b2e089811b0a152b1608593c095471c0c3654a8780ae015410f48fd950e2b5c47e955c950f23f456587c30f76107454385ff159923f655188fd15892a8eab78ac728662b44ac48ad715464a4c4869570954755bc5638547099e14a423b958915ae50cc5688ad30ec61e8456a88d10d0e2b3c4838aa291fb) (ReplayFast.packedGroup 6 0x2012a24c3332891070615681c0909716e40b945d791b6212c1c6436b8332056c1b596368ba711b4b4d847080db174c03685d6acef12ac08387d090d30454065445d89521934062924709b60b3c22e88692df1164625e96768b0316042c8873c80bf1684b7d805f0ba95bee2d0851508f550be02781810fc10986130942f04c55be6149864d045e091a9bec10d01da57f49be56f78a3607f406d56f58e225bce35e852cade3146c29a56ef853a5bb60c687e0add71b8438856e98b42176ab45c18d2d155b9e08996aaadcb03d4048851b2c565b8e9138534adc31b2429856df822a13eca6956dd86321b2ab6dc1df2bf15b6608780eca4730abc91c56d7815602a436556d58eb6538ab69c0ab09b15a1e08a9686919f233c14256d1869e00e2b67c03704c5537e11a94dead9b133c36f86caad971b5426584e2a603064498053f78f364fdab64c34f06a24b1ab63c6df099e4e04188c3112d8b043447056c38992138ab60c6430c821cdc39585bf2d7f12cc24956bdad7a2fec5f185fb18095af6b5e8dfb0c0638cab5ec6090bfe3802b5dc7990f6e1cac36556b9832e08aab3dd627024a59eab5bc7f1100e035c0078160872b1b8c1ca56b58d7e1eaab51d6a30a0d5ace12a823cad63190c31f8470ad5f042c9c656ad82225aae04e9246ad531b7c157870925ae141ab53c0bf2d4b0b0405656a38dda491c28454e182f65382b50d2d5113a176ab4fc46d2cba112429454e38db61982407c3a7101e058209ec13d29c55a76048969ca4531b94914569d81ea02e2b4dc6e50cc15a6616f86caacab110cb2a56978a2a5952b4ac087010608aab49c4fd01895a4602084a525a91fae3f580b8ad1f12d4046568d812e58a2aebc1c9012600ec082817d03ba013c3e887dd10264c240d983cf2bad5a2e3c185dcad1312cc2928490ad0f13e4062568590420892ae3c1152b8d5a0e0e381dd04495a0633b8492acff221429d42f18b3e495a173c2e70d7e0bc2a5ac02d004e007c01994b4acfb204423f567ba45a0582b3cc5a70ba959de32d86a2aceb0814a9556738db6197ab38c02d248d5656aca8224acdf0734b2c566d897a11c2b35c4b7092959a608896678a020312b32c1a12cc7130c2f5566182220312b2fc111248d597622384b108d9596e08084df0171596604980b8acaf1de43de5655893e11ea988c17d03ba4c440b1485785620232407c857101d594e07a84df0a365332a2ec20328b95946048964f81ea035ab26c13502e5592e04d81090189586e107961aac9304b410a8170ac8f531c20c95a2ac8b0aac92956438a6a221444088650fe2116400980d6ac83129429a563f813a2362b1ec12f299153b602994ecac77007c013808cac730074012808cac6f04cc0ab5635893e145429a54dba612536ab19c2b10d4558c60f49256aa07060ca81562f813e0284365562d8cb611bab15c51b03da035aac6c29f2b1958a628b80d6ac4f07c4a5655e1807a5782b12c2092a55588e221866d08f9588610993c0a9bb04bca6e4a4b8dc2292ab0fc5f32c3b1d5c3d3561b832a5172b0cca91152e180455056178212491a29bc0430222023205dc4a501f6137c04880bb0a6d585629186caac271b6c8d156118a4e1b2a188c3110d95583e2d38162ac1b048c1af8144a627089498985d4ac1708bc41b882d048a0c9c1385609806e0992a31c03f0302013c2579462ac0f05f409281dd26220582402c805028d581601880eca993066ca645603851a08bc124560185620aa433055ff810202142f5400590de4b54002847aabfb029418880eca4f7089493d8146abf70dac1d95239823648e2afcc09701a93f160ea81cb1f8957de3ac875504c957d617482ef02260312af9c5a71dc122e645c88c2abe30ab446555ef887210bc7b455ed81464a92a5fc0f7297d57a636195e8ab9b573479383611d6d57ae07b8e9eabd30bbca6182ecabcf1614ae755c59d62061c78d55c182f604840b05337ab823e442528fa49e6b571499b8f34abcb0d84a4655e38316060c75f55e1a5aa20040a355df8212026c07455dd854e1c42aedc1d71cdd5766023804305dd574636187390c7e191439182ed05d2195cae855d781fa575604980b69ea310e421d8f50a98718fc32294c2aba7041c07c8e9ea49f493c23755d186e60992ae7c18f025a055aae6c35d06b63acaae5cf0d086e3c22ae4c6410c7e0ac4a4986a2ab8f13ec06254a9875652a41d855c5852e0a4c79255c3808200fc79555c1895a12a47c552fd845e4bf2adfc1d503963abaaded48f258156ee37587230f8a1e92adcc0fd020a39e2a6dc7fd29b556de5918687164156d60cc83b0ab67163c28084729c1f15c47078e12ab6300f40208eb8ab430754ad055af804a01c406255ad86ce4c0aad5c1992b530ab41d855a780a256960268e92ab47026c0765269a4d20a12ad0c1d71cbd567eacf8f5f051e3d22acfc29b05263ce2acec80d02c54ce607e80932671566e044808b0765565e0c88dc9841608aa6e3c19702b537166e48dc70d0e3712ac7c1810b4a544e0b193230ba953660978158a84f22742ee538783924e1a1b4c18f06d14e1e07e809303ba4ce605b87eb8fd6089298cc49f0fb94c0e31f8645110d4b4601680c4a4fb193478a525782fa058a708c053009e3b62707c63f0c8238443438e0ea46f1cac39b85c2a12f)))) (q (q (ReplayFast.packedGroup 6 0x18e43b2973aae370d3cb8d57b18eee1a02bd7c5cd0aed22ae15988b28d6b1e5445288ab11ba216c35a83baaf5b12ec236578587a22d6a87bc559099a17ba860c4cb218141a683481fd21ed5c6e15e971aaec71af436482eeadf30aecbb186ed057618fc9ff825f2df15d8e31f86e727fe5d8cbd356dd899e5b74bc257ab808e010c17357a987a20f3c55d57a380625e8abd3d3ff06da12f423657a58a7a133c28657a3806a0712a1fc75d287d54e621d842d22f540363e287c32f3254e4bab900caf3f09fca105751adfa359aa9cc7c50f864034a9c83332f3d54e63e187c516e254e4ae8c3e31a1554e63e187c51c9e1f0c3e28c1116e2088c72c81a92f4654e46b3839f226e187c8905539af461f0c3e28b711822088c80682c51cb22a0c3cd83e718ce359c37097172a720e7c17682592ea20274ae88505037a5c348b9812f09e218948ed57a38f861f141a6900d058a0f245b882c50f360f9c63394950dc25c5ca9c925505da0964a6983b10a9e02240d096eb2c661904282862aa89f1da4a2757a183da45aa806c7c30f8a4034bcccd0b2eef0f8c5b8500da01a1f0c3e28b712f0e5e5a806c7c30f8a2dc48069796a517021c040833ca01b1f0c3e2900d2eee1c2c380834d150629fc3cd856b057e4fb49ce8e5325165e6410381b9036e4a9493192af04a60dbc17794d70a0a066c31557998f8610a2945c2bf034a379c9459768aeef1f0c3e28b712eee5e5e1f38c66aeef0d34541879b057e1b849ce971705da0964ae897512d9a03047058e4f0c0630440db9796aea3394c0d28de725171b44bbb8e4ea1834a2cbba500d869a5e641e287c50f865e649f68cc1201a0ab4a4a833ca01b4fb42b5978d0f861f145b88c67064e359ca4a83ff2d565d4486081d320195e663e287c32f325e7e63383e716e1447e88f81f521d15e7636c88b2af370ab419e57998f861f14bc386e1057e2a0c53f879b0ad610a4a4a81b7040e06e495297970e1656a493181a10c5617e4957850504a60bbabcbd7870dc20afc5418a7f2e2e0bb412994d3255e498a832d0f303fa4192bcac44909b15e4ebc890eb03fa417abc8c1e903da412abc7d12103ea43aabc6c19929ad5e2e1f18b9caf13073c8905787857e50a2824c1ed20915ce6b9c8d070732358ab9cc39f2e715e1629e852caf0749540419406af030f9c5c0577f858a0f1abbec0832939140e27885030d955dee2259262aef302742855777847e097c72995578e9e115caab97758ab25dbabb9d13722e6072480d5771917a21ec9c2576f899617babb6d62f01895dae0ea81d71f9146be8d7843b22d5212642488e6aed357d404e82eeaaaf555c3295767899e4b2abb2c56b0bf15d8e22486caaec3044c065575f889211cabaec6e925b15ad6b5a83c8aeab5d54badc3e707c630a2956c03125595d66224846caeaf1064b93575595de5d4e1f08abcaea3457c30f91bc8ccb198433284b1088e1b94236574f810a5d36044822aae971d9c2e68788ae9344dc8b981c721995d068669137039a406a684d7411a120e646b2448d80b6123401c5747822a5aaa55fcabf0f0d5d1608b822aa36746cc218843322c5478688285ab23c15d0e0509246a3d302ac04e850ca3b747a4866857123b546ce8d9843522e15d061d2839f199d39362ac85ee9c7b393470485fb1c795cfe93c85c8ae7b14242868049255d174e01a85d2ae771e4c2ac88daae730e94666573787620dd2b9ac0e704355cce36f84cf270214a4b0b88670a155cc6162841907955cbe26786df2702585c286572d813a0322a60c34d2e5a04bc91894c106e55cb61a6953d04c6021c154815706e55cae3708712909f20fc4275729a32a0b5c812553f8e3e54fa9f4c2bd27d15c9e1629276ae4b037c2975723825a05c2b90c6cf0e921942b7ec7692df95c7e023807d008a01ec1d8836eae3b52a41b8571b84a608f2b8cc55529a55c5e3709715857e0ba2b89d7072a395c4613792e52e1f1a1c9a3570d85765c2e37086caae1312dc2485707805e00cc0de52e38dd60afc971531d8aa64c72a1bc79b286d582e14a960aa4f7060c93d480f82fe203aae8c6bb2ba100160298004a97b062ca5e53758f364dd29bcc05b26f15bc625596f0addf12bcb7756e989425ba29fdc74b27f559ee0f8967aa623049498855d7824a575ab41c17d2d054ce60e49338802f03ec00b553180f654c2a85c17d2a1550ae096942aadf71284b7d568b895e5a2a980c057260158360c2960cad1b03ecb46562981f658a2b15c0fb2c55588e2549622ac1f0604b0755e5851a5792afdc1992bf54e1e0be9386943b1b8450e550583065412a66c0f5299954661499518aa5b0a54a9653b38986540231dc7652765111631d84449097065442545918556164232cc2ab0cb15a9e26996a6a96b0544a5a56478212591ab24c18f2c9153760cd94dcac5b12f4b16548d851a5232af4c6bb2bd1558636d9560a9170a9ca4548d78ed6235a469c17b11a523463b588d085070a8414148bb808a22ea561c8fd15855c163e2961eac2f026cb0b5703832e535aafec10d2bf90036026800c90cf12c443355a38212568a2c1c4bb0b055c063bb87bca7ff1d749ff45f78dd217da9ecc4b127b114862598520a4ff12c493f526b808e49aab7fc0e706455b461a896d0adfb0e7c3c356f9a9e613c41754805830e) (q (ReplayFast.packedGroup 6 0x2d12c5ad7a9121a213420783450ed20e7c1c6826b2f0a62ec1e88b630e8622c4b7e8685073e1da41a2879516c618dc31d88dd316a156c5a858bb868a1da4207890d109a0e7c1c7815d317222c41b6868507a21e2c2e598bb16a2169ca4c869716d162ee373825f0ebe157cc5d953f0b8562ee2af960129521cbc2e158b987a20f3457658b7888e11ba32ec75b0cb919a63708668823b037c08e58b5a8422da2c59c6f52f3962c636a86cf164152ce47488e70fa64884a5955138302544ac52c75f0b26165c23398a4b15f103c96086010bfa18145fc8be13102302ac56ce252e1e32823d3c7590f4d0eb626583acb15745ec0eb9022a88b1e5ca2258a98a8e18bac53c42304354ece15893b2b14b054c04658a388a6166ac50c7430da21942c4fc6eb289961ae2078769068a4a742fe989f0abe177cab9986b26b5627e3b48cab30d70e7c073833330d6497ac4ec60b1c61626e1cf838eb1330aec199831cb12f11dc4685895966e18045ad5235816a1b6491a58938b8662463bd927eb11f157c2ef85c10b861c7c3bd988da4fe1662c45c5df0c5962062af9880b113039c18f58878666621636e87c52679620e3e2870eb103177cab9545589961b64a2a587f95be180457258758dee61d2c3ed0bd0396075c85894d31fa561ee35e870eb0f3592c18f587783a23feac3ac6f519391b9634d877b091219fa31ec54f0c5d0d1e31e83470fc9118e37292af08c600e2c39c36f2b9e170a231c4630a0d61c61dc93fcb0df0afc19e586d83525dd28ecc5cd23b161662ac86a69ec721049f848b9ae1e22e49d246b58f360f2439c96cc8d670d143c981af0d6a1acc7b155338dc21c3a353d8590d4e1ab4a99879eb0d709ac1c65869891a1a0aacac7452b29619e1569270b0cb0d341bb812f2a79506e31b941b27e1618e2458450b0c31054c14437b86f61e1aac0d64b05d55536aa69580b0bf064c0b9584d8db661327b1cf6307755e76264979ca74b1d149d2585d8ef6123cab994ef0b91616e1528286b0b31e3c46d88dd121623fca5946b5881a0d140d786b4b0af5b5c0e157338a7e5ccac2ac09d2cc1614e20b929cb0a35b5c0dd584f81ce4b2c3648320aab71e4431c86ef2ab515162a2808cb09b1a5c387584b8df213243ed57eb899a5faac24c0e70439611e37082eaa96752cc3cf5845ab46086ac21c68711ad4f7ea2993df2ae5610637082eca57f1bbc95f53fd91461f4c9fe8e4cb07f1c8c31f926b06e160f6b2e85c0b07721a4bb08712b07348b406b554b8dba552a8e9d1b323a5509615a832728495c8e0c79722b06f123c3bd955cb06b101cc1458338fa64cd241dc6390de609bc41d58318dba1eaa9c2d1cf08764622455c87b117a18dc36888ab270934763738d1cb05f1a5ca295551aaa211d425c870c8ce3115c338582d855a501ac15c53f0e21606e2ac839f0ec61e443a2973b0bae23a4135981b2df960a637b929caa6754cc47c53c58d0e18ec9e288d6b04f087410c80a301d96096150833cad8f5b1c9a542c78b86170439987370ace159402d82c6b047173486558218ae24772c0fc223035244aac0ed18921b2074c81c581b8d0a1a02c0cc2af0e19605e11181a72255240e29f8902ae5f14fcb9758158d2e1c42163c2c70d95604e36f97a4b023422488581e522f5603e29f980d899e142ac05c1af2ee94e669cc8162af735b5cbdc580983b23f8ac03c41b275155363b4954ca9631e541a28769296250eaa22c6eb2b765112c02c7792f5d5ff602480470ccd5ebe20f87bca8771da4a1d55958aae5eba806c1c72b291aa680683d30d515eee2a392caa89718e4a254d1d84be3474bdd943eafe7223c3a5878f0c6e4e8c22b88dd0efe15d2bf6c6850e211aa63e1900d0d520fac5ae46a98f86403435483eb162d1aa635497ec9207133c36f85292702219c481850aafdb40343e1931f87ca0fac5774903817e030407446a9a01a1f0c98f83eb2fda5fcc5b781a516060afc3cd85590dbe1d2c1cf89030bde43dc35484c716721e7c93088ff120e2dac458863b16c9240e45287d71162240cb7e93f10d0a5ff2c01d62f019119c647c88a12eea156447f888f120221ec3389460a63f40343e1874b07d65fb45ae8b29034a1b5498f9774b00312bcb5057ff8ab206ac2f757fd86da2d92bfdc1af034e2d72bfcd7c9236932ce6a983ff19655fde0e68ff8afeb115cb6157678a7a5d9abf9c3e907d62af2bf8c34d2e615fbe0d290f6ae6b1064b9a57ed87ca0fa41f58aef157a5e1c58b57eb8df222cabf4c1ab21ed5f9e02c805b0d055f9636482ea906b09c441a880cafc70e7cba557e181ce14babe4d7c923795f7e0d29786afbb170c135815d07255f6e98a82248fd7024c07e81c90fd55f66218843d22f55f5e0918144ab2b048c0c19594afab00f40208578afa70db458757d18c26218c44057cfadfa31b2be6c08125a15f2e0998158858f0b1c1618038a6db4db4329500d8f8a4032be4c43322c95f1606e811ca01b1f0c80697c507a22dc2aa9d55328c15f1e4509774af8b1f146dc48eb8e8a23aaba5c7452e955ece3a297b2af8702740e157c183565dd2bdfc02d02ad5ef6103822aaf77114c0a0857891d71d9c47557b9827a070a359c8590bde1acc46e57b78356301241ed4d92b9e0862338c1cd0af10c16182883d0ce15ed645686b8af67) (ReplayFast.packedGroup 6 0x36a43718755272a551c342808d310a15dc5259760a2ff1d8c3a2917f0aea222c449922111e255fc94e4c8999122c449c483eb1b614e2630c85e31ae236349e68da908ea4e6a644cc891b023684ac486011b654d063b79564991318a4114955f13ba277c61b8485011a17e436e9819310930de2e082090a5d2126242852e847708ec64486f70a8b56246d9423b8476541cc028db30dea36042a38545050a60146d986f51b02039c29686c931120ccc58883e7186d1516c028db30dea15146c0423bb00a36cc37a8d81047615162a3833501ce14b4b7a86c9054a622211dd8051b661bd46c080e713be277411d82170a8a12144248229011921260738227042d15162e0852f097e067c2a5808c847760146d986f51b02039c4ee89df02d608ec297854b0a8908ee0b6816b02ba60146d986f51b02039c68b876f13be277420184852682023429683370d8a1b2436092c72dea6224342826b047616ec39f8daf073e5bf44248392a68360146d986f50a8e3602446c88d1a1d0c361508239061a0a02446d4531a2115de3a285590f0a23a4451888d2eea15dc0e39340a6c71edc396872f0e3e1eec3cc869f0d2e1b6c31f8547267a53ec08694f911c24d8c333969f11da4e22a7dc52f0a5a1354b3553638db64cf42a3869f0d4218fc086821504264d8ca42808d03360b6c12a813f28714bf614692fc9067202c41994fab19f024406a58cd80a24b52c65c4bb0092015408681c0b193472c86285712385631e0cb925ab18b0d541e558bf886a475ac5ec80102915dde36f854f0e2133fe9d184572aa530a66148cff07ca5dda67fcc29263e342a614d8bf317a2bbcc0a8cdb07ce30a415f86eb09b61aa491d947d1a060694bb486d1047e555c67f58bfb17a0f8c1a098150ed21aa45ae923b0e8a2c5c5b286370ab21e4c3f38847117a1f5cbba81a528fa51041218abcb17b62fcc5e8b28b17f0f8c67298bd8d524a8ac5ac34d0f360b14bab83c92dae06f2c57c0c92e5a0b2c1e458a1805a62560408154b0f310a493b405f8942017a3e6c7cd103206cac35c53f259d6186b90932927e160fe25384ab2d95560615d83332b0160f615d833330f20bb2c0ac3bb302a5c144824003aa26000c030581b87a20f3c55e5581ab020c7ac0acc1d07760f445a355358dbe54d2c07c1212bc15ff626588b2afc31ce4c1f52cd8f364b32bd4c3d32f515bc607d96f0adef03ecb7b4017893e005aa98c0732a615ece36d9814a8831d3ca2052bf8ed64afabc2c7790f715be63a59334ad531b7cc0753a38e9e4e8aa28c6d328a15996929808d00aa14ba288c0510a214aae3cd92aaaaeb1a14343867f1cad216634388590c7522e65e88c09181622e45c6554986665be2206c559081954d62a78712a96f1b7c38696a90e2552c63ac938ea9071b8cbfe53d58d2e198a7d6c0e70a611ace9f895752e1d103620686b2983b52dc1e983d1183a0eec35488fb29060e7c3a2856b068a15645a8974b0b9a23a4a5897b31ef23eb49ea8b68a96f0f3c1e983cd183a0eec35488fb29060e7c3a2856b19fa317471894b70b9a52c431b8f791f5a390cb32836ca7ab06849ea85eaa9073074a37c6dd0f7e1e9438f844c9c4b0484a374c1d877624141e886a9079a0f3c356490587a20f4c5b846ad957a627c57746a598be627c67f43bb8ed20d142078c1d253a1ab41dd86a50e8a241436e87c523461e9434287592dfa23a4b9d98bc920b0eec2078769183a4a7437a86dd0f8a1e943ac83cd07a22b7a3cac333063d1a961dd86a50dba1f143d2875931811a96b8283bb87a60eec3a2840f0ed2307494e86f50d5a4b041a28795073e389435289050ab217f42eb83cf290609ac95d8c628d4b0d142078c1d25821da494e86ad0dea0eecc3087451c4a151c1cf86a52a6a552465885fd30361dec65555498dc21d143b482bb06660ba4b759815047e1a14b7e88ef11d222f4b9d86511c8554d620783450f2a391c65d85590c0a0aec19985d7181609acc444e259bfe4bb4702877b30350eee1e983bb2f5124161e78c5c87770f4c60e840f0ed24a7437a98612582216c48297850bfa0eec3a183d116c62da4c178b50920b0f4c1e8989490b7389470d8ca11bda17f430285471c2a2fb424797e090b354d4c5043bb881e1da460e929d0d4a1ac4c30834507751c7619996ea87771c741dd885910b62134482879f2a911c762078769183a4a743569861068a1e542f6871d0d4e2144aa4d86b315d30762078769068a2434485884d116262d4c5f839f079e0e3c1c6815d04d630742b58745079a5d2cb7e943b0d0a172c1e88aa5156263143ac86e30cbe5524c1e58c58e8a5bf4342839f2e961da455a8ab10c6e1a1ca10973b16ad30761e798bf316a30742f983d1155d3076c5a9831079e62fcc5a87570eb20f3460e58c38dba1f143d458bfb16a1bacc5f98c30e7e1d0c3a287470f561e94c6295490c36631c1e88b3eb18f4ffc1b684bd07a22cf4b4f8601165563161e88ae0b18762d437598c3121a22c4b7e8685079a62d437587c523460f44c3f58c38f8a5132c60c3d1079a2b82c5fd8b5243f1bac2f9921eb17b0f44c5dc3cd15c962d61e997a9121a22c4426840f068a1da41cf838d04d662d4c5d83d1073e2d8c5a287430c765d2cb7e8b6916a21a14a1058bbb16a62e448688b106da1a141e896fd0e8a))) (q (ReplayFast.packedGroup 6 0x1d6472585770ebe38a406186b1197a1bdc6228db50c021c8c7038d150c6e1e4464c8c6501661d74b9940b38eb21d7c71485590d6232f437b80c30f2229dc53985770c6e1cfc6f28457099622cc35c87db112222b443b8cad0aea51049d1946109c6061c257824101664caa64cd787256e069464c4d158da21b4c6f292b718c932d63518714995b156422b8578994f1c9438f85c8988b1d646b187590d6232f43af8e290aee1cfc3d983450ede18dc485973b1c951ac63ac86b11b6a0f445b646b18eb231143584c99a1823792358c7590ebe15dc3ae86b11c9638a46f284570c0a18046078e070832039c2a3852f10ce17e48f746b1858a1d6439187212d9a381c3008e4a81871d6439187210566392c3588c6516da030c05a8ca681871d6462287590d62319415a8cbd056e36d41598e4b0ebe030c3918721195a408c64c85f881871d643588c65056a32f415b8db51c960acc39187212c2e030c19b8321195b10643028c0e8d631d643588cbd06661c8439186e10ebe38a472586ab056615dc17482ed047e02bc4558ca79bca3266b668c918c02381a455c4572aa65102358c759057236d4bc381a50dc21d7c7148e4b0ab21adc35882b30f2215dc39187210bde180445388ab1c0e5b346f24c879056215263bc7250e3e5cfc2df4c5b816a40aa626cd232ece31ea622c4031ac52b3e3c786372fd624049f845778eba15dc6c083eb16c115de3ae85770ebe36041f58b3e8aef2b3c47c922111fe22c463b8d430ec615dc3ae8c450c0217f46268c55306a329a62ac73f0e4a4f7a622cacf11f2488463b8d430ec61d746224c4db06a3262622d83519592b3e567875d1b021cfc2bb8d43188a316c1f98b54959f31dc6a187631b0215dc3ae873f189a31541f58b0f159e2d5437b8411190e616262ac6ed1b021d7439082bf24c20fac598860116a93136b7c83eb16413116b7c86010bfa1e7c1f48c4d18aa50cc6224c779a8636043ae8c77058a324420c83eb153218145aa4c918e4e0f0a63bcd430eba324465a860118ed32466c08d430eba355468a8d4b11fe5be43058d212ece32426a5c5cd0e7e22c4a1d85fd1a9535566a187631b0215dc3ae873f0e4a50ccab994531a42172c34293bf2df1350e2bb8d6f1a5b1aa49f24c7798ee367a68acd95183a350a5afd775250e5be22bbc5771b021d7439f8d2d0ec63554c1a83e912162d7c55a8b551a2a4ff4bef8b0e9adf1d745b28d5587d63602696c75d1b0236846d84d1588223452643cc87253934563b298592582321ec38890a98ef30746a549dd8d5227722bbc75d0aee31dc6c08c1d07d62b0a60ac4c10d452dfe36f92cc8aef2dfc2bb875d0e4e30549d48d70982b15dc38f86a90f712dfe3ae8d810aee2dfc2bb875d1b5235c25bfc41b1b6115de60a857707ea36043ae873f07d62d7c57e92c107d224344858ab511621f4cb7e96f90d0a2c8419997768aef30543ae8727190e15dc5bf93a91b3d2dfe6c0875d0aee0f7c5aa45778ec636043ae873f30b215dc60e987112164b046aa45779b0218143ae873f0aee301c5df92c327da1b5c5bf45779b0218043ae873f0e4e15dc96092c312161b549fe81a52e6235bcbb38d7e8aef360439393a90aed32d66bf8c1d1a59321e6438c1499232efc60e8bac990f1c9c9d4875d07fa100c68a4c159b021d7465a8cad0c023264710873f0e464b0c36a86d71922305495b8c8707be2b3a710c75d080631da6d9c765278e235a6d8c3eb16c936a63ae8d8107a61c9cc0383eb161d36063ae87591ca21d7c7108d810eb21d746d48e531b6218147214db18eba1d646048db12eae32da6d8c75d0eb236a47298e510ec660d448688b10ebe388439f8db11c6e1734a1d8d589b631d643ae8d590eba1d646d48e531ca21d8cc1a890d116230245b1873f0e4a1c7ca1d83e70b9631842e18dafa7da0844bc34da98eb21d743af8e211b431c7c6cbc7ad1b1b1aa43db4d819ab230746d54d219ade30746904d719ab630746d64d17961a2f0660e8afa93bf0b44273454593be1512588c4b509292106588884117821f0ca7c4c898a9e1422588c8411782277c5888db290af130442b4b1191f6365c2ff8da093bf21049c48bc09083210406f97051b1923c61d287470f0d037e6d0884111e235c406f8db30f824e3c4eec71f0f6d037e06f85fd1b2d23c66d780df1b2e155c2b5884113ba277c2e6874511e236842ba845308ae36a49ca85fb0bfa36046d987c126c523c644988f10e8a037c6cb85cd2876345a06fd5891b66037c3008da08cc31d6c33040df90825c1406f48db86821d4c46d423b864a0c1a06fc23b1b02037c420cdb10aef0fac58840dfa702037c29e84cf13be17d442087c5044e52da11dc5451b1a35c468b823b0ede100c94e890b0fa65be46d887c51a2e100c6c08d711b1a08ec2a38c890aed21063e293a08aef151c420862f0aee18c2420c7c51b5e36c43b1929d10825be22bbc5e513ba185430b95891b6615dc6b886df1b4218046c084cf23464cf49c08529055e4c322bbd5891b66185c30a86191b5e177c2f185e50b96136caa38bc1047636842bb8d8d0ab2136cac48db30ec61d146d886d50c021e7c6c088ff2d3e22c48bf878508ae1a14b098da8aa8f5624a7ccdb3271318146d045779b1a15645888daf0ec635c44ee89df0c023604b4f917f08ae) (q (ReplayFast.packedGroup 6 0xb1420c96ff04d636ca1c4c37b0aee02cc34387b10ec618dc3ac873f0f0a36cc47488e72e764884960838918f90dee377857701661a1c3d887630c6e1d6439f87250e3e172c2df84770cde230c94988c72e762434477888d2ece31f43b1837b25812236b7e8d24890f15dc05986870f621cfc392871f090d037e05987b10bfa18042ac85770eb21cfc392871f191a36146cd97671aea0d2406f8687090f4e946a788b70b9622d4c4b85be86931cfc39294532ae61a142e58d4e861302cc12087b10ec615dc3938723061218049f888f9114248841a484872e6206947268b5f098e1abc94e840316fe5eec68f4487816615dc9f888ff116217f43008763111a121c6398c5518e1121e44680b30aee121c34287b10e7e4fc447f88f9114222c442687630bfa1c9438f8403073e50ec98685cb0d5e393434081a504d65e1c1c9815d0b860fa4609488d816615dc24386870f624fc447c88a10e46352c1f48c16890f02cc2bb87b127e223e445088ff1162240445e86010e7e1d743af872327465bf46378c711a965cca1a4c0b30aee1ec49f888ff116217f430087630e7e0d246408c8318aa037c34397ce869302cc2bb87b127e223fc4588901117a180424386870692037a243c7b1016615dc39f93a32dfa34349b18d0e86931c7cbf380b30aee1ec49f888ff0e7e156444797d511f22284458884d0ec61e44a0d85fd0c02076c39286850d221a4c446867f0d02100c1cf943b0692121c135827d261a172c2e883930d5e057402781631c9a170c40681a51af6275496a80e701e6085c113808c86130c241d6c3eb16190ca699496f8861309041f597571585090605987630aee34845d38d350bfa18043d885590dee076c05987630f2215dc31b875d0eb21d7c39f87250e3e60d4203890f121a244c41f88c7109a22c446e885f04820e7cb7e943b2e1e0d2434286910d26172c2e883ad0b8628f45208e3b0d0209ac1c98163101a4b54194843f01ee0c221d6c15d072609ac3408e051b5e18dcb998c631bc21b4c1d6424181661d8cc1a890d1162243c3d885770eba1d643af87231a9234c462a8d5f048238a269ac7b101661d8c3ac873f306a24344588d350b9a50ec6a84d3581661d8cc1a890d1162213448788c70eb2101c6a880b30aee1d6439f839f2dfa50ecb8786850b9638da690c7591a6a369420386010bfa348269ac0b30aee101c37b930c9a4336146cd8d1b0dee1ec405987630aee4a74487890d118e22c4b878c5501bd328691087b297d343043d94ac98dee614a42dcd2129311ec605987630aee1d7c42d87b107d62b245d3cf6330691ec642d87b10ebe2e9c1f58a92974f2e9c42d875f0c1a4d225d3c7b1174e02cc3b185770ebe1cfc392871f194231dc5f4868729324b04690c477121a16fc45893dc97d338643028be898ef1c9438f97e72ae6123ca2985e30bca1a0c63b82a5003e58ec98e80e10a5d32866508be70bfa2f92650c6050c1638323d8c0b30aee1d7c6508ded08061ec41fa854701ce1d8c965852f08ee34841358d351a721a1c468956b278934d62478d350bfa34da6f6c85b07a632842bb885b0d9e02cc3b1875f0e7e5d5c6c585fd1b1252cc9618c55108134f61cf8af69943216c3af83d324c21804bab8d8a90b71d643af8ded0ebe1d6470a8bed19420bcc05985770a2634f41dd839f1b1e0b1420c885b2dfe09ac9e24e158eb21d7c3028e1a99431d7c3ac8ca11bdb37b43008e1a994302cc3b1875f0eb23284c1a890d1162243c70d88c70ebe1d642bb80b30ec617f470a8c55315a34f29b1c75d0ebe1c8c39095292e652e9e3af840908062e9a9a4c3eb16554c363b192879ec64a72930d7571af1493634982952e4147be6d283bb1aa145fe1dd8d5e8187153c36f875d0ebe1c8c39084cf267a5b34b99852905ba030a860d2a72e1d39469a493a49c6f1c9438f8e471c625f743404e29918e22f4b8793a51a4938866c283bb1a61384e1dd8d249bb7327465594331975374e2048403151536c624585289b530eec5804da187762eca6c1c3d11601360622b86d10dc21c8c390970d06660aec26394eb05da08fc0579555288135fe37097870e421c8cb6b85770e7e1c7cb8b93e9047e12349f186509ae30fac58d4d6f91fe4fc26aac3d31625322e0df94d3057e0bb263dcc7b081e322a4efc87b0992277cc594d438d6e277a65cc11329a5313622b86cf28c207440ec9775249a32b2059c57701663d8c6b78d551a8631342fe8d990c02360c2a38cb90c0a2f0a65cccb91916039c2978d19091e348e20192c1108132e63d98d18989b35bc0598d550aee1b3c3ae875f0e7e1c8c6268cb90c0a2fac9f888f91142352c5f58a9d2e6619c45e74cb98c0a18045ef4c4d9ade35546268407306a1ecc960876d0c0234bc39289c51aba35c46a34c4d9ade02cc6aa875f0e4e32e463d8d3b2e6206943008b5f189a34ba65ccd6f1aaa100c30092c10bfa02cc3af87271972384c6548df72e625d9c0d28b5f1a4532e639297571322326c65c8d718a8e55cc24794530bca178cb92869d2cc935be5ac83eb016535560598c4507d62dba6a5c6e12f0e498c0d284c71c99350e1e980b29a47376c2fe8dd29a431b2429383229a2b0ae4bf54c99a51605d2481c9032e6502ce3ac80b31cb2311638f86b18f861eda120d2b72e65030e43396a88167) (ReplayFast.packedGroup 6 0x240443d84cb09ce5b2c08088bd0ca623e4450878f0c6e11142f7941b012604ac11987cf0f9620b4442824505a214e2338c6cf0f1e1a4c34886850c6e156422b96f906122d7c48088ff0ce222f443d888f28825fccb659461195a15d4bea812b0202024c0c388b5028a290c40094530fde285405b82d18a320b44bce48d18d261a1c34883571bc629bc5358e27116b115c2ac86cf2df22d7c48088ff0ce222f443d888f2fe65b2ca308cad0aea04ac080818726f517462bb80b30d0e037c72488b5111a1514116868501be02cc2bb85d128a60c2471945d1916a08b4446854501be174470048b9983a34ca45ac0df0ebe3872446c68501be1d7c45a888d1c3922d636f857701661a1c34280df0eba1d7c38f88b51c4e19fc433854f0e2222e46f784cf10fd22e636f86850aee02cc34380df0ebe22d4713854f0e2208b49f889010bf6385c28f860317dd22d634280df111b1aa4abe487f95961c8c39086cb0a1658bc16e92468a3f037c3af8a290e3e1a1434082a12fce19fc2bb822d0d9e1e3c31b9453091237bc2668879011a0cdc19d851e90f31c9438f85e502d6170a42dc4cd10b63644c0a8d3e90b75e1cb98851f98a223d4651422d81be1d6405985770d0e395c342875f1c5a1aa4abe8de70e3e08b438686bd0d02223438a851f0a5a382c3ae957510ce216a28fc10d062a6092116c57701be1d64059854f1bce1b442a38e0b0a661d743af871f2aea219c34286871cae38b431b822d2fea21dc28f887919820ad4c2548798aee1d7c06f87591c5a153c6f386d10a8e382c29997f510f222c444784570e3e1a0453f8a8301661cfc392827d263a359c1cf887f0aea5d2c8ee85cb1c7e064c2e1487f8ebe037c3ac8e2d0ab2393a28fc4571f2908b606f8759016615dc2a78de70a8e382c3af8e2d0da214cc38f86850d0e395c3408a7f1506319c37086690e1e0a8498e97f502f21d6406f8cc10df2132438f80b30aee1a143438e570d0255d423b875f1c5a29f454086930d220d5c43c8877115a21fca20851f01a21f7c4168245045a0a02446c6e10d521c3242dc5770d0a115c26d80df0eb217445b887150e1a1b84633976118b51ec610296ae8ba315dc36793f1120221ecbfa853308ae037c3ac86a909b61d743af87250bf24814baf847308ea4d54314454581be17443af8dcd016615146bb8c1d1a4d17462a2875f0ba21ec41e98d688f634f9406f86a88ba3151405987590ebe372c6ba8c1d1a49151606f87590ebe1c7c2a28de71b1a372a2a2c0df0a8a1d7c6e685770e464fc41f488f9188e22846a58dde8a8b151406f89dc8a8b1d7c6e185770ebe1c943919701083a2f241f493f1187e23e437092632f0e228426381a50bde156c3018dc130ba36ea243ce512581105e8bf8840871311dc34388d086f7240447f88c71162610c1c0863a81bf121c3d680df0852105c306860501661d641bd8dff111a4fb42a2437b81660dec3b184870ba260d448587d3121a22c420b860b0c0a037c3d8875d0eb21d7c62a8e312df2240c6e7437b890e174420b8605016615dc1c4837a890f02cc20b860d0c16181406f85770eb21cfc2438d511bfe38c463b885b1c8d174620b860d0c16181406f80b30aee1cfc392871f18ea325c652957910b632ba243c4170c0a1834243854501be105c302860b0c1a02cc3d8873f0ec6121c45c840912261bbc35785770d9e22d422b96f9120252cc45e887b28824e8c27384e3007e1a443498101147a31dc51685d11a8128f65228d4d0ba34cac2e8943a92274a7448587d32df20fa462148b9890e105c306860526c615161f48c4a890f105c30686050e461c842a284870dde22e4a9483eb165d22e630686050f6215dc45c8d811b7922e63d8860b0c0a037c2bb8d81116b373c63b8dd88a8b02cc20b860d0c16181406f873f111a151c19986e10e221a1445a83bb1b2631dc1a48544916b0f4c689488d9a560eec6be4487816615dc3b193ed07ea4a1a20bc0df0eb2105c60183eb152d0c262e68308882f037c3d887ad016615dc3ae87590ebe1c9438f86010bfa105c17986f70852121c1dd8415261a2f845fc8bc52af24fb4b9988b8890f1bdc5d984072619105e05987b10bfa180406f85770eb2121c5d98ba517522e149f88c7712022ebc45e9363082d121e05985fd0c02037c2bb87590e7e121c5f08bf9171a31dc605885b8d0e0d22243c4030aee02cc1dd87b10c02037c3d6872727e24c3447c86af114239340d2848728fe2eda243c5770f6202cc9f888f911424c343578e4d034a1cfc3b194b30d9e4b0c2fe80df0f5a1c9c243947f1775121e06f80b30ec61eb43938c5528fe151220bd3a517450e263b18f6315910dee06f80b30ec615dc3ac873f0e4a1c7c6018e470c16105c564868710b638c2120d70f1c8d037e12083d301bd0c2622b96f927b64fea120c7590166037c1dd8d8281bf1d64120830901be3694bab8cb08693100cade96fc81bf0c2412087590c0217f406f837b06925d5c6ed8c928693090418480df0c021d641a4975719390d261c487b106f6090418480df0ab215dc3ac83492eae32ea1c4c2410612037c2fe875907110dee120830901be17f43ac837b07135d5c655437b8c021ec42ac80b30aee1d641c4848706f50e2637787631a62100c1cf929d291e18ea1bdc57701661a1c39f837b0712))))) (q (q (q (ReplayFast.packedGroup 6 0x1c425f1c0470d861aec1768259022a023227cc4f908dd2f4e32086430b6e12525d7cf250c9a3cfa5d3c58914852e8e0c8822a96bf1cdc31f86430e464b7cacd81a1033216642cb8acf8be211ba564ce270d0e38aa540d27d1e0929f6072852c94df3e5c7c484df1ced29ae084808c948b0a9446640c38c82190c0614a4389765ac2520c12d26e128f67a895ca945b0a9c1314a2b8d821cdc31f86bb0c861c8c25c84bb0a1a165c2394a27801e541250ac51301dd27a609a95ec93bb16dc29449d99ed23d4c21e8f1093af130433949d18abe177c3ab93ac937b2dbc5b2868716d5261635f870e92b7045cbcd4913897e4bba481d1cf23f610d48c448f387de0fcc49348ef897a5a7a46bc71f0e4a217a468d0950a3a4832462c8d113d21f0c46248d180aa016c2e389d10c022762462c05500b6171c4e88059118a1eec47d884113ae26f423c91ab0c1209bc4ad841f1309232602d8055099e4b6a462c7772fcd22d696588c4912b12d425f8528911b011cb22487f896a17642db8035092121e615a8c2490bf015c02d85c890b70d0435348518dda4b6241cc47310ce14f4bd296170a5d20b606280cb0dc258ba3ecc51b29991f3e02d968e8f9b1be41a283f70eea09bc2a088c90fb2214494b92908f970844a7747c786821d4c1cc85d68ee30eac8eb47678dd60afca3b87aa8ebf03a49e0941c8ebb4b0495388d68eb312cc24a45418ee21502357c90d306919fe26b80e50a6119ce320863f0d4519c61b2859a8ca7328447c464f8162537c14082a306e1174615582628b9f0d4c16483ca8b5f0a8ca54457781620ddc1b982a9280d151615a832710751506378928e8a3f0564a6c947489cb5e1c1a6943f273a48acbc644cd813a00e2222c2190146087221fc905162e0fac6dc43b98162011c022837486ff1504846436b816201f4023804500f65cda1a5cba5183a2eda194cbbb183a2ea216cc0b106e20dac1bb42d1857e492a119d083221207948bb41af977a30745d541ad80a24bf206fcd790bf63622058cc4501621d7c06f8b470eb20fac71640c3896e124a059c6e1289102c616c878f05a2030c05880df016615dc1ab873f0e4a1c7c9f8890111fe23e445e88c7116222849d1972111d62f4c2a28ddf1bae378c2ac87650c76512c3c2924d0466172c2df84770cde19cc35786f306fa09c42f78831035e06b41a542d98eb2037c059873f0aee02c41688de7274622f44779750859b08dc16642d18162037c2bb87590e7e0b6472786cf0652037c16886c90dbe114c2a786a910fe1c4a1a3c6cf065352bc9f842d986520b6406180df0e461c8435496c686531d6416880c301be15dc159860318221b3c5678b8f058a0f4c5e342d98162037c05985770eb2382c9f8890111fe22f4458972111d608fc6fd82d90ed234ca16cc0b30ebe1cfc392871f0f0a1e1c2e5839730e50b4636f80c301be15dc39387230e425b3416c82d11c022f8c9f888f911420ca472684c70d950ca60d281af0792361a168c57705b2037c06187230e425b3439382d1180a4fc426688f9114239340d283c9178e5fa4b0c42d185b2037c39382d10792180c5ae83df1b4d0b462bb82d90d9e1cfc06f80b10186153c36f93f1120223fc45e88b12e42193c301823f08a62944194812f06de0e5c1684329a69a5c1c0de92af2ef10b4605880df01661cfc168878685b31d6406f80c318221c8c39096cd1c1608b63018e4e82570b74ac540c381be1d640618d6707d6030c06f8b0281bb0ca49d140c38166307405880df0aee1d6439382d911de23a447988bd11461f4c42f93a302560d1c06e86a91c9e08b40618cc11c160ffc1cf9535064a10fc5b881cb21ed0d1e9f88db885b302cc058873f2df90b463b48d52845b5d9cb9897ef1c1504ae9f88de681bb4fc42bb40b181be1d7c39f83570aee02cc11685d1111a23442a286711452132c38f86850cfe5f9c34086cf0f1e18dc9f88901117a02c42fd8e170912180c5f780dd015e147c43c812b05a2328c68a88f51b2231440db8d7e85a309f498e808d04525f12095c75f01be1cfc1ab8577016608b42e8888d11a2151433880b10c6e1e3c36793f11202180c5f7872710b503762e8888d0e7e1d7c2bb80b301be08b4468854509961b3c9f8890110f6139429983570ce202c438f86850cfe17ec70b848905a2193451497e70d021e3c31b875d0a3e21e4b758c5124d623d4651827d1a7e0ec4046851b073e037483640b18aee0b44326888d0e7e1d7c05980df045a1744468854527e223e4450890110720d5c33884cb0d0a1b3c3c787271bde514c70b8767293e17fca0d85ef17de0694058812b07723642095d7872e62314465182b5064e0b62058c5d1111a1cfc3af85770166037c11688d10a8a132c9f888f911420d5c338868528a6385ca4f85ef0f1e1d9ca0d812b0bfe0b4422a88ff116222545158a270e3e19fc23b86930d22024c1bf85cf1a7e0d141a387cd0f8e02c43e8437f81be1d7c05987670e7e16bc3c4837f1a7d0b462e8822d111a1cfc3af85770166037c468854527e20d5c33888ff11620b44a1d8d3e85a315dc11686cf0ba2223439f875f0166037c468854527e2240443d84cb09ce5b2c08088ff109a0d5c3388a2b144e1c7c342867f08ee1a0413586930d221e0c3bf82d10e36527c0308181072234fa168c6cf27e2) (ReplayFast.packedGroup 6 0x349e08181071a4d36f63138f928657209419588531ab63cac032829108723c546de8e9b01ea39d46e0958b005a370c1d3835706be55bc75c4dc3870a0e0476b8f7d0322082c0b74dbd904a356c7958dbd1b830b3c1ad948c9b7b10e478a8dbd08563df26dec6bb041a0c5ca4288f7055e468c30f8f8e86570cac6adcd5b1b1b10dc7aa4d5b8c7e1914a458e7508720404693cf151f26189c7c5432b874a3caca4682cf06563d546678f8b020239d468a80fb1d35345604d958a999f1c2c7c94cbb992e0b3c0eb80b698db024432086432c56593c7c585130a3a5afc7c44c2f85220e141384b8f880631b24ecc6410c8a0bcc18182891e7d273e07b81031d291e566c681dd03be3a221d4c795139e2e3c1d489d907ee336c1f28db8971f1e541fa86c30e720f0a1d4c9cf0f2a0ffc1d4879507ea32ec5c743a98f2a0fd436186410752490c18e8333192d0ea61d487390e460dc256bc40107ee2f1a4ecd5bb15ae273c3ca83f507521b0c39c863f0c8a0f0c6d68c3d07fe323c617826713b2336a617c6c30e721c8cbf08371192e0c724e7cd151ace333c4e78c7f06660fa46174d15999e34543838723199e56ec617879507ea1b0c6dd89cf18fe0c8c58196171d0602d49c78d269a2b34543ca83a908563dda68ac6411ac218fc6e08d5a999f19046b0863f1ab61e541d48ccf1b823ddc2188f5e999f1e541fa86c31af20c7463f89cf939a273c3ca83f50d861ce41fc84050796347c5da4c93841a08aa3cacc930f2a1aec39187a51b7a359a649cc930f2a18fc1d487390c8a1c8c6678d672b7617441b88d14999f1a1431f8d5b30c208fc3838cce992719043ca8d610c7e356c6498dc18d0e3592649c7951b82359cadd83a91eee1ce43918d15086e324c1b84dc18f2a36f61f58b02999f0ea436187390d761c8c1748371185e0fbc6674dbb8c8219146d9c2a1050929c653880591b65283e5078f0c9b671b0c20c92f114e31ce45384daf82165ae26c6cecb03e23a3a6c1c6bb0e1d360602286450c86028c09780389aff5fecbdb8aa09af319043228d5f854a0a12520c7390c7e191439183b906e20dcca458a408f2b1e5468a43d987b20fc41eb8db887b32dc41ec8b169a2b3454add97549a2b4c7cbcc4c0d87ca2bba536cecf1dc219b476c49979dd63b1c1c28eee8f2b1c8c1d4873906e218fc322879500ea098cadd8d148f2b1ce43ca86c3132e0f24536879d087d29b639c86c30f2a265c1e486410e460ea41b8924315ae323c6dc95bb192e28f418f831d041a10924cbc99714da2b5ec0d95bb120929b61d4873907721b0c5368c8f0786347c2144a6d87521ce41dc872306e604bc95280a30c820dc492186c3063e0c8c64b83312b7636e45b88419182250acb5c82231aa6283e5078f06932f0ea439c872306e6195c1f583e915ae02cc55e47958c8219141798289132e108c79e83a90f2a3da24cbc6c30e72265c1e44795873e1e524ecc39904863c9a4cbc6410c8a0bcc14483a9132e3cec79e8429040e10e4783499793b20bcc1d48641132e09bc5368d1f085230345b58f6904460e147888ed303225d124ecc2f3075219046af899704de29b46bc8d1f085227647a98ac505f63a5a6bcc6c30e720f226afc6410c8a0bcc1448f39075210dc79d4d539e1a0754aed86571d6d324e64b8f5e8f2b39546b2826f197d0ea61d4879529465ac23cac3ab2b920ea402487370c7e190ca4a879519260ec4044807308de17c4c524d4d8c7e1aec321872325124e3c2394d4b96de34fe5819815162d34ce6998f169a7334e425784ad1f4134e6a558faa9a6f128c2508faa89eb18fc32184f49a6b3e943368f429a673c1c3368f2097c72f8c7db4d2b895212bc7c64d259e56580c79f4bef8c821914ac94ac99f12193479643a99a4a0ea4ae487370d761c8c69586a9159216642c981990c362fba695cd250752572439b86bb0e461c3cad481990b3229ec564c63f0c822b247114d25ab921e525f7d5a90e211e560d086bb2b521e543874be39e9a19b47cf43a9ab921aec7db83a9034256a43cac6210e210ea63ca9493075129c668f97308f2b57241568f5f08762fbc79043a9ab923e447d58d2514e2190432282852b923d243ca83a9033a06647908ec303aa15c45a343a997c60ea23cac6c30c8201543ca899697c71aec36195d9011a0cecb758be305d129c653887370d861ce435d87230b3206641d48367087e3454177865707913496ada8d249a2b34545414d25ab92191431f82631f563e4439b87230b323492538c7390c7e191439195bb04c652a24cbc9cf14e209bc4cb4d258e721c8c1bb94891d8615c46794a8195023c8268fc1b71a3d3486097946a9a3f06e49524d1587d6255a686c31f08512e3e63f8401171d32ee36187390c8a190c4ca8c7f132e0fdc64792a1079532be2618ca0987f30fc652c1d303923aba651c6bb0e1e1c4c33e89d78562275a650c2af0ce5325e31f86451459324e31f864301160ab4bbb846e98e718fc32082b118e531deac2846e98e712f43514a7b94f63b12637ce811dc24e1c780497fa67625fa62dce651e120b4c7824c55907e21e2628cec71d1607947724c479dd23bb41698e62988b3c141ad8f0c988710e47bb87071ef530fe9a18eb0984b0a844664c1780fa01e419e4c138d5238b2602c4530b312fbe35d870f0c4e)) (q (ReplayFast.packedGroup 6 0x276603d820f02dd272618b96208033333c00c4909999e3d52417cdbd003300647aa882f119710ec78a482f9f1e1a4630f8f928c6b04442c3c19d2f79033e0859254803300644138bef1e7e13040679309007a161c74d86351cea02443488f15022e20bc46580b7059e3e3c64b895b1e560bcc146864b03b6082c30c98cf1dae3e34a1787f4919706740e697bd1de920be3488f1517de1aec7c7861f13921c32348c5871d3618d473a80910032209c5f78f3f098201440679309007a060c65d81d31e560a343f0881f044a07ac7be81db0d22077c76b93bb1de918d6322863f29163cac1568bef1e7e006441387fd02821ce4391837706c25794167958b013a3bd409181cf028a05ec4658ed68b0f00644138bef1e7e13043fe8055105e3cac2c38f15030618d4021809b254a047c1b081d5028918d65f78f3f0032209c260882f019e161c78a81830ffa4c2436086bb1cea142c0e98635059e56ec05b800f1f1e5d940a346359e560a3408682ad067a52141798f7d0c6a0e2c4ec8ed6905f01541568019261218fc32280472606098ca458357059e39d40ec94db2baa05ec77a89e91dad161e08682ad0032209c5f78f3f0982033c795822f051a161c19e94851efa192c01e82050412038c77a8ed7024605ec1c585108c970674ba245879e7e3cac146822f033a0ab416792f3048913067c5863f0c8a041c07d81011eaa3a6c73a948b1a2a3cac16795e4819f126c4ee401997de202401e8f3f00a2242476b817b105e277c3ee80190c963e2a00cc0191e7e242476b817b105e00f4028880913be1f7407981210b0e0bcc079880910da12fc25984c11f1a3e247c8960f0b4e19b40ed80cf0902285474d40199e7e242476b817b105e00f4028880913be1f74079864b00323e2a325c107020a3d54c168f148033202448489df1dae3cfc418886d0b0e12fc25984c11f1a3e247c885a72a3219b400c847e8b0f3cfc4848ed702f620bc01e80511012277c3ee81210e561ce439886410e4630ac7c6923726f23e242c3960f0716076c7be86911eaa040c3254c2b9e7e242476b817b105e00f4028880913be1f74369812102f6234c0b2838b1efa1a447aa81030c463c524efced70c82190c24d89dd13ae3e442518f8909261254292859f1d3607f446949dd8c7e19046154909921227647aa490993be3df40c98f3f00a200f436186410c860c941478c87063e08540ba816f005a332c484808501c2042c08784931e2a3e2c7c48183263124260c989df1efa1b0c1928c87063e08540ba816f005a332c79f828f00a200f431f864112123c540c18c949213064c4ef8f7d0d860c94643831f042a05bc01680eb02ea332c79f828f00a200f439589dd1f1a24240c385250fba12ac7c549dd8d82188c4ee4ccb8e5603cc083810301d63e2c78a85250c462422643c9df1efa321c07980ff020603e473a8f151d36026c10580e8990f3cfc147977d13be3df479f8051007a18fc3208c87192b1f7424d8d2b2c663e42643c1930306372478a4c2bac664cda4efc3f50d7627644ef89c90e21277e7c98f3f13b23d541478051007a1c147c88d2b18561f7408189de9857060c4efc6271e2927660c995a893933df43958f931e7e1b0439b86c30c7e190438296330e0e3e2c25b84c31eaa0c747c485290b7e3e3417c85a10a2a3252417c28f05263d546178f908da7167c32086430b4a16ac7c68b111f111a460ed81fd1d36043418b96211dea0774325d2551e290df602882930fb909c675c8dbb1e7e1ce43208723072e09c4429826f1e560dd41af8ae8865709c408b832b070a3b5c0c8864b04550cae1be8c2f1f223e4c3c1832a8c97082c1048f7d13b23a6a1becf9306fa192c79583970e7218fc3918d57067230ac12183711995192e1be8c2f0d223e44795822f022e09c41798291067a0b3c36983570c3e272439b86410e4635744e2866d011a3e2425a864b0b26056a369c3a7190e0912325cf2b072e1ce4391864a8d233cac1cb87390e46065c325ceb906ea0d7c665437d8522014431f86452916530c73a8357074e21547c9803b0e0e1c2c7c5933702024b52138cf9304e206240c68f15065718947c642718e0e3e44195837d0c960a44028863f0c8a18d464b948b29860b3cadd8e7506ae00ec3ee87d125aa4c24417885504e209dc1d380110d0e02dc1f58d588c6b014479595c3045e4eba1bec64b06fa011414880510d821b0c31f8645070a0e0476b8f7d00ae04b4a1592a51b86076c10a8211015a3c5474d8ef52916062431a95f92b865062325cf930e0e1c2c99b463581ee03f474d8e75042a0c5c04d80f301d10e1e3438f9086fb356c78a839710a61a441c28ed7070e0df475c8f2b06be08bc0c295b1052209ac0288e5b0c6a0cac1cf8f931b9e1f743f087d100de4bf44138885105e227c69282730e0e1b4c7c8866d0c963e246eb84b3096a3e2c7c685dd297a5a8429d85570d52277c3f34dd78c82190c24a8bd30b3e5a847c64dcf9a561c1c7c84d2b893634ac2518dc197a63e226adc39710a61a441c08f7d070a3b5c08b959690a71ce4391837329851a4675c81852b620a4413580511e5608bc1af8271106220bc41388531a4a0e9c1958c2f0fa21a447c84c2f8e0e3e4a195c29101e6356c795822f1a4e3d5421c832b1e2a20bc61782711dae0e040c88dc91ef9) (q (ReplayFast.packedGroup 6 0x37d403686871f6131de39b872b0b7e32ec7cb8f9918ee489cb784cbb9f4607dcb4687f911125bc47d44c95801213e431f8643192a32ec25d846f09b63bf40fb8f9b1f4603ecb4687f9111258d265dc7230e6e18fc321859708e6136c7d48efd03ee3e6c7d196f1244e5a3264ac61f1e06073c7624c7781f652b4b1381db2e463b7a636c4f914131904289927f003113e631f8643097213e20b3c0cd00121b043208167141231b404e96870a5a49fc00c872b18da133439b864100121b04066809d2d0e14b493f85c91196012463b8c879f3616ac76f4c778d820334296872b14163b047d18edf03fa234c5eb880d040e347c3fb87bd1f0235ecb7b8411075131b600486c10e6e18fc35d86430e4631b451596b108de165c311850c98db033400486c10c8213d4296927f003200242c1864124fe1cdc39585bf142a30ac61743478e920d1a617c0090c3e35341f58df8985730ac2d085a51db130ae7cc85ab1db928560c8945c9413059c0048eb11e3a232c0ec8e64919718fc321809d0a025034b3344cd80ae04d426646d389ea3c72344c7370c7e190c39184bd18ee59b20b3c009025e09b42c78f1d02ce0a563138fb282cf1b04097826d0b1e0334320852d24fe00640b3426dad6202240ab4167974e1cdc395864124fe16fc09780490c7e1aec32286431f523e6c2d08df514164a948f4846f011612f47d8866d050a3d1a00cc51b0a3a3e5a004c0091f1d0056a6580b6801712d45e940098016002475c86410c861a2477a963d1f1a005424d84ab09423e2c7c485470925005600a88cb1f1500560048eb90d123bd4b1e8f8d074e3a6c09782950a663e4c00c801502ce3b5c02b95cf0cae15ac73a85d5262e31b20b3c0091d720e9c74d851b002a14cc360852d1f1a04bc00c80f704421cac39b863f0c82190c0ae85c309322f5c5048df3141637d47c4821d02ce195cb7483f50baa39d435484872dc9059e02686410c8a225c44e87f1100e4b540b381630516003c14280d504da3cfa344c29500123ae450a8f8d0da6573c2f886891197186c7c9468980ae002475c8045025a4a9404795cf0ad6078c7c580190d1204142ea889711361fc440f962b044a3a6c0e488ca8da73b5c3698f930c363e2c08281cb262129f626d853a852b002414a8eb8942b185c7c949dd8e561cdc02b805b0b89215602a942c908b518ca13482f825a4a923acc63f0c8256da348d7bf248d13061db838b15e10e9e02a8d80870f1c1433e432b8c82190c3ac429582fa062c76b95e71f1909c698495d48033002475c80450d821904321859f0da6168476b8f8900ae5c8c24c8a7d254900560048eb9008a07a40f68ed71d36015c4f4400980323dac0048d8c80171a4478a400980323dac0c286410c8a00241958db31e7d0026005800903aa3c52005c0191ed6050414c82951eaa214c795400980163e2c00c8f6b030a002476b812113ba051440080151056130200ac121009e3e2c00c8f6b030a00f432086430ff6200440392d509364cdc24f8f89092a167c0b283851af23cfa004c00b1f1600647b58185028200f439c86410e46015c344882f10aa200450a80091d3601343ee8827108a3cac1ba835f2c1a051477a811f002a091412484cd1cea0b4c7aa8ae904e20e9c6178386899b19143218043099921160058f8b142a00f434480191ed606140048e9b009a1f74984882f1002015c0a0863f0d761914321804710a621141ab8145023e003c09180391dea027473a80b7059e27662e88710908b00640a088531eaa01347b58185007a18fc322837904ce3cfc1678844801320bc400805700323dac0c280091e56011c4f48ef502460d740a24009905e20044ec8f5500163e2c50a868900ae00647b58185007a0d7cb0681451dea002400a89e90fba010c4138e7505a609124ecc05700323dac0c2814110a63cac1af960d028a3bd408f89d913d1285600c8f6b030a03cc08380fb020204147aa8e9b1cea3c54195809b04123cfc18a80e8905f002c7c5882b105e130608380fb09823d5474d8f3f124b0a84484c315119920be01e800b1f161a2400c8f6b030a20bc96a48cbac9639d2417c0511e7e00647b5863f105e0de4795835f124920be0a087390c821c8c92183748d13126c255849f1b823e32005c01902821ce4391800b06ea214c7aa8f6b087a36f478a400b80323dac00588cb1e29002e00c8f6b030a002c1958dbb1e7d002e6158f2b12123bd409180191ed606144ee814510021fbc7aa800b1cea0b4c50a400b801621a427d8f8e80173d546158f2b12123bd409180191ed606144ee8145100220ac3fe882f0c820b3c125948d2a5a3cfc0058ae90d1235e47c8468980323dac0c2803d0d12349c3ee4c2b80323dac0a088531b19285604980ff016d277600c835d1ed5242600c8f6b0282242478a89dd06ae0d7c79588531d5a189c6c149dd8032050439c8723142a0dd44ee8f6b185609c456c4c2b9e5639d436186bb1eaa0bac1698aa4942b242478a89dd1cea285400c8f6b105e061401e863f0c8219146158ead04ce0de47c882cf1e7e536c02887dd15d21a245734c2b80321ce40a0872306e5285600c8f6b030a03fc07a8f551d360cac1028f3f062a2b12484c0191ed6232e21e8908905f0a7414c8f910e123d5200cc0191eaa20bc46549df853653b24eed6df1f1d) (ReplayFast.packedGroup 6 0x1b41a382750c3e3a8a2e8c1252a2509d61a3806d00123a3c13a870718e61b4c004806d1d1e1f7c13a84bd0ce63c3478482991e32041c7588185007a190c31f966d0ad612f4237805500921b0435d8645054a0aac7838f050d2a01442e88f1b0b06143404d8039023e0524400880325aa582c933838517a63b2a2e8c0511e12041c758803d0b9612ac34485d125f91f7e321863f04ea3534b3642758da629ac5638f190c7e190c13a81011cca56cc78e451187fa210213ac9091e0a2494783822f021a2b1c5d38f1b1e423c642568297007e015402486450c8609d4732809b0072047c0968ecb030214441c295ab1e1909d678380511e423c642568f05052e00fc31f86431ab61f7c41b8ad11e1a355c0578f071e420a5c360863f0d7614342c788672b9e34cc13a8eca95a33c842568f05052e3c1c028803f1ab61f7c41b80af045e1b0c156927109623c5ca8c8d5905e62b4419e4d5b974e3c6c0c681811e1a3b2c15692711ab2119cae74d598c7e190c6abc4731a9b163c78e4ac79e423c642568eb1158e39940808a6b1a9a06140c38f0d31963c6a6a6c9091e0a2494783822f00a23c8414b803f009218fc32187dd26121ff46ab8ee52cde3534a6a4d57924a3c1c08680550c8a190c05189e900723b2c08f8511071627247884d4d8ad6136c2394d2b9e223c144928f07045e047c04d81091d621b0c39c87231d960e2ca87837707861fec41283612bca05141ed8cc2958f2b1cb2549099e3a3c844848f0d053a1b4c78c84ad0c7e191432185831e36063453588532916325c2c783a71cca0b3c23988671dca040426d8f1703a2014c05e4a6b8d761c42484cf210da63c6431f864505524c0cad6826306ae3ac45358f1b030e3c744848cbb8a02592a484c03d059e12b436186bb1cca0bb408081d929b60df44848f0694d7015402486c10c7e1aec32184bb0b0606842378a6b0a19316e15892708ba318fc32282cf0ba2316a1a3c0091a5632ec1a34acf8c7e190c25e8acf2cd934ae00484f51f653496322864300aa026c6924d278a4a49fa692c0390e6e1ce41048205027d32ee25e8a0898ef12c4567886694131aec63b43478d761c32036c06d00120d1c5044ca18d761c3463bcca10e2530be7d285171f392f8e497894b077624aa3f4c17b1c490d1e004863f0c861fa206ccbe3146901b603680d9068d2b1e2808f1c868f002431f8643068e1fa625c94d0893714fc93f4347819a0024360864118ee1b04066852b0c7e00241a384bd0c821a8c06686c3055e0a947ab8f41063e0bec5634347819a1b0465d852b1f3a18fc3208c2e81b301b406680090d8218fc3208477068e1fa406c849b0a563e94617cb33185e2cc224dc7370e4612e427a96b10936188c2cb449b832e126c31f8643097211bc26d94cd03b6345608c822a948b05ecc07449b89f213d473e40d988ee036407a80f9093613e43848e6a893718fc32184bd08de0334360852b1cf2140463689350a6e0abc152849b1eb20bec7a140d98c8618fc25e846f08ee03345228d1501b2024469240d9819a11dc68a8a450c7e190c25e846f09b603643f99309017234962a7849b8c7e190c25e846f0d821b0c2958e790a0224d46368ac7093614da68ac4bd1941291625e82f3148a34547a182fb19423d6268ac63f0c8612f4a684ccb89425bb23f4c63f0c863c6425c84f509f25ac42378e6509b600ec04880f5017253343f687e903b61fc406c82f31996291478382fb0e123c22665c7ff10c215ac0268f210946332c78d8ba71d6253847658d151e1a061414e87e09a2b2fbc79084a308ee34cc240859f2aed332e251804d0e6e1c8c2e596ef0b2e3c34ad68f05052e50bca158eca868f11dc03680cd0d8214cc2958ccb00123c7423b863f0c862cc468a8685097a493c1a38b369a2b190459986bb1a6636ec3884ccb8d8211dc06685330a5601b40048d1508ee332c5218d250bbe2cb2692cb2f0e56321c2fe85ff07522a4410587bc999711dc395873719963ea268ac72b0e6e160c30f85bf0f6e2cbc59685fd0751333e2c79702999716fc2d08b2c992b1cdc31f86430e4611cc23784bb0b2d30be3438b3489370a9418f416782225ae2036c00902ce01b4772849b1e3a18fc32195b31457073c758449b9dca0744732406d82ce033400486c100da126c2c184f5199614ac68a8a2b0b1e573c6158019185d28ae00480cd0936332c64a8d150d8213d42958ccf001213d42c18d25039a39ec5158e789a4b002427a85831d7a3afc515c5171455345666585830e561cdc2df4ccf9cee073475d4ccb89ea32ee360864118ed3256004849b09ea3be40668ef70a2e3bdc360800909ea14ac2c18efb0e561cdc2df8a2b8b4230ba24dc0cd00921b0431f86bb0c82190c64a927f197601dc24d84b9097628ac9b8850d023e04b4239856b18563bf47d48edf03e2544a65dc6bb0d8218fc321846f052a1432636c0490e6e18fc3218089010e01cc040819f2d6231b42374c958d82033429886c10c7e1aec32184b108de14f4286406d819a0024360864109f201b463bc52d24fd01b60b3806c98db629439b872308ce165c0cb963b02a901b6360800909f203342958c6d0e561cdc31f8643192a2e9cad985bf1dfa31dc26d8f9b1f46002431f864308de12f4239856b03ee5a343fa889b1f5218fc32085a11be6)))) (q (q (ReplayFast.packedGroup 6 0x1b400487dd00de1ff444f968b1d7e39eca8188cb1df50a6e00480bd04da099c0368ac709ea34e431f864308e6219c26d85011cee39ec73c8e6f00a61e0c082829b2b9e397c01e92f8853739dc0298e7b0e561cdc2e28e610b4e28dcb50426d8d8618fc35d86410c8a0a2c136829d052e0a4c7938f3b24d2098a136c28b0c8219147bb8291050a3d22133c06d01fa00ec5638009017a13d469c86410c8a0a6c7d58fa51eee09b425e856b0b1e099c761843313460e947c2814b05062004c668f48897b3ddc03680fd0076002431f864308e6219c26d8f9d00a6332cb3f426d80da00240e981c91d863c042c7812f04d90a6e00480bd09ea0a6c7b78f7100da03f401d8ac71a72053c7b6805329da221425e856b0b42018225ec63f0c8629f4239449b9d7a535c77c429b887201b2133c56b12924bea0a7c63f0c8631da05ec0bd00da075c0a78e7c81c710f473740bd897a02f43828fb2817b12f40a786410c8a038c041811b050a02f2071c06d0536062c31f8643001212f425c846f09b61cdc39196b10b2e053c32086450d16355c1338285051639f47ae80e3246e23b469b8e11122e0e9c48a40e380da053c25e863f0c86002425c846f05361c8c1338e7d0c82490c4848645050a0a2c04382890d16355c0c584db0e6e5ac42cb8049025a20bc0b7808f01c602e424d88cc84cf1a2c0a780bd9cfa567c036814f1aae0a6c0c5863f0c86002425e84b908de136c39b87232d62165c02486410c8a00ec5a6923711da34dc56887dd017a4c2416780b92d3a023c0498a57254a05440978267188d295e02a8ea28d170a6c0a7863f0c8236ec52b805700b627744a28943127a29b413a85a70d16353473b4a579b76002425e84b92d6218fc321846f029e012452b8e7d1a9b36ec036829b031618fc3218009097a12e423784db0e6e1c8cb5885970c8200ec07e8b4d246e23b469b8ad10fba4c2405c969d01263a8c1d38efc969b01b407e803b03160024024882f011e02e49848fb11e8e12bc1be48cd919a4c8252bc7370c7e19141458f35314a099248bc03b0c7e02f43f082cf05a61fb493596591dd1126e31f8643097211bc3208053009a126c74e48cd895e23347524915807618fc3f080bd0fda0b3c169969d24d63a42466c63f0c86002425c846f09b601b43208d3724fe144c466429b897a0a6c3848f5b00da002421e8c731ee10a6e39b8723001212f425c96b10b2e18fc321846f09b6053c73d806d01fa295c984891500763eac14d8d37294e3d1448b837c94af02e4b4e80931d420e9c77d49179cf61b0c35d8641158e56b41778f3105ae2ada14dc4bd029e39ec48a8d371f563e64029806d01fa00ec31f8643001212e423784db0e6e1c8cb5885970092016452b8ea1021e0e9c4928efb1eb6024c14d80b91a9a1fb41b489173149295e07e803b0c821914b4e87ed050a245e14582a3158e53b248ac63f0c86002425c846f09b601b4320927f1a4e144c75088cd83da533225ec4bd00d91d663ac8b24908b399cad68e6e897b0884315414f80da002427c814f020a3e8a0a7c4bd1f6218fc00487370e46053c2cb88671f363ea42d0806d001213e425e8d39029e578c466863f0e6e1c8c2cb88671f36014c760803d1f521cac2df863f0c822d344228b4a919b053c411c82300d9211634586872d41208e0ea8ec0829f053c25e800909f201b43608823074e535c26686570ad6016c4ee95af0a56136c4228ea504ea30bc505484580b613346368d39108a2334444889f0a763e847cb96791db52336025863f119a1a1c347891500dd2336025863f0c82295c48b869300dd211669c86bb0e221334636863f0c8a522c42248239b060eac036882303963bf2411c6bb0e46360c3d583572b5a002427c84bd1a7201b43888dbd1046062c7d448238d76002427c871102261ce436183c90e461eac1ab95ad00da23346e08db30136592cb0b84db066603a4ad181db0a26208c7d14db39d2236cc7494dc1855a41ba6dec2ad0e721b0c1e486410c8a3bec774818b1b660a147754db3807e014497e83e9079e2c52417c057105d360e6c184bd001213e439c863f0d76191439187111b1b522c1b84d83897a053c004815b02aa00b427c80490d8618fc35d86450e22360ca45958b08ce57d26c1c02d004e1aec388958b02260ce4046414f801213e425e8d3900921cdc31f86450c861c8c044808700e602040bc96b108de62942b58597029e0da49d582651f62425c422cfa91e66211476f4d81895614d497b85d492333db421e8f56897b01b400484bd044219cc15882af123135e68208f6e9ab7077cb464d5980ea19ca6abc10301fa39aa6a6cc6d0fba4c2405c8e7c9a6f34dc7cc84af1f3931b60c5817d1db92b4602980511e812b1e0c5899783123dc2484c03f0076399a466c04d00da002432081df12120894179881b10421fc4a56851324fe233496a803f1e5e5a3479648cd8516233479a490983be5f6cb6d4803820a57aa3efc6410c8a1f7479a95ef05063d42344c03d007e3aca1a3c6c10a52568a13acfab2be63e72036c009068e09d403686890c4a31b4085822b0e561b0439b86c30e7219041068209040a0f0c2e188ed1856189c2948efd1f463e6c7c08515076e35ea34ad0970d291b4e57c83bb16151a565a78e2f1a8e36640d589968d1309d430f834680db) (q (ReplayFast.packedGroup 6 0x128c3108f9e850702f4002806d0442001c310867c81c7001c03680e31cd5099e03680bd000e0884141838704cd0a0e05e89d704cd09b698487fd144e02e205ec6bb000e02f43884267801200142c18fb0817b0024639826700da01ac0c1803d001200142c184bb0c7e1904351828b054a02f493f8ad104da1f84141849f1f450a0e00480050b063e6a136c26700da001c00480050b062e9c64a84db110a09b429d849f123109b603680071af1099e003806d020a040c7ac40bd8d8214a4025c009000a290c32085df11d9001e0258009000a160c5d38c9509b6290c2b5806d00d639f407e80071f36099c05e8efc800f00240028583009639f435d8ba7192a1b04286800709b612ec320927f1a4e2f4c2898ea31dbe07f4a66426780da00240028583009639f407e86bb174e3254360850d0e123ec40358183007a001c26d84a304ce3a8cb4e87ed261253b41be829d1e8e2fbc7ba4267801200142c186bb174e3254360804b0a1a1c247d88e7d00d6290c2b5806d0092015449289e91e8e1f8c76f40bdaa0615a4422404b8226191431f948b001213e400380050976012403580bd31960704360805b0a560164025805700da200c0c18009000a2e9c391873906ee160c3208f9b04ce3cbc74f8edb06c2079471289a908f2267a133c009000a290c2b58583093e3ccc76f8f47051a29120a7c49f25a902f6004806d09f202f40a5c105029d02f60048005148615ac035800700da060c322863f29162e9cae6814b0ffa1ffc27c86412bde0a0c0a780bd0d0a310a0a7c4391edd02f603680bd001200145d386890b06325426d84ad06fa1f7ca8a95a4817b10e47bb406b801200145d385831d81001e00480050b062e9c4114005801202f4567800504ce09b400280070526053c133806d00d62fbc133406b853601ac033828b0c7e191475a959f1cd23cd476781d32606098c1ab82cf29b64e1c40e8eeb044a07940f38e9309363cf214dc06b00ce0a2c31f864517de3ad47348f352606098c1ab82cf2b3e074ca6d881d044a2fbc2178f3d03b61b0c39c86410c8a0a0c9dd83c91dd610840ef83171d25001e0a7800500d6019c145826700da1b0c31f86bb0c8a3b0c003930304c60d5c16781d505363a0417694db103a08942178f85293a3b8463781e51d4a126e08689c88537099c002826d800e18fc322948b17de567a0a7c00504ce56b4003cbef1e6900161338009017a13d469c806d0c7e190c0028fa1000e163cad981991cf6535c77d95d72b9e3b72003c005029e3e64133827500da002405e84f51f4204147d58d390c7e190caf18ebf007a53b43ee87ed0ffa09b42b5847309b614040038e7a84db001475f806d2bc6099c0a78275001202f427a8fa1020a34e414d8efb04da232c73d426d800a01b400480bd09ea34e4af18ebf1f420414133814f04ea00f43ee87fd1f563e64a76881f03a6542ca8282251dba047c0ed93b8800b099c00480bd09ea34e40a7827500da062c1cb863f0c86001426d84730ad6163c136849b0d16018444e85a11d75227613a818b0ad60e5c34587dd0ffa01840c5889d03a6168473b489d8ad61aec0a5871106ae2d7a24dc0bd001213d469c8267029e190c31f800509b611cc2b5858f04da126c2378089010a09d4036818b1196592c062802d011e227401e829b0fc2018477b8e8b0fea167c2d396291d8e076c0b8489d9d763abc74385171ab612f63fc88890a71126e13a806d0316002427a84bd1d7a00f4030426d801213d403688032c9656e2002c009017a13d4036826d017a002427a8d3904ce053c002827500da062c1cb889f119a1a2c44e87dd00de4c24444884509ea24242c781990a76126a484c53b1d79227613a806d03160e5c345806f11122272466c00909ea18fc32195b30a023af475d85172c963a1a44fc0bd001213d469c8267029e09d4036818b0c7e190c01e87dd00de4c243fe8889000e227428084730ad6018429d84bc913b002427a853b1cf1001e133806d0012074c05c800f2a0a05142b583572b365ac2002c27500da062c1cb800909ea012431f8643000a15acb58847300ee022428095b90d161f740379309111214d47cb8e79108a126c77c81d301725a740038e9f0b4e27a476d484583925962345c03d007e00ec4228e5e84eb2fbc568400580da002427a800504ea12f429a888903161b04294868b0be2281450394bc8d1727ac4f7806e897b002427a85a11f2d0a6e0e388cc84eb002427a806d04db03cc40195b90136599a002c18b0baa225c4358005020a040c4018f971eb212044928d34800b175444e8d81000a3e5a0a7c009029e02f2133c009017a13d469c806d0c7e190c563826d04ce0a6c7d58fa51d020414ad985011d8611cc237803d0ad612c47ce805300c21f7413a87fd099a540c780429b801202f4136826700da2b1c27a8d390c7e190c14d856b0b1e12f47b88f6f1cde3adc0828501007a11bc2588f6d00a601843ee85a70ffa3b44a8184cd1ddd12f600480bd09ea0a6c2c7889f04da099c0368ac71a721a2c25e48cd8246578225ec0bd0012163c2b584f500da12f408288030be2592c73c489f8d761a2442987108d170a6c00480bd04da099c27a806d0c7e1aec320804d0d161e0c52e8a670be217cc4ff8a770e1a1f0c3688749075210cc961468b9cf632ec75044bd817a) (ReplayFast.packedGroup 6 0x2152004c06b000e002407186230c2a3c72071c101000e3c643128fa680131cac39b85c300d6001c0718009036206d40b48ecb048f187476f41b59e3618747d441b1800a114c36086bb0a1e187430d8f2282d303fc07a800700ca01a4002863f0c82052c7478f091e2e1c2449284430b4e34cc23f8dd11c6a21ac22b88970ba9052e313861d1f650026071806b01fe03d40808007000a114c36086bb0a163c6476d8f971d3e3d647d089250b4e052c294800882973d0c3618739041a08147bf83cb1df20e2c6888af903563502004c06901e600249c68ef881c701ac07f80f50202001c034800508a61cac36087370e721cc435d86410c861c8c195966b26f2142c78c8edb1d3e3d647d08fa50b4a038c0048ef9074e16647078ebc81c73e8476d85a5124a022c7d286c30e721aec106820507961c3430f94070d2901ae0038e651d06187c73e40098b4a001431f812503ea544c5f984571795001e034800501fa03dc00380092b72397438489251d0239a40358e77088619b40718e610296398c09281dd02d211fc408925682d301ac2d58e76829700140358e7708860e9c72f81e90b5659f446940e381fa002400395b90e123a0407b8e5d124a39a40358e770cda052c02a89e901c5052e002863f0c82011c0a58a5481c7002407e800701ee39744928e692b721c24740806b1cee19b402a80050e561cdc36187390c7e190473180e3008a063c1e48841076e39cc10a96490b7e244c0f182a7180e052e3268e6681c703f4004800701ee3974adc80f31cc6397c0e389251cd21c2474086c30e721c8c1e480e3005a052c73982152772214c1b895cd03c62a220a5c641076e07844208a8d0cda03940da8e7681c7249473487091d02015432081b11ce60edc0f0892d10822a34952866d02da0cac73b4009800e041407980091006015404d89251e86052c0b480e3036210bc7bf41698c8a18fca458f2f0cae3af4af282cf2dcd038e08280091db6001c00286450c7e522c79780e30c9a3e9440189251e860154021809b254a03cc39b86c30e723be41e4813f039605842608f7e82c30abc021872b0e6e19043218317068e59ac929819b0b85052e0828009000a1914003863f29163cbc071864d1f4a200c4928f43045e0154021809b254a047c03280f30e561b0c39c8825105620040a58edb02c23dfc18b87072c4203b43db83c92975052e021816881c7041432280070c7e522c0048f2f100624947a1822f00aa010c04d92a5023e01940718f7f02962094415880102c23b6c0b4c4cd105e56fc75e836102890586032806701e60e2ca87414b845e019c12382cf2b15038e00380e3055a0414322863f291600247978803124a3d0c11780550086026c952811f00ca019c07987370e720c5c0d894852c4203a41a38edb027e0b3c0ed9271048e12d44128fa1100e16940b140e38296002600380f700121c2c75440bd859e092a004c00900d714940da4009800e01acb6f8055099a010c04d92a5023e1c2405e8edf03d2002205ec72b0e6e13342e480070136249407992e101da5ebc1d480bd1e8e3ec43368f9a817b1914003863f2916001422989c70c7e190471a85fd1c8101ae02a804301364a9400389250e12191431f948b00ba03cc39587390c8201ac07192e101da0bcc18b88d502c206d405e81692f5e3c947968f29075219b428840bd823e00143208ec71d9a3b3c76c8a6d045e110ca8c8841017a20c20dac6410c865afa0b4c00502c2193404d80f301c603b400392e100aa010c95289250e5618fc320882f02da5ebc19583a92b7e05a475a81b51d7505a604d92e10e5603cc07697af0752001432681db00aa010c952811f124a0d840b441b5a5fe19b4720416980ca019c31f81450ff62004409882b2c060924775801125fe06d20b0c0070e120582071c0070e12038c0b0c70b1f6d038e32280070c7e522c04d806b0a261494079816103c6038a0b0c925000a1cac36187390c823bac7748ec71dee588c11781b10cda21cc3de83cb1de2210441b83a908225462071c645000e18fca45809b00d6144c29287390e56249403380f3000a114c361864102c206c43de83cb01c60ea407482f302d22ebc3268ac92c463ca43368873108220dc207827682d3149402a804301364a9439587370c7e2ff42fe8bf30b7e05a429e8913065e51a20d8c215062e03a20b0d5c71dbd038e07380070a26149439c872b0d861ef41e583a901c61c2c7cf40e380aa010c04d92a5023e001c49286450c7e522c02e80e30e163d32071c005088619043369623108221b405e8f290822103c63c40bd800a010431f8641045e19343e481b11c8101ae003809b00aa010c95286450c7e522c08f95c700d501b6221847a80d7001c492806500ce03cc7998f471dfa08bc0ee800901da0bcc18b8f810716012e41a8160801305740328069000a144c2928c871f36058c221880d10de11ea003c103020a273c6ab8f590136571c7ae400580da01ac0c1803d000e00240028583174e325426d8a430ad602f427c8d57134e099c02580e3103a207c1368e6b13be39da071c06d001200145d38583017a13e44d380071aae01ac0c18c9509b6290c2b5822503b609d43fe826d028e5384071811f2772398213ac06d00d6060c0048005017a13e40038d570096099c342803d05062fbcacf82750fba))) (q (ReplayFast.packedGroup 6 0xa0c99d82c7008a01244bd834712ea1d04300933512da17f44b8855f0bbe62042cc897701621a1c1f792c285074cec4b9426d84ea007c3c88045009209b42f98a4914ea132c30086d5141a17f451c855f0bbe62042cc8a650e3e1cfc31c86ef258616fc99a83f508ee240446388b3257e0acc302826b2dfe2582136c26d1472007c2fe8a4884eb09d414189fc84eb09d414182c713ed09d6141801f0712177c13a801e87131d0c02280490b2a17cc4fa8a010bfa1b3c3cf89f30c0224042af89ed118e1664c40871f13f20e242df436b869a0daa1f7c90106f622f44b39451133109de0588757136105ce99d896c803f05cc00f827714060a0e2f8934484ef05cc00f897f14f201ec03e83ef14fe273414189b7075e0e7413b43ef82e6007c1f78283136d0fbe0b9801f07de25fa163c04700921d6c287401f803e12cc23f82c7123512ce022804929ea5ebc38f872d09661302287c6db0ccd117638f8598877342e47fb81cd224d007e0ed807b00f208acb8f801e838b07d4822401f83b611fc00f81c513360f4c2f989b0838b076c23f81bb00f601f41d981c504460f3449641c5808a011c859836122a506ee27c89ab0732271200fc1db003e13043de87b7008a01242ca847f003a177c3e0862503760c5c0e2845d2f565ea20ddc049008a165426087b70c4a1f042ef807d00f60ec41dc81db08fe06ea27cc39f074a26620ddc1db003e00740dd84f908b90ee6022804901620ee439d859a89f301f403d83b103b6007c0b7979307a60caa27ac3d3317111fe23f944309830114024871f0e5a166a259c6170b3111fe20d8045009211fc39384b30e761662259c72f0c2e4aca23fc2c5003e00740de83ca88bb007c03d81db02e2011402189d5137624b4111815f26ed0b1e1e88958851b42ecbfb912882e70b1c0b9828c881f06248654173858e05cc00f801d038505ce16387c3081e274c4df807b003e23eca7a8173142e25740af956d1431103e20788fb29ea28e44b085ff1491103e03d807f11f617aca7a845d183a103a22ec07b003e05cc0228043137627544ac85cd02be428c7ee90e3039a24b2207c045008627042e6914d21ae40d40e6892887bf4cec4bc43b7939630744f1438786fa30744ed826713c50df64e1826713950b1e95c82c6868f1b3c36b89748657272c4d8839d14e90b1e514829b939a29e41418c28851b27345148a79183a279a141ca79139a0dacc0a834d13cd09de021804704ce29844a98243016a3ffa13ac9f30bfa27d2139c74f1a9d09b602280490bbe1652133c7552905092e15d86eb2bb1092602c80550d920c8a123c4b1316d08be0db83552e61070608784b30a4a581424941b5a8f602c4b1b41b1810e022c0ad81570162174a0b4c57d0b161cf2079cda916d9034616e93ea80d35bf4578405d87ca2c5200dc601160d0026003801b1d96002400284530d821aec1238edb01f63a24b2585070c3e3b8a00dc01b0296006c00480f300ba05a4034819d01a2010c692925481a356a40684169800a114c36086bb0a0e592c7d180fb1d4501a602e801b000a114c39b872300d218642cc4161ab7617e2034c05d0036002400284530e561cdc39c863f0c8a1c8c034948b06ea186430f85c30f6e0ea4071d5cd14f633b42fe8cea80d3017400d8009008603cc068809b1a4a531c074872b0d821aec32086430c320b1c294974d0929017600d80090e721c8c02e80e31b8e0dc4004801b00ba01a4079802d0d761b040028453018a141c31f86452916187ca9a40e38d761b04002845301e601a401693c9018901a60cb87390c7e1914391806b02aa3634068405d80360024361873900ba18d404e812f00cf0f0c0e1405d8036065c00480f30e561b0439b86410c860174035951b00ce034415681610a5a170c24c8c2b00d2038c07d8fa082c3001422986c10d7653242f385072c720312071cea10c4a3aa2068d5d31d2a03ec7ac40698ad601a4079822b03b61742033ce8b01f63be2032c7630e9652cc3c3405d803603cc004802d0d8656b4c1688d88037002400380f3000a114c39586c10e6e1b0c39c863f0d76191407180651dca006c78c80fb020e3a3c784805501362494035964b29163c1c09f85071e0a0f240b4857b1e36017415689ad24e215ac22e8f2102c212dc7888f170b8a0edc1c585a71a2101766228a0f19860f7c56c401b800e019477281250362001c7728009008603cc00284530c7e19140358e8f0f2a03e404b8f0929161c247828a811b76006c02d832b096648dc10b81c1141e2eb200dc005000e3c5c2218f2100ba019c0208f071a6608bc00d87c910ea20c4b1180d104e50196003800900ca06d478c40658012001c032806701e618fc322824a81c70024003806500ce03cc31f864501c6092478c824b81f6041c7478f0900d60e9ca4589c91a55092600480e3000e06d6b6f8f1c81c70024003800508a618fc35d86450e46038c0da806b1d1e03e4784948b0e122a0412495bb10d213ec38587a284933b943ca863f042e30220dac0e30363001c004802d2b8e3c72071c0071dca002407980050e6e1b0c39c863f0c8a3c6407d81071d1e3c2404d892500d6585ca458f07027e56ec78283c902d2038c2b5845d1e420584788838b076e346a0b4c7390e460dc40a695a881c726b45078c45199901ae02186450c86) (q (ReplayFast.packedGroup 6 0xe2046c01d011921b63cd81be882b137c7ef441198f610542088d1890af1cdcc51800486f71b3c3a193f106f64b0a42ac01d0e6a0d541a982bf287121162a3832b2596039c36483210646171c19a8337090a4904113883782d6087241ad5f70f4920c600e84bf25cd06c60d880870116055c0ad803504ba11c2415c74f1899053e029814e835b00fc0d648258d56350a411c7693135204e370958090071b84c1e440d8e96103233fc7490cfd20062018ad686ff133c1bf47e38f5a34b23efc74f19591f263688cfe8f7b1b44455473f8e964ff224ec6d12aad05160bd8144876f043c1db406d893a01b22b2c56530c51be62fa975c8d3703d4c6746958162500a345c0b127ed0dc6058837086ef02c41bb437381620dca344c2051589196605886588d0702c4a60467f8f1e506a33ec74b30b119ce3b5955a8ccf1dccb884663ad625442329c0b130c9174e3a3944e8b8b5f64be4458b816254f22c1c01d09860abc982457dac564c541f7456f840650aa0a2c121028915a617096e6829f04140a7428389be0a0a23dc1fd02f604842d5847b2b3912ce1f584b28ac7194c99a453fa23a07c484c41df83be413a295c3332c2d1446c35934b055e14fc26785292d8e12dc339437581620dd227cc69d0e1d130600e8856836b16ac9884169833605a40da44b387ca0fa4552447b8fee21bc06b801308f511fe0cc93ce87df07b411243dfad0e571c2ca43b78a4a03aa1c4c4db088211b21c3c52115450df643480c505c658ba1b5c79b069a561a1a3c0e708324f0a195c01d0ef6123c3418fad0cfe09fc963937302da1722163c6070c1a2fc2141c0fd108909de08c96b884eb0bfc17d91a684db41dc83982f92111099e2b181bc837700c401a81c280ff01fc8be843122ed01fe21e98be80fb043ca72407b84224eea03cc0b106a20dda024c18102c5011e225966a808b007402b932680871a6c386401dae3e007200fc6c90a15007600f801d1362010c1e9899a8087007c00e89b107d2259437082bf2bb1007e00e81bb003e0f9453f40218ab617ba00fc3e5003a007c02380491326008452f86db0506198c534868514620df2010c07d00f60ecc3e1801d003e264c010807d0502272c8c593e514d1008e1378540803b099c3ce81bb00f601e4022807d00fe1f1400e8a6314b6250413b97052b1227dc50d8a2f0bd6173401180b504da627c4d283b302860e94865402384ce286c02280431f9e050cac189a4803b007c00e8991003e06ec4ca898d0e8609dcb829589130e26244c5844d0ab217343bb8d4f0d0e263a00ec7c504ce06ec03e807f003a29e452486dd2b1228e422687770d46468c2fd8a0c803b1f140dd801f00f6011403e807f003a305c13b9705313e0ecc0118a0313e2267413a9589074a17acc1189f2804701f403d87c5003e007460b989f07665c140dd804900fe008c4a989371246562422b83a50bd6476449d40238f8a007c00e8c172b765c1436e8043008e0f4401189d32ec6498a011c0230537113438f945a804706ec14d401d8f8a559c16380050bea17cc31b87c504ce1e5c0dd801d004601f403f86dd310a136438786850d460cac5018a291426294436586d127461be4264879305665ed2163c5f50be61f14133807d00fe0b1a195c7c527c90b1e36e82c70e1e4f9435142c78376280c22b8a2884ef17d49a2427584ea27c2125c1cd2265090e05892308377092c12181ba84970f840ddc24b068e1b74b8f832b04ee576415f81bb133509de1258277068e5c7c36e801f04da25944bc87430ec6305c163432bae3e0f34195434792f61b84aec971f057e26c41e689e286570f4449142c7874a60d448688b10f0e1a14c414277ae3e092c00f899313021b74490801f07da258c00f83d72bb20afc4c1424b858e09dc125827700f601e403e807f11e50b1eb8f83d30dc2576415f83e513350a0e36d804700924f5213bc3d306d60fac49642759262050c4ce426d92f6099c4ba41bb87c624b20b9c6d925b9007e00f83e9003e4cec0dd817312ce30744b4836b04970f944b241bb84da4cec4b74173803e4cec1f48978803f06ec13a8277049625ac13a801f008601244b996a90c0205ca13bc275267625ea13ac3e1048701ec03c807d00fe5c7c1f38926837709d413b826700f601f41d881bb14b6270c1c3839f06d6269412589751282011402180b502863f220ddc28307be0a0c13b845700fa01ec1d8804700920b1c0dd89ab04864642163c045008e0dba141c27708ae01f403d83b100924cec14182c712cd0a0e13b807d00f60ec4022804706de115c03e807b076201241418999058f0e7c3e291dc8507011c024824309f2464213bc26d003e28844df83bb13a60dac4d0933b07c225ba13ac26d144a29d43a2801f0ec61e4403d80450086012403e89cb076e0dac4d883af065609d48098fc91cda15bc2b8954c84eb09b45128a75076e0dac195807d00f60ebc4d88045009209dc13a80450092476c26f91e50c4247b213bc26d144a29d41db836b065601f403d83af136209dc26f8045233e432430d90ce84ef01140248275a33e431a136c26d05060b1c13b875b2e0a297c12180b104ea253405a807b0086011c03e83af06563ffa141c283058f0fa41364283803e5c1452682830bfa28fa141c0450092157c2ef859884db5c141368275003e) (ReplayFast.packedGroup 6 0x35545b64c47988e075c0ea8fd0988f42ec0ec8ff8988b107410e4a7d83ae40da526ca7d14991e3625a84968f170e6469747178f161c5c3c64bb5ac9a0872400c80117420ff45da4c438eb6545a172c2e52d31308e35e97e488a300e444f845080a7060c0c490c8809b014c028804d20e1305e01e804100763f32526ca4d213a05fc8594495892a14a2563cac70449301e29784b5174d2ff6051852c90af1c8c42b4bef87060e2c8d04a7f94fe418a16fc105009e05f4b489684849b0b9416f824d12611976ac6865d06f12b260278ac897a707b48214baf887210ec8d84bada2c210dc8b74ba78a5a2d7e29784d509292d3628e91de95af078c86e4ad183c6437a53ec18314f92b3e2248038959301440269046956b013c55a4ac788725e42562ca6904ba091a55ac04d2089103e501840e949b06140c1817b21d529265268a4893d701544f54283a266404414191c294b3049452c4a81a0f25a348e24a7594ea417407a8fee81fb03f4540810101f63ee2540cff501ea418a07ec0fd020a03dc7df4a7f83fa43c253ec18902fa427a53cc055021202321bac2a7055a0dd253bd05d03fa43a253ac0fd01ee3eea539d0b72142079481e41f1a21244e40f8908294e310ec21b917694bf060c52f4a6d893e4842534c05b09620232533c12503ea563a532c77b2485298e07c80ff1f71005600a965094c304840b24a5f830e05ec8794a5d82fa062c8514a5b8dbe4b6252cc383101d295e7728f0d1d621b0c1b983c906ba073c56d8a3f2b7613d228bc6bb0d82142a036c5172d1a54940364a559fee07448934a5181620d9439e4a4d85260a748ab4a49a2b60a448ba40f381e62c52523c1950f9d20462d3960f10221202522c2a10501290ea0e80388747075c7e2438f87460e3c0c08788947f521c56d83cf154928e60e781d11f8d004617d8010946f07240e38fd29463078c0e2447b8a3a11ea0e2ca3103ee0712518d05503fa436a517d2192072137c90249218a361454848424b84964042460cc1d165511ae1a6846b162a19c6393956288d70d3457888c1162e1dbc49783fb08d623e49109829253a4b0456186f510822c1c490854727ce4b2c585860b151911ae1a68af111822c5c3b783fb067e11ac584867d161911ae517834d0e761c9c2f893f1161e48a42358670945f0d345829415162528a62308038944b1d04b7e48c18f861cbc3db43fb869a230457883fb0e5e0ffc2018ac32f5e2c5a460c8c107a628a2460c72f144a0fd44604a2987ee2c02512c3f71449289e2239274944b0ff458143fb944a0fec1fb8a8a944b0d34546840115e128861b19258943f08a419e4a1b8ea6517a50cc8ab253d13060ce81190981285ea1187b29427157c2f08598941f04bca364a0d8f7e627a503c4af053a1e0cb504a058e4e1cec2c94a03830e062c0c690b2940312bc0c580608cb7196cb67962c93ff062c98949fd8eea2c0a4fdc2a5047927e6855912303a63f9a4fbc035144527d60ae934f03ba079482c49f39afe2f1a4f8d13b227a137c7f349efae4a24da4f6c1cd039242d24f5c10d011927a602c82a50119279e109852c8a9315242a1808c93c71d3c3a98d0293bf5864302860d165d276e2fe8601165926864d08ff303b242d24d0c1d51341275e22b88a7114a21ec447946103b21f7a4eac72f0785274e16b864d1375273e2d28980939b07fc87349cb808200fc01d9002939358e4b1d81c2938f33541a08d12938b0c649b586ca938702c41a696b491e31d8c47849c18d0a23c24dfc34f04c526ee55a89bb07c6308a4ddcab5135a0fac63049b78a8e18c24d8c73d0b26114c00249ad8f8a560a4d5c1d51ff526a61aa81b7078922b609781bc8ca31d0c45688b10ca21e1c11f839706e1269680281d722ad268e80b81d722dd268685a81d71f95267e0ec8ff0933b115c9bf944084e717341394999a4d62664921499b85560ac41ba485b8806216a4ccc6972ce52656a5c8d010ea6387a4c9c2bd2d65264615682a905cd263e36e87bf0e1926361b8834f0501262e08a82df131358bcb49498781ea57524c1c03b01fe4b524c0c1810bb64c8c02448338792547439c83551261012e35e84f32c5e5982008c28f10661fd406a800f0022012a4bfc51b01b525ee10c94bb042d25e6153837092ef4e04aef981292eb132cabd933492e71e5c67b454b8a9642324b8d22d2ca125beb1780c68cf319e4921496d8f265ff24b5c4d108a125a601a803708a2227c0ab49678192032c016945692cb00ec020902920261e0c81349619fc240d42d3902c928f25841f5894692c710743dd496194e62584b828a1e92c329cc4ac8a73148e00ec01f89fb0f7a29644aec7c5247525663e292a28ee7089c114808c881b1dcc206482f88322112272c6e7057e5e1c12f84e52ed1007600e882e92a700744f4494d803a29c24a4c01d1a3d250600e8d248f9f00743e7493b803a629249bc01d2cc924c600e9438925b0074c344463803a118a246c01d091924a600e931c924700749804921803a5b2248dc01d2da1246600e9238922f00749194915803a50da489c01d2935242600e937291e7007495548e3803a4dd246cc01d26e1235600e92a8919b007498248cb803a4ba2459c01d258d22ae00e92ae913f0074635489d803a4a9244bc01d24b921d600e925290e700744714039803a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46240ea90d89d5f1db43b78af88947128c9034e13a0323f741c2900686532f941948bf69bcb05fc87942cd8d9658bc1664d8d854636326bacd751c2637922e2cb150b8a2db274ecc19185a285c6314da18d7e0c7a69acda1181d3156aa78a230e212aa662a890e8aa334d4554454d8aa215340464e9b857a00e274bc12f30a13a5674a842d0856457274ad1af086e457a16cc25305b13a4e0db976904a624c2748c15102a600e473993e883e707cc5b74e8f8d7a1c4a6d0cda1178936a6b0b80c910d202842964cbb9166152a2e2cda916e107962e281e522e507ce0f98b46996b12fc65a41f3962e307458141eb8dfe1b2a0f3c2472f6649fa0f2c5c519765fe20eec1dd03e507860f081e703ca42220f0d10b03d6413a0eec1e103ce077489f41e1a1ca07848854e8b9c9647bc72744bf898612fc38a4e8384f20c7a662c39f074a3312740ce591b7260546b34e798d3a514a61fc027004a015402b81bd187e1e5448e467d8ede100c1a0867c9cef015402d852e9ceb0cd419b808c9ce70ce419d808c9cdf1074bc24e6d837e605a169c2d322bd39ae2018d129cd31b7cc154e6789164e2a731c057042d398620186a68ce751cc81c42b7856e19ca53bca7721f136f66de90ce9cbf122c01c430f861e1b2a46cc1f720c10bfe02b816d042a236217cd36105f20bfc83a4e5d83fe08048294e5ba1a640940e691408497092c8624e5596722cd458383bb15e9394604b857c9b7b074c80f4bd39b7a4312518c8b30a51071651881c503d22f4a724c4cf26cd38de992852e9bdb38dc77381f91e25376e6f68dda9c832a745508a8d07762a2a42ac73910a90fbe07b83ee8afb04142be4e23a81e388a6ddc1b71b75103e0c1840e94630694518497f8156070a23fc0fb12fd04c6098847e858f18041634e0182223802530c17b14c129760c18a5c8cb70aac32d404b8d8a012a4b9c64112e5254e02a89528acb13542b248f3877e23ca001c1810005290602b8a408a8b0ffc2a2492d8ef624b271ed10b03ea44fa71bc1e303de3bca6a6c1c91cf9040e0818105238d31466a6851b1c3125c681c90d9213244744b888d280ff01fc62891be9c6b1b042964db7896a124a6b2c5b904390b4e7f982d322a90e061c1838121f532fe26796a288231b2411e88b28817104465f8db70816359265fc411197d2f8e5f189569c5f38bc4ed8b2f0c0e2d22717cb5316ba17ec59c4e2ba98e577cb259617099e5112621cc431c7937f622980050632140a621cc430c0217f46fb4c439bfa181c717484bac962144b0b425b84b6310a198c84b042d0cbe198832f011938a602b8217123934ae69590bb039642ba695c1d51a55389e33883729c4b072c77f4e23a9be0a241a783709c3f0a9c1344e1d89ae5a92134c9bf04d1386681f8fc1039a416270bce1703c607a48724e17a25207d487a4e159fc607d47eb4dc19b8244ac0fa90f89c1f043c9e04dc183c63702706d189207207248a74e01a5a2546a6fdc20714e137266e4920893a747344e9900e9be71eec18796ba9bdb07b40f490529a9f234454849219a9e45a2468c92111a1378e07d810720f13786a6982169a7334e48344ddba1f207f48354dd99a5a1eea4e2c9c511c103fe07f8101239137466e881a106e537461b993bd06ed35e61068c06946f4cfc51b8d79216129de7f081d3214929d66e88a7694c7298c53a4dd783ae07547e94dd183d241226e7c1830312433a6e4c51d212537060f490e6995b32b40e481c71f9129fe8a790d9039a40e2539ca7314fe074c6e04ad795ae447a4e9d18d13a647026e1c91b06ed37067ed81e51f7d36f60e990109b7706e41a980389b672a745498a8b183a2a32554d7a915520fa458a4d8d84720a02628d169086646e23cac79518a1298e0818a629b071bb41764d7983a63fb260dd48707ce306a6adc38b070a475a6abd10d21fa0e04884453f8a7e453a696c31711ed29c65389169087246e2665c0cb074530be397813e93eb42f421e90ce851b30bc14641df999627d40ef934e84eb43648c481c7229d09b613a826d1a5a46f26a7d0c5038e44ca6a6d0d5205e07348a34bfd837a22cc5fe41fba1ea07ec8334d2f9a5e45926a1d6170a5a4d4426b80c89a83074481b4d3983da07a4828401182fe004200fc6bf003d321e1a698ae975f2ebc0e58c869a6f53c41b94d3587a20fac1f38c3a888b11140e182189a671aec3608506937f26fc1b94a2989662aec1f08aec88a322ac5148450948755c44d48a42937f26fc1b74d2f83ae403a696c303233531be3cc813d18de5ee2695c1cf2251295e39c95bf14ad349e48d83729a4b53ac2964d1faae200e268ccfef086e3fc2008c385002133fe8b2843722e533de21c900a99d719047868f171d963c1c69985ab070a351244ac19b29ad125644a8494999b022c04385ea999727d48724cbb886a475256bc1e915ad30be9a990af03923f4251ccc2f1d490e8e1d18a393012429a656cfe503a642a2652c3d107d62f1261fcc3f1cca329472f81c71cc5325615789ea990f075c7f54baf9ff2074489441f3a1ea45ec0f9912884eb09d41364bad975e2eb263dc0bf01825a8a63cc6bb0d860bba171c2dd05c61b2a63bc439087646da639c6bb0d860bb2637c41d037929f653e918698d75a8c0624c618d7a504a3eac08d2c764d343ea81c2989b) (ReplayFast.packedGroup 6 0x42ca5c7c3fd171d35deac483469a77050c49b444d87c61132033c09d00cd34761b4857b0b8533e6255806099b3056c0ac947b2a61176e25585da998755c4a834c1b87a2306a1a3ccd919f20d1a0d5c3ab225645dc31c81ab19860e7c66b4cc7873e331a673ccc519cd034608980d10a0933e64b1801e99b30d1c3e08cf8993f433c89c81cd203d312e2818594926f0e641d28d3a8edb1fdcb284347868e1db2226c3d107d633621a3c677089a5d6c33b8347089a0f9c49b8c4a991b00bc35180850189232664f8c8c8d6b232415f92b712921ad2688cdc714fd24de30089369897312c3038c5298930eac80f49378bfa31222a0c0c93142032a226c2bf0dd6487c3e292e328fa4a8c103844d05da0cec2a0444da9a65c64aff8630868f007c67c87c51a220d1c22682290a8e1b74c4289af0e19113600f8cf90f8a0d1c00f8cf91a221f142a386dd2e0a62143868631089a4a2c15784c3126d34463e292e328fa4a8cb0f8207089a1502687c2090a5933f6ab888b299f3320c3e44a47880e60a494193328f93007c3e4876d07d6151c73b8a4719fa0f9c67c8c5c99fb151c73b8a472f2d33e62fe8c5699b7585c9c08da8868f151c07383472596171c9378f06948f5e1c4a4879b057e5e1c37092b71d251db61f58c85148e17f43b64c8587d657424e0c22f068e32146684639938233241cf8cfa8baf18e41a0826f07320ffc2eb4c75880e100c63a4cd188324a641a38335244a4ea2642cf232595320e61e801e8f93007c3e48c3d883a2d7e3e187ba948f0f8c67c4a0d87d64bb24f0c3ff0de65092286c54f0dbe14324e0c3a513c126ae19995348f931f241f592ed1c7e17ec70547c987d64bb4727476d87c633f206fc36924b60204c13401f803e037c506867787a2037c00f89c1254626ac00f80df07a21db44e092a30cee30cc6b580b50a8e1b74b8298852346362434282af089a364c19e87c901ce4b2c5238d949357369c4d58d910eda30f46bb80b50a8e1b74c4291a30d0a0abc22687c9067a36b407392cb148f558434f8b5e93571db461e85f3250235dc05a8da9207119de4e0801f01be0f443b687972e0a26ac07385470dba62148d185c71cee4b2c71a8337066a011c25b87730cee18c4523922f2f7202c42fe8c3093571b744d549c18f8a007a3b6c6eb190a36746cc876d0f8a627c6699887190660d448691a311622702642c7c5313e30c42fe83e319b530c61f18cd4941b0a6c4e3c7c129ea1b74b8289abb10a468c22689ae85371f0414d48ed8336598a3e3c90d111e34722a0d4d929a626aa226d5ff276d0dfe023852e81bf007c1e8837f0f8253d49f288410c7215043c9844d0f765c143b083f501be156447685fb1906344413787c707ce334c5068c3291db18e46408d0f04de1f1c1f38cd1141a30c22a0c7c127ca2104a7a8d7d1b2632146898da3073e15044e383e7141a30d21bfc3d106fe361c6ce85fb1b4d0dfe1e8837f11da18046bd48ed87a217f41bfcd930c0e35f200fce0907d60f4479c87990f5a0dfc6c786a91b2e1f8c3958547003e23b279cc3eb07a23ce46dc4a17942e346a79ccd9b0bfa369200fc01f0bf10dfe78285470f861eec1bf820d0a5a14bc0238f0686ff1f0c3dd854711da0dfc3188c070b0a592c10983a29e0b1f0c9f249ab935661f26bcd03903b2436265fc82d2c963c1213ec2270ee60cbc13e925e91db1f0c9f287bb0a8e18a46bc98a8803f4e2c26793812d9a4d2c4768ebb003d0dfe29e93810be20dfc9c580e5197e23b4b80820d042618ac2c48d2a8f0b1d043c24b8f880e2e3a3b6c7630eda3662704c3eb07a2366c79c8d84918760cc4614def8c02361264fcc7d077632f264dc763305122e670488b91bdd31c664f8c9b077631c279cc5fb1b4938867108e069e6b112cb694c2386661674c4c970d2c96490c6114f338b4a16848894f31ad5223b49c54f2d8eb659ca2a0c77504de0ffc9728540929b1584a024249929a08bc20c8b7f2ae209244554f0981f65b8ca564efb8e563bea656ccad1e113cae06592471d72141428186df0142141a794c2c530dd3c9e3a0855b12e93c9605196f29e4709fc45949ab83b226aa790d47b1a553c66199972a9e2f4d7c8b44f1581ce3c524e4c33913913c5619794469cc70ce473989eb1cc53c4e46495ae93f35b9c08994d3119239ca4f6c9f913da3fcc0e38fca9e1342cc7f881cd22412ed65da821a802303e40084f078d7a1c32782c6c50a590c8676b83209e073b4c89181ff21b53c0652e8a5f217130163918737180a001228bc00508a6145a5d8c3a507322ec277dc7230e721cdc4d8425b848e096c5344ef9a1aa0d748f24ef7aa7246f421791649deb5dfc3af4ef18d2a5e8c6934eef93220b9c1b383b29ddb1a8434f808c9dd712e4bac4ee9aa3a0ef4165813f00713b9e35e87109dc712bc25592169db7474c8d99179087a46ea76cc3b700625a2276bc6bf0e213b4e0fa81f921d93b3621d842f237d33de21d8cf692df044c171896e802b024400a4ec7913e501401c4ec58242544a0fdd315295907860f081fb30213b0e23a84730116582270fc2e11c3d0df608d837c9d7f060475f4eb9822a3ae44344ebf831a43aa75ec18902fa44121fdc3fb06e53aee171961686fb0df41718eb9a7d613f2369c5fd0da53ade39685929d6b46240eb90389d67)) (q (ReplayFast.packedGroup 6 0x3f425489a5134602ec0eb9019203a3f64149800281773fc482f80bb22d9062652b80c30e020d1c30b8d8700ae13340c48c7e9b0f295c061811329a60d1c6bb96e706721c042f894d90c2e170402d81a30312023463f8485198a354a52bc0c31b0e0d1c52b870b1aee3c4c79e805702d60da410497410f8a33147a8852e9e7b3c4c0618d870c4a0d1c52b87071aee170402d87c5044e3cf4ba08cc51ea312147a2ce73184d3cf66e485c1022e3d046e387290e5e4f4c4d88a6930260a9ca7182469e27361c789820b0f8a3c96613947908993c4e1a380c31b0e189408b8d770f8a309c16e8f13078e1132789c5c100b60ccc19c8ead0845361e52b8baf14ae030c6bb8d8706d234aa52bc61f14ad3ab67948353aa760d4a52bcead07463ab406187010f8a11343cd8a5718ff044c63f4d87a45e08646c382169a3b3cf468e4ead868e35dc0618369245e086410b857b0b821c0499684230f8a3d04395937d1d5a58426c3c52b2c2e592c35a842299d32e3c684452b8a56568a673c79702265d84add882c98ff0344bb640c38f8a030a4d8c55f1362164cc4885c097df056c0ac80812ce113c6278979487032fbc1c091068187030c4c4c44d184e102e15f984087bf311c126c36929b22b342e08dc925d618ac2a38d868187102c1268203068e0814c2a93810c4a170402d8dc9318e623c113862702225ab410380c3089a06dcab88250849b0d1c061840b013a35dc4c483df089a093467443df8bbe0f7c3154ad387563314569424d836e1e6c7898cdb0a8e4a644a486e1057e5c5431596eb1262537c12685e304aa4aec3514ad3a19a07548b94989a4b62b3404094d30a9e18aa4bfcdc9281123269e896ea89e723246604251817e09442844411822a2622205c44d0186102c3128411041651e46134411868e170402d83530e5e3ab41e4440b868e2ebc69583691e82085c39793b12c2d0d4e2e18dc90e76245208ed13703a2406a061c7c50185037e26f8d808187030c27983470bf2187c30b861b0756102c06f8c7f1cee620408e8ad302da05ac10782112dea14b4297984f111a616c4bf88b306a61042569c5c108ba068c53482470db62b4a63fc0df068e35dc27980c30816187c4cfc3ab198a1bea06fc4f30c360d1c061840b0bf20da492d812f0b1e3d0403987290e56037c2b28c7f037200e4164899e991f12ac2ea92f70a7131fe0e18f2530ad037e1a384f306d23d0439780c30c2e17042fc840b0c3e361c0dd8c7f2752037a63fc3c1133f6104613440b8bf2157c30d86172e5a592ca6980850106020492d840b2dea620429686a30eb616642c894ea8817534c040925b311e102c0b6821127f25f0a37dd76b133d12363b1876f19cd030e30f848d1ea6323c06184f30f8a085c6bb821929761bec1a385f90c2e4b142e0872b0a4e498c61340c3991e123430f86fb1aee0d1c06183ab18fd030e1b4857b042e08642e084b70186363c2e18f3d8abe33626c7c7290ef64da424986cb006200d418c989501d932ee1b4857b2ade4ed42e04c8f8f8a186cb758c2698ff3314656448d8c3e0d1c279964b042e0da41d58a5702da086c30d86170f8a56bc6bb85f918fe1bec24698810a5e36a465f8d25096e020c65d82550d4512362af8c8f0b7e12dc0f38f3d0b320314064875b0106018c35188031ea21232647c71f0e521664c01962f2f2a498cb86842298ff5bd476b840b07921132205c55f0e4e49d40f3859887f32e3c20583f918fe605464746639b1e0754bc444f39aee198c279820f27021f142f88ce889e73d1427986630be2187c30b94d9068e170402d87050f8a1b7c6bb83ab034633a408e980d1dda219a0c4c79b0e520622331cf450be2187c30b84f31ea61c143e286df1aee0d1c2e084b70432085c1d18f4102b21ca43bd80350926603433194bb1d5b0afc61344f38f8a3d1427986df089a3ab46134f5386d20e8a7a8d51d08453d1673485f10f8a35dc6744d618eca3582756c79b1d5a5c5279ecc050b321c84b174ead9d5a0b9252fc5c10b861dec2494a5d94ba297a791c36929b2085a780ca8714860f1c24596e09cbf39dc72f852e9227170402d89129d07122c0729611057a245a513c3c5144e290a70ec2070406019c2e14dc98e3e1c942e14dbb840e36ec9fc4d5d81f631ee28d94ac8a1314244558c7a998f1704245848500b6087c70e8423122e0aec1978e828913173c48b427d80b6122413e4937926e331c6784ce78ed63572128c05b2cba12c42238a6924fe11c4231869904a13316662863884a30944b4d40678e76159c03345b18b6a16c2617cc2f1b9133163c586011a111e2e6738cc50f1530be28a851b211d297e52f8f0103024272501c16d2f8525963c198008953280c7919215095247fa4a3c965128d11762af845d2589074e0e98fcf039242b20e9c1d3038e3fa2501c4ab1e79103e8b1878322cd06162078a030309245e4848917185e00e27a0d2c519b13afe0c58ebe9b0f4b143bd988f0926022492d48b99172361a79fc565007138261239274831302747044185a2e206140c490b89e7b129425692029e734a14a6f4f23894e12bc9004e93895614d497b85da99d30fac1f18ce918253826a83891302da070a6d6c423043d3676201876f26364d026ccd60110cd365ead198a6984f12cc613499f933e42ca6c7d0a90396) (q (ReplayFast.packedGroup 6 0x14bc242965d1e2a0f7c8eb9083203e2e3c309428180ce000c0d592e304fa0cac11486eb2512371c1a397852b761e5c14091ed0a565114a948a7f09ae0312295cce923f50a0654382270dd64a2497197852b761e5c2cf85f50c3a18641408209001a14bc242965d0ee63c5414583df219e420c8ee91e723d600f40c380fb0ed90f7e49b8ce921a647e42b891f085032a1c10f8e830b8109f61958281040a080c1a3800300ce1bac94481ab25c65e140dd852b0f46329c6e484b50c46124c13e83de8a57000c03381ab25c60a0419582050dd64a241a397850c3a16741ef4281865608a400180670dd64a246e3834703565e1412882812b761e5cbb643df998a475c84191e7171e146c45c42818bea0a02195c3470006019c375928903564b8cadd8797107a0f7c195816d30ad0cae03380030a564e840d586eb251220f41a392e32f0a0874c24964b06564a6a295c00300ce06ac97186eb251220f41ef83472f0a14ac501821d2546592a295ccc515910f7e10d8a3704ea17d4b25432b99d2295a0d5c00300ce06ac103947d041a082cadd86eb0f2e0d1c11392890452056c19588fb08465b74bb68a7f0c3218742e08cc71cee1214046432b80060d1c47d80670dd6000c94481ab044e056c114820704a20a04add86eb0f2e17d4bb641ab80ce1bac00181ab254651f41ef8cb914e106ae03386eb00064a241fa83470a5623eca5d84231e46295c03386eb00064a24a2284c7068e23ecadd87970c72342449b81ab0ab20694c2b85ef004e1f5c195891125820f44420452b80060d1c47d852a8357019c00189a3124227d421e8d3b035514ae03386eb00064a24add8347198a295c1b4947b02b63c8c66c85c10112363a1c5c38b23490f7e3d5928929b10d4e1a9987722550d4e0e581d71fd907268bb91390392407a128ccc5193d019e033825100ce11341a380031cde0da43d58eb306a6084410796df0c6238dc29543538006019c1b487ab089a3acc52b83471cde17642a38cc48607154c7394281998a47b2033c28106060d4c226800300ce35e2181c35306060a041a380030c32170402d83df090a1dcc157986b2c26091c22e85f887bf0d1c14086190b82016c1ef82070c7a120c22689a90372347a31ec347050218642e0805b0606089c7a243df868e0d4cc4785f9068e0a0430c85c100b60c0c08b800307be022c756844c87bf18642e0805b0ee60abcabe435385020d1c0018f411b8e1c7c394872f06a6177c4d843538502089c0aa8027068e371c2ef8f410ef6631c181811700061134756835301160abc35f91a319750a061a380030606251c47d828131522b4a140c3df068e000c1818947050223ec2fc854f0c7a267c35a88b48c7b0f7c1a380030606251c14085f90a9e18c42f18ca10f360342295ccc514ad0f7e1a380030606251c1ef863d06060f7c1a38003128e0a042fc854f2abe18c42f189c90a5622d6b9984cf270261ac35088b48a570d1c0018303128e0f7caaf86310bc614ac47d899e93930cec4e4452b82262724b7343df868e000c4a38281042e29241ef83a30a56026c2fc955f2b164e2c2428e62928f3d044a387290e561dec2ef86310b82154c2a38387092657f40188035042e08741e081c28edb15c467c43038eda27a4128c20304163c92033c3470452089c001830317de27542ef86230772081c10281b9036e5ab4c2a95710786019c72f87270e5e217c12885c893ab2fbc1a9820713aa38725f7c2bf27d50c0e6e383031e8205542ef871f005a18a4b43859293d327a44c4491386a6081c0dc957107861cbc48943538b82016c1a949b19362151c31449e98eda0d1c0018bef13d231c4311854f298a56bc1a94c71868e1db4114822700061c5414383c90e5e1cec61385c9111a5c5a4f4c347000627a43b64befaa6a61524f4c227045227a44d288fb1b5927a6a9a947310065cac334c6690aa627a2564cdbd22ed17660b680571cde18c42ef85d9198a14bc2fc8215013614042e78f3e94af45dc0ea90ce87bf0f7c1d14a49868e000c31685df1e4118f631e862f13f35c6462349a5ac2e592c4d5934b2b4522be9ae91768edb000c53846138c261db44574947a9b2251a4d1c003068e251c51b8275022617d4c3e81d5039e44aa4a3c369245e07061b4815b1e4651ec66c955f038217023d5cdd71ff6076485e45418abe3724a0b85c089f31c9c2af988d24e90ee686c81cf229d074e0e983b887bf13ec2fc41c18ef60702181c7250e661cb439b855f2f950be66388c8085130be48df919d060641e2140c5df136e623a0c4c18905010a1e35f8712849b5bcc389418989f20a22008d11d235a47b48e780112131030e8a681c9206902ee2a0928117dd000e1d580bb14ae000c1018347018618942e0805b1b921c043d5844d184e2524bbd8dba8177187c001c00314ae0d1c1ef800314ae030c3858d77068e18ac12685e30bca27e4569400394ae000c108820f06d20d1c0b680570312030c3858d770df626844cf88450a5a33f467440038c2e000c0d183470b82016c3e28189018635dc7a8899e8007185c1a385c10312295c06187010e0e1c2c2cf81db29b2496c0978d1d0ad6163c0448087010205e4394872b0ef6251c25498571e521b2c9b4851319a2584419e828701fa0b3c56480bb0872000a05dca4900c24cac8c140039592) (ReplayFast.packedGroup 6 0x170c3db83a9159e001439c86410c8604fc0358e35093230ac02f8019058e3a847448e870f9204842b8880480bf3014002845314f637a2004c6c30e7201bc004863102b60da402f87d1011e325c03d8370811f0da439c863f0d76191404787d10d861ce403dc07b07861542047c9d906e1017e00e808f2b9e15ac0c78acf000a010422986410c8631cc63c87072b5a062c02f895301fa38d40598e73184a1314ad38c4b0932167c52a405f98f256b400e86c10d861ce41e480ad0f8602cc61b964905fe109a004c06f0a2e0014229872b0e6e18fc3208643132e18c42e1815b00121f441d38e35093230ac40f8b1d165a2d2c537801908aa115c750805f1d3d207e31886430c821cdc39585c302b601bc00487d1074e38d424c8c2b074e1f0c1d487c912cd1f46361873907921542004c7370e56170c4cb8009159e001402086c30d761904322864318e631e438395ad24d2290c62587d10fc21fc440f8a03025e0e9c01c8e35011e12646158ceb158e329c51589651aa5280e63987390d860f2461b87c30cf50586ad4837082b731c4037c06f0cae056cae7801d031e0da42f8809b02c21e56ad48a4087e732944544161803a026c71a8a3d025a1cac39b86c30d76190432195ad05d2032c04284930b7e617a0adc63100de195c567800500821cac39b86c30e721cc431f86bb0c8219143918009132e170c1f987950e0e522cad5837124d2290c62587d102c2201c2f8815b02b2022408f9379185633acb188edd1da22594770479580de195c1f986c30d7629b417443f38e6e1cac2e187390d860f2432086432c2e1e5471a8217093230ac5bd83f3152922a654f81ad87a62a32037c6c30e7218fc322806f099a280c1e481ad29160ddcaf895cd075f13d456d41ad947a1aec63f406f95922b3c00280410d8618fc35d86410c8a002450483af11521c1ca458cb92dce136c1678a492b9a49a45218c4b00de222429d8f43035a3cba524c7390c7e1914a458377075522a653595c914790ebe31f86bb0c8a31b4a4596e70e1a0b3c39c837700122b2456786c30c8219141d788a92b9a2922504c72b0e6e1ce43208643140604fc03587950b8638d410b849915a50ebe5048089055e0eba653cfa52c563a9252ac0611e362b3c00280410fa201843f88a549903137c29d41618e6e1cac2e18997159e001402086410c86592c0b08e35042e07142b584991c2230ac0308bd700323a8263fd5430e2131c628b8c6098db1aec3894c61980a17e2625cc4b053a0a4c79d4c4b9eee0a447a44c37abde3c442158f0c9273001431f893897632d8c1e98b0e9273250c49c845712652b4e6158a9494933cdc0d68f4c932f31b4524418b8316265c78d4acf800a12942538fa09593578cae24a8788062bda536d5ad1479295e1558370945728ac78d418b831a062c78649679c6a0b1c5eb86051be105860b0896694ab3e84b158ea094933c6c0c08eca948701440278ece9457075c73d4a03ab7e28ac772443d887a3dd2172c00304550b3617282cc93ef5cb4b6982e493eb0b8456049ef804e01cc0ab40d18226034441649e99c4a3c7a4eac6dd2ad1274667b8d18939340ec0ec8fb8936306fca67927687e70f6c1f98bc4934f02343728284934701dc6ac499f9e3a353477e49718162054456793d2928f00cc0ab438ba85628da1c1cd5707060e2a49bc6db24d5195636d86df0caa288c38a40c381864612488c6c70d7e3a5a11cc6bf0471227e44f85968e6b1cd409d985691af0b9c630890704c922d65d88b91073e2e6a457d5a11cca076475848759dce19641754857934e3c7223ec49f08fa4f8429c483d805e009401682c1126120e6370976d022a292a3d1d1a91ab644323b6c003037d1be68be90d3038e4502374c7152a021c4a11cc23903111ad66ba8de68c7b12b42558a6c8bb33afc75e8de522e114ae52a81d703963fa226bc8571895122652181b900710d1e3b195590f110caeb258de080070eac00142818bc6170213ed47d28b64b8c1088dc884a3621436e85472346557c73b82af04a208a42c18875186d0946c4286dd23460abc2a3955f0c62178c4f7848f038348ec35141ab9cea53fa033c7691ac1000e0338003068e167c0ed81ab0382089c13e8dc704a2080c10382052d5a5e141408cc50a2625c430e861909ad0a068f6861d050109460e083470006019c113827d1b8e06ac12888fb0656327c53f861d0c3239dc2958e5b0bb2082407280e70b8233a424584888bb306ac1a382510a563c0460d452b8006019c0d581c1068e089c13e82510656371c53f861d0c32082c10684d79b925bcc3d2432bacbe51cc018938f0bea1ba437c8755107109461a3800300ce0704113827d1b8e0cac47d825086570704001806703564a8ca39427da5021d5c4e8932f0be6177c0aa862913ee4f4a0e0c3470006019c0d581c104fa536419587aa87bf16ec2e3432bae8e4e7cb96427d8be6622a0e0c00300ce06ac13e81c1146e22bc13a8cc50bea36a20e0c3470006019c0d5961f04fa02ec79181c10392039c6624281a19e4424841901f23ce234c28d809101f660e213ec003068e39bc60d41ab80ce000c1a386eb03565e1497192890656371c113827d0502080c1ef87a311ae37242f18f150a5647b21efc2050a26089c375928925c65e142cf81db0bea187430c98551cee)))) (q (q (ReplayFast.packedGroup 6 0x39646b386e127fe0e7c4398e53047e216241ecdef1b4920ce1e98d228fab0ccc05982bb2dd6592c18f82a5191a357a3d2d835268231f214acc65185a318c60c8e9d2e1e0a52244d57109110a5634296731375074e00085f903a60fcc1d486570f365c4ca5a978727da1b8415f9769255a10a449889f70165074e2fc83eb07a20f8c1f387d503a618146d241d383a60fac2fc83e307ce1f5434987a500021e6ca3f92ad052a5b4ca6783c308525c343028c5c8fab000421f8d0b18ce52d49f686e1316a10a23d2c26728fd1c8e1fa840310021c8c1628b848e470f2c349c34d0e45099e14a879483a7099c2fc4171ac96032406581c5005a02040b841418b9a56540a081d28caf0facbc042678faa18c43d28267103e0fcc21f83eb099917765de8c01302a2eaa254ce3f0bfe393a133c0010dc215ac0df970710da0afc3ea8513107a5c2c4988267025e52d409a83a90b325da43ad8659110e12a470f96ea8953000452e86e110ea305c19987072d8a12a426280fd1a7229cc29c8885113617542ee860b0bfe16947228ddf14a6195c34994bc85ff5e1c1d48f2508520bfc0594823ada6498a40fc0d927611e963d2855090232fe42fe8c028f4b1e94a408c268f4b1e943eaca0d2d791f466f8860b17b11e963ca94b5184d1e56b838bfc8eb35c1c516834d04860dc40a995a8882f105c72b4739942e36e239bcb290bfa2c72398c5fd169d1caea1d8823307e544a14ac12f026a0a52391c7270e5e34749ac46c3831a33e2360c1a913e51aee1e98b048caf3f5c87884df21dd10f621e83528a632dc45948b5d0a6225d2322cafb0bfa2be2321c64116a617fc5ae46418c0a182c5a4463f96b617f45a845318e9a1d245778b6527fe145e1f48abc89e30ff45de44cd8c0a6272262d06503da07a482644a798522c0a24cc3fd15e1124e54483e5153d1176212845c81c7038c78181e921c111f60f78201139111761d1964b088511560f78f028887110c0fc81ef04024152221c44311b2448a221c1e303da415a21ed787190d0ea61f5978a874f6304584438f8d522d1a186ca75086e5e4a17fd64b038a05d4be68176800b12940024189948a0622179ca4511910a562ef845c84b756244e342398dee291a0c5c25b2cb9056e73b8a30805700c4015414b861a08e2071c1e31da5005607a801481b7306c51f40d98dc22152033c76300cd02b605084f0811f13a4775406fac721f52035c2e713a5017e3b4838e80b31e6c419402b805625a200ec0551c510066250881080131b444eb40078e9e2672002c4df0202596c985853a80030024002845300023ec4003801d0a9e34ca003c0070c4a006200ec005000e002400e8e7d00b2017c00487311df6001cb818efd03a21d6202cc0091f521cc477d8007000a3b042b8805900bf137c14a8fa280030024002845300d6017c699800080d7001c312862309863282000c007001200143988efb1f52129c00e8e7d00be3e8c26f81010a7622144418865261201ac000965b1d82024cb818efc80d7002400e8e7d0e623bec003806b2e06074477e406b801239f40ec8ec080bf052c003401d800a00247d484a70e623bec003872b1c0261547608efd0ae2048c0e78805167a17f435883a880172c9422b8b60800f007400386210031001e004800508a634cc00e86410c863c747d1800700be18bc0358b11096a002c24985df1dbe144c71a817d03d201bc112964b133e225442b406f800a1294003882110e214e2035c0091f6200147d184a50d763e6c22185150f861c4429c847d07522214440866d10c21fc47a39697184a249430582f301b63a8a02fc0090c7e190465784c31eba58cc21e40598c7e19046e2401d8032002478e80590e16007202cc0090c55007621d8f5c80333ecc004c0190c320064004861f13ba268c02d805900ae190400e4019801201c401280190be656ec2fa89ef248e22bc49c40198012268c02d805900ae1cac39b864110be006430a861b003b30ac06c401980120154360805b0a621cdc395885f1346015c31f86410032185c6158a3b146628d450586871471006600480550d82016c29887370e56217c039802700ee1edc31885eb299217c475495af003230fc3e489348013002400e87090c36185408d805f0e561edc2a998671f5e1aec8d196c11885017e004861b0d761c8c3d28615003a1c24abe8c60803b002430d861d1945002600486170d760074657870c803b1aeca7f400980121f1400486bb0e461e92004c00900be01bc035856f003a1b0436180ad00f70824a15406f80be002430f872b0e6e170c035819700de0e9c71a807b0d7615444a497450e2501ee39587b718e601ecba2406f8012187c02f806b0a2e1b0c39c83c90bf2154439b81970e56170c322864318e657a40a880390e561edc36197450f924d5c037406b98e2017e004861f00be0644266806b003a0da404d879518d901ee3e4806e80d71b0c39c805f099a0f24004861f180a17e42a886c103221cac3db80bf113a4924687816d00d601ba02fc0090222187c39587b707521cdc36187390b86017cc2a86570be201ec1e181bf12821f2471a806e80f7001422987390b0e0dcc636885301c5017e00487370e56170c30f87b70d821aec320864300be059c3e4806f0a5259ac386406f8e561edc717406b82da1f2202fc7370e56) (q (ReplayFast.packedGroup 6 0x6e4484438d808a17c41f58c130c61079e02285f10f9218c40f383eb095220420f3c3eb1825074e0d48b9e81e70f4c5854045906601142fc405f880e5512022c04503a615fc02f81e71a961aec07941e780be01146a588870c7d017e0e9857f008a017c0f3838d00c210045ad8b010c0a180454f8b372e6a55cc47e8b6904de08e440f8aba880315ac1c680610e9a1d0422e84010722110c232c7410c0217b42328af310b62b72232c741113a20bc19f8e6115e911764ef87231ba655cc36a92c305250e3642a8b7085ff5f4429c41e783ce18fc0f38e2f0c821cc4b9a87370e8223f42b1864483cf114c5a98b7116522d745b782ff0bf61b5426587410f3e240447f887b11625b2c2738093160604043a096fd07d212b405b930b0a71017e0e9857f0b1e15ac02281a500be076c1c6859f03ce10045938b5b16da2c04265839f0806180459b957316d21bbc960890b114617bc38c871b0aba0d24224c3471b3a1a34a89440180c215ac3a683910802110e1f28ae488030f7c1f28adc87bf1d042cf81db105e1caa1c8c741076a15ac235836b113a2bcc591840306f64b0c59084e510a5079e0d2838d0b3e076c2b5845316e22ca45ae8b6f16061b542658741073e4cd44ba890111fe157443d88b12d96139ca1d96fd095a04044ff88052a264274859821103ce0eaa1c6c2ff10be18fa17fcb5316e22ca45ae8f2716dd017e0d281d30afe15ac022845310ae167c02f8dd313be55cc14992c112161f4c3918391282a1a02149ca9b0c0a2d5a030c7630ede2bfa02fcb7112a22ca44aa8b5d15422c0c5b786d509961da41cf874108021e7c4ba890111fe1c6c43d884d1162139cb65838d00be5bf4a1d8101095a0a4c030426b8d7e1c320f3c1b727da090c34a848919860aa40f340fd82ee05d4016808101d501164198044819307fc87540458bf203240e984530afe011465280030f920fac740930f07a23a2c35a8d1b1b6a0e7c07e887711ce515461d826b107a105a135cdb50c7636ac1b6825f0d0a1d7439c826b102613ca07ed2210c024b046c29573082d01160e9858f0192011407e80030f920d34bc393ed06ee06dc0dc821104a6150401c40fd87520d34bc384e506e64ab4a51846e808b074c2c780c9008a000c1d588b50cc65cb437d404583a6163c064834d0cae1f24bab82430d2a03f432d82a929465254bcd8ee7008a3b5cc4789e724ed079e232826281fb62bc1d140d9af4e11ca064c5f903b6074c2c780c9037e076c22e40c98002074c2c6857f0b1e1e6c07e80c90dc20afc06c81e706665c34b758449015a58b417541e7857e076c17f842908860f2c47b81e724e90bfe0ed82fe81b3000415f86e10f36076c06c970b0e7a0f1426a842906665bac62a97b32c5a1df4175847d2c960f7a064c0010f360e8c06480cb300600c404284c488fb00040e285c1048e1b6cb0840fd83a6163c0ed92ad01fa1b8415f847d06665bacb1682e888fb00040e9858f01fa1b840ed92ad1046076c06c842927f103f600081db255a1e6c2b5972d119211f416280fd311e5b4c91e92cd0112131636d846e81fb00042cf81db0a261e5409a85c114ba091c36d961101fa131223ed72d03b610a426693a708f91336b9681db0f2a00b426644c5898a323c53944cd899a309a23ec47d134123261f584a8899b00043cd81db1de249dc4d094950d7e238423e44a9899a12a20e9c1d310671f0c318453187a22f12133c0010f320344416808501061ba20b8d72d02e1074e0e985f90c6214c41338b7116b62db41c88b0101e6100c1cf8833115f180459b48338abe55cc5b492c1121e243446388b10c762d8c36d93970d0a1c1c9a3929915a90e465ad8605153d099e2fc85310abe074c1c882670d771aec6aa8741266a23e491088331caa180443a4833aae620cc349c3d315e1099e2fc855f0ad61a4c133874d0ec61d0444e8b1f15e61804201839f163252cc3c395730d0a2c8c79698b1258522763a0876303b6167c99a88f9244220bcc1a88fd2e6206943958873965e2bec37a93408e571d0499a88f9114223fc458884d120221ec26586010bde2bd438d855d08061caa417d33511f24884c1a882f11f91d365928b590faa2bfc36a84cb2ae6100c5b392c12586242c38c874d114617bc57581a52f0e0a52133c5f90d02277c1338723963e181454742678daa1d042af957304ce1c8c302939316ad1c8e3a0933511f2488436a8763153660d439192c28d032d643028a9c8723074c5b78b290e824cd447f884d116234fc0e98b6f0a6217e458196fd0ed20e7c3428f2d137a1dec1b58681258a2bbc135815d06820e42298c1d30a6218fc5b8453183a614c443988878e621b4c43ac3d3161921ce1e98b168a63215c298885f9c5e3abc39887410e6e4cd447c9221306a270447e47318e622d62298cb5d16a6156c7178531034a207c28b485790ae19063208a950bfa2a5a42bc6431541215628b978718191cde39b8b1e90a71b5c36a8aaa8fab2d643008b34852b0fa455c41d383a61f2400185f90abe0a542a8843f27fe0fac1e887d5107b55cc41e47d59b56346c6da87d510822fa427942958002074c00185f901621f24a5a855f0f361a4c345836b2eae1d8471183eb10a64d6c1f387a5121e231c14a86e1057e4fb4bc3971b042224c42e08f3524c5214e72b97971bce) (ReplayFast.packedGroup 6 0x5e020e4c045029a07242a781bf0f32186c2aa864506a511760df942b02ee332c9b78562839301142a78045019a053430d92d3256a1e3c9f287990bf215542a995890d621eec24b86450e3e1cbc22e863b038a07245ec8bcd17e22eac5ff8b8b09921b5423c85452302445481686b3a70e45120e4d2b5038a28dc2c786b30d76072462d870283931d342fd81c917511d365d281c9873e0722381c98507911ace38487030cbe1aec3a685fb17522fcc5fa86b317111d365d28bdd170e1acc5ed46bb97be17ec5fb463ba8560e8a22ed2b5255a5b4c68283c1098a61046ed8656829b053435d8b5b008a153c2fc80cd08ba000c3e486bb029a01142998e4f1bba37fc6a886f51c963a2c1b58e4726820e7c487890d10f622c431d8e4309ca48d462e445d8d760534022874d0a8e1174601474d8d76053472746fda782376a35dc14d008a151c2a783eb16ba2c7c5978b5915f61b5437a874127e64d0232ecf290989119616387d087230e4453b43df821e4e321c8c1ff25350536022814d07222dc42a388ae87230534022861b0a66151c2a785f90ad638bc2af865d0faa1d8c35d860113be2c641c8846507bd19762fc8b2916722dbc36a8741266a240447f887b11625b0c2298b032dfa60541cf8685162e3cb44de8b6506d6508432683ab0cba464a0a6c0450a9e0fac022814d1d02151c3008e208003000437e40d180020342208c00108211cd600087348e97000441c473d800224422d8c0010b611ce60008cbe8e6f000479547318002308a395c00112dd1c6e0008a5086fb00041be42e380020b8a38cc0011d7107ae00081ea8daf0004b8546d380023aea166c00105990c3e000830e8d970004bb646b580022712346c00130051a2e0008c6e8d03000450c467d8002615a337c0011315012e000804a870f00041c3431180020c42281c0010a05198e00096748cb700045bf4169800205a2322c0011059190600098b48c7f0004b6245ef800224c22ddc001256d163600092cc8b030004b6b457f800254a22b1c0012e19157600085808a9700049be454180025b32282c0010d1513f6000962e89e70004b0a44e78002589209ec001027913560009636899b0004b0844c580022a8a246c0010b7504e6000813888e70004a954449800254ba221c00129e510f60008504882f0004a52440d800213f2192c00111e50c2e00088e08267000409943078002237a176c00124c50b6600086ca8483000439e414d800217e42b583eb008a186c3cd814d0482076c00187c9069a51641b5859f0ec2151c16c890d121622c445182ed034a10f2176c6011b7e381c7028d312ede1bbc201839f0e321c6c2ae84490f0d0b6630084731c0909060a683eb019a06b6302847c829b00043cd85f907d601140d680030f920dacbcb82bf2f0e05349f641ad87d6011460885470c06382a0a6c6e104225b7c17683870b8103362a3804480cb114cb654045808a17c40a6806516b62cf406687ad048103365ae8875019a23e491081ad152e0b6447e976710e50b663d98afa835b102430692c10c162cbc5ab9433169103361f493f115662d541f284e515c90196419814d008a17c40328b71168a06b458a88af16e2181454f83fd2ece2b5415c86f716da1d8c9c0938b306a033423b890f121a20fc46388b1060e0c94bbb868511d619bc5a8943116d106b65b88b6d0ec622bc00086df099e4e0496692b7019a23f455d86f7080e2aa4c1a4065829a011420b84c500ca06b411dc6011ca906b630285fd27024e2c0668477081a50c40d6976704761d8c3b58b6684771d2c22186ef07a62b0c20398352586526448786ab0d0a20fc11d8e6880cb0004022814d082e13142f8879b0dbe0c2c717860113be2cd457a867d08060e7c56f806501620d34342848d16661deca1082d90d16238c936856709de26642c5448d86f60fa459884e515590c2e00086df0bfa1e6c26793812d9a4b3494f80cd056623f437b84cd2862101c246983507d2243c55b883f061609bc55344cd87d22ac2262c5f1098a0f4c58444c5800217c42fe8b3b16861d043008b2b28622a1c95b8b4125861b5c5574417808a17c40a6838f0c6110363698b4e871b605c6c541af835e3002120c6a90c61079eac4801e829b20cc0a641b19bea34a46f4840d1af5053602285f103ce0e341f581b1082e3a2c6018e4b0ec605346a88dff08061bd494e890f118e09041248cb08483354400183e718ba0b64272877b0482390a20bc04507d606c41c681e71d16102420b845d8c1a37fa20bc0012866133c72386ef2582243c9c08b7f107e033495b8cb110f231720d8c3eb071a079c02285f10c0a18c40d88417045e18046c298151a61105ea19938b08ee3294bb3935b045e1d8c3d2890f118e13cc20b83d1260e4afa117c3d11b6906c60a6847d19221d8c0d8890f118e1314300822f04923272117c00307ce313c16c84e50ef6380cb878e0483630004c1a860108e63274702822f08322dfc22e88aa829b00043cd9433099e4e2c73396cd091a4adc16482cb2e66336c01c96a9099a000c2a581b702da245c0a68a691dda06c2266c001256e133c36f92cd18162e345c08bb304de08e2262c6011a610b66000868b069a1e6c16c447d8c022f82239c6ef0c024d04698445daf3e1c1ca91444387a62102200cc01035e2f9a16cd78705b2))) (q (ReplayFast.packedGroup 6 0x1e742fc8dc11bb60c0c0df8e490cb503a61a580010bce16142f8861502e207249f292d304ce03a4603878d11a21eac54841c982e20d2c00085e70bd2215c0e48429048639cc9f683ab14e1090e3ce8656839318543ce8f190cad05c61a5879b0002179c2c285f10c2a50440b893e50f764b4c0748c07038a07241e082d90dc21b6c2598759196a090c155871481d34f940748083021a1ba20b8c0010b0a17c4a0881710852215c6ed964b072105c600085850be2185478c81710f56215a1a5c001037e179c2c285e90c2a0e341ce93e50f76108473a834b03550e762128e4110021be21c6c1bf0c2a504407181c5084a108418b93e529fe0d2e38a93b314e10ca62f584c32af903a607780e90062029c24a43038dfa3702176c4bf0dd10b1e58b83f71605038e22a80e2856f5af423296bd058e17f43028bd6856b02c4b8e427f861e1c4a13ec6e105d905869458a2d02c105060a08bd50bf62f920acc1590d760ca42fd834a84771a8c3864223916636c401c415b8ace09fc0ad41e787fa39aa0d8c3d3177105662ff8603036105062ff86031bd1030e1a182b6800300040618159019a1f04a7a93e502821e8457d8b572b121eec4db8b49083a2cbc3e68b0c819b056406180010be603345ae8afb03ce2bec3e28b3d135a2b945ac839d075647ac2e68b4904fa1c0a0f9c9ad0005079e58683bb16b1056606180010be603340ac87c129ea4f943d095890f7626dc20e84c90cba17ec31d41a3814e0b620acc001019a05643e285f303e626dc11d415980021f1400080cd02b200042f980c3019a26b41d581e725c60afca3e82110c62147cb6f984103460c0a0f3c9ad03ce0944111860107c22ab2111c60115bd079e4db89da82b326b42f9814c82831f044b181e6819b030c00189ad0001030e00085f302b2030c066840516190336061800102b217cc20083d1000203340ac81bf0f2e17d43e086dd0a62030c0a095891b26368c2e6852a82831f042f9838c8187030c00081590be636cc00080cd01860f3c06180cd02b256242ff8b0a818700043cb85f5019a1f040ac86dd0a6256240df85f30282088c5e48bcb01862f3a111c5f50be606a4111912707a2562415a414180021e5c2fa80cd0f82056436e8531037e0f44ac487c10d5a05045dd85fb0eb90506ac487c103525dd41f388a5111e0f8c3a581410d651d2e619989f19a51ace66b989f18711ab6ac485f3177217fc6c445318e9660ea202cb3d17822d621e7c3cd079e1f0447d8405313e129e2ff8ae2856b35a46b985cd1ad5056600080cd0f8217d42f98045004605dcac481590e9a011415a83e716f90ad602286dd3076008c15a83e319c10ad6022802307c6088c6108cc918d233d419380b502be3f5c64c8fee82b3000406687c10be617d4022802302b20ad454283e115110ad600080cd02b256242fa82b50bfe2c7215ac0010be617d406687c1008a008cac4815902ee1e8425382b507c210162ff8ab0856b132c2028793154a2b6415a83270db220ec3f18ae8894f17fc59d4159800203343e085f50be6129c1f38158894f56243e0804500460f9c1f185ff183d05de3e092d282b3011401183e316e5033600087c5019a05640bb8b0d094e14c20bbc001019a05643e28531059e627c0bb8a8d0d070f34544417782ee18141e686ac8a631b743e280dba89a036a0bbc605162d05663e2853102b22ef40bb8bbd07b62df20acc531037e1f142fa85f30d661da4c4f8c31034e104c34182232246449c0ac84270ae23c64a22808f22491a0e3e285f30d0505663e2989f037e448c853842702b2621c9b794448ed317d43e285311cda1b746b68c35044602d4c1d8ffa8d67369c35982cf07ae1a92359c3db18bd14c629886b307a21f14300875d8c62151c5db46b387a22f1a298c1bf0f8a607a066c0010f8a14c406686b28e9b2b94381c3e115651ace4db89de819b000435985f50f8a01141f189ad01991ace00085310bea1f1402289ad0c0a1acc1f687c50c0226dc5ca46b38f8a1804318854716ed1a0e30686310a8e37aa298c5f5135a17cc0a687c5008a26b4bad44a7b13e62ea0bbd89f079a2e620a6cb4701e7129c5b74023ae26008a066c3e718410116b8986eb057e51f4bb4883501060a9c6454023a4761a0ca334001808a186c0a693e5000253d406695890a8e153c00f817700462da4580853116a1008e32e80f30e820f4c4208b0715e22c1446180228cbb2d9c57f8b13166a1f345a74531966e1f3458a417795aa0f4c56140cd8c36258a000c14d008a0334000853111521ac430d87bb08421cb438f85470aa656242a787990e0650acabb8177006a17e42cc936f08de1b6c6f98a708c772bd44608b068a63000406680450c3605349f2879925a615542a995890a8e153c24b8645256a14c4abb817502ee021c9b7865d14e114c60e28a9f15362a54548847912c246041f486b32229000600081be89932d3c57c8b3b183a2c2a22ec0f316a1000606680450c3605343cc92d31c1e151cac4854f0f7634141e081c900021314a998ddb153e0fa454241c9a55a5b4a061c5cd01850336066814d0f32011430d81c90aaa56242a787bb0c8a132431d842108ba14c4381c1c526d6158c2a8463ba5a618ec95a81c518062f842fd8bf889931eec3cc92ad037e0f7c68296d30782000426295331bb6) (q (ReplayFast.packedGroup 6 0x4c87f80570b9600040c88021041250ac91e824a8043004c87f80570b9600048089079002e092c00cc1350406500200bc01321fe015c2e580010c3a472428d84ab2856573c2b781db0b1e44cc8e184df1e11004e0099169239e005c8e486150032000401295c703ae404200cc013239e005c8e486152396169400083ed1279005e02091cb0956008483c8019002645a41c891cf0002016c4f791c50ad6169c00b95128083008483c8019002645a48e7963d0b0a066c899851b297e167c2d595992389008600c801322d204141c891cf1ece0154010961708e6592c08480010af61404b1e819b2f0e470c8998041003e0b7c0da828b0f9e4712020c013239e008400c964b0a02470c0208055000215ec0588f67299204cc08f819b021245a40be83910b3e178c2da81632c764714406828b029d008602a80190026473c808809900423c5a04cc0550032004c8b481050a6605f41c891cf044a207498480992cb602e48e184db0b1e59748e28631036a58f489940998026473c0499133004358f40004019802645a408291cf02fa0e447b28f61218a048400c901117a6089493d881b103a20843f8880726121ff443892572b8205142ab877506821d4c3f287e71116008483c80550002172c2ba84a519010086b4e869b2ca2024426e84e111ea02da00cd0c50242004c8b4810507223d947b0801923960084b41900d038e206c98881b52c0e49ec3f885a90b5a47141a08753096a1f94445857505be0a2c1cd91b9034229e422540218026473c8b48f67226605ec2cf85ab238a0084239964b042617c48df843323720684acc4021802605ec2d685a9024245a4082817d07223d947b090790a360d7c112927b0afa206c40e80990fe2218cb5b87fd08fe05141a088db0ea6211c48587d70f660084308435f802607548b4417b802645a4082817d0722234c403881b03aa089200cc0130a66172c318401386be47240099133024a473c30c91cb03ea16942559513009215ac404880d261220543fb8019218a63240bd90112cd2140404d965d150105ee09280ff01260734aea81b307aa1fa200cd1cf0c32472c2d28013226604940fa8049101a1fdc1af91c90956544c2b5819713de05ec80880ff0032042c225cc7b20f100662558181009e169402488072a1a0a2c4068871130214ec26f91c314d24b5c8e291d10a2a1a3c00c417ba39e18648e58013226604942d2835f239212ac0fa95130ad6546c0168049101a21c4b3084db2de2269483c41658062112c6354013a39e05ec83c81650026470c1af91c90c32333c8e590c503fa16942558ec482f7473c0bd82050d12042cb5c90c51ece198c808815d0c3206fc2e092d303b2215a0bdc2050d121ec400991c3088e149c0df86550b1905962b591cf2e06431400991c306be472430c91cb0b4a12ac0b290791bc607f423d88d3238a2034b2e887109b65bc20b2d703218a47247b3810b040a198c3d890110a2603fc0b284db2e9a5a7a0b2c4ab0b4a04840bd803d009e14d497a8e93110a202c0b283a124aa46e2009c4530b2e004cc648619239d004e2cb90c502f60d7c8e485eb1ece18ec0098663202203fc8e786190a3e472a009c35f239218ec2f584a520f2378c29a8885110221943f88459002607f406b463b8a261ec428d90788b2f5c0c2b5835f239217ac252859720f2378c0fe851b2c8517ae26d84df30aa40422cbc12f040a51aa2b3d64b0886585a295c219042e568c18c840c87230e440f490fe872308841c880570002473a1c8c19503b6078c91e913286bf18748e741498242539c1af98bc81b3044492a91cf01b206740a494d70be261520a4c61d239218648e584ab00060d8c8998a6721fe082410595cf078a46fc2f98551003e5e141c840d9833a0444862852b2266048c8e7861d0c3208ac8e491cb03b6000c0c384ab06ae03640a48a670ff643fc3f8820920f2378c63d40d98ad66324b33850100620364065452ba39e3d9c331907902225b7c8e4851b1bc60274b34985509b6431492a86190406472cc6490ff030e147e2d28d8089ef13dc83e851520fd13de28d8b4c89d316948f044b3831a281a24ac5551495119636f84cf269613f4171958a88ab0fb47174417822627d2182c6f304de0c1209cc13924f11016000862c871b0a841c644018f8a0ff6951804487db015c9b2432986521f221edc3fd1baa1f141fe8dd507b626b466f43db963a0f6c1fe8dd506ae000c1f6804518810fb61f68b1c87b72c746b583fd1baa0f5c66f83db313e31021fec3eb16390fde000862a8347081cbc340f1a7de068c07843cf879e307456c83d5154d0f3e57083d5155d0e7656183d310850e46a2383f8871b537c4c6434b8ac6108a194c003138619da160c197032225fa133c7210e66165a121c53d099e14b436f87990f861b4c99e41c985823a6a0d8c1b120b2078c83341b183da07dc89441af89ee13a416c4171842e086420f80ec82b335fc58b86c11b4d03a600080e902e21e6430a8ccd27ca0bb406887bb03921e742fc86df0a224b3c19484170f1a130c351819b1a9e4f9466694f12bfe0564969833d09ca22d437d4159836205640d741c98c2a33349f282ed0f7650443ce85f90dbe105c6ed41718f3a05c400080e90bf207240cd8328839307243cd8511056d07260df839c82e3000407495ff2822) (ReplayFast.packedGroup 6 0xf240c4928b02c21b24ad481b506e20a9c19e854d1596164438640258f7602c436f87990b0200943bb868a804b00743cc86df07820b642688581069a601c71180252e361a0419c833b025e349ca7885870809009600e86df251656a41b98371025e0a9c01c833d0a9a095c042823a803b00941f5801c804b009400e802707a22792013c02500e601c402d8055004e08ac2e38a11187a01c400e80730456016c02a80570f921704311862511a1009e013934d004a016c02a80570b8e31145278a110c022a0a013c025003a0f8c4d9978707ce25f2012c025118a0f4400e4025803a07cc03780b113aa009c01281bd290101be03880250f8a4a8c062934d00ea01cc1d98027003a0554038822b00aa015c65681c5116900a63688144803b08944a787c5044a253c00e805b00aa559ca3785c70c32115200ec22d07ea08944a7879700e601c402d802900ea01dc495801d0dd608bc91d945b313e20d43d489430e3e252c493818d00de0d041ce86672aba2512117c2250f8a253a037c2bb05d20344177401d80e601d41d8806f003a24ac116807100aa015c03a8a71067a252c5f1839f083208cc48e406f923e01cc038807500ee01bc1f0892680df01d40398225129e0ec400e8be30dba255c3c88071004a491c48f892b004e00a43388e2700de0ad40ab87050e0e098c2fb8641175a274434b8933073a251436c84dd0a8901be0588225129e01cc013802900ea389c1b8815704c60e54371858f0cbd0076495822d00e601c402a805700ea01dc4a583b1073e08bc3da979300de0072117c07500e60ec44a5822d044a253c0388a71067a106c4ea961f125e02c41e7422d927e08b44ab805b00aa171c3008934845b08944a787c10f75089602d80550b8e24d4112895712561bd49a0890d116208b4303893c845b0fb44a585cb287908960388073044a08ac48e87c300aa015c6ed42258f861eec20e83d3125d07ee1c58dc083cb53dca0485950b7e1d6c12341c78c1a08b20bdd78f03d22b42070c77b2576514cbf382a5098617942a4808d0d62171c294972501c2042c08686bd29fe53c421481e4827f07ec61e81c711f6320c09f81fb187a53d43dd87b70e5e05ec0ca839f07ea0e740a78e23044a0d14117939d1762199c1e98b68845f2874a0394f1136d0896582884104de469450e82b5047e097c42c8bb083f70a6c0bd41c7989a0fac11741b58d2e5ec20cad58904861f0c9f28f30831b0e7c1cc800882f7096c61e8550818f0454063413f83063c1409f87c32702133c3cc986b0f764d2c47d82af290a0b8c798413f9e0a1e64358871f0e5e1cb43bc817b2a961efc36e87bb083a17cc8d1813f003e2bec3428afd09922bdc5798aff0ab209ca0bdc17b187a1ac43bc801f1601060e3e194f482f730f43e188fb19061a4a09fc5471cee1b6cb09933d0d421a7cc2d8773174e10141098215192a52140cd8993027e17bc45982dd05b614a4798965d0a1d05d6058891b048105be37682bd05b1053e27a814f089a2c520a7c44d07ca0f4c56d41398dc20ccc92f823505d1002694a83dd2562341c3d4867519ae04e45cd8aeb034e053c68092b11a0e4a541ee8cfb251217d46788ce300125dd20a7d2b11a0e4a5491d41478d1a3fb20a2c55909964f5a09cc00315d504862e08dc90abe624c9e94105a2ee078c89c40ff8eae60c206cc1390b725042061c191041650ac0b7835106e502e638f8eb6813310dc006404189565432016c9df2c322d743018b388043549ca56401780060e7200acc751965004e07b81fb07dd00368e7801321fe00348e586192bce45a486281d5002e00348e5861922d2004c87f95e7218a060c30a91c9020a0e44112881b104221ac43880150bbe178c2db91c50a2a5954b4b96350712470a00ac017001a472c30c91690722005454a4017801a472c00990ff032a167c0ba8015801a472c30c86152392004c87f95e7218a005483c961b124245a408283910306089441088710042026c08480170a2638bca7a95a28043004c87f800d2396186430a91c92bce431400a90792c3624848b48105072244cc091927b0ad6060c112881d2612065480882830fd612ec26d845b08d9005eb25966709b659048e14015a2d2004c87f8195002a593489940158306071c728400d802643fc02b85cb0002187400a859f0b424714ac8801321fe285489991c9095606442e58f67218a00f40c38123002e404408884e7001a41e46f1851b03ee52b43fa87ff0fc20a2c04c8a693192051a00bc03d002643fc50a91332392064407f81cd002e076c1148209001a41e428d94ad2ca61fd48e187e1051629a200bc01328e243fa00ac01321fe015c2e5800103220054101923c802b008400990ff00ae172c000861d005a404400a942b002e082483c4015a26640448e484ab002643fc0c885cb218a061c09188050ad615ccc64856d002a41e408582090455005609180930a3607dc3ec80152ca2184c26d84dd09c21fd43f9965d10c21ffc40a91c52fae06cc0618480805b44cc00990ff00ae172c000861d239212ac7b384e720f2378c28d809703ee12f406b4021802643fc02b85cb000218748e484ab1ece008427390791bc6146c0209133012e07dc78480d709b61fd4b30889b005a0264a8d856b01b217540c691b88133073c8624041826a027410181bc8043))))) (q (q (q (ReplayFast.packedGroup 6 0x61c6e68b290ab2286a0c3c0291116001c04a82ff06c21f7a014c02905fe0252014c095076a0f6404a83430ea218dc3c985590fca053400382d711425f0426586490d0a061c3ed866b16d627f45a99453167214645b7877f0051061e04a800705ae22841a187510c6e1e4c2ac87e52f820acc15c839d052e1bac2ac814d0c9a0254324823f0ea2061c2ba889110f65184057833305d5061e3bf8b6e800f001c35b83a51142061c6e697ff1651061e1d280070d6e1aac04a8343052e0b3c0a6875105fe228431b87930ab2115c24e94410f7a5f043f28463117e168c3bf887d1126138c0c3810104e2176a003c095000e156417f4007812a0d0c3a886370f260e9400387e4874b025445b82d728820bfe1eb8b4685af0f5c5944007812a0f5c594809507ae22840a686370f26132c36887db168e115ca2087bd3016001c45f84af0b4621f427181010a320bfa14bc0952eb65d4a118c0e12ae5053604a814d046209161f28e2c8463053404a84b5168e0f5c6c8414d812a05340e9c3e31651053604a93a3117e224c22b85591436053204acce519e602549d188b71142074a04acce519e6025445381d3aeea2bbc00181d2812b1a143238cf313c61b4422b84cb136a26e445e887b2882138ca308297020212b41228095104a08c441388290fba1fb40c380b71116000c450986d173d091667984570da221eca3084cb09c6040429988bd2882191c4f189b5137218dc4b685190a724cac12288831a164c2441581871116228472682d72ba9061e2ac84570fbe061c2ba42458f8a1b74386423184622094122418d831a2bfc0c683a515b10c1647e8b03060a2daa25ac9ad08ab12d412087970c0a18042fe87c509762fac0bb8b9717aa10041d28cdb0a222de422a80b5189112ee3e280031676094459544b5a8de113e5a383e319e510169459744875b519c1fb89c284ff133c2c641838e8a1d1c3a18cee82e712246e38000808f1f0c0234147af2a13642278592808f53d40b986dd2ace051c2cf8799037e060c1d6861d27ca1eec4c7871304fe0c5c02385c70bfe18246be43ad80025044a7f87bb062e07120c1c1bf2ace17cc36e84db0f3214c40c181470b3e2e84202839f075a0004666861529e2263c4768cac875b060c0a395670be62ee42e6840517421b7426d87990a62167ca38861d0c321eec78c871316ea0cd418980b5280e384a0c1c14729ea12d20b9c3ad028e05cca7a85fb0bfe2eda0b9c147030605cc25acbc30bfe368a0b9c183028e0eb40b983ad0306051c3a093350bfe23fc5d093e511622104b7e86850d0e584c5df43ad875a36920b9c5ff1789051e25a88fb1b36051cb828d88828f23ec6c994f517761e6458581bf028e0b3c1f1874a828f2c2c2ac81a92ede229c43d84cb09b630cc05a81731b2a1b8c0a344b591f60fac58544a587d60e72249c00307c60f445c943bb97260eec5c84489ae0a51ea240c3691e8111fe89181cf216911eec4f83f729d1118e3a7936d0ae909c6138889888b7043c35a445588aa33741f18b1a8087154c02144559ae226b46e54395850e0e544c24241967a09044d6845484832cf41f18cec80b75c9c1a680b1058a1e6c370827d066602ccb8a93e900b601ccb23824114ca0c7a22cd3ed0ee1104e1da81db0826069c0df914088ab0fac70d44519a2e2d62226c22d0dd1112e2ef844b2b122d1a225c5df1686172c3b18a87089611344739221253a4b045a086f501c22caa226c76324461e1457089ad1689112e2ef8a8716861d8c2e5868508964a74226890d168a22c491189ad15c111362ef8b430e821a1422585cb1a7a0d1a225c6ef0dea2d04a298b2a81c3123c0704443895612bc90543dd8d7e043c18541778896110c54d8405153e0f7448088bd02ee586442b9431305e514cc408a8f15321a149d18a928887101454f83dd11f248840bb84431541112e0bb85472c31110e6e992c0880b26b4544840507c22a12202c401151a26b434143f78c36187c30b83ce87db08fc32943dd8f3a0fa49f88a8515320f7427283f287bb1e74249437fa7da5e1c05887990dc2160434541778f8605d202bc057088505d60ba88fb152905d60ba8a9f27ca1e641e98a8d25a60fa4542827d152e1b842cf85fb152212542a391a306160dfa0bac7bf0f6e2a5c3c997051526562454a85570f7e1d843bb8a9d151636cc54d87452b0605dc54485d70739007600e817487ab007420243cf803a0fda0e4c01d0391088e00e8222835700740d540cd803a0332074c01d01d1000600e80008767007440f439b803a12221cac01d09810e4600e8970871700744d34389803a227a1afc01d144d0d1600e8508868300743b9433d803a3ba2197c01d1dd90c9600e8ec685df007474842e3803a153216fc01d1ce50b6e00e832e857b0074b9e42a5803a349a14dc01d1b850a0e00e845084e700743404059803a016212fc01d1089096e00e883084af00742c1424b803a316a121c01d127508ee00e94b6846700742f7422f803a118a116c01d1251089600e891a83e7007429b41b5803a24620b0c01d25ad051600e8914811b00744844077803a0c9203ac01d11c501ce00e88d480e30074466406f803a232a02dc01d1165015e00e88aa8073007401c4055803a0232012c7c30049009e5f79508804b54d400e834d300e1b7c012951d2f0e) (ReplayFast.packedGroup 6 0x10044ac8ce7084a23bc6c981bf07b6069c4f8434581d218ba19ecbf10f8a12a413ac3eb10ad097e12f82750c0a182c629427598be17fc62c425f97062df42fe8b7a84a309d4577987f04ea2b94577835b04be0cf4576827507ee2b94577860504a205da19ec27515de002419e8ae7068a2ba41bd8ad8867b0cf457180090e8209d412f83f715de60bcb098ae90d0a0d2456c433d95ca09d42fe8aee84bf0cf4c618aed04be2b742dd83ae84bf002457286d504ea2bbc3b187410bfa4cd457188f924420d14c1a860515d20e740bb92c307ea097a19ecaa50a8e0cf41f48aec86b717f4571434584ea2bbc2a38ae50bfa181457181770dca038473c834100510cf6c1886dd0f8a2564b828755307655445178adc84eb1f0c13a413f8f6e1ddc09f427584ea2b64ac48ae312c653d49f28adb073a2ba409f87cd15bd09d613a8ae4865317fc0bb427582ee562425342218f864b3a05dc7c32a6902be05786eb0f5102be26d87a7015e088405d80af0442607405782211c1a1e9cb0e94d881775cb405d827481ff1e9c2448632815f0ca40579189067a1e9c07f8d10867b4624194833d0f4e000c05a84db2e0a4f34ba7847513764e6c22a433d8f4e1db2194c4db0ce64622187c119022e1c4a14bc701061d05fe0fa8296829305fc0a4431d82ba13a206dc0db0aa10c6602b8e1882fb1d6c0be43158e4a12f2178c11b06f90b060cf82c085df000c1d442e58942110a166c6c707b9033630a80cc8307060c4ca42bb8c2a0e6a147c6e105dd0a1602b8c5084cf099c26b428187820cf212bc1991ddd088e337871883bb1b7c28341d9a3ae0d6c8ca417d88d20cbcb394171a1b20d748f6416f87061e8a0b2d3eb0e6d058e12b81b50c5104ce8eb91f90f0647f208fd141039e434a081d02503b2434a060c60519a900ce4df8157006628b41ec409ba4be4fac18f406b888e059202bc06b2c2e040ca3c805708e638ac3cc8eff1f0605642048ca480af01acb0b810328f2030402b809b0f320fe47c141098c4a47ea04dd64b2b46133cb0b8003016251e4376809b021205bc166853d044e4b649c5849d088e29a4111817d07b205446cc40c193d2047a02bc06b2c96585c081846300ae1b14113816280af585cb2586ed000605c415d80b10136159c02b84d106a205f40cb81330182022c24e877b050a0ad4170831c82fb000c1a8829b06e60964a03416380061bb406092650502127208fc11f000601acb0b810328f245ec0b18d2a823f000c0359617020651e41108e251a56047c0b1c163043105c69f483152e35058e05896170212592cac8818f2b9e12f409880c12cae0fe2098c08b0bc2090a08fc1cb227d040e03596172c96026c08481310006083410a9787023e108c035964b020604c4106961700061bb418b831905d234ac1b381cb19fd04c69288472820701ac04d81092c963bfc239820d042a040c08fc19502e1040e0358eff08e60834894821521ca05f4027961700065e1c0ed964b084625ec917831b1bfa14ac8988103225a5c6c8a18345228e0a3c08f969102622034178406b975e058c23f806b03ba44c4106913f032e56a42159136853b177c09041e78c02079a0eec06b02c60834216913e82c711fc6d78bae80d701ac5d7413199060ca2035c06b08fe042c0cb8c9280f71ca439985c280d711fc5d7810b032e0b9403d806b08620c541c6407b88fe2ebc085806b054604c492a95fb00060d9ca54406b898611fc0ee80b1175e042c0cb941f00f612d40278125053a0d8c1b392550c4e18940ed801f0976167c2e0818102c6550440688071dc617442b5951b0cca52a4ad494a3006a11c4145806b139659dc4c1902e853b11fc0ee8baf00f6507c08584c30702189414e8490886307442184491832e170400f822a8703076c0d481a72856344c1c08e3c853b12ec08e81dd08fe2ebc0cb810b06ae12444468d41053a1e0c23184b5024a296440784c1234d124623f8baf032e042c0ee80b106e20f64a9f873b2a3601ec9758593044a12c411580e50b861242020c807008113061c0910b070a47520eec47f09820da41d581dd000622d4bb944c1898211fa261c1d1207113060cb810b05c912f6396855f09a912ee0e89032896b07447ef449d8006507c00f447f88fe12740e88fd0893b073c23fd0af03b23faa231c10b04122e8a22ec4f32b45113ea50822a8863403c811843120350df632284ed06f9037e07a851b01bd0fc625c8a232daa11b21ecc35106e10f5e33c813c854f0a9c03843a58f9238ba0f2c55f03c90e6e30e800082c30abc0b04343815e62aa17fc1fd20f50b5e23f81cb03aa42aa060c2db05761bb46c182e90182096402a42b98a0a1092138c5cb04e10a5e09289ce829b05345b24271a8762c0a122c45d2e0a13220e9c9a90735033630e80cc830f1b842f485e70c420b7c388414d800e2d72079c3330576611a003c44f01e6001c4ac8c84812b5c4c1324029819a18aa003c029000e364404a84b5048900a601484570ab2001c04a814d162e000c50d81592f8e222a0a6c02908ae156404a8751029a229c45288bd111e51041b08578829b0a5c01484cb0ab2053404a9775030e074c00180f283a70afc22b817714360fc44488c110dd65dc20c3c6850c8e076c0d4802d0c86514c4de402983a60252003c14d012a001c32680291116)) (q (ReplayFast.packedGroup 6 0xb2c1598001135a08b4155825d018e10e467f41998d7e082c08c85c1111a189c38741698d7e01f4ad483b105621c3c31380b100fa56a435f83b105620d34b00839707820fd403a877b0ec20b1415f82cb056600941d680c7aeee031c0008baf027b0e7404389bd157a0c9c1824087810e0a545b64087810e2d8c1f489ba810f52445b483e9156d01f61a680b1010e020403e813d05960b241628075011a1dec0b4816b04b60f0415a8f29130a164414f8199033a0a042b296d9042d0a7e15f83fe84b705ac1a680b100ea1dec16282bf0102074c14f869506e2065c08d825a853f05ac3bd8081010e02c40ce94a92f36096e4c285910aca609a0b4c13d058a0afc03e8081004a096c0b48199033a5e6c5f78001188e0eba0b4c13d058a0d3415f807d0d2a0dc40cb816884b74fd409ec34d079249dc03e8025027a064e10383d4827b61e41a683c900fa021c012879b2eae0ad4075813d0326063c12d4193827a0dcc0c9825b846e0c7c1c385c0846f028c1db85c0827b4aeca1083df0e120c7a075c34d079249dc058879b062608d4921984d0ef6098c09e805a80fb0204012834d01621e6c38587050dfe01f40cc819306ee151c11b83c903d616040d0975701d60c7c11a9243011a50d20d0d4df2842068211bc193010e0afc16482c51b1a0984a10927f0b81054e165803880fb1bfc012834d01621e6c34a8371031e054c111854f0a8e01f20d0c5210b8101f637f87050e16021c20585c12cba09844cc803728425afa015c037005e08dc26c81ea804b0d346e8819b045a0d340cd807d004a18844c282b114ad00960d0834d0c2a00ac93b83c90c461f2c707825b004a5c643108eb50705096e015987903430d34096819b00fa00ac1629807063e51fc2a383de825b0a8c14f837080fb0ab412d402b869a02c43cd9757025a49dca0f81d30d920b2c0d0819b29ba00ac03e85b10c462ed20d0c34d06e60ddc0d082a9045905a608d8a70825b0d346e885470c465d5c3cd8169025a1002156c2ad12f104b616583c12db20cc4096821688030d346e8862107921004206c5df1129100620e95830a8e0e921ffc34d06e2106408d8dfb07920d341b8811b0d2a2614155822d032e29c208dc11b15810d261a487c506920feeac183aa86930fec1d5834d033a501cad4949505620d2435f87110c4e26121fdc19d280e56a41588551143a189cb7543dd87560fd4163972700bd0b1e16384030931017e1ce805f07fe2c0a1d7d5712e4e0d341ce875f0c9e0a221d0d0d306c246521c0d53727950c6632b8176862310843dd4267833a099a0bfc51107ee25da092c00304a1041e1fd825080930c640c8861f1fc2067c18c861f206a04940ce81070632187430f800d044e02241ee819702fe3f2473890170956169453380490ae22034815887110de0e0426d84ff09de5bc41888fbc82ff0c6430e861f20620f7409285a50092203443781070632187c0068227032e05e42558a671fa615c41d78e85007a40ac27f817f09de0c447e141078632067c083861f2069041e1d0810706320f740c8819d032e05e4255861f1fc23f4c80f804f024a00f414c85a527310e8618c83a10c3e40c21d0c61d0633089c0cf903307ba05dc200902f032e069418c8fd1024600f40c88fdf033a406c1ee817902ff03ec255804f0a3616940bf967b07424e62200c62720710f760fa83dd03223f7a1eec19103ea187c7f043b3a662521418b86e10c7d0e062b58fc90ae2404cb2e846d070240521d7c56b01123f4c2b8902b2cba11b4816838188825bea0f9c51b0a2a42120e0c1f30702000c11581192e9e5a54ba28e8f0e2a0a1c4b981c083e7000cba7969503e65d144c4438180065d3cb4a81f32e8a187cc618988860f41640fe90e485d34f9437442678006113a117d57111ad050686190bf05f640fa008c09501360e3420c820d045e082cbc381db2e2e1864312814129be0042117c2bf01360e341058913012a5e1c001841d076638ba0a0c19d11c9026e15f809507920d54a8e82730816044415f809507921c9c397822b033e026c30f947d00961cecba7879b2f0e0c1c06285f900621664483846e81370afc04a83c90e761cbc1aa940108160444115819f0b865d3cb4a879b08e649543939787060e54743b392bd01360994b8a86ed08ea08bc3138d25028108be29f838081370afc04a83c908161e6c08883552a3a1b9c17482230dce1b2c05f822e812b0e342058111040e099c214879b0cc60afcb1f8635141e1a541d786270222026c04a97b32485099e1c6820708160ebc30f81110456067c31a8a0f0d2a61543769597057e1e6c04e85bb0f6a140c133868b1b9205061ee91db02810ebe2058111071a081c115819f057e1e6c1d798548283050412043dd916a1e2c3018638875f103421e8628871b102c08882bf0f3651e49f693f9013a198cb1f8355288e3ce40de8003073a0e3414443a988c217c42cd438d881651e43cd866302220afcb1f944727da02749fc8355037a000c1ce8f390c3e09b21c1cddb02ed0256b4a809487030bbc0bb437d8dbe142a019d67300650dee254881118210d6e956846c85ff0bfc8804349a4ee161c1e4433daf5a11b425c862884eb0b7ca99425f800218ca0d3c1a704be0f9c42b41a797e20cf415b85471c661b84b95870d0812215c13a8e312e0a) (q (ReplayFast.packedGroup 6 0x47d486a92190f86073c1ee8ef9020d074e18181768257153c05d82af0441027e143809f0255072602b81de838f001cb9c40658bbe00a4000853300ca4f4a0d3c7ad034d056e11892bb091e056a0dacaa7000e0fac6164183a7da5e1c103802482c7001c9878e8082b31b7c4d5854f2a6a322428383372e85054e2f18485109208242e0414d800e15420a1c5470f863c641884127800e000c12884f500b9027604e96ab292a0a92087c127021d03fe0e493ea818f07cc843851d23e503062e78153079502d602f97f1058d02be0b583f52f0a01dc00c80af085647b2057c3ab0f4e507c21f407787ea462448184332b5247b2022c0550d3a09d2011c0b127da01dcbc34007a8de001a005c71329fe0e6a004c54729f6468a003c7c5254602bc4d68023016a5c14003800912ba1f14063818d04a2060c060836123263b0c8ee800b0ec60112063c9ad075503061fd90ce816b5c140e389ad0f8a031c6e380fe808b3de41ac83612e76464c4748ec330421e22011c007135a00243e2800307ce0f8c01180450c0a2dca011c007001226b401140afae0a001c4d6800908aa0e9c011c6050925001e4d6800912ba5c14003814d07c6340a004c0090046317c1f38b5c80471f1405786dd001252c405a87a70be6008c12084510bba06d4c1d81bf03f60c3cb5c84251cb502be00480af18420f8c55940af87ce0f8412840098f8a4a8c05781c70f8a3c643e2989f018e1bac9448241016a0ff416780c1084e05640a180090d49056621381bf216205640da90d2815f1f1405a83fd313e03040578162838f0334c61416399c20f346b640db8c5e18a47478f07033e058a05ac95d0f8a02d44d6800315ca2d5436e970504822bec1cc83e115664a8c15f947d163e5da41d584571d864772060c0c115c902d63e280b508f61b7406d40b5816a0f3409240b5816a000c58640b592ba1f143d3847b296217cc5868c351ada02d41208d9f08ae1f1436e983b2aa240aa060c3cd1619002600180090776104c06041a783b6182c30281a6836b102427841adae5651a20d0c1a1038e37fc0d68e0a8343300c23e8c108017002c5a1419988520f1c77a86c90a59008e1fe8022832744040f4916a82e7100c1cf834682d30fe494d4147803253bc1ea414584c6251c134413dad720dca094c34f2e36094c1b882a30569049e1cb84391d29046e001818c822b0c748f085a12205043e74a842f235d03ae0fa81f7209d03861a6857681ab50ac09a946d188d031e2f98172811f1c44b7589371b41021e0f48fd480fb44fc0e8902280eb123c07098370a5e1704a9083ce80b71e6c05181b9015610a414b831e805709740be8054804b00941a6800f00561c5425f805b033601d404194f1005629c203ac0550496295a02dc34d001e00ac38a8033933634da015c02b069a0ab4058802500b658f42c29787079200cc79495ff2b1205142dc821728fd016e007862e80670d34156810d290a3ca493b402b804a0d341b982ad29e1009612f800f801e016c03a811924aa09dc34a400f8c4e1bfc382870b009a00cc012802b0d2a01d4b918079061a01f4043843b0bb22ad4939917121d63c2c82f8f0f22ea12bc2d280f912be2fdc5fd93990fc21e043bf800f0252049c3fa88dd0d5e0352043c02500661c2c3828627005601d434a97230dfe01e4186807d0c3646d203ec4370872458c874840f29f901e63cd936b021e163418540758a8e013401989ad074900ae0268033135a151c1d2861b0a8e189c385804d069a02c4a3f83df005616bc77b83c11a1900ae2a7834d0aaa154c026947f0a8e009403a86ff0e0a1c2c3cd82a900560d6c645826080eb1bfc3cd85810c36153c2a380b1028e07ac16488ad071101363e1804d00b700941ea404d869a258c13b8576807f098c15a4033ab1200cc1a6803f079201f43cd804d098a5c5cc208259022a0b8ca69404d809a00cc272834d007e0f2493b807d004a02ac03a869506e204bc12c805b085208440d0825329be24b460a4075943a0ec2019c07d069a013403a807900660dc415a95a9056261ea019c04d00ea01e4012834d007e0f2403e923d046e49dc214879b0066561c921831f055a08b2019d27708520d34058808f13320c7c0da82ad2b5200ca03cc79b007e13141a683c924ee01f40128429247a0b6411b8da1025a03ac15a4075809a0d3401f83c924ee00940c9404d869a00fc1e49277004a1e6c38281eb009a5d5c10885c1034214841b58652809b1e6c01f86ff0e160d3493b807d08b608b40968d0c807f00fc1628429007e01f41a6941f045a26c4097807905520dca01fc34d016201d43bd876105920b1432782bf05961afc159807d0b3e00943cd80c703a626a438c89ad0a8e033411696d905160ab408d839705520ac4b00858b0e1e4bac3138a63009a15ac0b4803f010e29f402f813c810f298c02680870332017c2168d2e8333457c83082d322b23fcc04882fb31560cb2043c19904b60d0c04389bc84b72804810419980be10d4697416982d2066412d9001085a3ff212dc56b007628048cb41998876463a0b4d155085a454208dc34d055a0a2c0e9941f05920b14058864f0b3e1a541b894d7055615ac09092eb040601345318e9513a23b6c63b803b1401031e1a6816906e2009403e82bf058a046c0cc83c107ea02c403a877b0ec2) (ReplayFast.packedGroup 6 0x1e64289854b2b12035c1be93d911a1035e36f854f0f8605344d580bb0f32144c2a5958904421344b8488d081a702c406c40af87ee03a204ac351069e0894223828281072644117404d8c7a02bc172921480131e645af80090a9e1554322841d08361f0c02683d50c2a1de4a0881d3188e066c7068071804a496a004cb5f083a1f0c3bc804d068a106c1fa80950eee1d843cc8083001201c406b839d04c609a414580d304b5035e3bb87c316be106c20e8779009a0d143cc80830012350c31783d5004a0eac0e3857b0df501c6038817481072d7c20e87c30ef201341a283d52822106c3bb878d0106035c1d581c72f2613dc14b40d78f86013401240839bb203bc04182ec80e30f9c06b404d96be107420d87c3012a1ddc3bc872f28e25a54ba780f1280e01c4344804d0dd22e9c08b84972d72234408a85770f1501365af80f10eee1f0c20e96952e9e01c4a03877928e202542a785470c3a09dcb8c804d092e35e40c6811481eb0a1c4d7826a81e32d7c20e877928e2106c3e180950eee1cbcb4a974f00e203c42a3861d092e0c9a078d6952e9e1ba49d8840480e3188c03886e881a70e7c0af826f13c2213c1c94095812a1de409e87790f862d7c20e82490f321ddc0ad80f50dc203c413e921d04ba079426381710672034a0f2d0752356079428e8bd71a520e7c0fe91a52aee43f2069c27111a21c2413f8d451c722fd41cf80d321060eaca03802484ff09bc5d480d3212219b484d42719bea09bc69441718f861ddc3bc8761001a02eca9983db0d0a09c417e82fb05ea3aac753827f056609bc0b8427f8daa1ae494988b104fe4d1c5128e3884ff351c3a084370f0d09c67a7907523563d2c17b83010a3a0a7c6fa86d524890976c2d923f30f509263cc87790eee1f0c5af841d02b603d4004c6e1092a0c2c00440f581ea0fac55841e597ee32a40698df682b71de41f383e904c104f625282a8812b1cbcc0340678412056c5b78d3f069a009c104800f07d20a1c55e809507910196164820907ca094423583e9157a0b2c01380250676192c09e402784122dbc3a083f7071e2d740138b29266a240447f887b1162019c12481770bfe2d4c0f2942b258a04846e485c10172151c5818065048e5bf416097450db65fb2124cb6f1606605458b82090e822d740138b29266a23fc45896fd073e019c480887b071e0fdc3c7824916a6156c7178547005209740d1851684bb09441d58f730ba50926594820902b61a1410480b106d64f4c03289bd08d25b5412e834080cf08245b78741004e2ca499a88ff116209c2013c38f07ee1aa41048b6f00ce009c5819815162e1e6c1f48abd057e150471740278a9e112c5818029302a08a458b80270f36150414e801904160f1a033c38f07ee1aa45b7885708964e44124825101624f4c2298d3f04122d943678b6f0e820dac5818067137a0e7c1c0417f8f361b7c13f817e835f08240d78b650d9e2dbc1b5834d137a019c3288d6e835f08246a584e502b70f9412841598a8e00a2059c0b302b21c14199977705a1056615f879b0166158c16881af09d60562059c0b30e3a0cccb9597b302b62d92168c80306661e6c2b186e1049209440589787001e53ac32083d70e3909261f2820881670cdc124879b066e0ccc168925f08e602ca168d24305a10cde199880324865c5a0adc68504121c1c1659717047e618203ac15b00e90cc62e58346865b058c5ae4327864e3ccc88d43279e6616ac907416387d6058a0d1c1a327d90c7688b8415221d0c6687381fd20b5080e534824724fe1a640c541e1858a4fba0b5c1db2856078203bc4b72d01005688e801523f6082c316401587ea5e140b58077040600548a741a18e021caa003c00703410c4e003837a8623001c514430f800e0c620a7c007029d0c3600385c4860b001c7104303800e11f2177c00705dd0bc600383f285c7001c61342d9800e1f22169c0071a690b2e003843e8593001c48242c7800e61d2159c0071a910ac60038bf88553001c65542a5800e361214fc0071bf10a5e0038be0852b001c5d9428b800e2db2140c007181d09d60038b5a84d3001c55d4263800e2c02130c00716a1097e0038b1484b7001c5b44253800e2cda125c007180509060038da4846f001c5f64231800e3042104c00716e107ee0038c7c83e7001c60541e9800e358a0f3c0071979077e0038cc082e3001c71d4163800e393a083c007173903ee0038bd081f3001c60c40f5800e315a06bc007170103060038c08817b001c65b40b5800e17e2043ce1503c6021a057c4ad095e128a02ec00704a213d4514947900b901b600385f90bbe0002010d08b01f647da00ac16d0412069411391fb21323ed403695cf02aa02bc2ef8629002a008407c80f5001a0bc481c40218412426404b81db0042035a00ac60103ce5fc400a4021800e1fe442e87f51052573c0b6815501623ed418a85930972248c14591fb015e1ebc0d280b506ae082484c859f03b6183c2f680210b7a12341af871b067e15440b191990cfe02f2010d21b23f606942cf927524261284010844101820fac0b1406d841242642cf81db020e077c31480fb0a3635742ef85b70fea1fe490988611112127cb4b806d0a6a110490284db0679041e8fd8627034a0ee41149597020e258c3dc872f0aee049a083c3dd02e2041a0efc2292b2e)))) (q (q (ReplayFast.packedGroup 6 0x34340628125002e02040aa814080e71e6c3709717057e610411196eb0556002413297b30cb2008c0398419024a084c00b8207119e0f3c566814080e70afcc2086e10f3611cc4678d0c80470eac004c2bf0f365e1c93b80f90dc2003c08398412e2e4fa401180ef08e609f4b75807300120ae433c831e81df03e4370810727d2008c1fb971704b20afc93b97870f3608440db80ef046653c434a8895053a0264717410781f20afc93b978706721c1c1998009083a03bca788187112a1a52004c2bf24ee002421440f9804a068c07c80fb8c965d140cb869481f3004401240e38dc21e6c18580791e31011607182190111010e3708043008903060c881c08173177c9e980b90b2a02c4240408980ca030202ac0890db60cbc02a95dd0cc1030614a8115046e03041588129121a22c4bf182808183044c060815b02fe0c0c12540c1822a08dc07c80c1052a056c20180fb0502092c2438107060504560bb82ef022603e40608115052a056c2018281073e52440f9836b062503e607c830e825304540ad840325820c4c0038107808e07ca07cc11309ca041c1f18176817b01940e3401780ca1e6c0a980f9057e005c37083f5083a077c0fd81e7073e0e74001978709ca068c09481b7017a08cc04d8743058e0cc20a9c3e70739005e9f68016829355c49fc835504e504c62a1815280170fdc0054085810a04c2004c00906fd050e3e1838e827315841d4411f858604e2089c2d302b5040e0fb8d5c81bf0b8c1884089811205f205bc7330629026664182d8802707b40094091869a0dc2041c5130a3a21fc8f1404babaa02dc89c80910936420a00dc021003601a402e804b21a6020c188825106ba1162041c69527da5c9c4ad802480bb507c02e404b804201a400d804b23ae10e48be98c727da5c9c09e404b80960084034806511762884b9493f904d1012e01080690036044c5f7815f078e0f0c128856906aa0e849d581d88043006c0418113004245f40e581d50872450486991fb23ae5e342f894d28043020c00d8f870096067c0cb819d032247e4869811f23ae4434c2a86630ad247ec27d8501004246548fb91f1095615c40a4404b8106006c08981c102be053416e8f8723f6012c36b4083a04a040c0eb81d122fa45048fd81972e0615bc667963d2a3e15ac88691f123f2422c30e818123ee169406f401b81323b348be819d0036020c0e0810306ce0b9c0a6839524ed020e006801b204a0b5404c80650286020a00dc01b1d9a45f408880651f0e2d7c0af806905960f441208601054a151c23281ad0499057e5f7927680370264766917d033a070412880991d9a45f40ce81c1079a0f8400d838d02bd026604c91d6830743440e7913e82eb11cc1d181751b5e11cc69083f706a505d66d784731a422eba0b9c49b081503d607a810d050d05060a0835d2102468417d91b482e30d042f182d882bf0194134415b822a08c2041c269010601a20a1c26927da01a209fc1110e7104f61a68025055a287c202412b84b20baa093d84d0d42113208ac0e905e103c6051928c81df068c04d40eb8f8656244b18c8300d1037600487b68137003c014406587ca03741f5825107d203ac0329757073a026c5598ab9157a1d043b18407306a1bdca59890b0fa64cd43cf81b515561b340b996fd0a9e18042e58685155a00a48d1861f2e5d026e1f583e501ba09440329757073a139404d8061306a242c3e993f116aa0fac1f280dd04a20194bab839d01360184c1a890b0fa64fc4bc381b9025206dc01c93ed0422069427286010bfa1cfc59f8b4b1662177c24585c08137019406e83e507d609440758027030501961f580eb07ca0374128817701365e1c9f684e500ca0fd40668643005a03bc03a8605137a06bc5b283ed30c1026e1f583e91566181455e406587d605dc07583e501ba09449f684e507ea190c01680ef0c0a009c032809b270903be1f580eb07ca0374128832d16aa1b3c3a492c316ae003c03a40eb81ba03a600486b081cb003c07a40dd87d601a205dc0eb060d01a60728069003603a4129827501760ca43e18b5f083e037413140e9829a03a40bb80e50f8604fa074c0e503b6050a072c069061903769f2839d0f9a096a06bc7c3004d02eeac4824480d30f4c00d40478a8e01d200dc0690176006c5828b1304be0f940a682510a8e11ac06b8b0f008e00a407280dd06121a1c12280751081039605d8b1708960392023c46b008e01a405d8b1706920dc412c834102a6039612285fd1619035e9ff836d287e4e744778589069200a2034c0bb162e01a458340bb808e097c58987410f864f9409f8841029a049c5788b070de21d941cf88fb048a11e455f86850d0e5f4a00dc01b01762c5a00dc01b161e035c584804700d22c1cbb3839d16261d8c12f8741161a15640a684070d4e0f94c1a833f0f8e094200dc0d700d22c1c323801b27165ccc1fb886710a1035e12f8069160e4b2458786cf008e17c452d846708c2114cbb3839d16261d8c3a093812e5e03941f2983504a2243c14788bd27060a6a023c0d716be02ec58280470841035e58b81770c0a2c32034c6011619006e586801b30d61a14589825f0e8205344d5839d171e326c48688b100d102ee05d8195160d02ee3e1825f029a26ac05d812b07ca094423580d7082e0ad206bc7c30a9e1b7c0a689ab0176) (q (ReplayFast.packedGroup 6 0x597402b831d0e46019a002c089001a00f4009810b0456067c23185c1004e11cc02480931b5e5a540fc81f5009e443485282bb0766073488c8287005a0014266848b0caa444201ec03d0019012e011814e807b022432181a70352058a014d401085204dc16283c8801b003401e80132d2a0224a03802920b644e410080bd01864502014c00d007a0c64044400d807a004cb4a802708e6042c2318daf019e08ac0bc819f00820aec02580890052014c1d9800c80a70224873802922720e14214831b225d012e00996952e9e2d7c9f283b30dd101060098daf004e11cc027804114fe012a027c013021608ac0cf86291b5e118c01384732b1217042928a7f005900f601380130c4a0fdc3e18627000e11cc2318daf019e01042e0897f08ee167c3e183f70112015c8579137228e43948a58feb005a050c01e804f03fe040403a829309665262020c08900ae190a003c089000e0fdc05d40078026009ca389401026e0104058848d000d0106a0081370f8651fc0a740078f86171c01683eb000d00368a6800d21ce3fb489c9149216216940278a6105320102025c7c301ba01a2014c9cd2281009e92880130112009c0fc81f703ea3b542318e98804f004c0448ef303fe080476484631d19004e04480130f361e642128dec8027009c0098089000206c2013c08900260714069814f0112004c0e280d30047002406f40138112004ca158053002650ac1e78001004618b2009c4730026009c000828d00d1009e0258013029e034c02295890849004e01482bb00be012c013802905764dac316806f002607aa037d36b076e02940f54029809600a41e78027804e16dc00983c88053012c04495890052014e6e086171c2d012e23980890096053c029806f008a021c0ba807315ae102c16a8269015e385a039cd2d062e0434074819880df014ca0883ce80a7012c239814f1db2004c029806f062e102c06f406f81d210a2029d4650089012e02580530c5a18ac037802380460112037c04b00a618ac2a380fc80a7012c029405f9c2e022202cce490a19014e058808901b2385a025c3f7011237040698000804f1c9c06c40238dfe116a009c6c903c20b1416685288023053c004c0090046000c61e801100be004c02540118022004c2ce4011804630f4009800900060eac008846300a6017c073802680a7004c004804b875602f403791d68023008c61e80090006004c1d580bd0096014c00b805f0022475a029c023187a004c004800307566124013ce2f004e0f542f185e505b601fa025c02300260814a3c4023802600241d580bd057e1e6c044804b00a6008c085805901c601be1fb91d480b302f41d58089004611cc0fc81ff21be1a243d8857f2212189c07998990e621c7434b837880a70afc00480bd0756004c025808908c6014c0fc81ef01e24482029c2bf001202f41d580130096118c044916b03c61b8489a807929de0f3a025c0890096014c02c97a120f5016610081ef20bd014e00c98c52801012e17f820103fe412a011c19303de0322009c009075602f40098369009602240298daf004605ea029c04b011200240098369075602f4bc998c7032e0704128805901ae07c2025c00900260afc0258207032e51d40aa404b8096106400b80090006004c1b483f5042e2b3400883d48097106400b80090006049400983f5075602f41678213041a012c06b80613052243413e88b100a60f3ca3d81870d0a23c4037404b86d244e4884917707aa4e1ca3d85850b12407c425964680270fd4039804b010210640098215041a020c00483ab149a076c05e82bf0f360b3c370809708ba014c0f591772672407a04bc017057e1e6c36b86e100120eac05e879b059e0044884917701b61c4c9c380d1203d020e00483ab017a0352029c0a70a465b62009c08100e6012c00483ab017a0ed4059821701de035400483ab017a014c1ea91770106373c0094053812e076c00483ab017a0afc3cd83b5059e0fdc37080c1103220543fb87ef103a040c4c380530c4210440c283ef1fe1014e8b7805307dd03be00483ab017a03ba059c1db0416035405980efa1060fdc84040d5a2720fdc89b40b3812e02cc1fb862723ca040c3f98815018306cc09190cc8167025c8679109024606cc40b881910161fdc46981030b4a479c31191ea81030224004807304a203a421480b300b318141f282748097012c1098022809700241d58059040e08445268419002e01cc004825107ea0eac05e82cf002245dc867908306c203dc1f79193103a537c98491a505f60034170804b203d004661e800904a202f406b86f700221c2c03783cf0e8e0cc202cc0e9085202041fb8333023e0162039c009000602241d580bd0f3601cc1fb8081020a327c060847303e102060448009075602f40118147210607f488440738012000c04483ab017a01cc84081fd220e030406a974880e7002400183ab017a1e6c23980232e8101be1f2828a804f0ccc00840238f3611cc0b94011857e61040118011078e0524c2a810e80230afcc2097170f361b8411196eb0d0a08fc1fb805904aa08d400880290b96009c2398d0c804f0fd400480030832005c08d802700c260a4487890d117a22c438b828b2e422d8202cc2bf30825c5c3cd86e104465bac01182ab09fa09f400482652f6601cc1e4805906aa48940379647063e) (ReplayFast.packedGroup 6 0x4bc005816a802b10940038005009621b409783bf00120054b8381bd00b61604024812d0db600fa00ac00500e2066c1ea4007800e00140048015292a5aac6234015800e0046004869501bd002ea358004800f00140df8005000e153c4fc4007800a06ec00580990c56178c2f280068017053c002809d188d001e002814f0dc20b7c3888735006500160038015000a0fdc6954005803e1b8400380050666002c1dc40058022007c00a9787005a1b8400e802108464cf4c228004802b007c0089787003600b400380050132089c114801507ee033430c80431e320174231816d005e48fc16f971b026215dc01c84f92d4e02d2017c02d003e00541fb80cd2e5500560028229044e026400f80112f0e02c40168015000e502c02b802f0846082c33d831f006219a478c40318c4a189c03d85c10e3a5524031402f803e0044bc3802d000e015c2ce83f903050046008801e8037007c008802d003e5e1c00d8005013200c41fb80cd00da3c64733802e8063006c0038d2a8037001400f9787006200b400a8007044e08a400d80c5006e00d41fb8f1907f2108c72d40378dc2154c11682df025500d604c801b045200c40628057000e00dc01a82851cbe007cbc380b1006e00c40168007077218941c4803a803708a404c801f2f0e02c401b8035005a1b84003854f0272399c00d82bd00d6015c617803b91720194182401b844e007c1fb801b08be0b7ca9a401b8132399c11480310a9e007c1fb8f1901da5e1c016842307f21b8401b8189011a089c4b5848305be422c14482f90a36006a017cd970039008600f80070cf60fe416b401f802a037ca14814c803b001c21183f913d9005636486c7003a005400f801d00a6037a00fc0090ac600b41fc401d800e00b400e82c5077a10a400180e11a563744000401d805a1b24363804e802b001c00a83f70305005600381830d921b1c35f800700160aec068826b000a27b415780030132089c114834101620584509837d0169001e00a802d05760fdc00280030132557c00e801f013e0a1c0a595a9004200bc1fc8006805f0a1c13582af00123ca407a8117043500860168423001204f2003c59f23ee46a48eb8007204a014414895cf2bce00ec080856b0d8647e200fc01d002a0fdc016801f08460fe4010401f800a50a4001401d802a0aec1fb8f19000a000cbf8814c802b005400f8111032e00b402a800305b200742a785530c4e21a41168e01018a0b7c12c80b900620fc40938a22803b007c0cb802d00aa0b6405b8003002a044400e813f1c02592c06580c50bbe02e414e81a3005e02843148203041616fc2ce872905e60fe40d080c704da0be200ec01f032e00b402a82d9016e000c00a811100be189402286c509a2133c26980ad003a059405c81a32b9e170402e80770e39011600f805f0c4a065c016805505b202dc00180b1002a04440ee806102a202144a6824301fe0114b97829d04160f1c0a640458222000c058894d01fe136c0ed81a3017e0b7c04a83252e3609e4022827b00ba108c1fc8e6908c649fc063804d227e47d4784908880c3007c02a802d05b2000c00a8111032e573c348807b0346158c02e405f803e0054088819701b608ea02ac01f02ce005200fc01f011250ac0e4401f805a005400182d90162007c1ea83cf0e0a153c2aa88690dfe5314208832b0e521cccae7818f0b7e062c9e9401f805a0b642ef95cf00a900565d7800500060054c0981971912143404c854f04521b1436484d109a602dc06d8225003a18943bd927f0b82573c1c88243049e08f402282a12eed00560028baf00ae08a400f8015032e019c82c913100be44c400183632946095c44b814d00c244b2033c00303a2403c7e0805f06c6528c12b8897029a4024030d73105f6005a02fc4370239007e77f81d11cfd00560cb95a9013200b4001805f003e08b4313800f066a00540ae805c803f000c04c81972b52017c02b86290e021c1c0308067069a0d9400f4067ab5208a404c802d000602c41b882ad091a2b1410f80b90cbe05140d1867a80c3047404c85c1041610ac03e405f8162177c2f182a72a7e1122006c5c70a8e003202ec42307f2001a02cc5df0abe297a02ac057042d014ea0f814c809f0d2c0a6404780ca00b410480470112181413a404780d2014c032802d041209d402a806104c6011cbab839c808f01940168209009e09a411c826f04b6011c300825280ab019413a802d041217f413040538622013e004806880970f0439e4049829e0024171401f829e02c41b8953f06de0f64a71834f0e6a112415e8005140a382400f4045855627ea020c37513361c5201ec0891cba422c0fe910c802706fc009402d81d603a4014c1bf0009009e03281e880370aec8fb4007808a001c30f801a801b01541234007800e02245af800d05b20174034400d800e022410f800d00ae01a2006c0450212525c1e2400783b600160028007000a012c0098089001a07d40fb8027005200b468a862901a6414a014c005011200340fa81f7002600a4ba2802d8322414a014c005001a02240fc81f72116004cba7969505760ba40028089001a07d40fb84250052414a002c0132d2a5d3c0028b5f0f864f941d986e905760102002c013021608ac0cf8daf08c6009c2399695001a02240fc81f5007a170400283f70c4e442c4bf80590766))) (q (ReplayFast.packedGroup 4 0x1c002819d2a82547c1909783002e0fdc13682a3280d002e002812f032e055ca8f800b002a001400c809904520a7405c93810019005600583f7000a631c1148013800e4fb4bab80e524ed002e00281972a3e04bc0ab80192e9e09dc01681bd255a02ac2968059056d001e0168001000e00140cf951f0c4600640a786250c3200a406d81bb045202640b8800b081a0104397873b0b9236dc021814c800f00140008007032e547cb81812f003200a416c81bb2a0e070c10382290b824b1405580a90016016403b81210116528c1fb838b00260c8c1fc4013800a000400c813302de009a005c5470a59001e00280010032053c01482d9292e15da000c02d000e000400983f7004a008a000c00707ee000c012800b000e026403686df07ee0334aaf80010bc606ac211400b800e0264036800b0dbe0fdc066955f0002178c0d58003000a58f46b2821d026a16cc28297c302d1002e003809900da0fdc066955f0002178c00180052c7a028c01281c3027601044f59534800f0014003812f00160264206815907aa18ac2aa854f0dfe006c00a820f014603b422285c11e6a163200dc003000a0844007807b0cf900560058007000a026420683d50c561c142a785550006087441b95cf0172005404d81ba802b0fc40158a228017022400a8005000e) (q (ReplayFast.packedGroup 2 0x36bc0478d0d0cf215744cc40098012001a005c007000a000c103802d085203ec19980de80070044001800d0016001c133834d0082501a001c119001a001400c85470f6200f40098002801b0054313800c802b60b4003800b002a001cba2800925165c9c06f40158d2a000a006c00d0023002c0088006801b) (ReplayFast.packedGroup 1 0x470002001c3cd80050006081c1df83c12f0600b4214800b0012037c0588695001e0244097819702ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37871 : (runProg 6 (evenMask 217) (s37871,get4 s37871 0) p37871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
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
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5988 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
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
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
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
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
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
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h30 h32 h46 h47 h64 h78 h91 h96 h109 h111 h112 h119 h120 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37871 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,Z6797,(R u1 Z4 1)⟩,⟨(R u47 Z725 47),Z4506,Z7806,(R u47 Z725 47)⟩,⟨(R u32 Z1559 32),(R (R Z5033 u109 109) u124 124),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u47 Z2415 47),(R Z5731 u109 109),(R u47 Z2415 47),(R u47 Z2415 47)⟩⟩,⟨⟨(R u68 Z168 68),Z3689,(R Z6988 u46 46),(R u68 Z168 68)⟩,⟨(R Z964 u91 91),Z4731,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1790,Z5224,Z1790,Z1790⟩,⟨(R Z2661 u119 119),Z6022,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u4 Z347 4),Z3877,Z7239,(R u4 Z347 4)⟩,⟨Z1139,(R (R Z4811 u78 78) u91 91),Z1139,Z1139⟩,⟨Z1968,(R Z5405 u124 124),Z1968,Z1968⟩,⟨(R u120 Z2900 120),Z6286,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u4 Z555 4),Z4190,(R Z7473 u64 64),(R u4 Z555 4)⟩,⟨Z1346,Z4919,Z1346,Z1346⟩,⟨Z2171,Z5537,Z2171,Z2171⟩,⟨Z3066,(R Z6586 u46 46),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3472,Z6851,(R u65 Z22 65)⟩,⟨Z758,(R Z4578 u124 124),Z758,Z758⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5080 u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u112 Z2497 112),Z5777,(R u112 Z2497 112),(R u112 Z2497 112)⟩⟩,⟨⟨(R u65 Z208 65),Z3733,Z7047,(R u65 Z208 65)⟩,⟨(R u68 Z1002 68),(R Z4750 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),Z5275,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2705 120),Z6082,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3982 u78 78),Z7296,(R u1 Z389 1)⟩,⟨(R Z1179 u119 119),(R Z4843 u78 78),(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨Z2004,(R Z5448 u91 91),Z2004,Z2004⟩,⟨(R u121 Z2931 121),Z6342,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4274,(R Z7584 u46 46),(R u68 Z592 68)⟩,⟨Z1403,(R Z4952 u91 91),Z1403,Z1403⟩,⟨(R u47 Z2194 47),(R Z5561 u109 109),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3201,Z6654,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3543,(R Z6900 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z877,Z4615,Z877,Z877⟩,⟨Z1659,Z5129,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5823 u109 109),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z270,Z3784,Z7109,Z270⟩,⟨(R u117 Z1059 117),(R (R Z4769 u78 78) u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1863 68),Z5312,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2747 117),(R Z6154 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z440,(R Z4026 u78 78),(R Z7369 u64 64),Z440⟩,⟨(R u57 Z1239 57),(R Z4863 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2060,(R (R Z5473 u91 91) u109 109),Z2060,Z2060⟩,⟨(R u57 Z2947 57),Z6422,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4334 u91 91),(R Z7663 u46 46),(R (R Z649 u78 78) u109 109)⟩,⟨Z1487,Z4974,Z1487,Z1487⟩,⟨(R Z2237 u111 111),Z5663,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u112 Z3293 112),(R Z6727 u46 46),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3620,Z6937,(R u4 Z146 4)⟩,⟨Z911,Z4690,Z911,Z911⟩,⟨Z1743,Z5181,Z1743,Z1743⟩,⟨Z2608,Z5962,Z2608,Z2608⟩⟩,⟨⟨Z317,Z3840,Z7179,Z317⟩,⟨Z1114,(R Z4789 u78 78),Z1114,Z1114⟩,⟨Z1940,(R Z5355 u109 109),Z1940,Z1940⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6226,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z514,(R Z4110 u124 124),Z7428,Z514⟩,⟨(R u30 Z1305 30),(R (R Z4891 u78 78) u124 124),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u121 Z2117 121),(R Z5502 u91 91),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2999,(R Z6489 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z708,(R Z4411 u124 124),Z7713,Z708⟩,⟨(R u32 (R u30 Z1511 30) 32),Z5010,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2270,Z5700,Z2270,Z2270⟩,⟨Z3353,(R Z6763 u64 64),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3424,(R Z6814 u46 46),(R u1 Z9 1)⟩,⟨Z736,Z4517,(R Z7819 u46 46),Z736⟩,⟨(R u32 Z1563 32),Z5045,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u47 Z2419 47),(R Z5751 u124 124),(R u47 Z2419 47),(R u47 Z2419 47)⟩⟩,⟨⟨(R u68 Z172 68),Z3696,(R Z7005 u46 46),(R u68 Z172 68)⟩,⟨(R Z969 u91 91),(R Z4735 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1799,Z5230,Z1799,Z1799⟩,⟨Z2669,Z6034,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z361 68),Z3881,(R Z7247 u64 64),(R u68 Z361 68)⟩,⟨Z1154,(R Z4816 u78 78),Z1154,Z1154⟩,⟨Z1972,(R Z5416 u124 124),Z1972,Z1972⟩,⟨(R u120 Z2904 120),Z6302,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u4 Z563 4),Z4214,(R (R Z7485 u46 46) u64 64),(R u4 Z563 4)⟩,⟨Z1352,Z4928,Z1352,Z1352⟩,⟨Z2177,Z5542,Z2177,Z2177⟩,⟨(R Z3075 u64 64),Z6602,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3491,Z6861,(R u65 Z26 65)⟩,⟨(R u112 Z793 112),Z4586,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5087,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u112 (R Z2501 u111 111) 112),(R Z5786 u124 124),(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩⟩,⟨⟨(R u65 Z218 65),Z3739,Z7057,(R u65 Z218 65)⟩,⟨(R u68 Z1010 68),(R Z4754 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),(R Z5282 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2724 53),(R Z6098 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z3990 u78 78) u91 91),(R Z7303 u46 46),(R u1 Z402 1)⟩,⟨(R u32 Z1190 32),(R Z4848 u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z5455 u91 91),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R u121 Z2935 121),Z6366,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z603,Z4296,(R Z7604 u64 64),Z603⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z4957 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u47 Z2202 47),Z5572,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨(R Z3208 u94 94),(R Z6674 u46 46),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3572,Z6905,(R u68 (R u65 Z65 65) 68)⟩,⟨Z888,(R (R Z4638 u109 109) u124 124),Z888,Z888⟩,⟨(R u65 Z1692 65),Z5139,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2573,(R Z5831 u109 109),Z2573,Z2573⟩⟩,⟨⟨(R Z279 u78 78),Z3792,Z7122,(R Z279 u78 78)⟩,⟨(R u117 Z1067 117),(R Z4774 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1874 53),(R (R Z5319 u91 91) u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2751 117),Z6172,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z464,(R (R Z4039 u78 78) u124 124),(R Z7387 u64 64),Z464⟩,⟨(R u57 Z1251 57),(R (R Z4868 u78 78) u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u112 Z2065 112),(R Z5479 u91 91),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2951 57),Z6442,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z654,(R (R Z4360 u91 91) u124 124),(R Z7677 u64 64),Z654⟩,⟨(R Z1498 u94 94),Z4992,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2241 u111 111),(R Z5669 u124 124),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3319,Z6737,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3639,Z6944,(R u4 Z154 4)⟩,⟨Z916,Z4702,Z916,Z916⟩,⟨Z1752,(R Z5200 u109 109),Z1752,Z1752⟩,⟨Z2613,Z5978,Z2613,Z2613⟩⟩,⟨⟨Z328,Z3859,Z7190,Z328⟩,⟨(R Z1124 u94 94),(R Z4794 u78 78),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1951,Z5371,Z1951,Z1951⟩,⟨(R u117 Z2787 117),Z6238,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z523,Z4134,(R Z7433 u64 64),Z523⟩,⟨Z1329,(R Z4896 u78 78),Z1329,Z1329⟩,⟨(R Z2131 u109 109),Z5522,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3003 57),Z6498,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u47 Z712 47),Z4420,(R Z7723 u46 46),(R u47 Z712 47)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z5016,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u112 Z2281 112),Z5708,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3372,Z6774,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3430,(R Z6828 u64 64),(R u1 Z13 1)⟩,⟨Z743,Z4548,Z7825,Z743⟩,⟨Z1568,Z5056,Z1568,Z1568⟩,⟨(R (R u47 Z2425 47) u48 48),Z5756,(R (R u47 Z2425 47) u48 48),(R (R u47 Z2425 47) u48 48)⟩⟩,⟨⟨(R u1 Z176 1),Z3712,(R Z7021 u64 64),(R u1 Z176 1)⟩,⟨(R u4 Z978 4),(R Z4740 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1813,Z5252,Z1813,Z1813⟩,⟨Z2680,Z6046,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z371 68),Z3885,(R Z7271 u64 64),(R u68 Z371 68)⟩,⟨Z1158,(R Z4821 u78 78),Z1158,Z1158⟩,⟨Z1976,(R Z5422 u91 91),Z1976,Z1976⟩,⟨(R u120 (R Z2908 u119 119) 120),Z6314,(R u120 (R Z2908 u119 119) 120),(R u120 (R Z2908 u119 119) 120)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4242 u124 124),Z7514,(R u68 Z577 68)⟩,⟨Z1365,(R Z4937 u91 91),Z1365,Z1365⟩,⟨Z2182,Z5550,Z2182,Z2182⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6622,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,(R Z6873 u64 64),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),Z4599,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 Z1611 32),Z5104,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z5794 u109 109),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩⟩,⟨⟨Z243,Z3756,(R Z7067 u64 64),Z243⟩,⟨(R u68 Z1016 68),(R Z4759 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),(R Z5290 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2729 53),Z6110,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4002 u78 78),(R Z7339 u46 46),(R u65 Z421 65)⟩,⟨Z1211,(R Z4853 u78 78),Z1211,Z1211⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z5462 u91 91),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R u121 Z2939 121),Z6382,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z619,Z4306,Z7637,Z619⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z4963 u91 91) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2217,Z5579,Z2217,Z2217⟩,⟨(R u47 Z3231 47),(R Z6694 u46 46),(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3579,Z6915,(R u4 (R u1 Z91 1) 4)⟩,⟨Z894,(R Z4646 u109 109),Z894,Z894⟩,⟨Z1706,Z5156,Z1706,Z1706⟩,⟨Z2582,(R Z5860 u124 124),Z2582,Z2582⟩⟩,⟨⟨Z291,Z3805,(R Z7141 u46 46),Z291⟩,⟨Z1082,(R Z4779 u78 78),Z1082,Z1082⟩,⟨(R u117 Z1903 117),Z5329,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2759 53),Z6190,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z476,(R Z4045 u78 78),Z7399,Z476⟩,⟨(R u121 Z1271 121),(R Z4874 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u120 Z2072 120),(R (R Z5486 u91 91) u109 109),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2955 57),Z6450,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u30 Z660 30),Z4380,(R Z7687 u64 64),(R u30 Z660 30)⟩,⟨(R u32 (R u30 Z1503 30) 32),Z5000,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨Z2258,Z5675,Z2258,Z2258⟩,⟨Z3327,(R Z6744 u46 46),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3647,Z6964,(R u68 Z160 68)⟩,⟨Z938,Z4708,Z938,Z938⟩,⟨Z1762,(R Z5211 u91 91),Z1762,Z1762⟩,⟨Z2635,Z5988,Z2635,Z2635⟩⟩,⟨⟨Z333,Z3863,Z7196,Z333⟩,⟨(R Z1128 u94 94),(R (R Z4799 u78 78) u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1957,(R Z5379 u124 124),Z1957,Z1957⟩,⟨(R u53 Z2818 53),Z6258,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z541,Z4154,Z7439,Z541⟩,⟨(R Z1336 u94 94),(R Z4903 u78 78),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2151,Z5527,Z2151,Z2151⟩,⟨(R u57 Z3013 57),Z6514,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z716,Z4474,(R Z7775 u64 64),Z716⟩,⟨(R u30 Z1519 30),(R Z5021 u109 109),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u112 Z2385 112),(R Z5717 u109 109),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3382,Z6782,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3446,Z6834,(R u1 Z17 1)⟩,⟨(R Z754 u111 111),(R Z4558 u109 109),(R (R Z7839 u46 46) u64 64),(R Z754 u111 111)⟩,⟨Z1593,Z5071,Z1593,Z1593⟩,⟨(R u112 Z2493 112),(R Z5763 u109 109),(R u112 Z2493 112),(R u112 Z2493 112)⟩⟩,⟨⟨(R u1 Z188 1),Z3726,(R (R Z7033 u46 46) u64 64),(R u1 Z188 1)⟩,⟨(R u4 Z987 4),(R Z4745 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1817,Z5262,Z1817,Z1817⟩,⟨Z2696,Z6068,Z2696,Z2696⟩⟩,⟨⟨(R u68 Z378 68),(R Z3963 u124 124),(R Z7282 u64 64),(R u68 Z378 68)⟩,⟨Z1169,(R Z4838 u78 78),Z1169,Z1169⟩,⟨(R u47 Z1985 47),(R (R Z5428 u91 91) u124 124),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u57 Z2917 57),Z6326,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4254 u91 91),(R (R Z7563 u46 46) u64 64),(R u68 Z586 68)⟩,⟨(R u32 Z1395 32),(R Z4944 u109 109),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2186,(R Z5556 u124 124),Z2186,Z2186⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6634,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3531,(R (R Z6880 u46 46) u64 64),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R Z4610 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z5112 u124 124),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5808 u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z250,Z3776,Z7077,Z250⟩,⟨(R u53 Z1038 53),(R (R Z4765 u78 78) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1857 68),(R Z5304 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2736 53),Z6138,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4012 u78 78),(R Z7352 u64 64),(R u65 Z428 65)⟩,⟨(R u120 Z1221 120),(R Z4858 u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5468 u91 91),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 Z2943 121),Z6402,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z639,Z4311,(R Z7642 u64 64),Z639⟩,⟨(R u30 Z1453 30),Z4969,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2225,Z5586,Z2225,Z2225⟩,⟨(R Z3259 u119 119),Z6716,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3593,(R Z6928 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z901,(R Z4681 u124 124),Z901,Z901⟩,⟨Z1734,Z5164,Z1734,Z1734⟩,⟨Z2601,(R Z5872 u124 124),Z2601,Z2601⟩⟩,⟨⟨Z304,Z3833,(R (R Z7169 u46 46) u64 64),Z304⟩,⟨Z1099,(R (R Z4784 u78 78) u91 91),Z1099,Z1099⟩,⟨(R Z1919 u109 109),Z5338,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2763 53),Z6206,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z491 u78 78),Z4066,Z7414,(R Z491 u78 78)⟩,⟨(R u30 Z1294 30),(R (R (R Z4880 u78 78) u109 109) u124 124),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u57 Z2089 57),(R Z5497 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2979 121),Z6470,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u30 Z669 30),(R Z4392 u109 109),Z7707,(R u30 Z669 30)⟩,⟨(R u30 Z1507 30),(R Z5004 u109 109),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2266,(R Z5682 u109 109),Z2266,Z2266⟩,⟨Z3339,Z6753,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3674,(R Z6981 u64 64),(R u68 Z164 68)⟩,⟨Z944,(R Z4726 u124 124),Z944,Z944⟩,⟨Z1782,(R Z5217 u91 91),Z1782,Z1782⟩,⟨Z2648,Z6006,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z340 4),Z3873,(R Z7201 u64 64),(R u4 Z340 4)⟩,⟨Z1134,(R (R Z4804 u78 78) u91 91),Z1134,Z1134⟩,⟨Z1963,Z5388,Z1963,Z1963⟩,⟨(R u53 Z2822 53),Z6270,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z546,(R Z4178 u124 124),Z7456,Z546⟩,⟨(R Z1340 u94 94),Z4911,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2161 u46 46),Z5532,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3037 121),(R Z6529 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u47 Z721 47),Z4494,(R Z7790 u64 64),(R u47 Z721 47)⟩,⟨(R u32 Z1555 32),Z5027,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2399 u78 78) u109 109),Z5723,(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3390,(R Z6789 u46 46),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3418,Z6798,(R u1 Z5 1)⟩,⟨Z732,Z4510,Z7810,Z732⟩,⟨(R u32 Z1560 32),(R Z5034 u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u47 Z2416 47),Z5741,(R u47 Z2416 47),(R u47 Z2416 47)⟩⟩,⟨⟨(R u68 Z169 68),Z3690,(R Z6991 u64 64),(R u68 Z169 68)⟩,⟨Z966,Z4732,Z966,Z966⟩,⟨Z1793,Z5226,Z1793,Z1793⟩,⟨(R Z2665 u119 119),(R Z6026 u64 64),(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u4 Z351 4),Z3878,Z7241,(R u4 Z351 4)⟩,⟨Z1146,(R (R Z4812 u78 78) u91 91),Z1146,Z1146⟩,⟨Z1969,Z5407,Z1969,Z1969⟩,⟨(R u120 Z2901 120),(R Z6290 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u4 Z557 4),Z4198,Z7474,(R u4 Z557 4)⟩,⟨Z1347,Z4920,Z1347,Z1347⟩,⟨Z2173,(R Z5539 u124 124),Z2173,Z2173⟩,⟨Z3072,(R Z6588 u46 46),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3475,(R Z6852 u46 46),(R u65 Z23 65)⟩,⟨(R u32 Z761 32),(R Z4579 u124 124),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5082,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u112 Z2498 112),Z5778,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u65 Z212 65),Z3735,Z7048,(R u65 Z212 65)⟩,⟨(R u68 Z1004 68),(R Z4751 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),Z5276,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2716 u124 124),(R Z6086 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3986 u78 78),Z7298,(R u1 Z392 1)⟩,⟨(R Z1181 u119 119),(R Z4844 u78 78),(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨Z2007,(R (R Z5451 u91 91) u124 124),Z2007,Z2007⟩,⟨(R u121 Z2932 121),(R Z6346 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z595,Z4275,Z7586,Z595⟩,⟨Z1404,(R Z4954 u91 91),Z1404,Z1404⟩,⟨(R u47 Z2195 47),(R (R Z5563 u109 109) u124 124),(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨Z3205,(R Z6658 u46 46),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3546,Z6901,(R u68 (R u65 Z62 65) 68)⟩,⟨Z882,Z4619,Z882,Z882⟩,⟨(R u1 Z1663 1),(R Z5130 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5826 u109 109),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z275 u78 78),Z3786,(R Z7114 u46 46),(R Z275 u78 78)⟩,⟨(R u117 Z1062 117),(R Z4770 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1864 68),(R Z5313 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2748 117),Z6162,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z459,(R Z4028 u78 78),(R Z7373 u46 46),Z459⟩,⟨(R u57 Z1242 57),(R (R Z4865 u78 78) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2061 112),(R Z5475 u91 91),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2948 57),Z6426,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4346 u91 91),(R Z7666 u64 64),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1495 u94 94),(R Z4976 u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2238 u111 111),(R Z5664 u109 109),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u120 (R u112 Z3298 112) 120),(R Z6730 u64 64),(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3627,Z6940,(R u4 Z147 4)⟩,⟨Z913,Z4692,Z913,Z913⟩,⟨Z1744,Z5185,Z1744,Z1744⟩,⟨Z2609,Z5966,Z2609,Z2609⟩⟩,⟨⟨Z321,Z3841,Z7183,Z321⟩,⟨Z1118,(R Z4790 u78 78),Z1118,Z1118⟩,⟨(R Z1945 u46 46),(R Z5360 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2784 117),(R Z6230 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z515,Z4122,Z7429,Z515⟩,⟨Z1317,(R Z4892 u78 78),Z1317,Z1317⟩,⟨(R u121 Z2119 121),(R (R Z5506 u91 91) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3000 57),(R Z6490 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u47 Z709 47),Z4414,(R Z7717 u64 64),(R u47 Z709 47)⟩,⟨(R u32 (R u30 Z1512 30) 32),Z5011,(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨(R u112 Z2273 112),Z5701,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3355,Z6764,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3425,Z6818,(R u1 Z10 1)⟩,⟨Z737,Z4520,Z7821,Z737⟩,⟨Z1564,Z5049,Z1564,Z1564⟩,⟨(R u47 Z2420 47),Z5752,(R u47 Z2420 47),(R u47 Z2420 47)⟩⟩,⟨⟨(R u68 Z173 68),Z3707,(R Z7008 u64 64),(R u68 Z173 68)⟩,⟨Z970,(R (R Z4736 u78 78) u91 91),Z970,Z970⟩,⟨Z1802,(R Z5232 u124 124),Z1802,Z1802⟩,⟨Z2670,Z6038,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z365 68),Z3882,(R Z7261 u46 46),(R u68 Z365 68)⟩,⟨Z1155,(R Z4817 u78 78),Z1155,Z1155⟩,⟨Z1973,Z5417,Z1973,Z1973⟩,⟨(R u120 Z2905 120),Z6305,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u4 Z564 4),Z4218,Z7490,(R u4 Z564 4)⟩,⟨Z1358,(R Z4929 u109 109),Z1358,Z1358⟩,⟨Z2178,(R Z5543 u109 109),Z2178,Z2178⟩,⟨(R Z3077 u64 64),Z6606,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3493,(R Z6862 u64 64),(R u65 Z27 65)⟩,⟨(R (R Z805 u78 78) u96 96),Z4587,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R (R Z5099 u91 91) u124 124),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨(R u112 (R Z2502 u111 111) 112),(R Z5787 u124 124),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩⟩,⟨⟨(R u65 Z219 65),Z3741,Z7059,(R u65 Z219 65)⟩,⟨(R u68 Z1012 68),(R Z4756 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),Z5283,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2725 53),(R Z6099 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z3992 u78 78) u91 91),(R Z7306 u64 64),(R u1 Z404 1)⟩,⟨(R u32 Z1196 32),(R Z4849 u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2026 u119 119),(R (R Z5456 u91 91) u109 109),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u121 Z2936 121),Z6370,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z609,(R Z4302 u124 124),(R Z7617 u64 64),Z609⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z4958 u91 91) u109 109),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u47 Z2207 47),Z5575,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R Z3209 u94 94),Z6682,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨Z88,Z3574,Z6906,Z88⟩,⟨Z890,(R (R Z4639 u109 109) u124 124),Z890,Z890⟩,⟨(R u65 Z1698 65),(R Z5140 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2575,(R (R Z5835 u109 109) u124 124),Z2575,Z2575⟩⟩,⟨⟨(R Z280 u78 78),Z3797,Z7123,(R Z280 u78 78)⟩,⟨(R u117 Z1069 117),(R Z4775 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1879 53),(R (R Z5324 u91 91) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R u117 Z2752 117) u119 119),Z6174,(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩⟩,⟨⟨Z466,(R (R Z4040 u78 78) u124 124),(R Z7388 u46 46),Z466⟩,⟨Z1256,(R Z4870 u78 78),Z1256,Z1256⟩,⟨(R u120 Z2066 120),(R (R Z5482 u91 91) u109 109),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2952 57),(R Z6445 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4362 u91 91),(R Z7681 u64 64),(R u30 Z655 30)⟩,⟨Z1499,Z4993,Z1499,Z1499⟩,⟨Z2242,Z5670,Z2242,Z2242⟩,⟨Z3321,Z6739,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3642,(R Z6945 u64 64),(R u4 Z155 4)⟩,⟨Z917,Z4705,Z917,Z917⟩,⟨Z1755,(R Z5205 u124 124),Z1755,Z1755⟩,⟨Z2618,Z5982,Z2618,Z2618⟩⟩,⟨⟨Z329,Z3860,Z7191,Z329⟩,⟨Z1125,(R (R Z4796 u78 78) u124 124),Z1125,Z1125⟩,⟨Z1952,Z5373,Z1952,Z1952⟩,⟨(R u117 Z2788 117),Z6242,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z526,Z4142,Z7435,Z526⟩,⟨Z1330,(R Z4897 u78 78),Z1330,Z1330⟩,⟨Z2136,Z5523,Z2136,Z2136⟩,⟨(R u57 Z3010 57),Z6502,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z713,Z4469,(R Z7726 u64 64),Z713⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z5018 u124 124),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R Z2292 u124 124),(R Z5709 u109 109),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3373,(R Z6775 u46 46),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3441,Z6831,(R u1 Z14 1)⟩,⟨Z745,Z4550,(R (R Z7829 u46 46) u64 64),Z745⟩,⟨Z1569,Z5064,Z1569,Z1569⟩,⟨(R (R u47 Z2426 47) u48 48),(R Z5758 u124 124),(R (R u47 Z2426 47) u48 48),(R (R u47 Z2426 47) u48 48)⟩⟩,⟨⟨(R u1 Z180 1),Z3713,(R Z7023 u46 46),(R u1 Z180 1)⟩,⟨(R u4 Z980 4),(R Z4741 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1814,Z5256,Z1814,Z1814⟩,⟨Z2681,Z6050,Z2681,Z2681⟩⟩,⟨⟨(R u68 Z372 68),Z3886,(R Z7274 u46 46),(R u68 Z372 68)⟩,⟨Z1160,(R (R Z4823 u78 78) u124 124),Z1160,Z1160⟩,⟨Z1977,(R (R Z5423 u91 91) u109 109),Z1977,Z1977⟩,⟨(R u120 (R Z2909 u119 119) 120),Z6316,(R u120 (R Z2909 u119 119) 120),(R u120 (R Z2909 u119 119) 120)⟩⟩,⟨⟨(R u68 Z580 68),Z4246,(R Z7521 u64 64),(R u68 Z580 68)⟩,⟨Z1366,Z4938,Z1366,Z1366⟩,⟨Z2183,(R Z5551 u109 109),Z2183,Z2183⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6626 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3501,(R Z6874 u46 46),(R u65 Z31 65)⟩,⟨(R u1 Z819 1),Z4600,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u32 Z1612 32),Z5106,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u112 Z2506 112),(R Z5795 u109 109),(R u112 Z2506 112),(R u112 Z2506 112)⟩⟩,⟨⟨Z244,Z3757,Z7071,Z244⟩,⟨Z1023,(R (R Z4760 u78 78) u109 109),Z1023,Z1023⟩,⟨(R u68 Z1851 68),(R Z5291 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2731 53),Z6114,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4004 u78 78),(R Z7342 u64 64),(R u65 Z422 65)⟩,⟨(R u120 Z1212 120),(R Z4854 u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2030,(R Z5463 u91 91),Z2030,Z2030⟩,⟨(R u121 Z2940 121),(R Z6386 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z620,Z4308,Z7638,Z620⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z4964 u91 91),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2219,Z5580,Z2219,Z2219⟩,⟨(R Z3233 u64 64),(R (R Z6698 u46 46) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3581,(R Z6916 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z895,(R Z4647 u109 109),Z895,Z895⟩,⟨Z1712,(R Z5157 u109 109),Z1712,Z1712⟩,⟨Z2585,Z5862,Z2585,Z2585⟩⟩,⟨⟨Z301,Z3806,(R Z7144 u64 64),Z301⟩,⟨Z1088,(R (R Z4781 u78 78) u124 124),Z1088,Z1088⟩,⟨(R u117 Z1907 117),Z5331,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2760 53),Z6198,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z482,(R Z4046 u78 78),Z7400,Z482⟩,⟨(R u121 Z1279 121),(R Z4875 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 (R u112 Z2073 112) 120),(R (R Z5487 u91 91) u109 109),(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R u57 Z2956 57),Z6458,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z663,Z4382,Z7700,Z663⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5001,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R Z2263 u48 48),(R Z5677 u124 124),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3331,(R Z6747 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3649,(R Z6967 u46 46),(R u68 Z161 68)⟩,⟨Z940,(R Z4721 u124 124),Z940,Z940⟩,⟨Z1763,(R Z5213 u91 91),Z1763,Z1763⟩,⟨Z2637,Z5994,Z2637,Z2637⟩⟩,⟨⟨Z334,Z3864,Z7197,Z334⟩,⟨Z1129,(R (R Z4801 u78 78) u91 91),Z1129,Z1129⟩,⟨Z1959,Z5381,Z1959,Z1959⟩,⟨(R u53 Z2819 53),Z6260,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4158 u109 109),(R Z7440 u46 46),(R Z543 u91 91)⟩,⟨(R Z1337 u94 94),Z4905,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2152,(R Z5529 u124 124),Z2152,Z2152⟩,⟨(R u57 Z3014 57),(R Z6517 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z717,Z4478,Z7776,Z717⟩,⟨(R u30 Z1520 30),Z5023,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u112 Z2386 112),Z5719,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3384,Z6784,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3469,(R Z6835 u46 46),(R u1 Z18 1)⟩,⟨(R Z755 u111 111),Z4566,(R (R Z7845 u46 46) u64 64),(R Z755 u111 111)⟩,⟨Z1594,Z5074,Z1594,Z1594⟩,⟨(R u112 Z2494 112),(R Z5766 u109 109),(R u112 Z2494 112),(R u112 Z2494 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3727,(R Z7036 u64 64),(R u65 Z202 65)⟩,⟨(R u4 Z989 4),(R Z4746 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,(R Z5265 u124 124),Z1818,Z1818⟩,⟨(R u120 Z2698 120),Z6070,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u68 Z379 68),(R Z3974 u78 78),(R Z7283 u46 46),(R u68 Z379 68)⟩,⟨Z1172,(R Z4839 u78 78),Z1172,Z1172⟩,⟨(R u47 Z1986 47),(R Z5429 u91 91),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2928 57),Z6330,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4258,(R Z7574 u46 46),(R u68 Z587 68)⟩,⟨Z1396,(R Z4949 u124 124),Z1396,Z1396⟩,⟨Z2187,Z5557,Z2187,Z2187⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6638 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3538,Z6886,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z851 65),(R Z4612 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5113,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5809,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z251,Z3778,(R Z7078 u46 46),Z251⟩,⟨(R u117 Z1053 117),(R Z4766 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1859 68),Z5305,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2738 117),Z6142,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4014 u78 78),Z7362,(R u65 Z430 65)⟩,⟨(R u120 Z1224 120),(R Z4859 u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2056 u48 48) u56 56),(R (R Z5470 u91 91) u124 124),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u121 Z2944 121),Z6406,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4314 u91 91),Z7655,(R Z646 u78 78)⟩,⟨Z1473,Z4970,Z1473,Z1473⟩,⟨Z2230,Z5653,Z2230,Z2230⟩,⟨(R (R Z3261 u111 111) u119 119),Z6719,(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3596,(R Z6931 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z903,(R Z4682 u124 124),Z903,Z903⟩,⟨Z1736,(R Z5166 u109 109),Z1736,Z1736⟩,⟨Z2602,Z5923,Z2602,Z2602⟩⟩,⟨⟨Z306,Z3835,Z7173,Z306⟩,⟨Z1103,(R Z4785 u78 78),Z1103,Z1103⟩,⟨Z1924,Z5339,Z1924,Z1924⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6210,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R Z492 u78 78),Z4068,Z7421,(R Z492 u78 78)⟩,⟨(R u30 Z1299 30),(R (R Z4881 u78 78) u109 109),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u57 Z2095 57),(R Z5498 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2980 121),Z6474,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z705,Z4398,(R Z7708 u46 46),Z705⟩,⟨(R u30 Z1508 30),Z5006,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R Z2267 u48 48),(R (R Z5684 u109 109) u124 124),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3341,Z6758,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3675,Z6983,(R u68 Z165 68)⟩,⟨Z947,(R Z4727 u124 124),Z947,Z947⟩,⟨Z1787,(R (R Z5219 u91 91) u124 124),Z1787,Z1787⟩,⟨Z2649,Z6010,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z341 4),Z3874,(R Z7223 u46 46),(R u4 Z341 4)⟩,⟨Z1135,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1135,Z1135⟩,⟨Z1965,(R (R Z5394 u109 109) u124 124),Z1965,Z1965⟩,⟨(R u120 Z2896 120),Z6274,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u4 Z548 4),Z4182,(R Z7457 u46 46),(R u4 Z548 4)⟩,⟨Z1342,Z4912,Z1342,Z1342⟩,⟨Z2164,Z5533,Z2164,Z2164⟩,⟨(R u121 Z3039 121),(R Z6530 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z722,(R Z4501 u124 124),(R (R Z7793 u46 46) u64 64),Z722⟩,⟨(R u32 Z1556 32),Z5028,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u47 Z2412 47),Z5724,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3412,(R Z6792 u64 64),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3420,Z6807,(R u1 Z7 1)⟩,⟨Z733,Z4513,(R (R Z7814 u46 46) u64 64),Z733⟩,⟨(R u32 Z1561 32),(R Z5035 u109 109),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u47 Z2417 47),Z5745,(R u47 Z2417 47),(R u47 Z2417 47)⟩⟩,⟨⟨(R u68 Z170 68),Z3691,Z7002,(R u68 Z170 68)⟩,⟨(R Z967 u91 91),(R Z4733 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1796,(R Z5227 u109 109),Z1796,Z1796⟩,⟨Z2666,(R Z6028 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z352 4),Z3879,Z7243,(R u4 Z352 4)⟩,⟨Z1151,(R Z4814 u78 78),Z1151,Z1151⟩,⟨Z1970,(R Z5409 u124 124),Z1970,Z1970⟩,⟨(R u120 Z2902 120),Z6294,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u4 Z560 4),Z4200,(R Z7482 u64 64),(R u4 Z560 4)⟩,⟨Z1349,(R Z4922 u91 91),Z1349,Z1349⟩,⟨Z2175,Z5540,Z2175,Z2175⟩,⟨(R Z3073 u64 64),Z6594,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3488,(R Z6855 u64 64),(R u65 Z24 65)⟩,⟨(R Z780 u48 48),Z4582,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5085 u124 124),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u112 Z2499 112),Z5781,(R u112 Z2499 112),(R u112 Z2499 112)⟩⟩,⟨⟨(R u65 Z213 65),Z3737,(R Z7052 u64 64),(R u65 Z213 65)⟩,⟨(R u68 Z1006 68),(R Z4752 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),(R Z5277 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2721 53),Z6094,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3987 u78 78),Z7299,(R u1 Z398 1)⟩,⟨Z1182,(R (R Z4846 u78 78) u124 124),Z1182,Z1182⟩,⟨Z2010,(R Z5452 u91 91),Z2010,Z2010⟩,⟨(R u121 Z2933 121),Z6350,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z599,Z4290,(R Z7587 u64 64),Z599⟩,⟨(R u32 Z1407 32),(R Z4955 u91 91),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u47 Z2196 47),(R Z5564 u109 109),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R Z3206 u94 94),Z6666,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3550,Z6902,(R u68 (R u65 Z63 65) 68)⟩,⟨Z885,(R Z4631 u109 109),Z885,Z885⟩,⟨Z1680,Z5132,Z1680,Z1680⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5827 u109 109),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z276 u78 78),Z3787,(R Z7117 u64 64),(R Z276 u78 78)⟩,⟨(R u117 Z1064 117),(R Z4772 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1865,(R Z5316 u91 91),Z1865,Z1865⟩,⟨(R u117 Z2749 117),(R Z6166 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z461,(R Z4032 u78 78),(R Z7382 u64 64),Z461⟩,⟨(R u57 Z1248 57),(R Z4866 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 Z2062 120),(R Z5476 u91 91),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2949 57),Z6430,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4358 u91 91) u124 124),(R Z7672 u64 64),(R Z651 u109 109)⟩,⟨(R Z1496 u94 94),Z4977,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2239,Z5666,Z2239,Z2239⟩,⟨(R u120 (R u112 Z3304 112) 120),Z6732,(R u120 (R u112 Z3304 112) 120),(R u120 (R u112 Z3304 112) 120)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3635,Z6941,(R u4 Z152 4)⟩,⟨Z914,(R Z4698 u124 124),Z914,Z914⟩,⟨Z1746,(R Z5190 u124 124),Z1746,Z1746⟩,⟨Z2610,Z5970,Z2610,Z2610⟩⟩,⟨⟨Z322,Z3854,(R Z7184 u46 46),Z322⟩,⟨Z1121,(R (R Z4791 u78 78) u109 109),Z1121,Z1121⟩,⟨(R Z1948 u46 46),Z5362,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2785 117),Z6234,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z517,Z4126,(R Z7430 u46 46),Z517⟩,⟨Z1322,(R Z4893 u78 78),Z1322,Z1322⟩,⟨(R u121 Z2123 121),(R (R Z5507 u91 91) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3001 57),(R Z6491 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z710,Z4416,(R Z7719 u46 46),Z710⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5012,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u112 Z2275 112),(R Z5705 u124 124),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3357,Z6768,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3427,Z6820,(R u1 Z11 1)⟩,⟨Z739,(R Z4542 u124 124),(R Z7822 u64 64),Z739⟩,⟨Z1565,Z5050,Z1565,Z1565⟩,⟨(R u47 Z2421 47),(R Z5753 u109 109),(R u47 Z2421 47),(R u47 Z2421 47)⟩⟩,⟨⟨(R u68 Z174 68),Z3708,(R Z7015 u64 64),(R u68 Z174 68)⟩,⟨(R u4 Z973 4),(R Z4737 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1805,Z5233,Z1805,Z1805⟩,⟨Z2674,Z6040,Z2674,Z2674⟩⟩,⟨⟨(R u68 Z366 68),Z3883,(R Z7264 u64 64),(R u68 Z366 68)⟩,⟨Z1156,(R (R Z4818 u78 78) u109 109),Z1156,Z1156⟩,⟨Z1974,(R Z5419 u91 91),Z1974,Z1974⟩,⟨(R u120 (R Z2906 u119 119) 120),Z6306,(R u120 (R Z2906 u119 119) 120),(R u120 (R Z2906 u119 119) 120)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4222 u109 109),(R Z7508 u46 46),(R u4 Z566 4)⟩,⟨Z1363,Z4935,Z1363,Z1363⟩,⟨Z2179,Z5546,Z2179,Z2179⟩,⟨(R Z3078 u64 64),Z6610,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,(R Z6868 u64 64),(R u65 Z28 65)⟩,⟨Z811,(R Z4591 u109 109),Z811,Z811⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5100 u91 91),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u112 (R Z2503 u111 111) 112),Z5788,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩⟩,⟨⟨Z225,Z3750,Z7063,Z225⟩,⟨(R u68 Z1013 68),(R Z4757 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),(R Z5286 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2726 53),(R Z6100 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3994 u78 78),(R Z7328 u46 46),(R u65 Z415 65)⟩,⟨(R Z1205 u56 56),(R Z4850 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2027 u111 111) u119 119),(R Z5458 u91 91),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R u121 Z2937 121),Z6374,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z612,(R Z4303 u124 124),(R (R Z7629 u46 46) u64 64),Z612⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z4960 u91 91),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u47 Z2208 47),Z5576,(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨Z3211,(R Z6685 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3575,Z6912,(R u4 (R u1 Z89 1) 4)⟩,⟨Z891,(R Z4642 u109 109),Z891,Z891⟩,⟨(R u65 Z1700 65),Z5142,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,(R (R Z5836 u109 109) u124 124),Z2576,Z2576⟩⟩,⟨⟨Z281,Z3801,(R Z7124 u46 46),Z281⟩,⟨Z1070,(R (R Z4776 u78 78) u109 109),Z1070,Z1070⟩,⟨(R u53 Z1885 53),(R Z5325 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2753,Z6178,Z2753,Z2753⟩⟩,⟨⟨Z469,(R Z4042 u78 78),(R Z7391 u64 64),Z469⟩,⟨(R u121 Z1268 121),(R Z4871 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u120 Z2068 120),(R (R Z5483 u91 91) u109 109),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2953 57),(R Z6446 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z657,(R Z4366 u91 91),(R Z7683 u46 46),Z657⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z4994 u109 109),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2245,Z5671,Z2245,Z2245⟩,⟨Z3323,Z6740,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3644,Z6948,(R u4 Z156 4)⟩,⟨Z922,Z4706,Z922,Z922⟩,⟨Z1760,(R Z5208 u91 91),Z1760,Z1760⟩,⟨Z2623,Z5985,Z2623,Z2623⟩⟩,⟨⟨Z330,Z3861,Z7193,Z330⟩,⟨(R Z1126 u94 94),(R Z4797 u78 78),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1954,(R Z5374 u109 109),Z1954,Z1954⟩,⟨(R u117 Z2789 117),Z6246,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z532,Z4146,Z7436,Z532⟩,⟨Z1334,(R (R Z4901 u78 78) u124 124),Z1334,Z1334⟩,⟨Z2140,(R Z5524 u109 109),Z2140,Z2140⟩,⟨(R u57 Z3011 57),Z6506,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u47 Z714 47),Z4470,(R (R Z7729 u46 46) u64 64),(R u47 Z714 47)⟩,⟨(R u30 Z1517 30),Z5019,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u47 Z2308 47),Z5715,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3375,(R Z6778 u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3443,Z6832,(R u1 Z15 1)⟩,⟨Z748,Z4551,Z7835,Z748⟩,⟨Z1571,Z5067,Z1571,Z1571⟩,⟨(R u112 Z2491 112),Z5759,(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨(R u1 Z181 1),Z3719,(R Z7026 u64 64),(R u1 Z181 1)⟩,⟨(R u4 Z984 4),(R Z4742 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,Z5259,Z1815,Z1815⟩,⟨Z2690,Z6054,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z373 68),Z3950,(R Z7277 u64 64),(R u68 Z373 68)⟩,⟨Z1161,(R Z4824 u78 78),Z1161,Z1161⟩,⟨(R u47 Z1982 47),(R Z5425 u91 91),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u120 (R Z2910 u119 119) 120),Z6318,(R u120 (R Z2910 u119 119) 120),(R u120 (R Z2910 u119 119) 120)⟩⟩,⟨⟨(R u68 Z581 68),Z4250,(R Z7538 u64 64),(R u68 Z581 68)⟩,⟨Z1367,Z4941,Z1367,Z1367⟩,⟨Z2184,Z5553,Z2184,Z2184⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6627 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3503,(R Z6877 u64 64),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z4604,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1614 32),(R Z5107 u109 109),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2507,Z5802,Z2507,Z2507⟩⟩,⟨⟨Z248,Z3763,Z7073,Z248⟩,⟨(R u53 Z1027 53),(R Z4762 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1853 68),Z5298,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2732 53),Z6118,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4008 u78 78),Z7344,(R u65 Z424 65)⟩,⟨(R u120 Z1215 120),(R (R Z4856 u78 78) u124 124),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2052 u48 48),(R Z5464 u91 91),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2941 121),Z6394,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z621,Z4309,(R Z7639 u46 46),Z621⟩,⟨Z1447,(R Z4965 u91 91),Z1447,Z1447⟩,⟨Z2223,(R Z5584 u124 124),Z2223,Z2223⟩,⟨Z3244,(R (R Z6700 u46 46) u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3585,Z6917,(R u68 (R u65 Z115 65) 68)⟩,⟨Z897,Z4674,Z897,Z897⟩,⟨Z1718,Z5159,Z1718,Z1718⟩,⟨Z2598,(R Z5867 u124 124),Z2598,Z2598⟩⟩,⟨⟨Z302,Z3823,(R Z7159 u46 46),Z302⟩,⟨(R u30 Z1090 30),(R Z4782 u78 78),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u117 Z1909 117),(R Z5332 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2761 53),Z6200,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4047 u78 78),Z7402,(R Z487 u78 78)⟩,⟨(R u121 Z1280 121),(R (R Z4877 u78 78) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 (R u112 Z2076 112) 120),(R Z5494 u91 91),(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u121 Z2977 121),Z6462,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u30 Z664 30),Z4386,(R Z7701 u46 46),(R u30 Z664 30)⟩,⟨(R u30 Z1505 30),Z5002,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R Z2264 u48 48),Z5678,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3333,Z6748,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3651,(R Z6970 u64 64),(R u68 Z162 68)⟩,⟨Z941,(R Z4722 u124 124),Z941,Z941⟩,⟨Z1764,(R (R Z5214 u91 91) u109 109),Z1764,Z1764⟩,⟨Z2639,Z5998,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z335 4),Z3866,(R Z7198 u46 46),(R u4 Z335 4)⟩,⟨Z1130,(R (R Z4802 u78 78) u91 91),Z1130,Z1130⟩,⟨Z1961,(R Z5382 u109 109),Z1961,Z1961⟩,⟨(R u53 Z2820 53),Z6262,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z544 u91 91),Z4166,Z7442,(R Z544 u91 91)⟩,⟨Z1338,Z4907,Z1338,Z1338⟩,⟨(R Z2157 u46 46),Z5530,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3015 57),(R Z6518 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u47 Z718 47),(R Z4482 u109 109),(R Z7783 u46 46),(R u47 Z718 47)⟩,⟨Z1553,Z5024,Z1553,Z1553⟩,⟨(R u112 Z2388 112),Z5720,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3385,Z6787,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3470,Z6837,(R u65 Z20 65)⟩,⟨(R Z756 u111 111),Z4567,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1595,Z5078,Z1595,Z1595⟩,⟨(R u112 Z2495 112),(R Z5767 u109 109),(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3729,Z7038,(R u65 Z206 65)⟩,⟨(R u4 Z990 4),(R (R Z4748 u78 78) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),Z5266,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2699 120),Z6074,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z384,(R Z3976 u78 78),(R (R Z7289 u46 46) u64 64),Z384⟩,⟨(R Z1177 u119 119),(R Z4840 u78 78),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u47 Z1995 47),(R Z5430 u91 91),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2929 57),(R Z6334 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4266,(R Z7577 u64 64),(R u68 Z589 68)⟩,⟨Z1398,Z4950,Z1398,Z1398⟩,⟨Z2188,Z5558,Z2188,Z2188⟩,⟨Z3158,Z6646,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3539,Z6895,(R u4 (R u1 Z37 1) 4)⟩,⟨Z859,Z4613,Z859,Z859⟩,⟨(R u32 Z1623 32),Z5114,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5815 u124 124),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z254,Z3780,(R Z7081 u64 64),Z254⟩,⟨(R u117 Z1056 117),(R Z4767 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1860 68),(R Z5310 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),Z6146,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4016 u78 78),Z7364,(R u65 Z431 65)⟩,⟨(R Z1229 u96 96),(R (R Z4860 u78 78) u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u112 Z2058 112),(R Z5471 u91 91),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2945 121),Z6414,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4316 u91 91),(R Z7656 u46 46),(R (R Z647 u78 78) u109 109)⟩,⟨Z1484,(R Z4971 u109 109),Z1484,Z1484⟩,⟨Z2235,(R Z5655 u109 109),Z2235,Z2235⟩,⟨(R (R Z3263 u111 111) u119 119),Z6720,(R (R Z3263 u111 111) u119 119),(R (R Z3263 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3613,Z6934,(R u4 Z144 4)⟩,⟨Z905,(R Z4683 u124 124),Z905,Z905⟩,⟨Z1738,(R Z5170 u109 109),Z1738,Z1738⟩,⟨Z2606,Z5954,Z2606,Z2606⟩⟩,⟨⟨Z315,Z3837,Z7176,Z315⟩,⟨Z1105,(R Z4787 u78 78),Z1105,Z1105⟩,⟨Z1928,Z5353,Z1928,Z1928⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6214,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z493,Z4082,Z7423,Z493⟩,⟨(R u30 Z1300 30),(R (R Z4882 u78 78) u109 109),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u57 Z2102 57),(R (R Z5500 u91 91) u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2981 121),(R Z6478 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z706,Z4402,(R Z7711 u64 64),Z706⟩,⟨(R u30 Z1509 30),Z5007,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R Z2268 u48 48),(R Z5685 u109 109),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3351,Z6759,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3677,Z6985,(R u68 Z166 68)⟩,⟨Z950,Z4729,Z950,Z950⟩,⟨Z1788,(R Z5220 u91 91),Z1788,Z1788⟩,⟨Z2659,(R Z6014 u46 46),Z2659,Z2659⟩⟩,⟨⟨(R u4 Z345 4),Z3875,(R Z7226 u64 64),(R u4 Z345 4)⟩,⟨Z1136,(R (R Z4807 u78 78) u91 91),Z1136,Z1136⟩,⟨Z1966,(R Z5395 u109 109),Z1966,Z1966⟩,⟨(R u120 Z2897 120),(R Z6278 u46 46),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u4 Z551 4),Z4184,(R Z7460 u64 64),(R u4 Z551 4)⟩,⟨Z1343,(R Z4913 u109 109),Z1343,Z1343⟩,⟨Z2166,(R Z5534 u109 109),Z2166,Z2166⟩,⟨(R (R Z3050 u91 91) u124 124),Z6570,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u47 Z723 47),(R Z4502 u124 124),(R Z7796 u64 64),(R u47 Z723 47)⟩,⟨(R u32 Z1557 32),(R Z5030 u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u47 Z2413 47),(R (R Z5729 u109 109) u124 124),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3413,Z6794,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3422,Z6813,(R u1 Z8 1)⟩,⟨Z734,Z4515,Z7818,Z734⟩,⟨(R u32 Z1562 32),Z5042,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u47 Z2418 47),(R Z5750 u124 124),(R u47 Z2418 47),(R u47 Z2418 47)⟩⟩,⟨⟨(R u68 Z171 68),Z3692,Z7003,(R u68 Z171 68)⟩,⟨(R Z968 u91 91),(R Z4734 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1797,Z5229,Z1797,Z1797⟩,⟨Z2668,Z6030,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z353 4),Z3880,(R Z7244 u46 46),(R u4 Z353 4)⟩,⟨Z1153,(R Z4815 u78 78),Z1153,Z1153⟩,⟨Z1971,(R Z5415 u124 124),Z1971,Z1971⟩,⟨(R u120 Z2903 120),Z6298,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u4 Z561 4),Z4206,(R Z7484 u46 46),(R u4 Z561 4)⟩,⟨Z1350,Z4926,Z1350,Z1350⟩,⟨Z2176,Z5541,Z2176,Z2176⟩,⟨(R Z3074 u64 64),(R Z6600 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3489,Z6858,(R u65 Z25 65)⟩,⟨(R u112 Z791 112),Z4585,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R Z1603 u96 96),Z5086,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u112 Z2500 112),Z5782,(R u112 Z2500 112),(R u112 Z2500 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3738,Z7053,(R u65 Z214 65)⟩,⟨(R u68 Z1008 68),(R (R Z4753 u78 78) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),Z5279,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2722 53),(R Z6097 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z401 1),(R Z3988 u78 78),Z7302,(R u1 Z401 1)⟩,⟨(R u32 Z1184 32),(R Z4847 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2016,(R Z5453 u91 91),Z2016,Z2016⟩,⟨(R u121 Z2934 121),Z6358,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z602,Z4291,(R Z7601 u46 46),Z602⟩,⟨Z1418,(R Z4956 u91 91),Z1418,Z1418⟩,⟨Z2198,(R Z5565 u109 109),Z2198,Z2198⟩,⟨(R Z3207 u94 94),(R Z6670 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3555,Z6904,(R u68 (R u65 Z64 65) 68)⟩,⟨Z887,(R (R Z4637 u109 109) u124 124),Z887,Z887⟩,⟨(R u65 Z1689 65),Z5137,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R Z5830 u109 109),Z2560,Z2560⟩⟩,⟨⟨Z277,Z3789,Z7120,Z277⟩,⟨(R u117 Z1065 117),(R Z4773 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1871,(R Z5317 u91 91),Z1871,Z1871⟩,⟨(R u117 Z2750 117),Z6170,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z462,(R (R Z4037 u78 78) u124 124),(R Z7384 u46 46),Z462⟩,⟨(R u57 Z1250 57),(R Z4867 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u120 (R u112 Z2064 112) 120),(R (R Z5478 u91 91) u124 124),(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u57 Z2950 57),(R Z6434 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z653,(R (R Z4359 u91 91) u124 124),(R Z7674 u46 46),Z653⟩,⟨(R Z1497 u94 94),Z4978,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2240 u111 111),Z5667,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3317,Z6733,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3637,(R Z6942 u46 46),(R u4 Z153 4)⟩,⟨Z915,(R Z4699 u124 124),Z915,Z915⟩,⟨Z1749,Z5192,Z1749,Z1749⟩,⟨Z2611,Z5974,Z2611,Z2611⟩⟩,⟨⟨Z327,Z3858,(R Z7187 u64 64),Z327⟩,⟨(R Z1123 u94 94),(R Z4793 u78 78),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1949 u46 46),(R Z5370 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2786 117),Z6236,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z518,(R Z4130 u91 91),Z7432,Z518⟩,⟨Z1328,(R (R Z4895 u78 78) u124 124),Z1328,Z1328⟩,⟨(R u121 Z2125 121),(R Z5508 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3002 57),(R Z6492 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z711,Z4418,(R Z7722 u64 64),Z711⟩,⟨(R u32 (R u30 Z1514 30) 32),(R Z5013 u109 109),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨(R u112 Z2279 112),Z5707,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3359,Z6770,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3428,(R Z6825 u46 46),(R u1 Z12 1)⟩,⟨Z742,(R Z4543 u124 124),(R Z7823 u46 46),Z742⟩,⟨Z1566,(R Z5054 u124 124),Z1566,Z1566⟩,⟨(R (R u47 Z2423 47) u48 48),Z5755,(R (R u47 Z2423 47) u48 48),(R (R u47 Z2423 47) u48 48)⟩⟩,⟨⟨Z175,Z3710,(R Z7018 u46 46),Z175⟩,⟨(R u4 Z976 4),(R Z4739 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1808,Z5234,Z1808,Z1808⟩,⟨Z2675,Z6042,Z2675,Z2675⟩⟩,⟨⟨(R u68 Z367 68),Z3884,(R Z7268 u46 46),(R u68 Z367 68)⟩,⟨Z1157,(R Z4820 u78 78),Z1157,Z1157⟩,⟨Z1975,(R Z5420 u91 91),Z1975,Z1975⟩,⟨(R u120 (R Z2907 u119 119) 120),Z6307,(R u120 (R Z2907 u119 119) 120),(R u120 (R Z2907 u119 119) 120)⟩⟩,⟨⟨(R u68 Z574 68),Z4234,Z7510,(R u68 Z574 68)⟩,⟨Z1364,Z4936,Z1364,Z1364⟩,⟨Z2180,Z5549,Z2180,Z2180⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6614 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,(R Z6870 u46 46),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),Z4598,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5101 u91 91),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R u112 (R Z2504 u111 111) 112),(R (R Z5793 u109 109) u124 124),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩⟩,⟨⟨Z228,Z3754,(R Z7064 u46 46),Z228⟩,⟨(R u68 Z1015 68),(R Z4758 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),(R Z5287 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2728 53),Z6106,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3996 u78 78),(R Z7331 u64 64),(R u65 Z418 65)⟩,⟨Z1209,(R (R Z4851 u78 78) u109 109),Z1209,Z1209⟩,⟨(R (R Z2028 u111 111) u119 119),(R (R Z5461 u91 91) u124 124),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R u121 Z2938 121),Z6378,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z615,(R Z4304 u124 124),Z7634,Z615⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z4961 u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2213,(R Z5578 u124 124),Z2213,Z2213⟩,⟨(R u47 Z3230 47),(R Z6686 u64 64),(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3577,(R Z6913 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨Z892,(R Z4644 u109 109),Z892,Z892⟩,⟨(R u65 Z1703 65),Z5146,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2581,(R Z5837 u109 109),Z2581,Z2581⟩⟩,⟨⟨Z289,Z3803,(R Z7127 u64 64),Z289⟩,⟨Z1076,(R Z4778 u78 78),Z1076,Z1076⟩,⟨(R u117 Z1900 117),(R Z5326 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2758 53),Z6182,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z470,(R Z4044 u78 78),(R (R Z7394 u46 46) u64 64),Z470⟩,⟨(R u121 Z1270 121),(R (R Z4873 u78 78) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u120 (R u112 Z2070 112) 120),(R (R (R Z5485 u91 91) u109 109) u124 124),(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨(R u57 Z2954 57),(R Z6447 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4368 u91 91),(R (R Z7684 u46 46) u64 64),(R u30 Z658 30)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z4999 u124 124),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2252,(R Z5672 u109 109),Z2252,Z2252⟩,⟨Z3325,Z6743,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3645,(R Z6958 u64 64),(R u4 Z158 4)⟩,⟨Z935,Z4707,Z935,Z935⟩,⟨Z1761,(R Z5210 u91 91),Z1761,Z1761⟩,⟨Z2634,Z5986,Z2634,Z2634⟩⟩,⟨⟨Z332,Z3862,Z7194,Z332⟩,⟨(R Z1127 u94 94),(R Z4798 u78 78),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1955,Z5376,Z1955,Z1955⟩,⟨(R u53 Z2817 53),Z6250,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z540 u91 91),Z4150,Z7438,(R Z540 u91 91)⟩,⟨(R Z1335 u94 94),(R (R Z4902 u78 78) u124 124),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2145,Z5526,Z2145,Z2145⟩,⟨(R u57 Z3012 57),Z6510,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u47 Z715 47),Z4471,(R Z7772 u46 46),(R u47 Z715 47)⟩,⟨(R u30 Z1518 30),Z5020,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R Z2320 u46 46),Z5716,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3376,Z6781,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3445,Z6833,(R u1 Z16 1)⟩,⟨(R Z753 u111 111),Z4554,(R Z7838 u46 46),(R Z753 u111 111)⟩,⟨Z1573,Z5068,Z1573,Z1573⟩,⟨(R u112 Z2492 112),Z5760,(R u112 Z2492 112),(R u112 Z2492 112)⟩⟩,⟨⟨(R u1 Z186 1),Z3725,(R Z7030 u64 64),(R u1 Z186 1)⟩,⟨(R u4 Z986 4),(R (R Z4743 u78 78) u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1816,(R Z5260 u109 109),Z1816,Z1816⟩,⟨(R u120 Z2693 120),Z6066,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u68 Z377 68),Z3954,(R Z7279 u46 46),(R u68 Z377 68)⟩,⟨Z1163,(R Z4825 u78 78),Z1163,Z1163⟩,⟨Z1984,(R Z5426 u91 91),Z1984,Z1984⟩,⟨(R u57 Z2914 57),Z6322,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4252,(R Z7557 u46 46),(R u68 Z583 68)⟩,⟨Z1394,Z4942,Z1394,Z1394⟩,⟨Z2185,Z5554,Z2185,Z2185⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6630,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3505,(R Z6879 u46 46),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R Z4609 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5110,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5805,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z249,Z3775,Z7076,Z249⟩,⟨(R u53 Z1032 53),(R Z4763 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),Z5301,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2735 53),Z6126,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4010 u78 78),(R Z7349 u46 46),(R u65 Z427 65)⟩,⟨(R u120 Z1218 120),(R Z4857 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2053 u56 56),(R (R Z5465 u91 91) u109 109),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2942 121),(R Z6398 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z637,Z4310,Z7641,Z637⟩,⟨(R u30 Z1450 30),Z4968,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2224,(R Z5585 u124 124),Z2224,Z2224⟩,⟨(R (R Z3258 u111 111) u119 119),(R Z6710 u64 64),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3586,Z6923,(R u68 (R u65 Z116 65) 68)⟩,⟨Z899,Z4676,Z899,Z899⟩,⟨Z1729,Z5163,Z1729,Z1729⟩,⟨Z2600,Z5868,Z2600,Z2600⟩⟩,⟨⟨Z303,Z3830,(R Z7166 u64 64),Z303⟩,⟨(R u30 Z1093 30),(R Z4783 u78 78),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u117 Z1913 117),(R Z5337 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2762 53),Z6202,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4048 u78 78),Z7412,(R Z488 u78 78)⟩,⟨Z1288,(R (R Z4878 u78 78) u109 109),Z1288,Z1288⟩,⟨(R u57 Z2086 57),(R (R Z5496 u91 91) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2978 121),Z6466,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u30 Z666 30),Z4388,(R Z7704 u64 64),(R u30 Z666 30)⟩,⟨(R u30 Z1506 30),Z5003,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R Z2265 u48 48),Z5679,(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨Z3337,Z6749,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3671,(R Z6978 u46 46),(R u68 Z163 68)⟩,⟨Z942,(R Z4723 u124 124),Z942,Z942⟩,⟨Z1765,(R Z5216 u91 91),Z1765,Z1765⟩,⟨Z2647,Z6002,Z2647,Z2647⟩⟩,⟨⟨(R u4 Z339 4),Z3868,Z7200,(R u4 Z339 4)⟩,⟨Z1132,(R (R Z4803 u78 78) u91 91),Z1132,Z1132⟩,⟨Z1962,(R Z5387 u124 124),Z1962,Z1962⟩,⟨(R u53 Z2821 53),Z6266,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z545 u91 91),Z4170,(R Z7443 u64 64),(R Z545 u91 91)⟩,⟨(R Z1339 u94 94),Z4910,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2159 u46 46),Z5531,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3036 121),Z6526,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u47 Z720 47),Z4490,(R Z7786 u64 64),(R u47 Z720 47)⟩,⟨(R u32 Z1554 32),(R Z5026 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2391,(R Z5722 u124 124),Z2391,Z2391⟩,⟨Z3386,Z6788,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3471,(R Z6838 u64 64),(R u65 Z21 65)⟩,⟨(R Z757 u111 111),(R Z4577 u124 124),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1599,Z5079,Z1599,Z1599⟩,⟨(R u112 Z2496 112),(R Z5776 u124 124),(R u112 Z2496 112),(R u112 Z2496 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3732,Z7042,(R u65 Z207 65)⟩,⟨(R u68 Z999 68),(R Z4749 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z5267,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2704 120),Z6078,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z387,(R Z3980 u78 78),Z7295,Z387⟩,⟨(R Z1178 u119 119),(R (R Z4841 u78 78) u109 109),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨Z2000,(R Z5443 u91 91),Z2000,Z2000⟩,⟨(R u121 Z2930 121),(R Z6336 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4272,Z7580,(R u68 Z590 68)⟩,⟨(R u32 Z1401 32),Z4951,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2189,(R Z5560 u109 109),Z2189,Z2189⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6650 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3540,(R Z6897 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨Z864,Z4614,Z864,Z864⟩,⟨(R (R u32 Z1631 32) u64 64),Z5128,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5816,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z264,Z3782,(R Z7103 u46 46),Z264⟩,⟨(R u117 Z1058 117),(R Z4768 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1862 68),(R Z5311 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),Z6150,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z436,(R (R Z4020 u78 78) u109 109),(R Z7366 u46 46),Z436⟩,⟨Z1235,(R Z4862 u78 78),Z1235,Z1235⟩,⟨(R u120 Z2059 120),(R Z5472 u91 91),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z2946,Z6418,Z2946,Z2946⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4330 u91 91),(R Z7659 u64 64),(R (R Z648 u78 78) u109 109)⟩,⟨Z1485,Z4973,Z1485,Z1485⟩,⟨(R Z2236 u111 111),Z5661,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u120 Z3292 120),Z6725,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3619,Z6935,(R u4 Z145 4)⟩,⟨Z908,Z4686,Z908,Z908⟩,⟨Z1739,(R Z5171 u109 109),Z1739,Z1739⟩,⟨Z2607,Z5958,Z2607,Z2607⟩⟩,⟨⟨Z316,Z3839,Z7177,Z316⟩,⟨Z1108,(R Z4788 u78 78),Z1108,Z1108⟩,⟨Z1937,Z5354,Z1937,Z1937⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6218 u46 46),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z512,Z4085,Z7425,Z512⟩,⟨Z1302,(R Z4889 u78 78),Z1302,Z1302⟩,⟨(R u121 Z2112 121),(R Z5501 u91 91),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2982 121),Z6486,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z707,Z4404,Z7712,Z707⟩,⟨(R u30 Z1510 30),(R Z5009 u124 124),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u112 Z2269 112),(R Z5686 u109 109),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3352,(R Z6760 u46 46),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3680,Z6986,(R u68 Z167 68)⟩,⟨Z956,Z4730,Z956,Z956⟩,⟨Z1789,(R Z5221 u91 91),Z1789,Z1789⟩,⟨(R Z2660 u119 119),(R Z6016 u46 46),(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u4 Z346 4),Z3876,(R Z7237 u64 64),(R u4 Z346 4)⟩,⟨Z1137,(R (R (R Z4810 u78 78) u91 91) u124 124),Z1137,Z1137⟩,⟨Z1967,(R Z5396 u109 109),Z1967,Z1967⟩,⟨(R u120 Z2899 120),(R Z6280 u46 46),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u4 Z554 4),Z4186,(R Z7467 u64 64),(R u4 Z554 4)⟩,⟨Z1344,Z4915,Z1344,Z1344⟩,⟨Z2167,Z5536,Z2167,Z2167⟩,⟨Z3060,Z6578,Z3060,Z3060⟩⟩,⟨⟨(R u47 Z724 47),(R Z4503 u124 124),Z7803,(R u47 Z724 47)⟩,⟨(R u32 Z1558 32),(R Z5031 u109 109),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u47 Z2414 47),(R Z5730 u109 109),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3415,Z6795,Z3415,Z3415⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37871 ok37871)
